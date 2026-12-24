/* Pure group-count comparison. Reuses the existing color-difference theory;
 * no clue reader, geometry, composition, certificate or search dependency.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_color_difference.js'));
  else root.HintProofCountDifference = factory(root.HintProofColorDifference);
})(typeof self !== 'undefined' ? self : this, function (Difference) {
  'use strict';
  const THEORY = Difference.THEORY;
  const OP_COMPARE = 'count.compare';
  const OP_IMPLICATION = 'bool.difference-implication';
  const COMPARE_WORK = 256, IMPLICATION_WORK = 256;
  const fields = (x, keys) => x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(k => keys.includes(k));
  const stable = x => x && typeof x === 'object' ?
    Array.isArray(x) ? '[' + x.map(stable).join(',') + ']' :
      '{' + Object.keys(x).sort().map(k => JSON.stringify(k) + ':' + stable(x[k])).join(',') + '}' :
    JSON.stringify(x);
  const refOf = f => ({ kind: f.kind, scope: f.scope, id: f.id });
  const boardOK = s => Array.isArray(s?.st) && s.st.length > 0 &&
    s.st.every(v => [-1, 0, 1].includes(v));
  function countBody(p, s) {
    const b = p?.body;
    if (p?.theory !== 'count' || !fields(b, ['cells', 'side', 'value']) ||
        b.side !== 'exact' || !Array.isArray(b.cells) || !b.cells.length ||
        new Set(b.cells).size !== b.cells.length ||
        b.cells.some(c => !Number.isInteger(c) || c < 0 || c >= s.st.length) ||
        !Number.isInteger(b.value) || b.value < 0 || b.value > b.cells.length) return null;
    return b;
  }
  function source(p, s) {
    let positive, negative, value;
    if (p?.theory === THEORY) {
      const b = Difference.normalizeColorDifference(p.body, s);
      if (!b || b.side !== 'exact') return null;
      ({ positive, negative, value } = b);
    } else {
      const b = countBody(p, s);
      if (!b) return null;
      positive = b.cells; negative = []; value = b.value;
    }
    const support = [...positive, ...negative];
    value -= positive.filter(c => s.st[c] === 1).length;
    value += negative.filter(c => s.st[c] === 1).length;
    positive = positive.filter(c => s.st[c] === -1);
    negative = negative.filter(c => s.st[c] === -1);
    if (value < -negative.length || value > positive.length) return null;
    return { positive, negative, value, support };
  }
  function factProp(f) {
    return f?.kind === 'prop' ? f.content :
      f?.kind === 'bound' ? { theory: 'count', body: f.content } : null;
  }
  function resolved(p, s) {
    const ref = p?.ref;
    const f = s.facts?.find(f => f.kind === ref?.kind && f.scope === ref?.scope && f.id === ref?.id);
    const actual = factProp(f);
    // Re-read the scoped publication, not a caller-supplied numerical premise.
    return actual && stable(actual) === stable(p.prop) ? actual : null;
  }
  function combine(sources, signs) {
    const weights = new Map(), support = new Set();
    let value = 0;
    for (let i = 0; i < sources.length; i++) {
      const s = sources[i], sign = signs[i];
      value += sign * s.value;
      for (const c of s.positive) weights.set(c, (weights.get(c) || 0) + sign);
      for (const c of s.negative) weights.set(c, (weights.get(c) || 0) - sign);
      s.support.forEach(c => support.add(c));
    }
    if ([...weights.values()].some(w => ![-1, 0, 1].includes(w))) return null;
    const positive = [...weights].filter(([, w]) => w === 1).map(([c]) => c).sort((a, b) => a - b);
    const negative = [...weights].filter(([, w]) => w === -1).map(([c]) => c).sort((a, b) => a - b);
    return { body: { positive, negative, side: 'exact', value }, support: [...support] };
  }
  const reads = (s, cells) => [...new Set(cells)].sort((a, b) => a - b)
    .map(cell => ({ cell, val: s.st[cell] }));
  function checkCompare(ctx, s, { step, claims, premises }) {
    if (!boardOK(s) || !fields(step.args, ['signs']) || !Array.isArray(step.args.signs) ||
        !premises.length || step.args.signs.length !== premises.length ||
        step.args.signs.some(k => k !== 1 && k !== -1) ||
        claims.length !== 1 || claims[0].prop?.theory !== THEORY) return false;
    const sources = premises.map(p => source(resolved(p, s), s));
    if (sources.some(p => !p)) return false;
    const result = combine(sources, step.args.signs);
    const b = Difference.normalizeColorDifference(claims[0].prop.body, s, ctx);
    return result && b && stable(b) === stable(result.body) ?
      { reads: reads(s, result.support) } : false;
  }
  function implicationBodies(relation) {
    if (relation.value !== 0) return [];
    const out = [];
    for (const [single, group] of [[relation.positive, relation.negative],
      [relation.negative, relation.positive]]) {
      if (single.length !== 1) continue;
      for (const cell of group) out.push({ when: { cell, val: 1 }, then: { cell: single[0], val: 1 } });
    }
    return out;
  }
  function checkImplication(ctx, s, { step, claims, premises }) {
    if (!boardOK(s) || !fields(step.args || {}, []) || premises.length !== 1 || !claims.length) return false;
    const p = resolved(premises[0], s);
    if (p?.theory !== THEORY) return false;
    const relation = source(p, s);
    if (!relation) return false;
    const allowed = implicationBodies(relation);
    return claims.every(c => c.prop?.theory === 'implication' &&
      allowed.some(b => stable(b) === stable(c.prop.body))) ?
      { reads: reads(s, relation.support) } : false;
  }
  const has = (s, p) => s.facts.some(f => stable(factProp(f)) === stable(p));
  const nextId = s => 1 + Math.max(0, ...s.facts.filter(f => f.kind === 'prop' &&
    f.scope === s.scope).map(f => f.id));
  function proposal(s, op, args, refs, props) {
    const id = nextId(s);
    return { steps: [{ kind: 'operator', op, args, premises: refs,
      claims: props.map((prop, i) => ({ id: id + i, prop })), children: [] }],
    provider: 'composition', variant: op };
  }
  function* generateCompare(ctx, s) {
    if (!boardOK(s)) return;
    const sources = s.facts.map(f => ({ f, p: source(factProp(f), s) }))
      .filter(x => x.p).sort((a, b) => Number(factProp(a.f).theory === THEORY) -
        Number(factProp(b.f).theory === THEORY));
    let work = COMPARE_WORK;
    const seen = new Set();
    // Pairwise proposals compose through published differences. The checker
    // accepts variable-length signatures; this is a separate discovery budget.
    for (let i = 0; i < sources.length; i++) for (let j = 0; j < i; j++)
      for (const signs of [[1, -1], [-1, 1], [1, 1], [-1, -1]]) {
        if (work-- <= 0) return;
        const chosen = [sources[j], sources[i]], result = combine(chosen.map(x => x.p), signs);
        if (!result || !Difference.normalizeColorDifference(result.body, s, ctx)) continue;
        const p = { theory: THEORY, body: result.body }, key = stable(p);
        if (seen.has(key) || has(s, p)) continue;
        seen.add(key);
        yield proposal(s, OP_COMPARE, { signs }, chosen.map(x => refOf(x.f)), [p]);
      }
  }
  function* generateImplications(ctx, s) {
    if (!boardOK(s)) return;
    let work = IMPLICATION_WORK;
    for (const f of s.facts) {
      if (factProp(f)?.theory !== THEORY) continue;
      const relation = source(factProp(f), s);
      if (!relation) continue;
      const props = [];
      for (const body of implicationBodies(relation)) {
        if (work-- <= 0) return;
        const p = { theory: 'implication', body };
        if (!has(s, p)) props.push(p);
      }
      if (props.length) yield proposal(s, OP_IMPLICATION, {}, [refOf(f)], props);
    }
  }
  const operators = Object.freeze({
    [OP_COMPARE]: Object.freeze({ check: checkCompare, generate: generateCompare }),
    [OP_IMPLICATION]: Object.freeze({ check: checkImplication, generate: generateImplications }),
  });
  return Object.freeze({ THEORY, OP_COMPARE, OP_IMPLICATION, checkCompare, checkImplication,
    generateCompare, generateImplications, operators, extension: Object.freeze({ operators }),
    budgets: Object.freeze({ compare: COMPARE_WORK, implications: IMPLICATION_WORK }) });
});
