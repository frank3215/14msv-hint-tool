/* Pure group parity atoms. No composition, certificate, search or UI imports. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_color_difference.js'));
  else root.HintProofGroupParity = factory(root.HintEngine, root.HintProofColorDifference);
})(typeof self !== 'undefined' ? self : this, function (E, Difference) {
  'use strict';
  const THEORY = 'group-parity';
  const OP_COMBINE = 'group-parity.combine', OP_TIGHT = 'group-parity.tight';
  // Discovery limits only. The checkers impose no source-count or group-size cap.
  const COMBINATION_WORK = 256, TIGHTEN_WORK = 512;
  const fields = (x, keys) => x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(key => keys.includes(key));
  const same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  const cellsOf = (cells, n) => {
    if (!Array.isArray(cells) || !cells.length ||
        cells.some(c => !Number.isInteger(c) || c < 0 || c >= n) ||
        new Set(cells).size !== cells.length) return null;
    return cells.slice().sort((a, b) => a - b);
  };
  const prop = (cells, value) => ({ theory: THEORY, body: { cells: cells.slice(), value } });
  function normalize(body, state) {
    if (!fields(body, ['cells', 'value']) || ![0, 1].includes(body.value)) return null;
    if (!Number.isInteger(state?.st?.length) || state.st.length < 1) return null;
    const cells = cellsOf(body.cells, state?.st?.length);
    return cells ? { cells, value: body.value } : null;
  }
  const theory = Object.freeze({
    normalize,
    negate: b => [[prop(b.cells, 1 - b.value)]],
    split: b => [[prop(b.cells, 0)], [prop(b.cells, 1)]],
    holds: (b, s) => b.cells.every(c => s.st[c] !== -1) &&
      (b.cells.filter(c => s.st[c] === 1).length & 1) === b.value,
  });
  function neighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      const rr = r + dr, cc = c + dc;
      if ((dr || dc) && rr >= 0 && rr < N && cc >= 0 && cc < N) out.push(rr * N + cc);
    }
    return out;
  }
  const boardOK = (ctx, s) => Number.isInteger(ctx?.N) && ctx.N > 0 &&
    s?.st?.length === ctx.N * ctx.N && s.st.every(v => [-1, 0, 1].includes(v));
  function clueSource(ctx, s, ref) {
    if (!boardOK(ctx, s) || ctx.liar !== true || ctx.multi || ctx.wall || ctx.cancellation || ctx.cross ||
        !fields(ref, ['cell', 'value']) || !Number.isInteger(ref.cell) || !Number.isInteger(ref.value) ||
        !Array.isArray(ctx.clues) ||
        ctx.clues.filter(c => c.cell === ref.cell).length !== 1 ||
        !ctx.clues.some(c => c.cell === ref.cell && c.value === ref.value) ||
        ref.cell < 0 || ref.cell >= s.st.length || s.st[ref.cell] !== 0 ||
        ref.value < 0 || ref.value > 9) return null;
    // Read only the authorized clue digit. Other board digits never enter here.
    const ch = ctx.rows?.[Math.floor(ref.cell / ctx.N)]?.[ref.cell % ctx.N];
    // Public verifyProof supplies authorized clues and parsed facts after
    // checking the board encoding; its context does not include rows.
    if (ctx.rows && ch !== '?' && E.clueValue(ch) !== ref.value) return null;
    const all = neighbors(ctx.N, ref.cell), cells = all.filter(c => s.st[c] === -1);
    const flags = all.filter(c => s.st[c] === 1).length;
    const allowed = [ref.value - 1, ref.value + 1]
      .filter(n => n >= flags && n <= flags + cells.length);
    if (!allowed.length) return null;
    const value = (allowed[0] - flags) & 1;
    if (allowed.some(n => ((n - flags) & 1) !== value)) return null;
    return { cells, value, support: [ref.cell, ...all] };
  }
  function countBody(p, s) {
    const b = p?.body, cells = cellsOf(b?.cells, s.st.length);
    return p?.theory === 'count' && fields(b, ['cells', 'side', 'value']) && cells &&
      ['exact', 'min', 'max'].includes(b.side) && Number.isInteger(b.value) &&
      b.value >= 0 && b.value <= cells.length ? { ...b, cells } : null;
  }
  function factSource(p, s) {
    if (p?.theory === Difference.THEORY) {
      const b = Difference.normalizeColorDifference(p.body, s);
      if (!b || b.side !== 'exact') return null;
      const positive = b.positive.filter(c => s.st[c] === -1);
      const negative = b.negative.filter(c => s.st[c] === -1);
      const value = b.value - b.positive.filter(c => s.st[c] === 1).length +
        b.negative.filter(c => s.st[c] === 1).length;
      if (value < -negative.length || value > positive.length) return null;
      // Modulo two, subtracting a mine and adding it are identical. Known
      // positive/negative mines must first be removed with their actual signs.
      return { cells: [...positive, ...negative].sort((a, b) => a - b),
        value: value & 1, support: [...b.positive, ...b.negative] };
    }
    const b = p?.theory === THEORY ? normalize(p.body, s) : countBody(p, s);
    if (!b || p.theory === 'count' && b.side !== 'exact') return null;
    const flags = b.cells.filter(c => s.st[c] === 1).length;
    const cells = b.cells.filter(c => s.st[c] === -1);
    if (p.theory === 'count' && (b.value < flags || b.value > flags + cells.length)) return null;
    return { cells, value: (b.value - flags) & 1, support: b.cells };
  }
  function resolvedProp(p, s) {
    const ref = p?.ref;
    const f = s.facts?.find(f => f.kind === ref?.kind && f.scope === ref?.scope && f.id === ref?.id);
    const actual = f?.kind === 'prop' ? f.content :
      f?.kind === 'bound' ? { theory: 'count', body: f.content } : null;
    // Runtime-resolved premises must correspond to an actual scoped fact.
    if (!actual || JSON.stringify(actual) !== JSON.stringify(p.prop)) return null;
    return actual;
  }
  function combine(sources) {
    const cells = new Set(), support = new Set();
    let value = 0;
    for (const source of sources) {
      value ^= source.value;
      for (const c of source.cells) if (!cells.delete(c)) cells.add(c);
      source.support.forEach(c => support.add(c));
    }
    return { cells: [...cells].sort((a, b) => a - b), value, support: [...support] };
  }
  const reads = (s, support) => [...new Set(support)].sort((a, b) => a - b)
    .map(cell => ({ cell, val: s.st[cell] }));
  function checkCombine(ctx, s, { step, claims, premises }) {
    if (!boardOK(ctx, s) || !fields(step.args, ['clues']) || !Array.isArray(step.args.clues) ||
        claims.length !== 1 || claims[0].prop?.theory !== THEORY ||
        !step.args.clues.length && !premises.length) return false;
    if (new Set(step.args.clues.map(c => c.cell)).size !== step.args.clues.length ||
        new Set(premises.map(p => JSON.stringify(p.ref))).size !== premises.length) return false;
    const sources = [...step.args.clues.map(c => clueSource(ctx, s, c)),
      ...premises.map(p => factSource(resolvedProp(p, s), s))];
    if (sources.some(x => !x)) return false;
    const result = combine(sources), b = normalize(claims[0].prop.body, s);
    return b && same(b.cells, result.cells) && b.value === result.value ?
      { reads: reads(s, result.support) } : false;
  }
  function interval(parity, bounds, s) {
    const source = factSource(parity, s);
    if (!source?.cells.length) return null;
    let low = 0, high = source.cells.length;
    for (const p of bounds) {
      const b = countBody(p, s);
      if (!b) return null;
      const cells = b.cells.filter(c => s.st[c] === -1);
      const value = b.value - b.cells.filter(c => s.st[c] === 1).length;
      if (!same(cells, source.cells)) return null;
      if (b.side !== 'max') low = Math.max(low, value);
      if (b.side !== 'min') high = Math.min(high, value);
    }
    const first = low + ((source.value - low) & 1);
    const last = high - ((high - source.value) & 1);
    return first === last && first >= 0 && last <= source.cells.length ?
      { cells: source.cells, side: 'exact', value: first } : null;
  }
  function checkTight(ctx, s, { step, claims, premises }) {
    if (!boardOK(ctx, s) || !fields(step.args, []) || premises.length < 1 || claims.length !== 1) return false;
    const [parity, ...bounds] = premises.map(p => resolvedProp(p, s));
    if (parity?.theory !== THEORY || bounds.some(p => p?.theory !== 'count')) return false;
    const result = interval(parity, bounds, s), b = countBody(claims[0].prop, s);
    return b && result && b.side === 'exact' && same(b.cells, result.cells) && b.value === result.value ?
      { reads: reads(s, [...parity.body.cells, ...bounds.flatMap(p => p.body.cells)]) } : false;
  }
  const refOf = f => ({ kind: f.kind, scope: f.scope, id: f.id });
  const nextId = s => 1 + Math.max(0, ...s.facts.filter(f => f.kind === 'prop' && f.scope === s.scope).map(f => f.id));
  const has = (s, p) => s.facts.some(f => f.kind === 'prop' &&
    JSON.stringify(f.content) === JSON.stringify(p));
  function canGenerate(ctx, s) {
    if (!boardOK(ctx, s)) return false;
    // Raw clue parity remains an L reader. Other modes enter through actual
    // published exact differences (or their published parity consequences),
    // never merely through a balance flag or an arbitrary visible digit.
    if (ctx.liar === true) return true;
    return (s.facts || []).some(f => {
      const p = f.kind === 'prop' ? f.content : null;
      return [Difference.THEORY, THEORY].includes(p?.theory) &&
        !!factSource(p, s)?.cells.length;
    });
  }
  function proposal(s, op, args, premises, p) {
    return { steps: [{ kind: 'operator', op, args, premises,
      claims: [{ id: nextId(s), prop: p }], children: [] }], provider: 'composition', variant: op };
  }
  function* generateCombine(ctx, s) {
    if (!canGenerate(ctx, s)) return;
    const sources = [];
    for (const f of s.facts) {
      const p = f.kind === 'prop' ? f.content : f.kind === 'bound' ? { theory: 'count', body: f.content } : null;
      const source = factSource(p, s);
      if (source?.cells.length) sources.push({ source, ref: refOf(f) });
    }
    for (const c of ctx.clues || []) {
      const clue = { cell: c.cell, value: c.value }, source = clueSource(ctx, s, clue);
      if (source) sources.push({ source, clue });
    }
    let work = COMBINATION_WORK;
    const seen = new Set();
    // One source or one pair per proposal. More sources can be composed through
    // published parity facts, so no separate three-clue algorithm is needed.
    for (let i = 0; i < sources.length && work > 0; i++) for (let j = -1; j < i && work-- > 0; j++) {
      const chosen = j < 0 ? [sources[i]] : [sources[j], sources[i]];
      const r = combine(chosen.map(x => x.source));
      if (!r.cells.length) continue;
      const p = prop(r.cells, r.value), key = JSON.stringify(p);
      if (seen.has(key) || has(s, p)) continue;
      seen.add(key);
      yield proposal(s, OP_COMBINE, { clues: chosen.flatMap(x => x.clue ? [x.clue] : []) },
        chosen.flatMap(x => x.ref ? [x.ref] : []), p);
    }
  }
  function* generateTight(ctx, s) {
    if (!canGenerate(ctx, s)) return;
    let work = TIGHTEN_WORK;
    for (const f of s.facts) {
      if (f.kind !== 'prop' || f.content?.theory !== THEORY) continue;
      const source = factSource(f.content, s);
      if (!source?.cells.length) continue;
      let lower = null, upper = null;
      for (const g of s.facts) {
        if (work-- <= 0) return;
        const p = g.kind === 'prop' ? g.content : g.kind === 'bound' ? { theory: 'count', body: g.content } : null;
        const b = countBody(p, s);
        if (!b || !same(b.cells.filter(c => s.st[c] === -1), source.cells)) continue;
        const value = b.value - b.cells.filter(c => s.st[c] === 1).length;
        if (b.side !== 'max' && (!lower || value > lower.value)) lower = { g, p, value };
        if (b.side !== 'min' && (!upper || value < upper.value)) upper = { g, p, value };
      }
      const chosen = [...new Map([lower, upper].filter(Boolean).map(x => [JSON.stringify(refOf(x.g)), x])).values()];
      const b = interval(f.content, chosen.map(x => x.p), s);
      if (!b) continue;
      const p = { theory: 'count', body: b };
      if (!has(s, p)) yield proposal(s, OP_TIGHT, {}, [refOf(f), ...chosen.map(x => refOf(x.g))], p);
    }
  }
  const operators = Object.freeze({
    [OP_COMBINE]: Object.freeze({ check: checkCombine, generate: generateCombine }),
    [OP_TIGHT]: Object.freeze({ check: checkTight, generate: generateTight }),
  });
  const extension = Object.freeze({ theories: Object.freeze({ [THEORY]: theory }), operators });
  return Object.freeze({ THEORY, OP_COMBINE, OP_TIGHT, theory, check: checkCombine, generate: generateCombine,
    checkCombine, checkTight, generateCombine, generateTight, canGenerate, extension,
    budgets: Object.freeze({ combinations: COMBINATION_WORK, tightening: TIGHTEN_WORK }) });
});
