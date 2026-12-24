/* B parity recipes propose existing atoms; they neither assign board cells nor
 * own a checker/runtime. The caller supplies pure b.line-difference candidates
 * so Source can integrate this module without a circular dependency.
 */
(function(root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_group_parity.js'),
      require('./proof_count_difference.js'), require('./proof_color_difference.js'));
  else root.HintProofBalanceParityRecipes = factory(root.HintProofGroupParity,
    root.HintProofCountDifference, root.HintProofColorDifference);
})(typeof self !== 'undefined' ? self : this, function(Parity, Compare, Difference) {
  'use strict';
  const VARIANT = 'b-group-parity';
  // Discovery budgets only. Group sizes, readings and differences are variable.
  const budgets = Object.freeze({ seeds: 128, parities: 512, comparisons: 2048, candidates: 2 });
  const mixed = ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'domino', 'quad', 'triple', 'conn', 'outside'];
  const clone = x => JSON.parse(JSON.stringify(x));
  const refOf = f => ({ kind: f.kind, scope: f.scope, id: f.id });
  const keyRef = r => JSON.stringify([r.kind || 'prop', r.scope, r.id]);
  const propOf = f => f.kind === 'prop' ? f.content :
    f.kind === 'bound' ? { theory: 'count', body: f.content } : null;
  const count = body => ({ theory: 'count', body });
  const nextId = s => 1 + Math.max(0, ...s.facts.filter(f =>
    f.kind === 'prop' && f.scope === s.scope).map(f => f.id));
  function guard(ctx, s) {
    return ctx?.balance === true && !mixed.some(k => ctx[k]) &&
      Number.isInteger(ctx.N) && ctx.N > 0 && s?.version === 2 &&
      s.st?.length === ctx.N * ctx.N && Array.isArray(s.facts) &&
      s.st.every(v => [-1, 0, 1].includes(v));
  }
  function exact(p, s) {
    if (p?.theory === Difference.THEORY)
      return Difference.normalizeColorDifference(p.body, s)?.side === 'exact';
    const b = p?.body;
    return p?.theory === 'count' && b?.side === 'exact' &&
      Array.isArray(b.cells) && b.cells.length > 0 &&
      new Set(b.cells).size === b.cells.length &&
      b.cells.every(c => Number.isInteger(c) && c >= 0 && c < s.st.length) &&
      Number.isInteger(b.value) && b.value >= 0 && b.value <= b.cells.length;
  }
  function remainingCount(p, s) {
    if (!exact(p, s) || p.theory !== 'count') return null;
    const cells = p.body.cells.filter(c => s.st[c] === -1).sort((a, b) => a - b);
    const value = p.body.value - p.body.cells.filter(c => s.st[c] === 1).length;
    return value >= 0 && value <= cells.length ? { cells, value } : null;
  }
  function compile(s, terminal) {
    const steps = [], seen = new Set(), refs = new Map();
    let id = nextId(s);
    function visit(node) {
      if (seen.has(node)) return;
      seen.add(node);
      node.parents.forEach(visit);
      if (!node.step) { refs.set(keyRef(node.ref), node.ref); return; }
      const step = clone(node.step);
      step.premises = step.premises.map(r => refs.get(keyRef(r)) || r);
      step.claims = step.claims.map(c => {
        refs.set(keyRef({ kind: 'prop', scope: s.scope, id: c.id }),
          { kind: 'prop', scope: s.scope, id });
        return { ...c, id: id++ };
      });
      steps.push(step);
    }
    visit(terminal);
    return { steps, provider: 'composition', trust: 'atomic', variant: VARIANT,
      discoveryEffort: steps.length };
  }
  function* generate(ctx, s, objective, options = {}) {
    if (!guard(ctx, s)) return;
    const target = objective?.target || ctx.target;
    if (!Number.isInteger(target?.cell) || s.st[target.cell] !== -1 ||
        ![0, 1].includes(target.value)) return;
    const limits = { ...budgets, ...options.budgets };
    for (const k of Object.keys(budgets))
      if (!Number.isSafeInteger(limits[k]) || limits[k] < 0)
        throw new Error('Invalid B parity budget: ' + k);
    const stats = options.stats || {};
    Object.assign(stats, { seeds: 0, parities: 0, comparisons: 0,
      candidates: 0, stopReason: 'running' });
    if (!limits.candidates) { stats.stopReason = 'candidate-limit'; return; }
    let virtualId = nextId(s);
    const inputs = [], publishedParities = [], inputKeys = new Set();
    function node(p, step, parents = [], ref = null) {
      const r = ref || { kind: 'prop', scope: s.scope, id: virtualId++ };
      const actual = step ? { ...clone(step), claims: [{ id: r.id, prop: clone(p) }] } : null;
      return { prop: p, step: actual, parents, ref: r,
        fact: { ...r, content: r.kind === 'bound' ? p.body : p } };
    }
    function add(p, step, ref) {
      if ((!exact(p, s) && p?.theory !== Parity.THEORY) ||
          inputKeys.has(JSON.stringify(p))) return;
      if (stats.seeds >= limits.seeds) return;
      inputKeys.add(JSON.stringify(p));
      const n = node(p, step, [], ref);
      (p.theory === Parity.THEORY ? publishedParities : inputs).push(n);
      stats.seeds++;
    }
    const atomic = (op, premises, p, args = {}) => ({ kind: 'operator', op, args, premises,
      claims: [{ id: virtualId, prop: p }], children: [] });
    for (const f of s.facts) add(propOf(f), null, refOf(f));
    // Only authorized clues supply digits. Existing exact counts/differences
    // are equally valid inputs, including legacy bound publications.
    for (const q of ctx.clues || []) {
      const all = ctx.adj?.[q.cell];
      if (!all || s.st[q.cell] !== 0) continue;
      const b = { cells: all.filter(c => s.st[c] === -1).sort((a, b) => a - b),
        side: 'exact', value: q.value - all.filter(c => s.st[c] === 1).length };
      const p = count(b);
      add(p, atomic('count.source', [{ kind: 'clue', cell: q.cell, value: q.value }], p));
    }
    const supplied = typeof options.lineCandidates === 'function' ?
      options.lineCandidates(ctx, s, objective) : options.lineCandidates || [];
    for (const candidate of supplied) {
      const step = candidate?.steps?.[0] || candidate;
      if (candidate?.steps?.length > 1 || step?.op !== 'b.line-difference' ||
          step.premises?.length || step.children?.length || step.claims?.length !== 1) continue;
      add(step.claims[0].prop, step);
    }
    function checkedNode(candidate, parents, checker) {
      const step = candidate.steps[0], local = { ...s, facts: parents.map(n => n.fact) };
      const premises = step.premises.map(ref => {
        const n = parents.find(n => keyRef(n.ref) === keyRef(ref));
        return { ref, prop: n?.prop };
      });
      if (!checker(ctx, local, { step, claims: step.claims, premises })) return null;
      return node(step.claims[0].prop, step, parents.filter(n =>
        step.premises.some(r => keyRef(r) === keyRef(n.ref))));
    }
    const parityNodes = publishedParities.slice(), seenParity = new Set(
      parityNodes.map(n => JSON.stringify(n.prop)));
    // Each combine is one atom. Published parity facts can be reused on later
    // calls, so variable-length combinations do not require private closure.
    for (let i = 0; i < inputs.length && stats.parities < limits.parities; i++)
      for (let j = -1; j < i && stats.parities < limits.parities; j++) {
        const parents = j < 0 ? [inputs[i]] : [inputs[j], inputs[i]];
        for (const c of Parity.generateCombine(ctx, { ...s, facts: parents.map(n => n.fact) })) {
          if (stats.parities++ >= limits.parities) break;
          const p = c.steps[0].claims[0].prop, k = JSON.stringify(p);
          if (seenParity.has(k)) continue;
          const n = checkedNode(c, parents, Parity.checkCombine);
          if (n) { seenParity.add(k); parityNodes.push(n); }
        }
      }
    // Small disjoint intermediate groups first; this ranks candidates, never
    // limits the parity theorem to two cells or a particular geometry.
    parityNodes.sort((a, b) => Number(a.prop.body.cells.includes(target.cell)) -
      Number(b.prop.body.cells.includes(target.cell)) ||
      a.prop.body.cells.length - b.prop.body.cells.length);
    const seenCandidates = new Set();
    for (const parity of parityNodes) {
      for (const c of Parity.generateTight(ctx, { ...s, facts: [parity.fact] })) {
        const tight = checkedNode(c, [parity], Parity.checkTight);
        if (!tight) continue;
        for (const input of inputs) {
          const parents = [input, tight], local = { ...s, facts: parents.map(n => n.fact) };
          for (const comparison of Compare.generateCompare(ctx, local)) {
            if (stats.comparisons++ >= limits.comparisons) {
              stats.stopReason = 'comparison-limit'; return;
            }
            const diff = checkedNode(comparison, parents, Compare.checkCompare);
            if (!diff) continue;
            for (const b of Difference.derivedUpperBounds(diff.prop.body, s.st)) {
              const upper = node(count(b),
                atomic(Difference.OP_UPPER_BOUND, [diff.ref], count(b)), [diff]);
              const finish = (parent, cells, val) => {
                const step = { kind: 'operator', op: 'count.fill', args: {},
                  premises: [parent.ref], claims: cells.map((cell, i) =>
                    ({ id: virtualId + i, prop: { theory: 'bool', body: { cell, val } } })),
                  children: [] };
                virtualId += cells.length;
                return compile(s, { parents: [parent], step });
              };
              const candidates = [];
              if (target.value === 0 && b.value === 0 && b.cells.includes(target.cell))
                candidates.push(finish(upper, b.cells, 0));
              if (target.value === 1) for (const whole of inputs) {
                const w = remainingCount(whole.prop, s);
                if (!w || !b.cells.every(c => w.cells.includes(c))) continue;
                const rest = w.cells.filter(c => !b.cells.includes(c));
                if (!rest.includes(target.cell) || w.value - b.value !== rest.length) continue;
                const p = count({ cells: rest, side: 'min', value: rest.length });
                const remainder = node(p, atomic('count.remainder', [whole.ref, upper.ref], p),
                  [whole, upper]);
                candidates.push(finish(remainder, rest, 1));
              }
              for (const result of candidates) {
                const k = JSON.stringify(result.steps);
                if (seenCandidates.has(k)) continue;
                seenCandidates.add(k); stats.candidates++;
                if (stats.candidates >= limits.candidates) stats.stopReason = 'candidate-limit';
                yield result;
                if (stats.candidates >= limits.candidates) return;
              }
            }
          }
        }
      }
    }
    stats.stopReason = stats.parities >= limits.parities ? 'parity-limit' : 'done';
  }
  return Object.freeze({ VARIANT, budgets, guard, generate, propose: generate });
});
