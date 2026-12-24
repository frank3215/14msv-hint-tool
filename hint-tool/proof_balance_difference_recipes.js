/* B difference recipes: propose existing atoms, never commit a proof state.
 * The caller supplies b.line-difference candidates to avoid a Source/registry
 * dependency cycle. Published exact counts/differences are equally valid
 * inputs. Virtual facts retain a DAG of real sources; compile() emits only
 * the needed DAG, with consecutive public prop IDs, for public inspection.
 */
(function(root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_count_difference.js'), require('./proof_color_difference.js'));
  else root.HintProofBalanceDifferenceRecipes =
    factory(root.HintProofCountDifference, root.HintProofColorDifference);
})(typeof self !== 'undefined' ? self : this, function(CountDiff, Difference) {
  'use strict';
  const VARIANT = 'b-difference-cancellation';
  // Discovery limits only; neither the atom nor its checker limits the number
  // of source groups. New differences may be compared again with any group.
  const budgets = Object.freeze({ seeds: 128, nodes: 256, pairs: 2048, candidates: 2 });
  const mixed = ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'domino', 'quad', 'triple', 'conn', 'outside'];
  const clone = value => JSON.parse(JSON.stringify(value));
  const refOf = f => ({ kind: f.kind, scope: f.scope, id: f.id });
  const refKey = r => JSON.stringify([r.kind || 'prop', r.scope, r.id]);
  const propOf = f => f.kind === 'prop' ? f.content :
    f.kind === 'bound' ? { theory: 'count', body: f.content } : null;
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const count = body => ({ theory: 'count', body });
  const bool = (cell, val) => ({ theory: 'bool', body: { cell, val } });
  const nextId = s => 1 + Math.max(0, ...s.facts.filter(f =>
    f.kind === 'prop' && f.scope === s.scope).map(f => f.id));

  function guard(ctx, s) {
    return ctx?.balance === true && !mixed.some(k => ctx[k]) &&
      Number.isInteger(ctx.N) && ctx.N > 0 && s?.version === 2 &&
      Array.isArray(s.st) && s.st.length === ctx.N * ctx.N &&
      s.st.every(v => v === -1 || v === 0 || v === 1) && Array.isArray(s.facts);
  }
  function relation(p, s) {
    let b;
    if (p?.theory === Difference.THEORY) {
      b = Difference.normalizeColorDifference(p.body, s);
      if (b?.side !== 'exact') return null;
    } else {
      const q = p?.body;
      if (p?.theory !== 'count' || q?.side !== 'exact' || !q.cells?.length ||
          new Set(q.cells).size !== q.cells.length || !Number.isInteger(q.value) ||
          q.value < 0 || q.value > q.cells.length ||
          q.cells.some(c => !Number.isInteger(c) || c < 0 || c >= s.st.length)) return null;
      b = { positive: q.cells, negative: [], value: q.value };
    }
    const positive = sorted(b.positive.filter(c => s.st[c] === -1));
    const negative = sorted(b.negative.filter(c => s.st[c] === -1));
    const value = b.value - b.positive.filter(c => s.st[c] === 1).length +
      b.negative.filter(c => s.st[c] === 1).length;
    if ((!positive.length && !negative.length) ||
        value < -negative.length || value > positive.length) return null;
    return { positive, negative, value };
  }
  function key(b) {
    const a = JSON.stringify([b.positive, b.negative, b.value]);
    const reverse = JSON.stringify([b.negative, b.positive, -b.value]);
    return a < reverse ? a : reverse;
  }
  function atomic(id, op, premises, props) {
    return { kind: 'operator', op, args: {}, premises,
      claims: props.map((prop, i) => ({ id: id + i, prop })), children: [] };
  }
  function compile(s, terminal) {
    const steps = [], mapped = new Map(), visited = new Set();
    let id = nextId(s);
    function visit(node) {
      if (visited.has(node)) return;
      visited.add(node);
      node.parents.slice().sort((a, b) =>
        (b.countLeaves?.size || 0) - (a.countLeaves?.size || 0)).forEach(visit);
      if (!node.step) { mapped.set(refKey(node.ref), node.ref); return; }
      const step = clone(node.step);
      step.premises = step.premises.map(r => mapped.get(refKey(r)) || r);
      step.claims = step.claims.map(c => {
        mapped.set(refKey({ kind: 'prop', scope: s.scope, id: c.id }),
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
      if (!Number.isSafeInteger(limits[k]) || limits[k] < 0) throw new Error('Invalid B recipe budget: ' + k);
    if (!limits.candidates) return;
    const stats = options.stats || {};
    Object.assign(stats, { seeds: 0, nodes: 0, pairs: 0, comparisons: 0,
      candidates: 0, stopReason: 'running' });
    const nodes = [], byKey = new Map(), tasks = [];
    let virtualId = nextId(s);
    const precedes = (a, b) => a.score > b.score || a.score === b.score &&
      (a.b.index < b.b.index || a.b.index === b.b.index && a.a.index < b.a.index);
    function pushPair(a, b) {
      const task = { a, b, score: priority([a, b]) };
      let i = tasks.length; tasks.push(task);
      while (i > 0) {
        const parent = (i - 1) >> 1;
        if (!precedes(task, tasks[parent])) break;
        tasks[i] = tasks[parent]; i = parent;
      }
      tasks[i] = task;
    }
    function popPair() {
      const first = tasks[0], last = tasks.pop();
      if (tasks.length) {
        let i = 0;
        while (i * 2 + 1 < tasks.length) {
          let child = i * 2 + 1;
          if (child + 1 < tasks.length && precedes(tasks[child + 1], tasks[child])) child++;
          if (!precedes(tasks[child], last)) break;
          tasks[i] = tasks[child]; i = child;
        }
        tasks[i] = last;
      }
      return first;
    }
    function make(prop, step, parents = [], published = null) {
      const b = relation(prop, s);
      if (!b || byKey.has(key(b))) return null;
      if (nodes.length >= limits.nodes) { stats.stopReason = 'node-limit'; return null; }
      const ref = published || { kind: 'prop', scope: s.scope, id: virtualId++ };
      if (step) step = { ...clone(step), claims: [{ id: ref.id, prop: clone(prop) }] };
      const fact = { ...ref, content: ref.kind === 'bound' ? prop.body : prop };
      const countLeaves = new Set(parents.flatMap(n => [...n.countLeaves]));
      if (!parents.length && prop.theory === 'count') countLeaves.add(key(b));
      const node = { prop, b, ref, fact, step, parents, countLeaves, index: nodes.length };
      for (const other of nodes) pushPair(other, node);
      nodes.push(node); byKey.set(key(b), node); stats.nodes = nodes.length;
      return node;
    }
    // All scoped publications are real inputs. No clue-source test is imposed.
    for (const f of s.facts) {
      if (stats.seeds >= limits.seeds) { stats.stopReason = 'seed-limit'; break; }
      const p = propOf(f);
      if (p && make(p, null, [], refOf(f))) stats.seeds++;
    }
    // Only ctx.clues (the authorized evidence) supplies numerical readings.
    for (const q of ctx.clues || []) {
      if (stats.seeds >= limits.seeds) { stats.stopReason = 'seed-limit'; break; }
      const all = ctx.adj?.[q.cell];
      if (!Array.isArray(all) || s.st[q.cell] !== 0) continue;
      const cells = sorted(all.filter(c => s.st[c] === -1));
      const value = q.value - all.filter(c => s.st[c] === 1).length;
      const p = count({ cells, side: 'exact', value });
      const source = atomic(virtualId, 'count.source', [{ kind: 'clue', cell: q.cell, value: q.value }], [p]);
      if (make(p, source)) stats.seeds++;
    }
    const supplied = typeof options.lineCandidates === 'function' ?
      options.lineCandidates(ctx, s, objective) : options.lineCandidates || [];
    for (const candidate of supplied) {
      if (stats.seeds >= limits.seeds) { stats.stopReason = 'seed-limit'; break; }
      const step = candidate?.steps?.[0] || candidate;
      if (candidate?.steps?.length > 1 || step?.op !== 'b.line-difference' ||
          step.premises?.length !== 0 || step.children?.length ||
          step.claims?.length !== 1) continue;
      if (make(step.claims[0].prop, step)) stats.seeds++;
    }
    function priority([a, b]) {
      const same = a.b.positive.filter(c => b.b.positive.includes(c)).length +
        a.b.negative.filter(c => b.b.negative.includes(c)).length;
      const opposite = a.b.positive.filter(c => b.b.negative.includes(c)).length +
        a.b.negative.filter(c => b.b.positive.includes(c)).length;
      const counts = new Set([...a.countLeaves, ...b.countLeaves]).size;
      return Math.max(same, opposite) * 8 + (counts >= 2 ? 40 : 0) +
        (counts ? 8 : 0);
    }
    // Saturation gives an empty group through the existing difference upper
    // bound. A filled count may then give a mine goal through count.remainder.
    function* finish(node) {
      if (node.prop.theory !== Difference.THEORY) return;
      for (const upper of Difference.derivedUpperBounds(node.prop.body, s.st)) {
        if (upper.value !== 0) continue;
        const upperRef = { kind: 'prop', scope: s.scope, id: virtualId++ };
        const u = { ref: upperRef, parents: [node],
          step: atomic(upperRef.id, Difference.OP_UPPER_BOUND, [node.ref], [count(upper)]) };
        if (target.value === 0 && upper.cells.includes(target.cell)) {
          const fill = atomic(virtualId++, 'count.fill', [upperRef], upper.cells.map(c => bool(c, 0)));
          yield compile(s, { parents: [u], step: fill });
        } else if (target.value === 1) for (const whole of nodes) {
          if (whole.prop.theory !== 'count' || whole.prop.body.side !== 'exact' ||
              whole.prop.body.cells.some(c => s.st[c] !== -1)) continue;
          const cells = whole.prop.body.cells.filter(c => !upper.cells.includes(c));
          if (!cells.includes(target.cell) || cells.length !== whole.prop.body.value) continue;
          const rRef = { kind: 'prop', scope: s.scope, id: virtualId++ };
          const r = { ref: rRef, parents: [whole, u], step: atomic(rRef.id, 'count.remainder',
            [whole.ref, upperRef], [count({ cells: sorted(cells), side: 'min', value: cells.length })]) };
          const fill = atomic(virtualId++, 'count.fill', [rRef], sorted(cells).map(c => bool(c, 1)));
          yield compile(s, { parents: [r], step: fill });
        }
      }
    }
    for (const node of nodes.slice()) for (const result of finish(node)) {
      stats.candidates++;
      if (stats.candidates >= limits.candidates) stats.stopReason = 'candidate-limit';
      yield result;
      if (stats.candidates >= limits.candidates) return;
    }
    // This is a worklist of algebraic expressions, not board propagation.
    // No virtual assignment is made, and no unneeded node enters a certificate.
    while (tasks.length && stats.pairs < limits.pairs && stats.candidates < limits.candidates) {
      const { a, b } = popPair();
      stats.pairs++;
      const pairSnapshot = { ...s, facts: [a.fact, b.fact] };
      for (const candidate of CountDiff.generateCompare(ctx, pairSnapshot)) {
        stats.comparisons++;
        const step = candidate.steps[0], p = step.claims[0].prop;
        const premises = step.premises.map(ref => {
          const node = refKey(ref) === refKey(a.ref) ? a : b;
          return { ref, prop: node.prop };
        });
        if (!CountDiff.checkCompare(ctx, pairSnapshot, { step, claims: step.claims, premises })) continue;
        const node = make(p, step, [a, b]);
        if (!node) continue;
        for (const result of finish(node)) {
          stats.candidates++;
          if (stats.candidates >= limits.candidates) stats.stopReason = 'candidate-limit';
          yield result;
          if (stats.candidates >= limits.candidates) break;
        }
        if (stats.candidates >= limits.candidates) break;
      }
    }
    if (stats.candidates >= limits.candidates) stats.stopReason = 'candidate-limit';
    else if (tasks.length && stats.pairs >= limits.pairs) stats.stopReason = 'pair-limit';
    else if (stats.stopReason === 'running') stats.stopReason = 'done';
  }
  return Object.freeze({ VARIANT, budgets, guard, generate, propose: generate });
});
