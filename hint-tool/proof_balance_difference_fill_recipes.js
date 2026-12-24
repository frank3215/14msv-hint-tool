/*
 * Propose existing count atoms for a filled remainder.
 * A published difference bounds the shared part of a counted group. If the
 * remaining mines fill every other cell, count.remainder + count.fill suffice.
 * No board propagation, new checker, registry or runtime lives here.
 */
(function(root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_color_difference.js'));
  else root.HintProofBalanceDifferenceFillRecipes = factory(root.HintProofColorDifference);
})(typeof self !== 'undefined' ? self : this, function(Difference) {
  'use strict';
  const VARIANT = 'balance-difference-filled-remainder';
  const budgets = Object.freeze({ seeds: 128, combinations: 4096, candidates: 2 });
  const mixed = ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e',
    'snake', 'domino', 'quad', 'triple', 'conn', 'outside'];
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const key = prop => JSON.stringify(prop);
  const refOf = fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id });
  const propOf = fact => fact.kind === 'prop' ? fact.content :
    fact.kind === 'bound' ? { theory: 'count', body: fact.content } : null;
  const count = body => ({ theory: 'count', body });
  const atom = (op, premises, props, args = {}) =>
    ({ kind: 'operator', op, args, premises, claims: props.map(prop => ({ prop })), children: [] });
  const nextId = s => 1 + Math.max(0, ...s.facts.filter(f =>
    f.kind === 'prop' && f.scope === s.scope).map(f => f.id));
  function guard(ctx, s) {
    return ctx?.balance === true && !mixed.some(k => ctx[k]) &&
      Number.isSafeInteger(ctx.N) && ctx.N > 0 && s?.version === 2 &&
      Array.isArray(s.st) && s.st.length === ctx.N ** 2 &&
      s.st.every(v => [-1, 0, 1].includes(v)) && Array.isArray(s.facts);
  }
  function countBody(prop, s) {
    const b = prop?.body;
    return prop?.theory === 'count' && Array.isArray(b?.cells) && b.cells.length > 0 &&
      new Set(b.cells).size === b.cells.length &&
      b.cells.every(c => Number.isSafeInteger(c) && c >= 0 && c < s.st.length) &&
      ['min', 'max', 'exact'].includes(b.side) && Number.isSafeInteger(b.value) &&
      b.value >= 0 && b.value <= b.cells.length ? b : null;
  }
  function* generate(ctx, s, objective, options = {}) {
    const target = objective?.target || ctx?.target;
    if (!guard(ctx, s) || !Number.isSafeInteger(target?.cell) ||
      target.cell < 0 || target.cell >= s.st.length ||
      target.value !== 1 || s.st[target.cell] !== -1) return;
    const limits = { ...budgets, ...options.budgets };
    for (const name of Object.keys(budgets))
      if (!Number.isSafeInteger(limits[name]) || limits[name] < 0)
        throw new Error('Invalid B filled-remainder budget: ' + name);
    const stats = options.stats || {};
    Object.assign(stats, { seeds: 0, combinations: 0, candidates: 0, stopReason: 'running' });
    if (!limits.candidates) { stats.stopReason = 'candidate-limit'; return; }
    const nodes = [], seen = new Set(), published = new Map();
    function add(prop, step = null, parents = [], ref = null) {
      if (!countBody(prop, s) && !(prop?.theory === Difference.THEORY &&
        Difference.normalizeColorDifference(prop.body, s, ctx))) return null;
      const signature = key(prop);
      if (seen.has(signature)) return null;
      if (stats.seeds >= limits.seeds) { stats.stopReason = 'seed-limit'; return null; }
      seen.add(signature); stats.seeds++;
      const node = { prop, step, parents, ref };
      nodes.push(node); return node;
    }
    for (const f of s.facts) {
      const prop = propOf(f);
      if (!prop) continue;
      published.set(key(prop), refOf(f));
      add(prop, null, [], refOf(f));
    }
    for (const q of ctx.clues || []) {
      const all = ctx.adj?.[q.cell];
      if (s.st[q.cell] !== 0 || !Array.isArray(all)) continue;
      const body = { cells: sorted(all.filter(c => s.st[c] === -1)), side: 'exact',
        value: q.value - all.filter(c => s.st[c] === 1).length };
      const prop = count(body);
      add(prop, atom('count.source', [{ kind: 'clue', cell: q.cell, value: q.value }], [prop]));
    }
    const lines = typeof options.lineCandidates === 'function' ?
      options.lineCandidates(ctx, s, objective) : options.lineCandidates || [];
    for (const candidate of lines) {
      if (stats.seeds >= limits.seeds) { stats.stopReason = 'seed-limit'; break; }
      const step = candidate?.steps?.[0];
      if (candidate?.steps?.length !== 1 || step?.op !== 'b.line-difference' ||
        step.premises?.length !== 0 || step.children?.length || step.claims?.length !== 1) continue;
      add(step.claims[0].prop, step);
    }
    const caps = [], wholes = [];
    for (const node of nodes) {
      const b = countBody(node.prop, s);
      if (b) {
        const body = { cells: sorted(b.cells.filter(c => s.st[c] === -1)), side: b.side,
          value: b.value - b.cells.filter(c => s.st[c] === 1).length };
        if (!countBody(count(body), s)) continue;
        const residual = key(count(body)) === key(node.prop) ? node :
          { prop: count(body), step: atom('count.reduce-known', [], [count(body)]), parents: [node] };
        if (b.side !== 'max') wholes.push(residual);
        if (b.side !== 'min') caps.push(residual);
      } else for (const upper of Difference.derivedUpperBounds(node.prop.body, s.st))
        caps.push({ prop: count(upper), step: atom(Difference.OP_UPPER_BOUND, [], [count(upper)]),
          parents: [node] });
    }
    const proposals = [], outputs = new Set();
    search: for (const whole of wholes) for (const cap of caps) {
      if (stats.combinations >= limits.combinations) {
        stats.stopReason = 'combination-limit'; break search;
      }
      stats.combinations++;
      const w = whole.prop.body, u = cap.prop.body;
      const part = sorted(u.cells.filter(c => w.cells.includes(c)));
      const rest = sorted(w.cells.filter(c => !part.includes(c)));
      const value = Math.min(part.length, u.value), need = w.value - value;
      if (!part.length || !rest.includes(target.cell) || need !== rest.length) continue;
      const partProp = count({ cells: part, side: 'max', value });
      const overlap = key(partProp) === key(cap.prop) ? cap :
        { prop: partProp, step: atom('count.project', [], [partProp]), parents: [cap] };
      const lowerProp = count({ cells: rest, side: 'min', value: need });
      const lower = { prop: lowerProp, step: atom('count.remainder', [], [lowerProp]),
        parents: [whole, overlap] };
      const fill = { step: atom('count.fill', [], rest.map(cell =>
        ({ theory: 'bool', body: { cell, val: 1 } }))), parents: [lower] };
      const steps = [], ids = new Map(published), visited = new Set();
      let id = nextId(s);
      function visit(node) {
        if (visited.has(node)) return;
        visited.add(node);
        if (node.prop && ids.has(key(node.prop))) return;
        node.parents.forEach(visit);
        if (!node.step) return;
        const step = JSON.parse(JSON.stringify(node.step));
        if (node.parents.length)
          step.premises = node.parents.map(parent => ids.get(key(parent.prop)));
        step.claims = step.claims.map(({ prop }) => {
          const claim = { id: id++, prop };
          ids.set(key(prop), { kind: 'prop', scope: s.scope, id: claim.id });
          return claim;
        });
        steps.push(step);
      }
      visit(fill);
      const signature = JSON.stringify(steps);
      if (!steps.length || outputs.has(signature)) continue;
      outputs.add(signature);
      proposals.push({ steps, provider: 'composition', trust: 'atomic',
        variant: VARIANT, discoveryEffort: stats.combinations });
    }
    proposals.sort((a, b) => a.steps.length - b.steps.length);
    for (const proposal of proposals.slice(0, limits.candidates)) {
      stats.candidates++; yield proposal;
    }
    if (stats.candidates >= limits.candidates) stats.stopReason = 'candidate-limit';
    else if (stats.stopReason === 'running') stats.stopReason = 'done';
  }
  return Object.freeze({ VARIANT, budgets, guard, generate });
});
