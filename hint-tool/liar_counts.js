/* Regional count domains and checked chains for [L], also with [M] weights. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./count_bounds_core.js'), require('./linear_bounds.js'));
  } else {
    root.HintLiarCounts = factory(root.HintCountBoundsCore, root.HintLinearBounds);
  }
})(typeof self !== 'undefined' ? self : this, function (Count, Linear) {
  'use strict';
  const UNK = -1, MINE = 1, SAFE = 0;

  const distinctCounts = values => [...new Set(values)].sort((a, b) => a - b);
  const sumCountDomains = parts => parts.reduce((sums, counts) =>
    distinctCounts(sums.flatMap(s => counts.map(c => s + c))), [0]);
  function fillGroup(ctx, cells, values) {
    if (!cells.length || values.length !== 1) return [];
    const value = values[0], max = cells.reduce((sum, i) => sum + Count.clueWeight(ctx, i), 0);
    return value === 0 || value === max ? cells.map(cell => ({ cell, val: Number(value > 0) })) : [];
  }
  function fillCountDomain(ctx, cells, counts) {
    const filled = fillGroup(ctx, cells, counts);
    if (filled.length || !counts.length || !ctx.multi) return filled;
    // With mixed weights, a single cell can also be forced away from 0/capacity.
    return cells.flatMap(cell => {
      const w = Count.clueWeight(ctx, cell), sums = Count.groupSums(ctx, cells.filter(i => i !== cell));
      const safe = sums.some(v => counts.includes(v));
      const mine = sums.some(v => counts.includes(v + w));
      return safe === mine ? [] : [{ cell, val: Number(mine) }];
    });
  }
  function partitionCounts(left, right) {
    const shared = left.cells.filter(i => right.cells.includes(i));
    return { shared, a: left.cells.filter(i => !shared.includes(i)), b: right.cells.filter(i => !shared.includes(i)) };
  }
  function pairInfo(ctx, left, right) {
    const { shared, a, b } = partitionCounts(left, right);
    if (!shared.length) return null;
    const as = Count.groupSums(ctx, a), bs = Count.groupSums(ctx, b), ss = Count.groupSums(ctx, shared);
    const project = (need, outside) => ss.filter(s => outside.some(v => need.includes(s + v)));
    const ap = project(left.need, as), bp = project(right.need, bs);
    const common = ap.filter(v => bp.includes(v));
    const av = as.filter(v => common.some(s => left.need.includes(s + v)));
    const bv = bs.filter(v => common.some(s => right.need.includes(s + v)));
    return { left, right, shared, a, b, ap, bp, common, av, bv, conclusions: [
      ...fillGroup(ctx, shared, common), ...fillGroup(ctx, a, av), ...fillGroup(ctx, b, bv),
    ].sort((a, b) => a.cell - b.cell) };
  }
  function inspectPair(ctx, st, rule) {
    if (!ctx.liar || rule.c1?.cell === rule.c2?.cell) return null;
    const read = c => ctx.clues.find(x => x.cell === c?.cell && x.value === c?.value);
    const c1 = read(rule.c1), c2 = read(rule.c2);
    return c1 && c2 ? pairInfo(ctx, Count.numericClueInfo(ctx, st, c1), Count.numericClueInfo(ctx, st, c2)) : null;
  }

  // Hold the shared subtotal fixed, so the disjoint groups can be combined
  // independently. In each group, retain only the contribution inside the
  // region being counted. Never mix different shared subtotals before adding.
  function projectCountCases(ctx, groups, cases, wanted) {
    const regions = groups.map(g => {
      const inside = g.cells.filter(c => wanted.has(c)), outside = g.cells.filter(c => !wanted.has(c));
      return { ...g, inside, outsideCells: outside, insideSums: Count.groupSums(ctx, inside), outsideSums: Count.groupSums(ctx, outside) };
    });
    const insideCounts = cases.map(({ totals }) => regions.map(({ insideSums, outsideSums }, i) => {
      const allowed = new Set(totals[i]);
      return insideSums.filter(v => outsideSums.some(w => allowed.has(v + w)));
    }));
    const caseSums = insideCounts.map(sumCountDomains);
    return { regions, insideCounts, caseSums, occupied: distinctCounts(caseSums.flat()) };
  }

  // A unary projection or the intersection on the whole shared region needs
  // no cases. Group identical explanations before counting or displaying them.
  function projectedCountCases({ regions, cases, insideCounts, caseSums, difference }) {
    if (difference || regions.length === 1 || (regions[0].cells.length && !regions[0].outsideCells.length &&
        !regions.slice(1).some(g => g.inside.length))) return [];
    const groups = new Map();
    for (const [i, { shared, totals }] of cases.entries()) {
      const parts = regions.flatMap((g, j) => g.inside.length && (j !== 0 || g.outsideCells.length)
        ? [[totals[j], insideCounts[i][j]]] : []);
      const key = JSON.stringify([parts, caseSums[i]]);
      if (!groups.has(key)) groups.set(key, { index: i, shared: [] });
      groups.get(key).shared.push(shared);
    }
    return [...groups.values()];
  }

  // A reference names the card which publishes the record, not its setup.
  function projectedCardSlots(log, first=1) {
    let next=first;
    return log.map(r=>{
      const branches=r.region ? projectedCountCases(r.region) : [];
      const start=next;
      next+=branches.length>1 ? branches.length+2 : 1;
      return {start,end:next-1};
    });
  }
  const COUNT_CHAIN_MAX_REGION = 24, MAX_REGIONAL_OPS = 5;
  function regionCountBasis(ctx, counts) {
    const [left, right] = counts;
    if (counts.some(c => !c.need.length)) return null;
    if (!right) return { groups: [{ cells: left.cells }], cases: [{ totals: [left.need] }] };
    const { shared, a, b } = partitionCounts(left, right);
    const groups = [shared, a, b].map(cells => ({ cells, sums: Count.groupSums(ctx, cells) }));
    const cases = groups[0].sums.flatMap(s => {
      const av = groups[1].sums.filter(v => left.need.includes(s + v));
      const bv = groups[2].sums.filter(v => right.need.includes(s + v));
      return av.length && bv.length ? [{ shared: s, totals: [[s], av, bv] }] : [];
    });
    return cases.length ? { groups, cases } : null;
  }

  function projectRegionCount(ctx, basis, cells, from) {
    const projection = projectCountCases(ctx, basis.groups, basis.cases, new Set(cells));
    const need = projection.occupied;
    if (!need.length || need.length === Count.groupSums(ctx, cells).length ||
        from.some(({ count }) => count.cells.length === cells.length && count.cells.every(c => cells.includes(c)) &&
          count.need.length === need.length && need.every((value, i) => count.need[i] === value))) return null;
    // For nested regions, the difference of their counts is exactly the
    // count of the larger region's exclusive cells. No case split is needed.
    let difference;
    if (from.length === 2 && projection.regions[0].cells.length) {
      const whole = projection.regions[1].cells.length ? 0 : 1;
      const inner = 1 - whole, exclusive = projection.regions[whole + 1];
      if (!projection.regions[inner + 1].cells.length && !exclusive.outsideCells.length &&
          cells.length === exclusive.cells.length) {
        const diff = subtractRegionCounts(ctx, from[whole].count, [from[inner].count]);
        if (diff) difference = { whole, inner, ...diff };
      }
    }
    return { ...projection, cases: basis.cases, count: { cells, need }, difference };
  }

  // Subtract any disjoint subregions from a count over their containing
  // region. Keep discrete count domains, including any gaps.
  function subtractRegionCounts(ctx, whole, parts) {
    if (!whole.need.length || whole.cells.length > COUNT_CHAIN_MAX_REGION) return null;
    const rest = new Set(whole.cells);
    for (const { cells, need } of parts) {
      if (!cells.length || !need.length || cells.some(c => !rest.delete(c))) return null;
    }
    if (!rest.size) return null;
    const cells = [...rest], sums = Count.groupSums(ctx, cells);
    const removed = sumCountDomains(parts.map(p => p.need));
    const candidates = sumCountDomains([whole.need, removed.map(n => -n)]);
    const need = sums.filter(n => candidates.includes(n));
    if (!need.length || need.length === sums.length) return null;
    return { removed, candidates, sums, count: { cells, need } };
  }

  // Project the pair's shared/exclusive counts onto a third neighborhood.
  // Prefer a short capacity argument when it already fills the third clue's quota.
  function inspectQuota(ctx, st, rule) {
    const cap = ctx.clues.find(c => c.cell === rule.cap?.cell && c.value === rule.cap?.value);
    if (!cap || cap.cell === rule.c1?.cell || cap.cell === rule.c2?.cell) return null;
    const budget = Count.numericClueInfo(ctx, st, cap), quota = budget.need.at(-1);
    if (!quota) return null;
    const pair = inspectPair(ctx, st, rule);
    if (!pair?.common.length) return null;
    const weight = cells => cells.reduce((v, c) => v + Count.clueWeight(ctx, c), 0);
    const groups = [pair.shared, pair.a, pair.b].map((cells, i) => {
      const inside = cells.filter(c => budget.cells.includes(c));
      const capacity = weight(cells);
      return { i, cells, inside, capacity, outside: capacity - weight(inside), sums: Count.groupSums(ctx, cells) };
    });
    const cases = pair.common.map(shared => {
      const exclusive = (need, group) => group.sums.filter(v => need.includes(v + shared));
      const totals = [[shared], exclusive(pair.left.need, groups[1]), exclusive(pair.right.need, groups[2])];
      const demand = totals.map(v => v[0]);
      const parts = groups.flatMap((g, i) => demand[i] > g.outside
        ? [{ ...g, demand: demand[i], insideMin: demand[i] - g.outside }] : []);
      return { shared, totals, parts, min: parts.reduce((v, g) => v + g.insideMin, 0) };
    });
    if (cases.every(c => c.min >= quota)) {
      const covered = [...new Set(cases.flatMap(c => c.parts.flatMap(p => p.inside)))].sort((a, b) => a - b);
      const conclusions = budget.cells.filter(c => !covered.includes(c)).map(cell => ({ cell, val: SAFE }));
      return conclusions.length ? { pair, budget, quota, cases, covered, conclusions } : null;
    }

    const covered = groups.flatMap(g => g.inside).sort((a, b) => a - b);
    const rest = budget.cells.filter(c => !covered.includes(c));
    if (!covered.length || !rest.length) return null;
    const projection = projectCountCases(ctx, groups, cases, new Set(covered));
    const { occupied } = projection;
    const remaining = Count.groupSums(ctx, rest).filter(r => occupied.some(c => budget.need.includes(c + r)));
    const conclusions = fillCountDomain(ctx, rest, remaining);
    return conclusions.length ? { pair, budget, quota, cases, covered, conclusions,
      projection: { ...projection, remaining, rest } } : null;
  }

  function quotaCoveredCounts(ctx, { pair, cases, covered, projection }) {
    return projection?.occupied ?? projectCountCases(ctx, [pair.shared, pair.a, pair.b].map(cells => ({ cells })),
      cases, new Set(covered)).occupied;
  }

  // Project the source onto the overlap and add the attainable counts of the
  // pivot's other cells. Keep the discrete domain until it tightens an endpoint.
  function liarOverlapDomain(ctx, source, pivot) {
    const pair = pairInfo(ctx, source, pivot);
    if (!pair?.common.length) return null;
    const outside = Count.groupSums(ctx, pair.b);
    const possible = sumCountDomains([pair.ap, outside]);
    const narrowed = pivot.need.filter(v => possible.includes(v));
    return narrowed.length < pivot.need.length ? { pair, outside, narrowed } : null;
  }

  function liarCountBound(ctx, info, sign, need = info.need) {
    return { terms: info.cells.map(c => [c, sign * Count.clueWeight(ctx, c)]),
      min: sign === 1 ? need[0] : -need.at(-1) };
  }

  // Interpolate the tight endpoint at x=0 and x=1. The resulting linear
  // bound holds for both values without committing to either assignment.
  function countCellBound(ctx, count, cell, sign) {
    if (!count?.cells.includes(cell) || ![1, -1].includes(sign)) return null;
    const w = Count.clueWeight(ctx, cell);
    const rest = Count.groupSums(ctx, count.cells.filter(c => c !== cell));
    const choose = sign === 1 ? values => values[0] : values => values.at(-1);
    const ordinary = v => sign === 1 ? Math.max(count.need[0], v) : Math.min(count.need.at(-1), rest.at(-1) + v);
    const ends = [0, w].map(v => choose(count.need.filter(total => rest.includes(total - v))));
    if (ends.includes(undefined) || ends.every((end, x) => end === ordinary(x * w))) return null;
    const [base, full] = ends, slope = full - base;
    const total = liarCountBound(ctx, count, 1).terms;
    const form = Linear.add([{ form: { terms: total, min: base }, factor: sign },
      { form: { terms: [[cell, -sign * slope]], min: 0 } }]);
    return { cell, sign, w, rest, base, full, slope, total, form };
  }

  // A program may read any evidence clue or earlier result. A count can
  // supply either endpoint; a lower bound may only be reused as stated.
  function inspectChain(ctx, st, rule) {
    if (rule.type === 'liar-overlap-bound') rule = expandLegacyLiarBound(ctx, st, rule);
    if (!rule || !ctx.liar || st[rule.cell] !== UNK || !Array.isArray(rule.ops) || !rule.ops.length || rule.ops.length > 32) return null;
    const log = [], clues = new Map();
    const bounded = n => Number.isInteger(n) && Math.abs(n) <= 1000000;
    const read = ref => {
      if (!ref || (Number.isInteger(ref.clue) === Number.isInteger(ref.step))) return null;
      if (Number.isInteger(ref.step)) return log[ref.step - 1] || null;
      if (!clues.has(ref.clue)) {
        const clue = ctx.clues.find(c => c.cell === ref.clue);
        if (!clue) return null;
        clues.set(ref.clue, { clue, count: Count.numericClueInfo(ctx, st, clue) });
      }
      return clues.get(ref.clue);
    };
    for (const op of rule.ops) {
      if (!Array.isArray(op?.from) || !op.from.length || op.from.length > 12) return null;
      const from = op.from.map(read);
      if (from.some(x => !x)) return null;
      const id = log.length + 1;
      if (op.kind === 'clue-count') {
        const [source] = from;
        if (from.length !== 1 || source.id || op.from[0].sign != null ||
            !source.count.need.length || source.count.need.length === source.count.sums.length) return null;
        log.push({ id, from, count: source.count, clueCount: true });
      } else if (op.kind === 'subtract-counts') {
        if (from.length < 2 || from.some(x => !x.count) || from.slice(1).some(x => !x.id) ||
            op.from.some(r => r.sign != null)) return null;
        const subtraction = subtractRegionCounts(ctx, from[0].count, from.slice(1).map(x => x.count));
        if (!subtraction) return null;
        log.push({ id, from, subtraction, count: subtraction.count });
      } else if (op.kind === 'restrict-count') {
        const [source, focus] = from;
        if (from.length !== 2 || !source?.clue || !focus?.clue || source.clue.cell === focus.clue.cell ||
            op.from.some(r => r.sign != null)) return null;
        const domain = liarOverlapDomain(ctx, source.count, focus.count);
        if (!domain) return null;
        log.push({ id, from, domain, clue: focus.clue, count: { ...focus.count, need: domain.narrowed } });
      } else if (op.kind === 'project-count') {
        if (from.length > 2 || from.some(x => !x.count) || new Set(from).size !== from.length ||
            op.from.some(r => r.sign != null) || !Array.isArray(op.cells) || !op.cells.length ||
            op.cells.length > COUNT_CHAIN_MAX_REGION || new Set(op.cells).size !== op.cells.length) return null;
        const counts = from.map(x => x.count);
        if (op.cells.some(c => !counts.some(count => count.cells.includes(c)))) return null;
        const basis = regionCountBasis(ctx, counts);
        const region = basis && projectRegionCount(ctx, basis, op.cells, from);
        if (!region) return null;
        log.push({ id, from, region, count: region.count });
      } else if (op.kind === 'count-cell-bound') {
        if (from.length !== 1 || op.from[0].sign != null || st[op.cell] !== UNK) return null;
        const cellBound = countCellBound(ctx, from[0].count, op.cell, op.sign);
        if (!cellBound) return null;
        log.push({ id, from, cellBound, form: cellBound.form });
      } else if (op.kind === 'combine-bounds') {
        if (from.length < 2) return null;
        const forms = from.map((x, i) => {
          const sign = op.from[i].sign;
          if (x.form) return sign == null ? x.form : null;
          return x.count?.need.length && (sign === 1 || sign === -1) ? liarCountBound(ctx, x.count, sign) : null;
        });
        if (forms.some(x => !x) || !Array.isArray(op.keep) || !op.keep.length ||
            op.keep.length > st.length || new Set(op.keep).size !== op.keep.length) return null;
        const raw = Linear.add(forms.map(form => ({ form })));
        const cells = new Set(raw.terms.map(([c]) => c));
        if (!bounded(raw.min) || raw.terms.some(([, k]) => !bounded(k)) || op.keep.some(c => !cells.has(c))) return null;
        const projection = Linear.project(raw, new Set(op.keep));
        if (!bounded(projection.bound.min)) return null;
        log.push({ id, from, forms, raw, projection, form: projection.bound });
      } else return null;
    }
    const last = log.at(-1);
    const fixed = last.form ? Linear.fill(last.form) : fillCountDomain(ctx, last.count.cells, last.count.need);
    const conclusions = fixed.filter(x => x.cell === rule.cell);
    return conclusions.length ? { log, conclusions } : null;
  }

  function buildCountChain(root, target) {
    const ops = [], counts = new Map();
    const countRef = node => {
      if (!node.from) return { clue: node.clue.cell };
      if (!counts.has(node)) {
        const from = node.from.map(countRef);
        const kind = node.kind || (node.clue ? 'restrict-count' : 'project-count');
        ops.push(kind === 'project-count' ? { kind, from, cells: node.count.cells } : { kind, from });
        counts.set(node, ops.length);
      }
      return { step: counts.get(node) };
    };
    const boundRef = (node, keep) => {
      if (!node.parts) return { ...countRef(node.countNode), sign: node.sign };
      const [a, b] = node.parts;
      const carry = new Set(keep);
      const coeff = new Map(b.form.terms);
      for (const [c, k] of a.form.terms) if (k * (coeff.get(c) || 0) < 0) carry.add(c);
      const from = node.parts.map(p => boundRef(p, carry));
      ops.push({ kind: 'combine-bounds', from, keep: node.form.terms.map(([c]) => c).filter(c => keep.has(c)) });
      return { step: ops.length };
    };
    if (root.lifted) {
      const atoms = [];
      const collect = node => node.parts ? node.parts.forEach(collect) : atoms.push(node);
      collect(root);
      // Present the lifted bound once, then add all the inequalities at once.
      const refs = atoms.map(node => countRef(node.countNode));
      const from = atoms.map((node, i) => {
        if (!node.cellBound) return { ...refs[i], sign: node.sign };
        ops.push({ kind: 'count-cell-bound', from: [refs[i]], cell: node.cellBound.cell, sign: node.sign });
        return { step: ops.length };
      });
      ops.push({ kind: 'combine-bounds', from, keep: [target.cell] });
    } else if (root.form) {
      const collectCounts = node => {
        if (node.parts) node.parts.forEach(collectCounts);
        else countRef(node.countNode);
      };
      collectCounts(root);
      boundRef(root, new Set([target.cell]));
    } else countRef(root);
    return { kind: 'derive', rule: { type: 'liar-count-chain', cell: target.cell, ops },
      conclusions: [{ cell: target.cell, val: target.value }] };
  }

  function isDifferenceChain(checked) {
    const last = checked?.log.at(-1);
    return !!(last?.region?.difference || (last?.subtraction && last.from.some(x => x.region?.difference)));
  }

  // Search local overlaps for a fixed point of count domains, then compose
  // connected bounds. The beam and the number of combinations are bounded;
  // the verifier above does not depend on the discovery strategy.
  function proveChain(ctx, st, order, target,
    { maxSteps = Infinity, caseFree = false, requireSubtraction = false, partitionOnly = false } = {}) {
    if (st[target.cell] !== UNK) return null;
    const maxHops = 4;
    const local = new Map(), byCell = new Map();
    for (const clue of order) {
      const count = Count.numericClueInfo(ctx, st, clue);
      if (!count.need.length || !count.cells.length) continue;
      local.set(clue.cell, { clue, count, deps: new Set() });
      for (const cell of count.cells) {
        if (!byCell.has(cell)) byCell.set(cell, []);
        byCell.get(cell).push(clue.cell);
      }
    }
    const distance = new Map((byCell.get(target.cell) || []).map(c => [c, 0]));
    const queue = [...distance.keys()], near = new Map();
    for (const c of queue) {
      const neighbors = [...new Set(local.get(c).count.cells.flatMap(i => byCell.get(i)))].filter(x => x !== c);
      near.set(c, neighbors);
      if (distance.get(c) >= maxHops) continue;
      for (const x of neighbors) if (!distance.has(x)) {
        distance.set(x, distance.get(c) + 1);
        queue.push(x);
      }
    }
    const current = new Map(queue.map(c => [c, local.get(c)]));
    const todo = queue.slice(), restricted = [];
    let best = null;
    const searchSubtraction = requireSubtraction || partitionOnly;
    const bestLength = () => best?.rule.ops.length ?? maxSteps + 1;
    function accept(node) {
      if (searchSubtraction && !node.usesSubtraction) return;
      const step = buildCountChain(node, target);
      if (step.rule.ops.length >= bestLength()) return;
      const checked = inspectChain(ctx, st, step.rule);
      if (checked?.conclusions[0].val === target.value && !(partitionOnly && isDifferenceChain(checked))) best = step;
    }
    for (const c of todo) {
      const source = current.get(c);
      for (const x of near.get(c)) {
        const focus = current.get(x);
        if (!focus || focus.count.need.length < 2) continue;
        const domain = liarOverlapDomain(ctx, source.count, focus.count);
        if (!domain) continue;
        const narrowed = { ...focus.count, need: domain.narrowed };
        const node = countNode({ clue: focus.clue, count: narrowed, from: [source, focus] });
        restricted.push(node);
        current.set(x, node);
        todo.push(x);
        if (fillCountDomain(ctx, narrowed.cells, narrowed.need).some(p => p.cell === target.cell && p.val === target.value)) accept(node);
      }
    }
    if (best?.rule.ops.length === 1) return best;

    const nodes = queue.flatMap(c => current.get(c) === local.get(c) ? [local.get(c)] : [local.get(c), current.get(c)]);
    const distanceOf = node => node.clue ? distance.get(node.clue.cell) : node.distance;
    if (!searchSubtraction) searchLiarCountBounds(ctx, nodes, target, distanceOf, accept, bestLength);
    if (best?.rule.ops.length === 1) return best;

    const roots = queue.slice(0, 24).map(c => local.get(c));
    const nearby = new Set(roots.map(n => n.clue.cell));
    const seeds = restricted.filter(n => n.deps.size < MAX_REGIONAL_OPS && nearby.has(n.clue.cell));
    const regional = searchRegionalCounts(ctx, roots, seeds, target, distanceOf, accept, bestLength, caseFree,
      searchSubtraction);
    const allNodes = [...nodes, ...regional];
    if (!best && !searchSubtraction && regional.length) {
      searchLiarCountBounds(ctx, allNodes, target, distanceOf, accept, bestLength, { regionalOnly: true });
    }
    if (!searchSubtraction && bestLength() > 2) {
      searchLiarCountBounds(ctx, allNodes, target, distanceOf, accept, bestLength, { lifted: true });
    }
    return best;
  }

  function countNode(node, deps = new Set(node.from.flatMap(n => [...n.deps]))) {
    node.deps = new Set([...deps, node]);
    node.usesSubtraction = node.kind === 'subtract-counts' || node.from.some(n => n.usesSubtraction);
    return node;
  }

  // Project regions that nearby clues can reuse, and subtract disjoint
  // known subtotals. Either operation can consume the other's results.
  function searchRegionalCounts(ctx, roots, seeds, target, distanceOf, accept, bestLength, caseFree,
    requireSubtraction) {
    const pool = [], derived = [], byRegion = new Map();
    const memberships = new Map();
    for (const [i, root] of roots.entries()) for (const c of root.count.cells) {
      memberships.set(c, (memberships.get(c) || 0) | (1 << i));
    }
    const clueMask = c => memberships.get(c) || 0;
    const touchingClues = cells => cells.reduce((mask, c) => mask | clueMask(c), 0);
    const groupKey = cells => cells.slice().sort((a, b) => a - b).join(',');
    const register = node => {
      const key = groupKey(node.count.cells), previous = byRegion.get(key) || [];
      if (previous.some(p => p.deps.size <= node.deps.size && p.count.need.every(v => node.count.need.includes(v)) &&
          (!requireSubtraction || !node.usesSubtraction || p.usesSubtraction))) return false;
      previous.push(node);
      byRegion.set(key, previous);
      pool.push(node);
      return true;
    };
    const stepLimit = () => Math.min(MAX_REGIONAL_OPS + 1, bestLength());
    const room = { 'restrict-count': 96, 'project-count': 180, 'subtract-counts': 180 };
    let pairWork = 2400, projectionWork = 10000, subtractionWork = 5000;
    function remember(node) {
      if (node.deps.size >= stepLimit()) return;
      if (node.count.cells.includes(target.cell) && fillCountDomain(ctx, node.count.cells, node.count.need)
        .some(p => p.cell === target.cell && p.val === target.value)) {
        accept(node);
        return; // Don't append deductions to a fact that already proves the goal.
      }
      const kind = node.kind || (node.clue ? 'restrict-count' : 'project-count');
      if (room[kind] && node.deps.size + 1 < stepLimit() && register(node)) {
        room[kind]--;
        derived.push(node);
      }
    }
    const rawCounts = new Map(), subtotals = new Map();
    const asStep = node => {
      if (node.from) return node;
      if (!rawCounts.has(node)) rawCounts.set(node, countNode({
        kind: 'clue-count', from: [node], count: node.count, distance: distanceOf(node),
      }));
      return rawCounts.get(node);
    };
    const subset = (part, whole) => part.count.cells.length < whole.count.cells.length &&
      (part.from || part.count.need.length < part.count.sums.length) &&
      part.count.cells.every(c => whole.count.cells.includes(c));
    function subtract(whole, options, required) {
      const seed = required ? asStep(required) : null;
      const queue = [{ parts: seed ? [seed] : [], used: new Set(seed?.count.cells), next: 0,
        deps: new Set([...whole.deps, ...(seed?.deps || [])]) }];
      for (const { parts, used, next, deps } of queue) {
        if (subtractionWork <= 0) break;
        if (deps.size + 1 >= stepLimit() || used.size === whole.count.cells.length) continue;
        if (parts.length) {
          subtractionWork--;
          const ordered = parts.slice().sort((a, b) => Math.min(...a.count.cells) - Math.min(...b.count.cells));
          const result = subtractRegionCounts(ctx, whole.count, ordered.map(p => p.count));
          if (result) remember(countNode({ kind: 'subtract-counts', from: [whole, ...ordered], count: result.count,
            distance: Math.min(distanceOf(whole), ...ordered.map(distanceOf)) }, deps));
        }
        if (parts.length >= 4 || deps.size + 1 >= stepLimit()) continue;
        for (let i = next; i < options.length && subtractionWork > 0; i++) {
          subtractionWork--;
          const part = asStep(options[i]);
          if (used.size + part.count.cells.length >= whole.count.cells.length ||
              part.count.cells.some(c => used.has(c))) continue;
          const nextDeps = new Set([...deps, ...part.deps]);
          if (nextDeps.size + 1 >= stepLimit()) continue;
          queue.push({ parts: [...parts, part], used: new Set([...used, ...part.count.cells]), next: i + 1,
            deps: nextDeps });
        }
      }
    }
    function subtractWith(i) {
      const current = pool[i], options = [];
      for (let j = 0; j < i && subtractionWork > 0; j++) {
        const other = pool[j];
        if (subset(other, current)) options.push(other);
        else if (subset(current, other)) {
          const prior = subtotals.get(other);
          subtract(other, prior, current);
          prior.push(current);
        }
      }
      subtotals.set(current, options);
      if (options.length && subtractionWork > 0) subtract(current, options);
    }
    function projectWith(i) {
      const left = pool[i];
      // Each earlier fact is paired once, including with newly projected facts.
      for (let j = -1; j < i && pairWork-- > 0 && projectionWork > 0; j++) {
        const right = pool[j], from = right ? [left, right] : [left];
        const deps = new Set(from.flatMap(n => [...n.deps]));
        if (deps.size + 1 >= stepLimit()) continue;
        const basis = regionCountBasis(ctx, from.map(n => n.count));
        if (!basis) continue;
        const [shared, a, b] = basis.groups.map(g => g.cells);
        const union = right ? [...shared, ...a, ...b] : shared;
        if (union.length > COUNT_CHAIN_MAX_REGION) continue;
        // Disjoint facts can be useful together if a third clue touches both.
        if (right && !shared.length && !(touchingClues(a) & touchingClues(b))) continue;
        const candidates = right ? [shared, a, b, union, [...a, ...b], left.count.cells, right.count.cells] : [];
        if (union.includes(target.cell)) candidates.unshift([target.cell]);
        for (let k = 0; k < roots.length; k++) {
          const inside = union.filter(c => clueMask(c) & (1 << k));
          if (!inside.length || inside.length === union.length) continue;
          candidates.push(inside, union.filter(c => !(clueMask(c) & (1 << k))));
        }
        const seen = new Set();
        for (const cells of candidates) {
          if (!cells.length) continue;
          const key = groupKey(cells);
          if (seen.has(key)) continue;
          seen.add(key);
          if (projectionWork-- <= 0) break;
          const region = projectRegionCount(ctx, basis, cells.slice().sort((a, b) => a - b), from);
          if (!region || (caseFree && projectedCountCases(region).length > 1)) continue;
          remember(countNode({ from, count: region.count, distance: Math.min(...from.map(distanceOf)) }, deps));
        }
      }
    }
    roots.forEach(register);
    // Keep disjoint clue counts separate when they already form a proof.
    // Projecting their union first would hide both counts in one step.
    const rawEnd = pool.length, initialLimit = bestLength();
    for (let i = 0; i < rawEnd && subtractionWork > 0; i++) subtractWith(i);
    if (bestLength() < initialLimit) return derived;
    let done = 0;
    for (const seed of seeds) remember(seed);
    while (done < pool.length && bestLength() > 1 && (subtractionWork > 0 || (pairWork > 0 && projectionWork > 0))) {
      const end = pool.length;
      for (let i = Math.max(done, rawEnd); i < end && subtractionWork > 0; i++) subtractWith(i);
      if (pairWork > 0 && projectionWork > 0) for (let i = done; i < end && pairWork > 0 && projectionWork > 0; i++) {
        projectWith(i);
      }
      done = end;
    }
    return derived;
  }

  function searchLiarCountBounds(ctx, nodes, target, distanceOf, accept, bestLength,
    { regionalOnly = false, lifted = false } = {}) {
    const maxFacts = 6, beamWidth = 480;
    const atoms = [], seeds = [], opposites = new Map();
    const seen = new Set(), groupIds = new Map();
    for (const countNode of nodes) for (const sign of [1, -1]) {
      const form = liarCountBound(ctx, countNode.count, sign);
      const group = form.terms.map(([c]) => c).sort((a, b) => a - b).join(',');
      const identity = JSON.stringify([sign, group, form.min]);
      if (!groupIds.has(group)) groupIds.set(group, groupIds.size);
      const atom = { countNode, sign, form, used: [groupIds.get(group)], distance: distanceOf(countNode) };
      if (lifted && countNode.deps.size + 2 < bestLength()) for (const cell of countNode.count.cells) {
        const cellBound = countCellBound(ctx, countNode.count, cell, sign);
        if (cellBound) seeds.push({ ...atom, form: cellBound.form, cellBound, lifted: true });
      }
      if (seen.has(identity)) continue;
      seen.add(identity);
      atoms.push(atom);
      for (const [i, k] of form.terms) {
        const key = i * 2 + Number(k > 0);
        if (!opposites.has(key)) opposites.set(key, []);
        opposites.get(key).push(atom);
      }
    }
    const targetSet = new Set([target.cell]);
    const prefer = target.value === MINE ? 1 : -1;
    let beam = lifted ? seeds.sort((a, b) => a.countNode.deps.size - b.countNode.deps.size ||
      Number(b.cellBound.cell === target.cell) - Number(a.cellBound.cell === target.cell) || a.distance - b.distance)
      .slice(0, beamWidth) : atoms.filter(a => !regionalOnly || !a.countNode.clue)
      .sort((a, b) => Number(!!b.countNode.from) - Number(!!a.countNode.from));
    let work = lifted ? 12000 : 24000;
    const minimumSteps = size => lifted ? 2 : size - 1;
    for (let size = 2; size <= maxFacts && minimumSteps(size) < bestLength() && beam.length && work > 0; size++) {
      const next = new Map();
      for (const prev of beam) {
        const options = new Set(prev.form.terms.flatMap(([c, k]) => opposites.get(c * 2 + Number(k < 0)) || []));
        for (const atom of options) {
          if (work-- <= 0) break;
          if (prev.used.includes(atom.used[0])) continue;
          const form = Linear.add([{ form: prev.form }, { form: atom.form }]);
          if (!form.terms.length) continue;
          const used = [...prev.used, atom.used[0]].sort((a, b) => a - b);
          const node = { form, used, distance: Math.min(prev.distance, atom.distance), parts: [prev, atom], lifted };
          const goal = Linear.project(form, targetSet).bound;
          const coeff = goal.terms[0]?.[1] || 0;
          if (coeff * prefer > 0 && Linear.fill(goal).some(p => p.val === target.value)) {
            accept(node);
            if (bestLength() === minimumSteps(size)) return;
            continue;
          }
          node.score = goal.min + (coeff < 0 ? 0 : -coeff) + (coeff * prefer > 0 ? Math.abs(coeff) + 1 : 0);
          const key = JSON.stringify([used, form.terms, form.min]);
          if (!next.has(key)) next.set(key, node);
        }
        if (work <= 0) break;
      }
      beam = [...next.values()].sort((a, b) => b.score - a.score || a.distance - b.distance).slice(0, beamWidth);
    }
  }

  // Translate archived witnesses; both versions now go through the same checker.
  function expandLegacyLiarBound(ctx, st, rule) {
    if (!ctx.liar || ![1, -1].includes(rule.sign)) return null;
    const read = ref => {
      const clue = ctx.clues.find(c => c.cell === ref?.cell && c.value === ref?.value);
      return clue && Count.numericClueInfo(ctx, st, clue);
    };
    const refs = [rule.source, rule.pivot, rule.compare];
    if (new Set(refs.map(c => c?.cell)).size !== refs.length) return null;
    const [source, pivot, compare] = refs.map(read);
    if (!source || !pivot || !compare?.need.length) return null;
    let keep = [rule.cell];
    if (rule.close != null) {
      const close = read(rule.close);
      const domain = liarOverlapDomain(ctx, source, pivot);
      if (!domain || !close?.need.length || ![1, -1].includes(rule.closeSign)) return null;
      const diff = Linear.add([
        { form: liarCountBound(ctx, pivot, rule.sign, domain.narrowed) },
        { form: liarCountBound(ctx, compare, -rule.sign) },
      ]);
      const opposite = new Map(liarCountBound(ctx, close, rule.closeSign).terms);
      keep = diff.terms.filter(([c, k]) => c === rule.cell || k === -opposite.get(c)).map(([c]) => c);
    }
    const ops = [
      { kind: 'restrict-count', from: [{ clue: rule.source.cell }, { clue: rule.pivot.cell }] },
      { kind: 'combine-bounds', from: [{ step: 1, sign: rule.sign }, { clue: rule.compare.cell, sign: -rule.sign }], keep },
    ];
    if (rule.close) ops.push({ kind: 'combine-bounds', from: [{ step: 2 }, { clue: rule.close.cell, sign: rule.closeSign }], keep: [rule.cell] });
    return { type: 'liar-count-chain', cell: rule.cell, ops };
  }

  // Cancelling the shared cells loses information. Use the shorter explanation
  // only when the resulting difference alone proves the entire step.
  function pairDifference(ctx, info) {
    const known = info.left.known - info.right.known;
    const allowed = distinctCounts(info.left.allowed.flatMap(a => info.right.allowed.map(b => a - b - known)));
    const as = Count.groupSums(ctx, info.a), bs = Count.groupSums(ctx, info.b);
    const fits = (a, b) => allowed.includes(a - b);
    const av = as.filter(a => bs.some(b => fits(a, b)));
    if (!info.common.length) return av.length ? null : { allowed, known };
    const bv = bs.filter(b => as.some(a => fits(a, b)));
    const conclusions = [...fillGroup(ctx, info.a, av), ...fillGroup(ctx, info.b, bv)].sort((a, b) => a.cell - b.cell);
    const expected = info.conclusions;
    return conclusions.length && conclusions.length === expected.length &&
      conclusions.every((x, i) => x.cell === expected[i].cell && x.val === expected[i].val) ? { allowed, known } : null;
  }

  return { pairInfo, inspectPair, inspectQuota, quotaCoveredCounts, inspectChain, proveChain, pairDifference, projectedCountCases, isDifferenceChain,
    fillCountDomain, distinctCounts, sumCountDomains, projectedCardSlots };
});
