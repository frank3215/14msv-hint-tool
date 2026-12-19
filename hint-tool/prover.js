/*
 * 形式化提示理解器 / Formal proof generator for Minesweeper variant hints.
 *
 * Input: board facts (rows of '.', digit, '?', 'F'), hint evidence (subset of
 * key clues + optional variant rules), and a target conclusion (cell is mine / safe).
 *
 * Output: a direct proof where possible, otherwise a refutation tree whose
 * nodes start from an assumption and end in an explicit conflict. Rules include:
 *   - clue-unit       : clue counting saturates (all remaining safe / all mine)
 *   - clue-diff       : two clue equations combined (bounds on set sums)
 *   - linear-bound   : combine clue/group bounds, project by 0/1 capacity
 *                      and round to whole mines when useful
 *   - liar-count-chain: compose regional count domains and linear bounds;
 *                       later operations reference checked intermediate facts
 *   - mine-fact      : a group contains a mine, or a mine there forces another
 *                      mine; check each candidate's route to the conclusion
 *   - clue-overlap-unit: a forced mine group fills another clue's remaining quota
 *   - bound / count-fill: checked lower and upper bounds on groups of cells,
 *                         reusable by later steps in the same proof node
 *   - weighted-count  : [M] exact weighted group counts by parity, clue
 *                       subtraction and substitution of earlier counts
 *   - weighted-overlap: [M] transfer a weighted lower bound or intersect the
 *                       possible point counts of the shared region
 *   - weighted-parity : [M] combine clue parities by canceling repeated
 *                       ordinary cells, then transfer the result to a clue
 *   - conn-cut        : [C] 8-connectivity: a cut vertex separating two known
 *                       mines must itself be a mine
 *   - clue-cut        : a clue forces ">=1 mine" in a group S. Every cell of
 *                       S other than x needs x to reach a known mine, so x
 *                       is a mine whether or not it belongs to S
 *   - path-split      : every connecting path exhausts at least one clue's quota
 *                       outside a common unknown neighbour, so it is safe
 *   - path-quota      : an exact subgroup caps one route; the remaining routes
 *                       exhaust the enclosing clue's quota away from the target
 *   - conflict rules  : clue count contradiction, [C] disconnected known mines,
 *                       clue-pair infeasibility, [C] minimum path exceeds a clue's quota
 *   - lemma           : a local property discovered by SAT probing, followed by
 *                       its own complete refutation proof (find first, prove later)
 * SAT is used ONLY as an oracle to choose useful local properties / branching;
 * it never appears as a justification. verifyProof() re-checks every step
 * mechanically against the stated rules.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./minisat_js.js'), require('./theory_conn.js'),
      require('./count_bounds.js'), require('./weighted_counts.js'), require('./linear_bounds.js'), require('./mine_rules.js'));
  } else {
    root.HintProver = factory(root.HintEngine, root.HintMiniSat, root.HintConnTheory,
      root.HintCountBounds, root.HintWeightedCounts, root.HintLinearBounds, root.HintMineRules);
  }
})(typeof self !== 'undefined' ? self : this, function (E, MS, CT, Count, Weighted, Linear, MineRules) {
  'use strict';
  const { FastSatSolver } = MS;
  const { makeConnTheory } = CT;
  const MINE = 1, SAFE = 0, UNK = -1;
  const PATH_SPLIT_BUDGET = 160000; // dequeued states, shared by the entire discovery pass

  // ---------- basic helpers ----------
  function cellName(N, i) { return '(' + (Math.floor(i / N) + 1) + ',' + (i % N + 1) + ')'; }
  function cellsName(N, list) { return list.map(i => cellName(N, i)).join('、'); }
  function valText(v) { return v === MINE ? '雷' : '空'; }

  function buildAdj(N) {
    const n = N * N, adj = [];
    for (let i = 0; i < n; i++) {
      const r = Math.floor(i / N), c = i % N, list = [];
      for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
        if (!dr && !dc) continue;
        const rr = r + dr, cc = c + dc;
        if (rr >= 0 && rr < N && cc >= 0 && cc < N) list.push(rr * N + cc);
      }
      adj.push(list);
    }
    return adj;
  }

  const adjacentClues = (N, a, b) =>
    Math.abs(Math.floor(a / N) - Math.floor(b / N)) <= 1 && Math.abs(a % N - b % N) <= 1;

  function parseRows(N, rows) {
    const n = N * N, facts = new Int8Array(n).fill(UNK);
    for (let r = 0; r < N; r++) {
      const row = rows[r];
      for (let c = 0; c < N; c++) {
        const ch = row[c], i = r * N + c;
        if (E.clueValue(ch) >= 0) facts[i] = SAFE;
        else if (ch === '?') facts[i] = SAFE;
        else if (ch === 'F') facts[i] = MINE;
      }
    }
    return facts;
  }

  function validRows(N, rows) {
    return Number.isInteger(N) && N > 0 && Array.isArray(rows) && rows.length === N &&
      rows.every(row => typeof row === 'string' && row.length === N && /^[.F?0-9ABCD]+$/.test(row));
  }

  function validTarget(target, n) {
    return target && Number.isInteger(target.cell) && target.cell >= 0 && target.cell < n &&
      (target.value === SAFE || target.value === MINE);
  }

  function clueEvidenceError(N, rows, facts, clues, multi, liar) {
    const seen = new Set();
    for (const c of clues) {
      if (!Number.isInteger(c.cell) || facts[c.cell] !== SAFE) return '证据线索格不是已知安全格';
      const ch = rows[Math.floor(c.cell / N)][c.cell % N];
      if (!Number.isInteger(c.value) || c.value < 0 || c.value > (multi ? 12 : 8) + Number(liar) || (ch !== '?' && E.clueValue(ch) !== c.value)) {
        return '证据线索与盘面数字不符：' + cellName(N, c.cell);
      }
      if (seen.has(c.cell)) return '证据线索格重复：' + cellName(N, c.cell);
      seen.add(c.cell);
    }
    return null;
  }

  // ---------- rule primitives (shared by generator & verifier) ----------
  function clueInfo(st, c, adj) {
    let m = 0; const U = [];
    for (const j of adj[c.cell]) {
      if (st[j] === MINE) m++;
      else if (st[j] === UNK) U.push(j);
    }
    return { m, U };
  }

  function weightedInfo(N, st, clue, adj, assumed) {
    let known = 0, singles = 0, doubles = 0;
    const unknown = [];
    for (const cell of adj[clue.cell]) {
      const v = cell === assumed?.cell ? assumed.val : st[cell];
      const w = E.mineWeight(Math.floor(cell / N), cell % N, true);
      if (v === MINE) known += w;
      else if (v === UNK) {
        unknown.push(cell);
        if (w === 1) singles++;
        else doubles++;
      }
    }
    const need = clue.value - known;
    // A single weight-1 cell fills every gap between the even sums of the weight-2 cells.
    const possible = need >= 0 && need <= singles + 2 * doubles && (singles > 0 || need % 2 === 0);
    return { known, singles, doubles, unknown, need, possible };
  }

  // Reachable sums of a group of unknown cells. The same cell weighs the same
  // in both clues, so the shared group can be projected and intersected.
  const clueWeight = (ctx, cell) => E.mineWeight(Math.floor(cell / ctx.N), cell % ctx.N, ctx.multi);
  function groupSums(ctx, cells) {
    if (!ctx.multi) return Array.from({ length: cells.length + 1 }, (_, i) => i);
    let twos = 0;
    for (const cell of cells) if (clueWeight(ctx, cell) === 2) twos++;
    // A single 1-point cell fills the gaps between all adjacent even sums.
    return twos === cells.length ? Array.from({ length: twos + 1 }, (_, i) => 2 * i)
      : Array.from({ length: cells.length + twos + 1 }, (_, i) => i);
  }
  const distinctCounts = values => [...new Set(values)].sort((a, b) => a - b);
  const sumCountDomains = parts => parts.reduce((sums, counts) =>
    distinctCounts(sums.flatMap(s => counts.map(c => s + c))), [0]);
  function numericClueInfo(ctx, st, clue) {
    let known = 0;
    const cells = [];
    for (const i of ctx.adj[clue.cell]) {
      if (st[i] === MINE) known += clueWeight(ctx, i);
      else if (st[i] === UNK) cells.push(i);
    }
    const allowed = ctx.liar ? [clue.value - 1, clue.value + 1].filter(v => v >= 0) : [clue.value];
    const sums = groupSums(ctx, cells);
    const need = sums.filter(v => E.clueMatches(clue.value, known + v, ctx.liar));
    return { cells, known, allowed, sums, need };
  }
  function fillGroup(ctx, cells, values) {
    if (!cells.length || values.length !== 1) return [];
    const value = values[0], max = cells.reduce((sum, i) => sum + clueWeight(ctx, i), 0);
    return value === 0 || value === max ? cells.map(cell => ({ cell, val: Number(value > 0) })) : [];
  }
  function fillCountDomain(ctx, cells, counts) {
    const filled = fillGroup(ctx, cells, counts);
    if (filled.length || !counts.length || !ctx.multi) return filled;
    // With mixed weights, a single cell can also be forced away from 0/capacity.
    return cells.flatMap(cell => {
      const w = clueWeight(ctx, cell), sums = groupSums(ctx, cells.filter(i => i !== cell));
      const safe = sums.some(v => counts.includes(v));
      const mine = sums.some(v => counts.includes(v + w));
      return safe === mine ? [] : [{ cell, val: Number(mine) }];
    });
  }
  function partitionCounts(left, right) {
    const shared = left.cells.filter(i => right.cells.includes(i));
    return { shared, a: left.cells.filter(i => !shared.includes(i)), b: right.cells.filter(i => !shared.includes(i)) };
  }
  function liarPairInfo(ctx, left, right) {
    const { shared, a, b } = partitionCounts(left, right);
    if (!shared.length) return null;
    const as = groupSums(ctx, a), bs = groupSums(ctx, b), ss = groupSums(ctx, shared);
    const project = (need, outside) => ss.filter(s => outside.some(v => need.includes(s + v)));
    const ap = project(left.need, as), bp = project(right.need, bs);
    const common = ap.filter(v => bp.includes(v));
    const av = as.filter(v => common.some(s => left.need.includes(s + v)));
    const bv = bs.filter(v => common.some(s => right.need.includes(s + v)));
    return { left, right, shared, a, b, ap, bp, common, av, bv, conclusions: [
      ...fillGroup(ctx, shared, common), ...fillGroup(ctx, a, av), ...fillGroup(ctx, b, bv),
    ].sort((a, b) => a.cell - b.cell) };
  }
  function inspectLiarPair(ctx, st, rule) {
    if (!ctx.liar || rule.c1?.cell === rule.c2?.cell) return null;
    const read = c => ctx.clues.find(x => x.cell === c?.cell && x.value === c?.value);
    const c1 = read(rule.c1), c2 = read(rule.c2);
    return c1 && c2 ? liarPairInfo(ctx, numericClueInfo(ctx, st, c1), numericClueInfo(ctx, st, c2)) : null;
  }

  // Hold the shared subtotal fixed, so the disjoint groups can be combined
  // independently. In each group, retain only the contribution inside the
  // region being counted. Never mix different shared subtotals before adding.
  function projectCountCases(ctx, groups, cases, wanted) {
    const regions = groups.map(g => {
      const inside = g.cells.filter(c => wanted.has(c)), outside = g.cells.filter(c => !wanted.has(c));
      return { ...g, inside, outsideCells: outside, insideSums: groupSums(ctx, inside), outsideSums: groupSums(ctx, outside) };
    });
    const insideCounts = cases.map(({ totals }) => regions.map(({ insideSums, outsideSums }, i) => {
      const allowed = new Set(totals[i]);
      return insideSums.filter(v => outsideSums.some(w => allowed.has(v + w)));
    }));
    const caseSums = insideCounts.map(sumCountDomains);
    return { regions, insideCounts, caseSums, occupied: distinctCounts(caseSums.flat()) };
  }

  const COUNT_CHAIN_MAX_REGION = 24;
  function regionCountBasis(ctx, counts) {
    const [left, right] = counts;
    if (counts.some(c => !c.need.length)) return null;
    if (!right) return { groups: [{ cells: left.cells }], cases: [{ totals: [left.need] }] };
    const { shared, a, b } = partitionCounts(left, right);
    const groups = [shared, a, b].map(cells => ({ cells, sums: groupSums(ctx, cells) }));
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
    if (!need.length || need.length === groupSums(ctx, cells).length ||
        from.some(({ count }) => count.cells.length === cells.length && count.cells.every(c => cells.includes(c)) &&
          sameCells(count.need, need))) return null;
    return { ...projection, cases: basis.cases, count: { cells, need } };
  }

  // Project the pair's shared/exclusive counts onto a third neighborhood.
  // Prefer a short capacity argument when it already fills the third clue's quota.
  function liarPairQuotaInfo(ctx, st, rule) {
    const cap = ctx.clues.find(c => c.cell === rule.cap?.cell && c.value === rule.cap?.value);
    if (!cap || cap.cell === rule.c1?.cell || cap.cell === rule.c2?.cell) return null;
    const budget = numericClueInfo(ctx, st, cap), quota = budget.need.at(-1);
    if (!quota) return null;
    const pair = inspectLiarPair(ctx, st, rule);
    if (!pair?.common.length) return null;
    const weight = cells => cells.reduce((v, c) => v + clueWeight(ctx, c), 0);
    const groups = [pair.shared, pair.a, pair.b].map((cells, i) => {
      const inside = cells.filter(c => budget.cells.includes(c));
      const capacity = weight(cells);
      return { i, cells, inside, capacity, outside: capacity - weight(inside), sums: groupSums(ctx, cells) };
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
    const remaining = groupSums(ctx, rest).filter(r => occupied.some(c => budget.need.includes(c + r)));
    const conclusions = fillCountDomain(ctx, rest, remaining);
    return conclusions.length ? { pair, budget, quota, cases, covered, conclusions,
      projection: { ...projection, remaining, rest } } : null;
  }

  // Project the source onto the overlap and add the attainable counts of the
  // pivot's other cells. Keep the discrete domain until it tightens an endpoint.
  function liarOverlapDomain(ctx, source, pivot) {
    const pair = liarPairInfo(ctx, source, pivot);
    if (!pair?.common.length) return null;
    const outside = groupSums(ctx, pair.b);
    const possible = sumCountDomains([pair.ap, outside]);
    const narrowed = pivot.need.filter(v => possible.includes(v));
    return narrowed.length < pivot.need.length ? { pair, outside, narrowed } : null;
  }

  function liarCountBound(ctx, info, sign, need = info.need) {
    return { terms: info.cells.map(c => [c, sign * clueWeight(ctx, c)]),
      min: sign === 1 ? need[0] : -need.at(-1) };
  }

  // A program may read any evidence clue or earlier result. A count can
  // supply either endpoint; a lower bound may only be reused as stated.
  function inspectLiarCountChain(ctx, st, rule) {
    if (!ctx.liar || st[rule.cell] !== UNK || !Array.isArray(rule.ops) || !rule.ops.length || rule.ops.length > 32) return null;
    const log = [], clues = new Map();
    const bounded = n => Number.isInteger(n) && Math.abs(n) <= 1000000;
    const read = ref => {
      if (!ref || (Number.isInteger(ref.clue) === Number.isInteger(ref.step))) return null;
      if (Number.isInteger(ref.step)) return log[ref.step - 1] || null;
      if (!clues.has(ref.clue)) {
        const clue = ctx.clues.find(c => c.cell === ref.clue);
        if (!clue) return null;
        clues.set(ref.clue, { clue, count: numericClueInfo(ctx, st, clue) });
      }
      return clues.get(ref.clue);
    };
    for (const op of rule.ops) {
      if (!Array.isArray(op?.from) || !op.from.length || op.from.length > 12) return null;
      const from = op.from.map(read);
      if (from.some(x => !x)) return null;
      const id = log.length + 1;
      if (op.kind === 'restrict-count') {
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
        ops.push(node.clue ? { kind: 'restrict-count', from } : { kind: 'project-count', from, cells: node.count.cells });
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
    if (root.form) {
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

  // Search local overlaps for a fixed point of count domains, then compose
  // connected bounds. The beam and the number of combinations are bounded;
  // the verifier above does not depend on the discovery strategy.
  function findLiarCountChain(ctx, st, order, target) {
    if (st[target.cell] !== UNK) return null;
    const maxHops = 4;
    const local = new Map(), byCell = new Map();
    for (const clue of order) {
      const count = numericClueInfo(ctx, st, clue);
      if (!count.need.length || !count.cells.length) continue;
      local.set(clue.cell, { clue, count });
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
    const todo = queue.slice();
    let best = null;
    function accept(node) {
      const step = buildCountChain(node, target);
      if ((!best || step.rule.ops.length < best.rule.ops.length) &&
          inspectLiarCountChain(ctx, st, step.rule)?.conclusions[0].val === target.value) best = step;
    }
    for (const c of todo) {
      const source = current.get(c);
      for (const x of near.get(c)) {
        const focus = current.get(x);
        if (!focus || focus.count.need.length < 2) continue;
        const domain = liarOverlapDomain(ctx, source.count, focus.count);
        if (!domain) continue;
        const narrowed = { ...focus.count, need: domain.narrowed };
        const node = { clue: focus.clue, count: narrowed, from: [source, focus] };
        current.set(x, node);
        todo.push(x);
        if (fillCountDomain(ctx, narrowed.cells, narrowed.need).some(p => p.cell === target.cell && p.val === target.value)) accept(node);
      }
    }
    if (best?.rule.ops.length === 1) return best;

    const nodes = queue.flatMap(c => current.get(c) === local.get(c) ? [local.get(c)] : [local.get(c), current.get(c)]);
    const distanceOf = node => node.clue ? distance.get(node.clue.cell) : node.distance;
    searchLiarCountBounds(ctx, nodes, target, distanceOf, accept, () => best?.rule.ops.length ?? Infinity);
    if (best) return best;

    const regional = searchRegionalCounts(ctx, queue.slice(0, 24).map(c => local.get(c)), target, distanceOf, accept,
      () => best?.rule.ops.length ?? Infinity);
    if (!best && regional.length) {
      searchLiarCountBounds(ctx, [...nodes, ...regional], target, distanceOf, accept, () => best?.rule.ops.length ?? Infinity, true);
    }
    return best;
  }

  // Prefer regions that another clue can use. The checker also accepts
  // arbitrary subsets, independently of these discovery limits.
  function searchRegionalCounts(ctx, roots, target, distanceOf, accept, bestLength) {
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
      if (previous.some(p => p.deps.size <= node.deps.size && p.count.need.every(v => node.count.need.includes(v)))) return false;
      previous.push(node);
      byRegion.set(key, previous);
      pool.push(node);
      return true;
    };
    roots.forEach(root => register({ ...root, deps: new Set() }));
    let pairWork = 2400, projectionWork = 10000, serial = 0;
    for (let i = 0; i < pool.length && bestLength() > 1 && pairWork > 0 && projectionWork > 0; i++) {
      const left = pool[i];
      // Each earlier fact is paired once, including with newly projected facts.
      for (let j = -1; j < i && pairWork-- > 0 && projectionWork > 0; j++) {
        const right = pool[j], from = right ? [left, right] : [left];
        const deps = new Set(from.flatMap(n => [...n.deps]));
        if (deps.size >= Math.min(5, bestLength())) continue;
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
          if (!region) continue;
          const node = { from, count: region.count, distance: Math.min(...from.map(distanceOf)),
            deps: new Set([...deps, ++serial]) };
          if (cells.includes(target.cell) && fillCountDomain(ctx, cells, node.count.need)
            .some(p => p.cell === target.cell && p.val === target.value)) accept(node);
          if (derived.length < 180 && node.deps.size < Math.min(5, bestLength()) && register(node)) derived.push(node);
        }
      }
    }
    return derived;
  }

  function searchLiarCountBounds(ctx, nodes, target, distanceOf, accept, bestLength, regionalOnly = false) {
    const maxFacts = 6, beamWidth = 480;
    const atoms = [], opposites = new Map();
    const seen = new Set(), groupIds = new Map();
    for (const countNode of nodes) for (const sign of [1, -1]) {
      const form = liarCountBound(ctx, countNode.count, sign);
      const group = form.terms.map(([c]) => c).join(',');
      const identity = JSON.stringify([sign, group, form.min]);
      if (seen.has(identity)) continue;
      seen.add(identity);
      if (!groupIds.has(group)) groupIds.set(group, groupIds.size);
      const atom = { countNode, sign, form, used: [groupIds.get(group)], distance: distanceOf(countNode) };
      atoms.push(atom);
      for (const [i, k] of form.terms) {
        const key = i * 2 + Number(k > 0);
        if (!opposites.has(key)) opposites.set(key, []);
        opposites.get(key).push(atom);
      }
    }
    const targetSet = new Set([target.cell]);
    const prefer = target.value === MINE ? 1 : -1;
    let beam = atoms.filter(a => !regionalOnly || !a.countNode.clue)
      .sort((a, b) => Number(!!b.countNode.from) - Number(!!a.countNode.from)), work = 24000;
    for (let size = 2; size <= maxFacts && size - 1 < bestLength() && beam.length && work > 0; size++) {
      const next = new Map();
      for (const prev of beam) {
        const options = new Set(prev.form.terms.flatMap(([c, k]) => opposites.get(c * 2 + Number(k < 0)) || []));
        for (const atom of options) {
          if (work-- <= 0) break;
          if (prev.used.includes(atom.used[0])) continue;
          const form = Linear.add([{ form: prev.form }, { form: atom.form }]);
          if (!form.terms.length) continue;
          const used = [...prev.used, atom.used[0]].sort((a, b) => a - b);
          const node = { form, used, distance: Math.min(prev.distance, atom.distance), parts: [prev, atom] };
          const goal = Linear.project(form, targetSet).bound;
          const coeff = goal.terms[0]?.[1] || 0;
          if (coeff * prefer > 0 && Linear.fill(goal).some(p => p.val === target.value)) {
            accept(node);
            if (bestLength() === size - 1) return;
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
      return clue && numericClueInfo(ctx, st, clue);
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
  function liarPairDifference(ctx, info) {
    const known = info.left.known - info.right.known;
    const allowed = [...new Set(info.left.allowed.flatMap(a => info.right.allowed.map(b => a - b - known)))].sort((a, b) => a - b);
    const as = groupSums(ctx, info.a), bs = groupSums(ctx, info.b);
    const fits = (a, b) => allowed.includes(a - b);
    const av = as.filter(a => bs.some(b => fits(a, b)));
    if (!info.common.length) return av.length ? null : { allowed, known };
    const bv = bs.filter(b => as.some(a => fits(a, b)));
    const conclusions = [...fillGroup(ctx, info.a, av), ...fillGroup(ctx, info.b, bv)].sort((a, b) => a.cell - b.cell);
    return sameCountConclusions(conclusions, info.conclusions) ? { allowed, known } : null;
  }

  // Remainder = mines inside + mines outside. A legal split fits both groups.
  function totalPartitionInfo(ctx, st, clue) {
    if (ctx.total == null) return null;
    const local = numericClueInfo(ctx, st, clue), outside = [];
    if (!local.cells.length || !local.need.length) return null;
    let known = 0;
    for (let i = 0; i < st.length; i++) {
      if (st[i] === MINE) known++;
      else if (st[i] === UNK && !local.cells.includes(i)) outside.push(i);
    }
    const remaining = ctx.total - known;
    if (!outside.length || remaining <= 0 || remaining >= local.cells.length + outside.length) return null;
    let localCounts = local.need;
    if (ctx.multi) {
      // [M] weights apply to the clue, while [R] counts every mine once.
      const doubles = local.cells.filter(c => clueWeight(ctx, c) === 2).length;
      const singles = local.cells.length - doubles, counts = new Set();
      for (let d = 0; d <= doubles; d++) for (let s = 0; s <= singles; s++) {
        if (local.need.includes(2 * d + s)) counts.add(d + s);
      }
      localCounts = [...counts].sort((a, b) => a - b);
    }
    const splits = localCounts.map(inside => [inside, remaining - inside])
      .filter(([, other]) => other >= 0 && other <= outside.length);
    if (splits.length !== 1) return null;
    const [[insideCount, outsideCount]] = splits;
    const fill = (group, count) => count === 0 || count === group.length
      ? group.map(cell => ({ cell, val: Number(count > 0) })) : [];
    // If the clue already fixed the inside count, leave those cells to the simpler clue rule.
    const conclusions = [...(localCounts.length > 1 ? fill(local.cells, insideCount) : []),
      ...fill(outside, outsideCount)].sort((a, b) => a.cell - b.cell);
    return conclusions.length ? { local, localCounts, known, remaining, outside, insideCount, outsideCount, conclusions } : null;
  }

  function quadGroup(st, block) {
    return block && !block.some(i => st[i] === MINE) ? block.filter(i => st[i] === UNK) : [];
  }

  // Rebuild the groups from their square coordinates and the current proof state.
  function quadPackingInfo(N, st, clue, tops, adj) {
    if (!clue || !Array.isArray(tops) || tops.length > 8) return null;
    const { m, U } = clueInfo(st, clue, adj);
    const outside = new Set(U);
    const groups = [];
    for (const top of tops) {
      const group = quadGroup(st, E.quadBlock(N, top));
      if (!group.length || !group.every(i => outside.delete(i))) return null;
      groups.push(group);
    }
    return { groups, need: clue.value - m, outside: [...outside] };
  }

  // A clue has at most 8 unknown neighbors. Pack disjoint groups by their
  // occupied-neighbor mask, keeping the packing that guarantees the most mines.
  function findQuadPacking(st, U, blocks) {
    const bits = new Map(U.map((i, k) => [i, 1 << k]));
    const dp = new Array(1 << U.length);
    dp[0] = [];
    for (const block of blocks) {
      const group = quadGroup(st, block);
      if (!group.length || !group.every(i => bits.has(i))) continue;
      const mask = group.reduce((acc, i) => acc | bits.get(i), 0);
      for (let used = dp.length - 1; used >= 0; used--) {
        if (!dp[used] || (used & mask)) continue;
        const next = used | mask, k = dp[used].length + 1;
        if (!dp[next] || dp[next].length < k) dp[next] = dp[used].concat(block[0]);
      }
    }
    let best = null;
    for (let mask = 1; mask < dp.length; mask++) {
      const tops = dp[mask];
      if (!tops || (best && tops.length < best.tops.length)) continue;
      const outside = U.filter((_, k) => !(mask & (1 << k)));
      if (!best || tops.length > best.tops.length || outside.length > best.outside.length) best = { tops, outside };
    }
    return best;
  }

  function quadOverlapInfo(N, st, source, clue, tops, adj) {
    if (!source || !clue || source.cell === clue.cell) return null;
    const pack = quadPackingInfo(N, st, source, tops, adj);
    if (!pack) return null;
    const { S, B, r2, sMin, sMax } = diffInfo(st, source, clue, adj);
    const limit = pack.need - pack.groups.length;
    if (!S.length || !B.length || pack.groups.some(g => g.some(i => S.includes(i))) ||
        limit < sMin || limit >= sMax || r2 - limit !== B.length) return null;
    return { ...pack, shared: S, rest: B, limit, r2 };
  }

  // Decode older quad-joint-quota certificates saved before reusable bounds.
  function quadPairInfo(left, right) {
    const shared = left.filter(i => right.includes(i));
    const a = left.filter(i => !right.includes(i)), b = right.filter(i => !left.includes(i));
    return shared.length && a.length && b.length ? { groups: [left, right], shared, wings: [...a, ...b] } : null;
  }

  function quadJointInfo(N, st, source, clue, rule, adj) {
    if (!source || !clue || source.cell === clue.cell) return null;
    const pair = tops => Array.isArray(tops) && tops.length === 2 &&
      quadPairInfo(...tops.map(top => quadGroup(st, E.quadBlock(N, top))));
    const first = pair(rule.sourcePair), second = pair(rule.cluePair);
    if (!first || !second) return null;
    const p = quadPackingInfo(N, st, source, rule.sourcePacks, adj);
    const q = quadPackingInfo(N, st, clue, rule.cluePacks, adj);
    if (!p || !q || p.need - p.groups.length !== 1 || q.need - q.groups.length !== 2) return null;
    if (!first.wings.every(i => p.outside.includes(i))) return null;
    const union = [...second.shared, ...second.wings];
    if (!union.every(i => q.outside.includes(i)) ||
        !first.shared.every(i => q.outside.includes(i) && !union.includes(i))) return null;
    // The shared group from the first pair leaves at most one mine for the
    // entire second pair. That mine covers both squares at their intersection.
    const conclusions = second.wings.map(cell => ({ cell, val: SAFE }));
    if (second.shared.length === 1) conclusions.push({ cell: second.shared[0], val: MINE });
    conclusions.sort((a, b) => a.cell - b.cell);
    return { first, second, p, q, conclusions };
  }

  function knownMinesArr(st) {
    const a = [];
    for (let i = 0; i < st.length; i++) if (st[i] === MINE) a.push(i);
    return a;
  }

  // connected components of the non-safe graph (unknown or known mine), optionally removing `skip`
  // (skip may be a single cell index, -1, or a Set of cell indices)
  function connComps(st, skip, adj, n) {
    let skipSet = null;
    if (skip instanceof Set) skipSet = skip;
    else if (typeof skip === 'number' && skip >= 0) { skipSet = new Set(); skipSet.add(skip); }
    const comp = new Int16Array(n).fill(-1);
    let cid = 0;
    for (let i = 0; i < n; i++) {
      if ((skipSet && skipSet.has(i)) || st[i] === SAFE || comp[i] >= 0) continue;
      const stack = [i]; comp[i] = cid;
      while (stack.length) {
        const u = stack.pop();
        for (const v of adj[u]) {
          if ((skipSet && skipSet.has(v)) || st[v] === SAFE || comp[v] >= 0) continue;
          comp[v] = cid; stack.push(v);
        }
      }
      cid++;
    }
    return comp;
  }

  // Naive exact-k cardinality encoding (sequential counter) for the SAT oracle's [R] total constraint.
  // Adds auxiliary variables after s.nVars and clauses for at-most-k over `lits`.
  function encodeAtMost(s, lits, k) {
    const m = lits.length;
    if (k < 0) return false;
    if (k >= m) return true;
    if (k === 0) { for (const l of lits) s.addClause([-l]); return true; }
    const base = s.nVars;
    const idx = (i, j) => base + i * k + j; // s[i][j], i=0..m-2, j=1..k
    s.nVars = base + (m - 1) * k;
    for (let i = 0; i <= m - 2; i++) {
      s.addClause([-lits[i], idx(i, 1)]);
      if (i >= 1) {
        for (let j = 2; j <= k; j++) s.addClause([-lits[i], -idx(i - 1, j - 1), idx(i, j)]);
        for (let j = 1; j <= k; j++) s.addClause([-idx(i - 1, j), idx(i, j)]);
      }
    }
    for (let i = 1; i <= m - 1; i++) s.addClause([-lits[i], -idx(i - 1, k)]);
    return true;
  }

  // Find a small subset S of `U` (size 2..3) whose removal separates two known mines.
  // Returns { S, pair } or null.
  function findCorridor(st, U, mines, adj, n) {
    const k = U.length;
    if (k < 2 || mines.length < 2) return null;
    const check = (S) => {
      const comp = connComps(st, new Set(S), adj, n);
      let a = mines[0], b = null;
      for (let i = 1; i < mines.length; i++) if (comp[mines[i]] !== comp[a]) { b = mines[i]; break; }
      return b == null ? null : { S, pair: [a, b] };
    };
    for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) {
      const r = check([U[i], U[j]]);
      if (r) return r;
    }
    if (k >= 3) {
      for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) for (let l = j + 1; l < k; l++) {
        const r = check([U[i], U[j], U[l]]);
        if (r) return r;
      }
    }
    return null;
  }

  function pathSplitCase(st, clue, x, adj) {
    const { m, U } = clueInfo(st, clue, adj);
    const need = clue.value - m;
    if (!U.includes(x) || need < 1 || need >= U.length) return null;
    return { ...clue, m, need, outside: U.filter(v => v !== x) };
  }

  function pathQuotaInfo(st, outer, source, adj) {
    const { m, U: group } = clueInfo(st, source, adj);
    const exact = source.value - m;
    if (exact < 1 || exact >= group.length || exact >= outer.need ||
        group.some(v => !outer.outside.includes(v))) return null;
    const rest = outer.outside.filter(v => !group.includes(v));
    const remaining = outer.need - exact;
    if (remaining > rest.length) return null;
    return { group, exact, rest, remaining };
  }

  function pathQuotaCaps({ group, exact, rest, remaining }) {
    return [{ outside: group, need: exact + 1 }, { outside: rest, need: remaining }];
  }

  // Shortest paths by the number of unknown neighbours of one clue. Entering
  // one of those cells costs 1; other non-safe cells cost 0. Removing cycles
  // never increases the cost, so a finite minimum is at most group.length.
  function cluePathDistances(st, start, group, adj) {
    const charged = new Set(group);
    const dist = new Int8Array(st.length).fill(-1);
    const layers = Array.from({ length: group.length + 1 }, () => []);
    dist[start] = 0;
    layers[0].push(start);
    for (let d = 0; d < layers.length; d++) {
      const layer = layers[d];
      for (let i = 0; i < layer.length; i++) {
        const a = layer[i];
        if (dist[a] !== d) continue;
        for (const b of adj[a]) {
          if (st[b] === SAFE) continue;
          const next = d + Number(charged.has(b));
          if (next >= layers.length || (dist[b] >= 0 && dist[b] <= next)) continue;
          dist[b] = next;
          layers[next].push(b);
        }
      }
    }
    return dist;
  }

  // Reachability with every case kept below its threshold. A simple path with
  // these budgets is a walk counted here; any counted walk can also have its
  // cycles erased, which only reduces the costs. The unknown conclusion cell
  // remains passable and free. A shared cell contributes to all its cases.
  // A null result means the search was incomplete, never that a path is absent.
  function pathSplitReachable(st, a, cases, adj, work, goals) {
    const n = st.length;
    const mask = new Uint8Array(n), stride = [];
    let base = 1;
    for (let i = 0; i < cases.length; i++) {
      stride.push(base);
      base *= cases[i].need;
      for (const v of cases[i].outside) mask[v] |= 1 << i;
    }
    const pending = new Set(goals);
    const reached = new Uint8Array(n);
    const seen = new Set([a]);
    const q = [a]; // state = (mixed-radix visit counts) * n + cell
    for (let head = 0; head < q.length; head++) {
      if (work.left-- <= 0) return null;
      const v = q[head] % n, counts = Math.floor(q[head] / n);
      reached[v] = 1;
      if (pending.delete(v) && pending.size === 0) break;
      for (const nv of adj[v]) {
        if (st[nv] === SAFE) continue;
        let next = counts;
        for (let bits = mask[nv]; bits; bits &= bits - 1) {
          const i = 31 - Math.clz32(bits & -bits), need = cases[i].need;
          if (Math.floor(counts / stride[i]) % need === need - 1) { next = -1; break; }
          next += stride[i];
        }
        if (next < 0) continue;
        const key = next * n + nv;
        if (seen.has(key)) continue;
        seen.add(key);
        q.push(key);
      }
    }
    return reached;
  }

  function reachableCells(reached) {
    const cells = [];
    for (let i = 0; i < reached.length; i++) if (reached[i]) cells.push(i);
    return cells;
  }

  function sameCells(a, b) {
    return Array.isArray(a) && a.length === b.length && b.every((cell, i) => a[i] === cell);
  }

  function diffInfo(st, c1, c2, adj) {
    const i1 = clueInfo(st, c1, adj), i2 = clueInfo(st, c2, adj);
    const r1 = c1.value - i1.m, r2 = c2.value - i2.m;
    const set2 = new Set(i2.U);
    const set1 = new Set(i1.U);
    const S = i1.U.filter(x => set2.has(x));
    const A = i1.U.filter(x => !set2.has(x));
    const B = i2.U.filter(x => !set1.has(x));
    const nA = A.length, nB = B.length, nS = S.length;
    const sMin = Math.max(0, r1 - nA, r2 - nB);
    const sMax = Math.min(nS, r1, r2);
    const feasible = sMin <= sMax;
    const forced = { A: null, B: null, S: null };
    if (feasible) {
      if (nA > 0) {
        if (r1 - sMax === nA) forced.A = MINE;
        else if (r1 - sMin === 0) forced.A = SAFE;
      }
      if (nB > 0) {
        if (r2 - sMax === nB) forced.B = MINE;
        else if (r2 - sMin === 0) forced.B = SAFE;
      }
      if (nS > 0) {
        if (sMin === nS) forced.S = MINE;
        else if (sMax === 0) forced.S = SAFE;
      }
    }
    return { c1, c2, m1: i1.m, m2: i2.m, r1, r2, A, B, S, nA, nB, nS, sMin, sMax, feasible, forced,
      adjacent: adj[c1.cell].includes(c2.cell) };
  }

  function slimDiff(d) {
    return {
      m1: d.m1, m2: d.m2, r1: d.r1, r2: d.r2,
      A: d.A.slice(), B: d.B.slice(), S: d.S.slice(),
      nA: d.nA, nB: d.nB, nS: d.nS, sMin: d.sMin, sMax: d.sMax,
      forced: { A: d.forced.A, B: d.forced.B, S: d.forced.S },
    };
  }

  function diffConclusions(d) {
    const conclusions = [];
    for (const key of ['A', 'B', 'S']) {
      const val = d.forced[key];
      if (val === MINE || val === SAFE) for (const cell of d[key]) conclusions.push({ cell, val });
    }
    return conclusions;
  }

  // Decode legacy saved quad-diff-cover certificates.
  function quadDiffCoverInfo(N, st, c1, c2, cell, tops, adj) {
    if (st[cell] !== UNK || c1.cell === c2.cell) return null;
    const d = diffInfo(st, c1, c2, adj);
    // If T is in B and r2-r1 = |B|-1, then T >= m(A): even filling
    // every other cell of B cannot cover any of A without using T.
    if (!d.feasible || !d.S.length || !d.B.includes(cell) || d.r2 - d.r1 !== d.B.length - 1 ||
        !Array.isArray(tops) || tops.length !== d.r1 + 1 || new Set(tops).size !== tops.length) return null;
    const exclusive = new Set(d.A), source = new Set([...d.A, ...d.S]), hits = new Map();
    const groups = [];
    let targetHits = 0;
    for (const top of tops) {
      const g = quadGroup(st, E.quadBlock(N, top));
      if (!g.length) return null;
      groups.push(g);
      for (const i of g) {
        if (i === cell) { targetHits++; continue; }
        if (!source.has(i) || (hits.has(i) && !exclusive.has(i))) return null;
        hits.set(i, (hits.get(i) || 0) + 1);
      }
    }
    // The clue pays for the first copy of each covered neighbor. All
    // extra copies of A together cost at most maxRepeat * m(A).
    const maxRepeat = Math.max(0, ...[...hits.values()].map(k => k - 1));
    if (targetHits + maxRepeat === 0) return null;
    return { d, groups, hits, targetHits, maxRepeat };
  }

  function overlapUnitInfo(st, source, clue, adj) {
    const from = clueInfo(st, source, adj);
    const { m, U } = clueInfo(st, clue, adj);
    const S = from.U.filter(x => U.includes(x));
    // Even if every source-only unknown is a mine, S still needs this many.
    const need = source.value - from.m - (from.U.length - S.length);
    if (need < 1 || need > S.length || m + need !== clue.value || S.length === U.length) return null;
    return { S, m, need, rest: U.filter(x => !S.includes(x)) };
  }

  // ---------- main proof search ----------
  function proveHint(input) { return searchProof(input, false); }

  // Autoplay has already checked satisfiability and found exactly one forced cell.
  // Thus any direct deduction from these facts must conclude that cell.
  function hasOneStepProof(input) {
    const result = searchProof(input, true);
    if (!result.ok) throw new Error(result.error);
    return result.oneStep;
  }

  function searchProof(input, oneStepOnly) {
    const tStart = Date.now();
    const N = input.N, n = N * N;
    const rows = Array.isArray(input.rows) ? input.rows.slice() : String(input.rows).trim().split(/\r?\n/);
    if (!validRows(N, rows)) return { ok: false, error: '盘面行格式不正确' };
    const facts = parseRows(N, rows);
    const multi = input.multi === true;
    const liar = input.liar === true, specialClues = multi || liar;
    const clues = [];
    let conn = false, quad = false, total = null;
    for (const ev of (input.evidence || [])) {
      if (ev.kind === 'clue') clues.push({ cell: ev.cell, value: ev.value });
      else if (ev.kind === 'conn') conn = true;
      else if (ev.kind === 'quad') quad = true;
      else if (ev.kind === 'total' && Number.isInteger(ev.value)) total = ev.value;
    }
    if (total != null && (total < 0 || total > n)) return { ok: false, error: '[R] 总雷数超出范围' };
    const target = input.target;
    if (!validTarget(target, n)) return { ok: false, error: '目标格无效或越界' };
    if (facts[target.cell] !== UNK) return { ok: false, error: '目标格在盘面事实中已是已知格' };
    const clueError = clueEvidenceError(N, rows, facts, clues, multi, liar);
    if (clueError) return { ok: false, error: clueError };

    const adj = buildAdj(N);
    const clueCtx = { N, clues, adj, multi, liar, total };
    const tryCountProof = () => specialClues ? null : Count.prove({ N, clues, quad, total, adj }, facts, target);
    const tryWeightedProof = limit => multi && !liar ? Weighted.prove(clueCtx, facts, target, limit) : null;
    const tryClueCombination = limit => multi && !liar ? Linear.proveClueCombination(clueCtx, facts, target, limit) : null;
    const tryMineFacts = singleStep => liar ? null : MineRules.prove({ N, clues, adj, quad, multi, total }, facts, target, singleStep);
    const blocks = quad ? E.quadBlocks(N) : [];
    const plainClues = specialClues ? [] : clues;
    const liarOrder = liar ? clues.slice().sort((a, b) =>
      Number(adj[b.cell].includes(target.cell)) - Number(adj[a.cell].includes(target.cell))) : [];
    const liarPairs = liarOrder.flatMap((a, i) => liarOrder.slice(i + 1)
      .filter(b => adj[a.cell].some(cell => adj[b.cell].includes(cell) && facts[cell] === UNK))
      .map(b => [a, b]));
    const nearBlocks = quad ? plainClues.map(c => blocks.filter(block => block.some(i => adj[c.cell].includes(i)))) : [];
    const inClue = new Uint8Array(n);
    for (const c of clues) for (const j of adj[c.cell]) inClue[j] = 1;
    if (oneStepOnly) {
      if (findTotalPartitionStep(facts)) return { ok: true, oneStep: true };
      const st = facts.slice();
      applyOneRule(st, null, false);
      if (st[target.cell] === target.value) return { ok: true, oneStep: true };
      const opposite = facts.slice();
      opposite[target.cell] = 1 - target.value;
      // The assumption isn't a deduction. Only count a conflict that needs no intermediate steps.
      if (applyOneRule(opposite, null, false, true) !== 'none') return { ok: true, oneStep: true };
      const path = !specialClues && conn && target.value === SAFE &&
        findPathRule(facts, target.cell, knownMinesArr(facts), { left: PATH_SPLIT_BUDGET });
      return { ok: true, oneStep: !!path || !!tryWeightedProof(1) || !!tryClueCombination() || !!tryMineFacts(true) ||
        (liar && Weighted.proveParity(clueCtx, facts, target)?.steps.length === 1) ||
        (total != null && target.value === SAFE && tryCountProof()?.steps.length === 1) };
    }

    function findTotalPartitionStep(st) {
      if (total == null || st[target.cell] !== UNK) return null;
      for (const clue of clues) {
        const info = totalPartitionInfo(clueCtx, st, clue);
        if (info?.conclusions.some(c => c.cell === target.cell && c.val === target.value)) {
          return { kind: 'derive', rule: { type: 'total-partition', clue }, conclusions: info.conclusions };
        }
      }
      return null;
    }

    function findLiarPairQuotaStep(st) {
      if (!liar || st[target.cell] !== UNK) return null;
      for (const cap of liarOrder) {
        if (!adj[cap.cell].includes(target.cell)) continue;
        const nearby = c => c.cell !== cap.cell && adj[c.cell].some(i => adj[cap.cell].includes(i) && st[i] === UNK);
        for (const [c1, c2] of liarPairs) {
          if (c1.cell === cap.cell || c2.cell === cap.cell || (!nearby(c1) && !nearby(c2))) continue;
          const rule = { type: 'liar-pair-quota', c1, c2, cap };
          const info = liarPairQuotaInfo(clueCtx, st, rule);
          if (info?.conclusions.some(c => c.cell === target.cell && c.val === target.value)) {
            return { kind: 'derive', rule: { ...rule, cases: info.pair.common }, conclusions: info.conclusions };
          }
        }
      }
      return null;
    }

    const connTheory = conn ? makeConnTheory(N) : null;
    const clueCNF = clues.map(c => E.encodeConstraints(N, [{ kind: 'clue', cell: c.cell, value: c.value, multi, liar }]));
    let satVarCount = n;
    for (const e of clueCNF) if (e.varCount > satVarCount) satVarCount = e.varCount;
    const clueClauses = clueCNF.map(e => e.enc[0]);
    let satCalls = 0;

    // SAT oracle: returns a complete model satisfying state + evidence constraints, or null if UNSAT
    function satModel(st, extra) {
      satCalls++;
      const s = new FastSatSolver();
      s.nVars = satVarCount;
      for (let i = 0; i < n; i++) {
        if (st[i] === MINE) s.addClause([i + 1]);
        else if (st[i] === SAFE) s.addClause([-(i + 1)]);
      }
      if (extra) s.addClause([extra.val === MINE ? extra.cell + 1 : -(extra.cell + 1)]);
      for (const cls of clueClauses) for (const cl of cls) s.addClause(cl.slice());
      for (const block of blocks) s.addClause(block.map(i => i + 1));
      if (total != null) {
        let mfix = 0; const U = [];
        for (let i = 0; i < n; i++) {
          if (st[i] === MINE) mfix++;
          else if (st[i] === UNK) U.push(i + 1);
        }
        const need = total - mfix;
        if (need < 0 || need > U.length) return null;
        if (!encodeAtMost(s, U, need)) return null;
        if (!encodeAtMost(s, U.map(v => -v), U.length - need)) return null;
      }
      if (connTheory) s.theory = connTheory;
      if (!(s.ok && s.solve())) return null;
      const m = new Int8Array(n);
      for (let i = 0; i < n; i++) m[i] = s.val[i + 1] === 1 ? MINE : SAFE;
      return m;
    }

    // apply one inference rule; returns null if applied, 'none' if nothing applies, or a conflict object
    function applyOneRule(st, steps, record, conflictsOnly = false, checkPathConflicts = conflictsOnly) {
      for (const block of blocks) {
        if (block.every(i => st[i] === SAFE)) return { type: 'quad-conflict', top: block[0] };
      }
      if (liar) {
        const domains = new Map();
        const derive = (rule, conclusions) => {
          for (const { cell, val } of conclusions) st[cell] = val;
          if (record) steps.push({ kind: 'derive', conclusions, rule });
          return null;
        };
        for (const clue of liarOrder) {
          const info = numericClueInfo(clueCtx, st, clue);
          if (!info.need.length) return { type: 'liar-clue-conflict', clue };
          domains.set(clue.cell, info);
          if (conflictsOnly) continue;
          const conclusions = fillCountDomain(clueCtx, info.cells, info.need);
          if (conclusions.length) return derive({ type: 'liar-clue-unit', clue }, conclusions);
        }
        for (const [c1, c2] of liarPairs) {
          const pair = liarPairInfo(clueCtx, domains.get(c1.cell), domains.get(c2.cell));
          if (!pair) continue;
          if (!pair.common.length) return { type: 'liar-pair-conflict', c1, c2 };
          if (!conflictsOnly && pair.conclusions.length) return derive({ type: 'liar-pair-unit', c1, c2 }, pair.conclusions);
        }
      }
      if (multi && !liar) for (const clue of clues) {
        const info = weightedInfo(N, st, clue, adj);
        if (!info.possible) return { type: 'weighted-clue-conflict', clue };
        if (conflictsOnly) continue;
        for (const cell of info.unknown) {
          for (const val of [SAFE, MINE]) {
            if (weightedInfo(N, st, clue, adj, { cell, val: 1 - val }).possible) continue;
            st[cell] = val;
            if (record) steps.push({ kind: 'derive', conclusions: [{ cell, val }], rule: { type: 'weighted-clue-unit', clue } });
            return null;
          }
        }
      }
      // 1) clue count conflicts
      for (const c of plainClues) {
        const info = clueInfo(st, c, adj);
        if (info.m > c.value) return { type: 'clue-conflict', clue: { cell: c.cell, value: c.value }, kind: 'too-many', m: info.m, u: info.U.length };
        if (info.m + info.U.length < c.value) return { type: 'clue-conflict', clue: { cell: c.cell, value: c.value }, kind: 'too-few', m: info.m, u: info.U.length };
      }
      const mines = knownMinesArr(st);
      const preferredMine = group => group.find(m => facts[m] !== MINE) ?? group[0];
      const comp0 = conn && mines.length ? connComps(st, -1, adj, n) : null;
      // 2) [C] conflict: known mines in different non-safe components
      if (comp0 && mines.length >= 2) {
        const groups = new Map();
        for (const mc of mines) {
          const id = comp0[mc];
          if (!groups.has(id)) groups.set(id, []);
          groups.get(id).push(mc);
        }
        if (groups.size >= 2) {
          const arr = [...groups.values()];
          return { type: 'conn-conflict', pair: arr.slice(0, 2).map(preferredMine), groups: arr };
        }
      }
      if (!conflictsOnly) for (const block of blocks) {
        const available = block.filter(i => st[i] !== SAFE);
        if (available.length !== 1 || st[available[0]] !== UNK) continue;
        const cell = available[0];
        st[cell] = MINE;
        if (record) steps.push({
          kind: 'derive', conclusions: [{ cell, val: MINE }],
          rule: { type: 'quad-unit', top: block[0] },
        });
        return null;
      }
      // 3) clue units
      if (!conflictsOnly) for (const c of plainClues) {
        const info = clueInfo(st, c, adj);
        if (!info.U.length) continue;
        if (info.m === c.value) {
          const conclusions = info.U.map(cell => ({ cell, val: SAFE }));
          for (const x of conclusions) st[x.cell] = x.val;
          if (record) steps.push({
            kind: 'derive', conclusions,
            rule: { type: 'clue-unit', clue: { cell: c.cell, value: c.value }, mode: 'all-safe', m: info.m, u: info.U.length },
          });
          return null;
        }
        if (info.m + info.U.length === c.value) {
          const conclusions = info.U.map(cell => ({ cell, val: MINE }));
          for (const x of conclusions) st[x.cell] = x.val;
          if (record) steps.push({
            kind: 'derive', conclusions,
            rule: { type: 'clue-unit', clue: { cell: c.cell, value: c.value }, mode: 'all-mine', m: info.m, u: info.U.length },
          });
          return null;
        }
      }
      // Each disjoint [Q] group consumes at least one of the clue's remaining mines.
      let quadDerivation = null;
      for (let j = 0; j < nearBlocks.length; j++) {
        const clue = clues[j];
        const { m, U } = clueInfo(st, clue, adj);
        const need = clue.value - m;
        if (need < 0 || need >= U.length) continue;
        const pack = findQuadPacking(st, U, nearBlocks[j]);
        if (!pack) continue;
        if (pack.tops.length > need) return { type: 'quad-quota-conflict', clue, tops: pack.tops.slice(0, need + 1) };
        if (!conflictsOnly && pack.tops.length === need && pack.outside.length && !quadDerivation) {
          quadDerivation = { ...pack, clue };
        }
      }
      if (quadDerivation) {
        const { outside, clue, tops } = quadDerivation;
        const conclusions = outside.map(cell => ({ cell, val: SAFE }));
        for (const x of conclusions) st[x.cell] = SAFE;
        if (record) steps.push({ kind: 'derive', conclusions, rule: { type: 'quad-quota', clue, tops } });
        return null;
      }
      if (!conflictsOnly) for (let j = 0; j < nearBlocks.length; j++) {
        const source = clues[j];
        const { m } = clueInfo(st, source, adj);
        for (const clue of clues) {
          if (clue === source) continue;
          const d = diffInfo(st, source, clue, adj);
          if (!d.feasible || !d.A.length || !d.S.length || !d.B.length || d.r2 - d.sMax >= d.B.length) continue;
          const count = source.value - m - (d.r2 - d.B.length);
          if (count < 1 || count > d.A.length) continue;
          const pack = findQuadPacking(st, d.A, nearBlocks[j]);
          if (!pack || pack.tops.length < count) continue;
          const tops = pack.tops.slice(0, count);
          const info = quadOverlapInfo(N, st, source, clue, tops, adj);
          if (!info) continue;
          const conclusions = info.rest.map(cell => ({ cell, val: MINE }));
          for (const x of conclusions) st[x.cell] = MINE;
          if (record) steps.push({ kind: 'derive', conclusions, rule: { type: 'quad-overlap-quota', source, clue, tops } });
          return null;
        }
      }
      // 3b) [R] total mine count units / conflicts
      if (total != null) {
        let mt = 0; const Ut = [];
        for (let i = 0; i < n; i++) {
          if (st[i] === MINE) mt++;
          else if (st[i] === UNK) Ut.push(i);
        }
        if (mt > total) return { type: 'total-conflict', total, kind: 'too-many', m: mt, u: Ut.length };
        if (mt + Ut.length < total) return { type: 'total-conflict', total, kind: 'too-few', m: mt, u: Ut.length };
        if (!conflictsOnly && Ut.length) {
          if (mt === total) {
            const conclusions = Ut.map(cell => ({ cell, val: SAFE }));
            for (const x of conclusions) st[x.cell] = x.val;
            if (record) steps.push({
              kind: 'derive', conclusions,
              rule: { type: 'total-unit', total, mode: 'all-safe', m: mt, u: Ut.length },
            });
            return null;
          }
          if (mt + Ut.length === total) {
            const conclusions = Ut.map(cell => ({ cell, val: MINE }));
            for (const x of conclusions) st[x.cell] = x.val;
            if (record) steps.push({
              kind: 'derive', conclusions,
              rule: { type: 'total-unit', total, mode: 'all-mine', m: mt, u: Ut.length },
            });
            return null;
          }
        }
      }
      if (!specialClues && checkPathConflicts && conn && mines.length >= 2) {
        const cf = findCluePathConflict(st, mines, preferredMine(mines));
        if (cf) return cf;
      }
      // A shared group can exhaust a clue before any of its cells are assigned.
      if (!conflictsOnly) for (const source of plainClues) for (const clue of plainClues) {
        if (source.cell === clue.cell) continue;
        const info = overlapUnitInfo(st, source, clue, adj);
        if (!info) continue;
        const { S, m, need, rest } = info;
        const conclusions = rest.map(cell => ({ cell, val: SAFE }));
        for (const c of conclusions) st[c.cell] = c.val;
        if (record) steps.push({
          kind: 'derive', conclusions,
          rule: { type: 'clue-overlap-unit', source: { ...source }, clue: { ...clue }, S, m, need },
        });
        return null;
      }
      // 4) [C] cut vertices, including a cut between a clue-forced mine group
      // and a known mine. Prefer ordinary cuts that feed the evidence clues,
      // then the group argument, before adding cuts elsewhere on the board.
      if (!conflictsOnly && comp0) {
        const anchor = preferredMine(mines);
        const groups = plainClues.map(clue => {
          const { m, U } = clueInfo(st, clue, adj);
          return { clue, m, U, need: clue.value - m };
        }).filter(g => g.need > 0 && g.need < g.U.length);
        const deriveMine = (rule) => {
          st[rule.cell] = MINE;
          if (record) steps.push({ kind: 'derive', conclusions: [{ cell: rule.cell, val: MINE }], rule });
          return null;
        };
        let groupCut = null, deferredCut = null;
        for (let x = 0; x < n && (mines.length >= 2 || groups.length); x++) {
          if (st[x] !== UNK) continue;
          const comp = connComps(st, x, adj, n);
          const a = mines[0], b = mines.find(m => comp[m] !== comp[a]);
          if (b != null) {
            const cut = { type: 'conn-cut', cell: x, pair: [a, b] };
            if (inClue[x]) return deriveMine(cut);
            if (!deferredCut) deferredCut = cut;
            continue;
          }
          if (groupCut) continue;
          for (const { clue, m, U, need } of groups) {
            const S = U.includes(x) ? [x] : [];
            for (const y of U) {
              if (y !== x && comp0[y] === comp0[anchor] && comp[y] !== comp[anchor]) S.push(y);
            }
            // Outside S there isn't room for all the remaining mines.
            const size = U.length - need + 1;
            if (S.length < size) continue;
            groupCut = { type: 'clue-cut', clue: { ...clue }, cell: x, S: S.slice(0, size), anchor, m, u: U.length };
            break;
          }
        }
        if (groupCut || deferredCut) return deriveMine(groupCut || deferredCut);
      }
      // 4b) [C] bottleneck (multi-cell corridor) + clue bound
      // If a set S of the clue's unknown neighbours separates two known mines, then at
      // least one cell of S must be a mine (otherwise those mines are disconnected).
      if (conn && mines.length >= 2) {
        for (const c of plainClues) {
          const info = clueInfo(st, c, adj);
          if (info.U.length < 2) continue;
          if (info.m + 1 > c.value) {
            const cr = findCorridor(st, info.U, mines, adj, n);
            if (cr) return { type: 'corridor-conflict', clue: { cell: c.cell, value: c.value }, S: cr.S, pair: cr.pair, m: info.m, u: info.U.length };
            continue;
          }
          if (!conflictsOnly && info.m + 1 === c.value && info.U.length > 2) {
            const cr = findCorridor(st, info.U, mines, adj, n);
            if (cr) {
              const Sset = new Set(cr.S);
              const conclusions = info.U.filter(x => !Sset.has(x)).map(cell => ({ cell, val: SAFE }));
              if (conclusions.length) {
                for (const x of conclusions) st[x.cell] = x.val;
                if (record) steps.push({
                  kind: 'derive', conclusions,
                  rule: { type: 'corridor-unit', clue: { cell: c.cell, value: c.value }, S: cr.S, pair: cr.pair, m: info.m, u: info.U.length },
                });
                return null;
              }
            }
          }
        }
      }
      // 5) two-clue difference bounds
      for (let i = 0; i < plainClues.length; i++) for (let j = i + 1; j < plainClues.length; j++) {
        const d = diffInfo(st, clues[i], clues[j], adj);
        if (!d.feasible) {
          return { type: 'clue-diff-conflict', c1: { cell: clues[i].cell, value: clues[i].value }, c2: { cell: clues[j].cell, value: clues[j].value }, info: slimDiff(d) };
        }
        if (conflictsOnly) continue;
        const conclusions = diffConclusions(d);
        if (conclusions.length) {
          for (const x of conclusions) st[x.cell] = x.val;
          if (record) steps.push({
            kind: 'derive', conclusions,
            rule: { type: 'clue-diff', c1: { cell: clues[i].cell, value: clues[i].value }, c2: { cell: clues[j].cell, value: clues[j].value }, info: slimDiff(d) },
          });
          return null;
        }
      }
      return 'none';
    }

    function applyRulesToFixpoint(st, steps, record) {
      for (let guard = 0; guard < 10000; guard++) {
        // Scoring probes omit the extra path search; actual refutations check it.
        const r = applyOneRule(st, steps, record, false, record);
        if (r === 'none') return null;
        if (r && r.type) return r;
      }
      return null;
    }

    function pathMineRepresentatives(st, mines, charged) {
      // Known mines joined by a path of zero cost are interchangeable.
      const comp = connComps(st, charged, adj, n);
      const reps = [], seen = new Set();
      for (const m of mines) if (!seen.has(comp[m])) { seen.add(comp[m]); reps.push(m); }
      return reps;
    }

    function findCluePathConflict(st, mines, anchor) {
      const ordered = anchor === mines[0] ? mines : [anchor, ...mines.filter(m => m !== anchor)];
      for (const clue of clues) {
        const { m, U } = clueInfo(st, clue, adj);
        const remaining = clue.value - m;
        if (remaining < 1 || remaining >= U.length) continue;
        const reps = pathMineRepresentatives(st, ordered, new Set(U));
        for (let i = 0; i < reps.length - 1; i++) {
          const a = reps[i];
          const dist = cluePathDistances(st, a, U, adj);
          const b = reps.slice(i + 1).find(v => dist[v] > remaining);
          if (b != null) return { type: 'path-clue-conflict', clue, pair: [a, b], group: U, m, min: dist[b] };
        }
      }
      return null;
    }

    function findPathWitness(st, mines, caps, work) {
      const reps = pathMineRepresentatives(st, mines, new Set(caps.flatMap(c => c.outside)));
      for (let i = 0; i < reps.length - 1; i++) {
        const a = reps[i], others = reps.slice(i + 1);
        const reached = pathSplitReachable(st, a, caps, adj, work, others);
        if (!reached) return null;
        const b = others.find(v => !reached[v]);
        if (b != null) return { pair: [a, b], reachable: reachableCells(reached) };
      }
      return null;
    }

    function findPathQuota(st, x, mines, work) {
      if (st[x] !== UNK || mines.length < 2 || work.left <= 0) return null;
      for (const clue of clues) {
        const outer = pathSplitCase(st, clue, x, adj);
        if (!outer || outer.need < 2) continue;
        for (const source of clues) {
          if (work.left <= 0) return null;
          if (source.cell === clue.cell) continue;
          const info = pathQuotaInfo(st, outer, source, adj);
          if (!info) continue;
          const witness = findPathWitness(st, mines, pathQuotaCaps(info), work);
          if (witness) return { type: 'path-quota', clue, source, m: outer.m, ...info, ...witness };
        }
      }
      return null;
    }

    // Discover a "path case split" (classification over all [C] mine-paths between two
    // known mines): every path must pass enough cells of U\\{x} for at least one clue,
    // so in every case clue c's remaining mines are used up outside x => x is safe.
    function findPathSplit(st, x, mines, work) {
      if (st[x] !== UNK || mines.length < 2 || work.left <= 0) return null;
      const cands = clues.map(c => pathSplitCase(st, c, x, adj)).filter(Boolean).sort((a, b) => a.cell - b.cell);
      // Try shorter explanations first, but let any adjacent clues participate.
      const choose = (start, left, cases) => {
        if (work.left <= 0) return null;
        if (!left) {
          const witness = findPathWitness(st, mines, cases, work);
          return witness && { type: 'path-split', clues: cases.slice(), ...witness };
        }
        for (let i = start; i + left <= cands.length && work.left > 0; i++) {
          cases.push(cands[i]);
          const found = choose(i + 1, left - 1, cases);
          cases.pop();
          if (found) return found;
        }
        return null;
      };
      for (let size = 1; size <= cands.length && work.left > 0; size++) {
        const found = choose(0, size, []);
        if (found) return found;
      }
      return null;
    }

    function findPathRule(st, x, mines, work) {
      return findPathQuota(st, x, mines, work) || findPathSplit(st, x, mines, work);
    }

    function tryDirectProof(overlap = false) {
      const st = facts.slice();
      const steps = [];
      const pathWork = { left: PATH_SPLIT_BUDGET };
      const pathCells = target.value === SAFE ? [target.cell, ...candCells.filter(x => x !== target.cell)] : candCells;
      for (let guard = 0; guard < 200; guard++) {
        if (st[target.cell] === target.value) return { assume: null, direct: true, steps };
        const partition = findTotalPartitionStep(st);
        if (partition) return { assume: null, direct: true, steps: [...steps, partition] };
        const r = applyOneRule(st, steps, true);
        if (r && r.type) return null;
        if (st[target.cell] === target.value) return { assume: null, direct: true, steps };
        // A path using just the board facts is shorter than starting with an unrelated deduction.
        if (!specialClues && guard === 0 && r !== 'none' && conn && target.value === SAFE) {
          const rule = findPathQuota(facts, target.cell, knownMinesArr(facts), pathWork);
          if (rule) return { assume: null, direct: true, steps: [{ kind: 'derive', conclusions: [{ cell: target.cell, val: SAFE }], rule }] };
        }
        if (r === 'none') {
          const quota = findLiarPairQuotaStep(st);
          if (quota) return { assume: null, direct: true, steps: [...steps, quota] };
          if (overlap) {
            const derived = findLiarCountChain(clueCtx, st, liarOrder, target);
            if (derived) return { assume: null, direct: true, steps: [...steps, derived] };
          }
          if (specialClues || !conn || !clues.length || pathWork.left <= 0 || st[target.cell] !== UNK) return null;
          const mines = knownMinesArr(st);
          let advanced = false;
          for (const x of pathCells) {
            const rule = findPathRule(st, x, mines, pathWork);
            if (!rule) continue;
            st[x] = SAFE;
            steps.push({ kind: 'derive', conclusions: [{ cell: x, val: SAFE }], rule });
            advanced = true;
            break;
          }
          if (!advanced) return null;
        }
      }
      return null;
    }

    function countUnknown(st) { let k = 0; for (let i = 0; i < n; i++) if (st[i] === UNK) k++; return k; }

    // ---- minimal refutation search (DPLL-style case split, cost = proof cards) ----
    // Every state below is already UNSAT (the root assumption makes it so), so branching on
    // a cell is just a case split: prove the opposite branch as a lemma, then continue in
    // the main branch; minimise the total number of cards. Build a greedy proof first,
    // then try to shorten it within the remaining search budget.
    const stats = { nodes: 0, lemmas: 0 };
    const TIME_BUDGET_MS = 350;
    const deadline = tStart + TIME_BUDGET_MS;
    let work = 0, timedOut = false;
    const WORK_LIMIT = 600000;
    const memo = new Map();

    let candCells = [];
    // With just clues and [Q], all other unknowns can be mines without weakening
    // any constraint. Only split outside clue neighborhoods when another rule
    // can force those cells to be safe.
    for (let i = 0; i < n; i++) if (inClue[i] || ((quad || specialClues) && (conn || total != null))) candCells.push(i);
    if (!candCells.length) for (let i = 0; i < n; i++) candCells.push(i);

    function stateKey(st) {
      let s = '';
      for (let i = 0; i < n; i++) s += st[i] === UNK ? '.' : (st[i] === MINE ? '1' : '0');
      return s;
    }

    // Explore alternate rule orders under just the opposite target. Greedy
    // propagation may fill unrelated cells or prove each forced square
    // separately before seeing that they already overfill a clue.
    function* localQuadSteps(st) {
      for (let i = 0; i < plainClues.length; i++) for (let j = i + 1; j < plainClues.length; j++) {
        const c1 = plainClues[i], c2 = plainClues[j];
        if (!adj[c1.cell].some(c => st[c] === UNK && adj[c2.cell].includes(c))) continue;
        const d = diffInfo(st, c1, c2, adj);
        if (!d.feasible) continue;
        const conclusions = diffConclusions(d);
        if (conclusions.length) yield { kind: 'derive', conclusions, rule: { type: 'clue-diff', c1, c2, info: slimDiff(d) } };
      }
      for (const clue of plainClues) {
        const { m, U } = clueInfo(st, clue, adj);
        if (!U.length || (m !== clue.value && m + U.length !== clue.value)) continue;
        const val = m === clue.value ? SAFE : MINE;
        yield { kind: 'derive', conclusions: U.map(cell => ({ cell, val })),
          rule: { type: 'clue-unit', clue, mode: val === SAFE ? 'all-safe' : 'all-mine', m, u: U.length } };
      }
      for (const block of blocks) {
        const group = quadGroup(st, block);
        if (group.length === 1) yield { kind: 'derive', conclusions: [{ cell: group[0], val: MINE }],
          rule: { type: 'quad-unit', top: block[0] } };
      }
    }

    function tryShortQuadRefutation(assume, st, maxSteps) {
      const queue = [{ st, steps: [] }];
      const seen = new Set([stateKey(st)]);
      const stateLimit = 96;
      for (let i = 0; i < queue.length; i++) {
        const cur = queue[i];
        const conflict = applyOneRule(cur.st, null, false, true, false);
        if (conflict !== 'none') return { assume, steps: cur.steps, conflict };
        if (cur.steps.length + 1 >= maxSteps || queue.length >= stateLimit) continue;
        for (const step of localQuadSteps(cur.st)) {
          const next = cur.st.slice();
          for (const { cell, val } of step.conclusions) next[cell] = val;
          const key = stateKey(next);
          if (seen.has(key)) continue;
          seen.add(key);
          queue.push({ st: next, steps: cur.steps.concat(step) });
          if (queue.length >= stateLimit) break;
        }
      }
      return null;
    }

    // Look-ahead score for a candidate split (cell = val): assumes the opposite branch is
    // refuted as a lemma, so estimate subproof cost by how far the rules get on it.
    function splitEstimate(st, cell, val) {
      const a = st.slice(); a[cell] = 1 - val;
      const sa = [];
      const cfa = applyRulesToFixpoint(a, sa, false);
      const estSub = 1 + sa.length + (cfa ? 1 : 8);
      const b = st.slice(); b[cell] = val;
      const sb = [];
      const cfb = applyRulesToFixpoint(b, sb, false);
      const estMain = sb.length + (cfb ? 1 : 5);
      let sc = 0;
      for (const c of plainClues) {
        for (const j of adj[c.cell]) if (j === cell) {
          let m = 0, u = 0;
          for (const q of adj[c.cell]) { const v = q === cell ? val : st[q]; if (v === MINE) m++; else if (v === UNK) u++; }
          if (m > c.value || m + u < c.value) sc += 20;
          else if (u === 0 || m === c.value || m + u === c.value) sc += 3;
          break;
        }
      }
      return 1 + estSub + estMain - sc;
    }

    function orderedCands(st) {
      const out = [];
      for (const cell of candCells) {
        if (st[cell] !== UNK) continue;
        out.push({ cell, val: SAFE, score: splitEstimate(st, cell, SAFE) });
        out.push({ cell, val: MINE, score: splitEstimate(st, cell, MINE) });
      }
      out.sort((a, b) => a.score - b.score || a.cell - b.cell);
      return out;
    }

    function overBudget() {
      if (timedOut) return true;
      if ((work++ & 63) === 0 && (Date.now() > deadline || work > WORK_LIMIT)) { timedOut = true; }
      return timedOut;
    }

    let rngState = 20261218;
    function rnd01() {
      rngState = (Math.imul(rngState, 1103515245) + 12345) & 0x7fffffff;
      return rngState / 0x7fffffff;
    }

    // Greedy refutation: pick a high-scoring split, then recurse until proved or out of time.
    // With `noisy` the candidate choice is randomised (multi-start search keeps the best).
    function greedyRefute(st0, cell, val, noisy, end) {
      if (Date.now() >= end) return null;
      const st = st0.slice();
      if (st[cell] !== UNK) {
        if (st[cell] !== val) return { cost: 2, steps: [], conflict: { type: 'assume-conflict', cell, val, actual: st[cell] } };
        return { cost: 1, steps: [], conflict: null };
      }
      st[cell] = val;
      const steps = [];
      const cf = applyRulesToFixpoint(st, steps, true);
      if (cf) return { cost: 1 + steps.length + 1, steps, conflict: cf };
      const cont = greedyStall(st, noisy, end);
      return cont && { cost: 1 + steps.length + cont.cost, steps: steps.concat(cont.steps), conflict: cont.conflict };
    }

    function greedyStall(st, noisy, end) {
      if (Date.now() >= end) return null;
      const cands = orderedCands(st);
      if (noisy) {
        // pick randomly among the top few candidates (weighted toward better scores)
        cands.sort((a, b) => (a.score + (rnd01() - 0.5) * 4) - (b.score + (rnd01() - 0.5) * 4));
      }
      let chosen = null, chosenSub = null;
      for (const { cell, val } of cands) {
        if (Date.now() >= end) return null;
        const sub = greedyRefute(st, cell, 1 - val, noisy, end);
        if (sub && sub.conflict) { chosen = { cell, val }; chosenSub = sub; break; }
      }
      if (!chosen) return null;
      const { cell, val } = chosen, sub = chosenSub;
      const tmp = st.slice(); tmp[cell] = val;
      const stepsC = [];
      const cfC = applyRulesToFixpoint(tmp, stepsC, true);
      const lemmaStep = { kind: 'lemma', cell, val, source: 'split', subproof: { assume: { cell, val: 1 - val }, steps: sub.steps, conflict: sub.conflict } };
      if (cfC) {
        return { cost: 1 + sub.cost + stepsC.length + 1, steps: [lemmaStep].concat(stepsC), conflict: cfC };
      }
      const cont = greedyStall(tmp, noisy, end);
      return cont && { cost: 1 + sub.cost + stepsC.length + cont.cost, steps: [lemmaStep].concat(stepsC, cont.steps), conflict: cont.conflict };
    }

    // Return an exact/optimised segment {cost, steps, conflict} within cap, or null.
    function refuteAssume(st0, cell, val, cap) {
      if (cap < 2 || overBudget()) return null;
      const st = st0.slice();
      if (st[cell] !== UNK) {
        if (st[cell] !== val) {
          return { cost: 2, steps: [], conflict: { type: 'assume-conflict', cell, val, actual: st[cell] } };
        }
        return { cost: 1, steps: [], conflict: null };
      }
      st[cell] = val;
      const steps = [];
      const cf = applyRulesToFixpoint(st, steps, true);
      if (cf) {
        const cost = 1 + steps.length + 1;
        return cost <= cap ? { cost, steps, conflict: cf } : null;
      }
      const rem = cap - 1 - steps.length;
      const cont = solveStall(st, rem);
      if (!cont) return null;
      return { cost: 1 + steps.length + cont.cost, steps: steps.concat(cont.steps), conflict: cont.conflict };
    }

    function solveStall(st, cap) {
      if (cap < 4 || overBudget()) return null;
      const key = stateKey(st);
      const m = memo.get(key);
      if (m) {
        if (m.res && m.res.cost <= cap) return m.res;
        if (m.failCap >= cap) return null;
      }
      const cands = orderedCands(st);
      let best = null;
      for (const { cell, val } of cands) {
        if (overBudget()) break;
        const budget = best ? best.cost - 1 : cap;
        if (budget < 4) break;
        const sub = refuteAssume(st, cell, 1 - val, budget - 2);
        if (!sub || sub.conflict == null) continue;
        const rem = budget - 1 - sub.cost;
        if (rem < 1) continue;
        const tmp = st.slice(); tmp[cell] = val;
        const stepsC = [];
        const cfC = applyRulesToFixpoint(tmp, stepsC, true);
        let segSteps, segConflict, contCost;
        if (cfC) {
          segSteps = stepsC; segConflict = cfC; contCost = stepsC.length + 1;
        } else {
          if (stepsC.length >= rem) continue;
          const cont = solveStall(tmp, rem - stepsC.length);
          if (!cont) continue;
          segSteps = stepsC.concat(cont.steps); segConflict = cont.conflict;
          contCost = stepsC.length + cont.cost;
        }
        const total = 1 + sub.cost + contCost;
        if (total <= budget) {
          const lemmaStep = {
            kind: 'lemma', cell, val, source: 'split',
            subproof: { assume: { cell, val: 1 - val }, steps: sub.steps, conflict: sub.conflict },
          };
          best = { cost: total, steps: [lemmaStep].concat(segSteps), conflict: segConflict };
        }
      }
      if (best) { memo.set(key, { res: best }); return best; }
      if (timedOut) return null;
      memo.set(key, { failCap: Math.max((m && m.failCap) || 0, cap) });
      return null;
    }

    function proveNode(state0, assumeLiteral) {
      stats.nodes++;
      // [Q] can bring many cells into the case search. Stop expanding the
      // initial tree if the local deductions haven't kept it small.
      let best = greedyRefute(state0, assumeLiteral.cell, assumeLiteral.val, false, quad ? Date.now() + 1200 : Infinity);
      if (!best || !best.conflict) return null;
      let node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: best.steps, conflict: best.conflict };
      if (!best.steps.some(step => step.kind === 'lemma')) return node;
      // 2) multi-start randomised greedy within a time slice: shrink the proof
      const multiEnd = Date.now() + Math.floor(TIME_BUDGET_MS * 0.55);
      for (let trial = 0; trial < 400 && Date.now() < multiEnd; trial++) {
        rngState = (rngState * 1103515245 + 12345 + trial * 7919) & 0x7fffffff;
        try {
          const cand = greedyRefute(state0, assumeLiteral.cell, assumeLiteral.val, true, quad ? multiEnd : Infinity);
          if (cand && cand.conflict && cand.cost < best.cost) best = cand;
        } catch (e) { /* ignore bad trial */ }
      }
      node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: best.steps, conflict: best.conflict };
      // 3) exact search under the best bound with remaining time
      timedOut = false; work = 0;
      const improved = refuteAssume(state0, assumeLiteral.cell, assumeLiteral.val, best.cost - 1);
      if (improved && improved.conflict && improved.cost < best.cost) {
        node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: improved.steps, conflict: improved.conflict };
      }
      return node;
    }

    // The opposite value must be impossible, and the claimed value must have
    // a model. Otherwise inconsistent input could "prove" either value.
    const rootAssume = { cell: target.cell, val: 1 - target.value };
    const pre = facts.slice(); pre[target.cell] = rootAssume.val;
    if (satModel(pre, null)) return { ok: false, error: '证据无法推出该结论：存在反例盘面' };
    if (!satModel(facts, { cell: target.cell, val: target.value })) return { ok: false, error: '盘面事实与提示证据互相矛盾' };

    // Keep direct proofs on ties. Try a short [Q] refutation before expanding
    // a case tree, and show it in preference to a longer direct proof.
    let directRoot;
    if (liar) {
      directRoot = tryDirectProof();
      if (!directRoot || directRoot.steps.length > 2) directRoot = Weighted.proveParity(clueCtx, facts, target) || directRoot;
      if (!directRoot) directRoot = tryDirectProof(true);
    } else if (multi) {
      directRoot = tryWeightedProof();
      if (!directRoot || directRoot.steps.length > 2) {
        directRoot = Linear.proveWeightedQuota({ N, clues, adj, multi }, facts, target) || directRoot;
      }
      // Prefer short region transfers to a larger combined equation.
      if (!directRoot || directRoot.steps.length > 2) directRoot = tryClueCombination(2) || directRoot;
      if (!directRoot || directRoot.steps.length > 2) {
        directRoot = Weighted.proveParity({ N, clues, adj }, facts, target) || directRoot;
      }
      if (!directRoot || directRoot.steps.length > 1) {
        const simple = tryDirectProof();
        if (simple && (!directRoot || simple.steps.length < directRoot.steps.length)) directRoot = simple;
      }
    } else if (quad) directRoot = tryCountProof() || tryDirectProof();
    else {
      directRoot = tryDirectProof();
      if (!directRoot || (total != null && directRoot.steps.length > 1)) {
        const counted = tryCountProof();
        if (counted && (!directRoot || counted.steps.length < directRoot.steps.length)) directRoot = counted;
      }
    }
    const oneMineFact = (!directRoot || directRoot.steps.length > 1) && tryMineFacts(true);
    const countedSteps = directRoot?.steps.length > 1 && directRoot.steps.some(s => s.kind === 'bound');
    if (oneMineFact) directRoot = oneMineFact;
    else if (!directRoot || directRoot.steps.length > 2 || countedSteps) {
      const mineFacts = tryMineFacts();
      // The final case split restates earlier facts. Allow that extra card
      // when it replaces a chain of arithmetic bounds.
      const allowed = directRoot ? directRoot.steps.length + Number(countedSteps) : Infinity;
      if (mineFacts && mineFacts.steps.length <= allowed) directRoot = mineFacts;
      else if (!liar && (!directRoot || directRoot.steps.length > 2)) {
        directRoot = Linear.prove({ N, clues, adj, quad, multi, total }, facts, target) || directRoot;
      }
    }
    const maxShortSteps = !directRoot ? 3 : directRoot.steps.length > 3 ? Math.min(3, directRoot.steps.length - 2) : 0;
    const shortRoot = quad && !specialClues && maxShortSteps > 0 && tryShortQuadRefutation(rootAssume, pre, maxShortSteps);
    let root = shortRoot || directRoot;
    if (root) stats.nodes = 1;
    else {
      root = proveNode(facts, rootAssume);
      let work2 = 0;
      (function countLem(nd, depth) {
        work2++;
        if (depth > 400 || work2 > 20000) return;
        for (const st of nd.steps) if (st.kind === 'lemma') { stats.lemmas++; countLem(st.subproof, depth + 1); }
      })(root || { steps: [] }, 0);
    }
    if (!root) return { ok: false, error: '证明搜索超出限制（局面过大或规则不足）' };
    const proof = {
      version: 1, ...(root.direct ? { mode: 'direct' } : {}), N,
      rows: rows.map(r => String(r)),
      facts: Array.from(facts),
      clues: clues.map(c => ({ cell: c.cell, value: c.value })),
      conn,
      quad,
      multi,
      ...(liar ? { liar } : {}),
      total: total == null ? null : total,
      target: { cell: target.cell, value: target.value },
      root,
      stats: { nodes: stats.nodes, lemmas: stats.lemmas, satCalls, ms: Date.now() - tStart },
    };
    const v = verifyProof(proof);
    proof.verified = v.ok;
    proof.verifyErrors = v.errors;
    if (!v.ok) return { ok: false, error: '内部形式化校验失败：' + v.errors.slice(0, 3).join('；'), proof };
    return { ok: true, proof };
  }

  // ---------- proof verifier ----------
  function verifyProof(proof) {
    const errors = [];
    try {
      if (!proof || !proof.root) return { ok: false, errors: ['证明为空'] };
      const N = proof.N, n = N * N;
      if (!validRows(N, proof.rows)) return { ok: false, errors: ['证明的盘面行格式不正确'] };
      const facts = parseRows(N, proof.rows);
      if (!sameCells(proof.facts, facts)) return { ok: false, errors: ['证明事实与图示盘面不符'] };
      if (!validTarget(proof.target, n) || facts[proof.target.cell] !== UNK) return { ok: false, errors: ['目标格不是盘面中的未知格'] };
      const clues = (proof.clues || []).map(c => ({ cell: c.cell, value: c.value }));
      const conn = proof.conn === true;
      const quad = proof.quad === true;
      const multi = proof.multi === true;
      const liar = proof.liar === true;
      const total = (proof.total == null) ? null : proof.total;
      if (total != null && (!Number.isInteger(total) || total < 0 || total > n)) return { ok: false, errors: ['证明的总雷数无效'] };
      const clueError = clueEvidenceError(N, proof.rows, facts, clues, multi, liar);
      if (clueError) return { ok: false, errors: [clueError] };
      const adj = buildAdj(N);
      const ctx = { N, n, clues, conn, quad, multi, liar, total, adj, facts, target: proof.target };
      const st = facts.slice();
      if (proof.mode === 'direct' || (proof.root && proof.root.direct)) {
        if (proof.root.assume) errors.push('直接证明不应有根反设');
        const err = verifyDirectNode(ctx, proof.root, st, '根');
        if (err) errors.push(err);
      } else {
        const want = { cell: proof.target.cell, val: 1 - proof.target.value };
        if (!proof.root.assume || proof.root.assume.cell !== want.cell || proof.root.assume.val !== want.val) {
          errors.push('根反设与目标结论不互补');
        }
        const err = verifyNode(ctx, proof.root, st, '根');
        if (err) errors.push(err);
      }
    } catch (e) {
      errors.push('校验异常：' + ((e && e.message) || e));
    }
    return { ok: errors.length === 0, errors };
  }

  function verifySteps(ctx, steps, st, path) {
    if (!Array.isArray(steps)) return path + ': 缺少步骤列表';
    const bounds = new Map();
    const weighted = new Map();
    const parity = new Map();
    const linear = new Map();
    const mineFacts = new Map();
    for (let k = 0; k < steps.length; k++) {
      const step = steps[k];
      const where = path + '·步骤' + (k + 1);
      if (step.kind === 'mine-fact') {
        if (ctx.liar || !MineRules.inspect(step, ctx, st, mineFacts)) return where + ': 候选雷组、蕴含关系或引用不成立';
        if (step.conclusions !== undefined) {
          if (!sameCountConclusions(MineRules.fill(step.fact), step.conclusions)) return where + ': 候选雷组不足以确定这些格';
          for (const x of step.conclusions) st[x.cell] = x.val;
        }
        mineFacts.set(step.id, step.fact);
      } else if (step.kind === 'linear-bound') {
        if (ctx.liar || !Linear.inspect(step, ctx, st, linear)) return where + ': 不等式系数、界限或引用不成立';
        if (step.conclusions !== undefined) {
          if (!sameCountConclusions(Linear.fill(step.bound), step.conclusions)) return where + ': 不等式不足以确定这些格';
          for (const x of step.conclusions) st[x.cell] = x.val;
        }
        linear.set(step.id, step.bound);
      } else if (step.kind === 'weighted-count') {
        if (!ctx.multi || ctx.liar || !Weighted.inspect(step, ctx, st, weighted)) return where + ': [M] 格组的加权等式或引用不成立';
        if (step.conclusions !== undefined) {
          if (!sameCountConclusions(Weighted.fill(ctx, step.count), step.conclusions)) return where + ': 加权等式不足以确定这些格';
          for (const x of step.conclusions) st[x.cell] = x.val;
        }
        weighted.set(step.id, step.count);
      } else if (step.kind === 'weighted-overlap') {
        const info = ctx.multi && !ctx.liar && Weighted.inspectOverlap(step, ctx, st);
        if (!info || !sameCountConclusions(info.conclusions, step.conclusions)) return where + ': [M] 两条线索的重叠区域无法推出这些格';
        for (const x of step.conclusions) st[x.cell] = x.val;
      } else if (step.kind === 'weighted-parity') {
        const info = (ctx.multi || ctx.liar) && Weighted.inspectParity(step, ctx, st, parity);
        if (!info || (step.conclusions !== undefined && !sameCountConclusions(info.conclusions, step.conclusions))) {
          return where + ': 奇偶关系或引用不成立';
        }
        parity.set(step.id, step.parity);
        for (const x of step.conclusions || []) st[x.cell] = x.val;
      } else if (step.kind === 'bound') {
        if (ctx.multi || ctx.liar) return where + ': 非精确线索或加权线索不可用普通雷数界限';
        if (!Count.verify(step, ctx, st, bounds)) return where + ': 格组雷数界限或引用不成立';
        bounds.set(step.id, step.bound);
        if (step.conclusions !== undefined) {
          const from = { kind: 'bound', id: step.id };
          if (!sameCountConclusions(Count.fill(from, ctx, st, bounds), step.conclusions)) {
            return where + ': 雷数界限不足以确定这些格，或结论格不符';
          }
          for (const x of step.conclusions) st[x.cell] = x.val;
        }
      } else if (step.kind === 'derive') {
        const err = verifyDerive(ctx, step, st, bounds);
        if (err) return where + ': ' + err;
        for (const c of step.conclusions) {
          if (c.cell < 0 || c.cell >= ctx.n || (c.val !== 0 && c.val !== 1)) return where + ': 结论无效';
          if (st[c.cell] !== UNK) return where + ': 结论格 ' + cellName(ctx.N, c.cell) + ' 已被赋值';
        }
        for (const c of step.conclusions) st[c.cell] = c.val;
      } else if (step.kind === 'lemma') {
        if (!step.subproof) return where + ': 引理缺少子证明';
        const sa = step.subproof.assume;
        if (!sa || sa.cell !== step.cell || sa.val !== (1 - step.val)) return where + ': 引理子证明反设与结论不互补';
        if (st[step.cell] !== UNK) return where + ': 引理格已被赋值';
        const subState = st.slice();
        subState[step.cell] = 1 - step.val;
        const serr = verifyNode(ctx, step.subproof, subState, where + '(引理' + cellName(ctx.N, step.cell) + ')');
        if (serr) return serr;
        st[step.cell] = step.val;
      } else return where + ': 未知步骤类型 ' + step.kind;
    }
    return null;
  }

  function verifyNode(ctx, node, state0, path) {
    const st = state0.slice();
    if (!node || !node.assume) return path + ': 缺少反设';
    const { cell, val } = node.assume;
    if (cell < 0 || cell >= ctx.n || (val !== 0 && val !== 1)) return path + ': 反设字面量无效';
    if (st[cell] !== UNK) {
      if (st[cell] === val) { /* redundant */ }
      else {
        const cf = node.conflict;
        if (cf && cf.type === 'assume-conflict' && cf.cell === cell && cf.val === val && cf.actual === st[cell] &&
            Array.isArray(node.steps) && !node.steps.length) return null;
        return path + ': 反设与当前赋值直接矛盾，但未以 assume-conflict 结束';
      }
    } else st[cell] = val;
    const stepErr = verifySteps(ctx, node.steps, st, path);
    if (stepErr) return stepErr;
    if (!node.conflict) return path + ': 证明节点未以矛盾结束';
    return verifyConflict(ctx, node.conflict, st, path);
  }

  function verifyDirectNode(ctx, node, state0, path) {
    if (!node || node.assume) return path + ': 直接证明节点格式无效';
    if (node.conflict) return path + ': 直接证明不应以矛盾结束';
    const st = state0.slice();
    const stepErr = verifySteps(ctx, node.steps, st, path);
    if (stepErr) return stepErr;
    if (st[ctx.target.cell] !== ctx.target.value) return path + ': 直接证明结束时未推出目标结论';
    return null;
  }

  function sameCountConclusions(expected, actual) {
    if (!expected?.length || !Array.isArray(actual) || expected.length !== actual.length) return false;
    const sorted = actual.slice().sort((a, b) => a.cell - b.cell);
    return expected.every((x, i) => x.cell === sorted[i]?.cell && x.val === sorted[i].val);
  }

  function verifyDerive(ctx, step, st, bounds) {
    const { N, n, clues, conn, adj } = ctx;
    const rule = step.rule, concl = step.conclusions;
    if (!Array.isArray(concl) || !concl.length) return '步骤没有结论';
    if (rule.type === 'liar-clue-unit') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.liar && clue && numericClueInfo(ctx, st, clue);
      return info && sameCountConclusions(fillCountDomain(ctx, info.cells, info.need), concl)
        ? null : '[L] 线索允许的雷数无法确定这些格';
    }
    if (rule.type === 'liar-pair-unit') {
      const info = inspectLiarPair(ctx, st, rule);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '[L] 两条线索的公共区域无法推出这些格';
    }
    if (rule.type === 'liar-pair-quota') {
      const info = liarPairQuotaInfo(ctx, st, rule);
      return info && sameCells(rule.cases, info.pair.common) && sameCountConclusions(info.conclusions, concl)
        ? null : '[L] 两条线索在第三条线索邻域的计数不能确定这些格';
    }
    if (rule.type === 'liar-count-chain' || rule.type === 'liar-overlap-bound') {
      const chain = rule.type === 'liar-count-chain' ? rule : expandLegacyLiarBound(ctx, st, rule);
      const info = chain && inspectLiarCountChain(ctx, st, chain);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '[L] 引用的中间结论或计数界无法推出该格';
    }
    if (rule.type === 'total-partition') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = clue && totalPartitionInfo(ctx, st, clue);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '线索计数与 [R] 总雷数无法确定这些格';
    }
    if (rule.type === 'weighted-clue-unit') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const [x] = concl;
      return ctx.multi && !ctx.liar && clue && concl.length === 1 && adj[clue.cell].includes(x.cell) && st[x.cell] === UNK &&
        (x.val === SAFE || x.val === MINE) &&
        weightedInfo(N, st, clue, adj, x).possible &&
        !weightedInfo(N, st, clue, adj, { cell: x.cell, val: 1 - x.val }).possible
        ? null : '线索无法确定该格的加权计数';
    }
    if ((ctx.multi || ctx.liar) && !['quad-unit', 'total-unit', 'conn-cut'].includes(rule.type)) return '当前模式不可用普通线索规则';
    if (rule.type === 'count-fill') {
      return sameCountConclusions(Count.fill(rule.from, ctx, st, bounds), concl)
        ? null : '雷数界限没有确定这些格，或结论格不符';
    }
    if (rule.type === 'quad-unit') {
      if (!ctx.quad) return '未启用 [Q] 无方';
      const block = E.quadBlock(N, rule.top);
      const [x] = concl;
      return block && concl.length === 1 && x.val === MINE && st[x.cell] === UNK &&
        block.includes(x.cell) && block.every(i => i === x.cell || st[i] === SAFE)
        ? null : '[Q] 结论格必须是有效 2×2 区域里唯一未确定为空的格';
    }
    if (rule.type === 'quad-diff-cover') {
      const clue = ref => clues.find(c => c.cell === ref?.cell && c.value === ref?.value);
      const c1 = clue(rule.c1), c2 = clue(rule.c2), [x] = concl;
      return ctx.quad && c1 && c2 && concl.length === 1 && x.val === MINE &&
        quadDiffCoverInfo(N, st, c1, c2, x.cell, rule.tops, adj)
        ? null : '[Q] 方块重计与线索相减不足以确定这格为雷';
    }
    if (rule.type === 'quad-quota') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.quad && quadPackingInfo(N, st, clue, rule.tops, adj);
      if (!info) return '[Q] 格组必须互不重叠、尚无已知雷，且候选格都在线索邻域内';
      return info.groups.length === info.need && concl.every(x => x.val === SAFE) &&
        sameCells(concl.map(x => x.cell).sort((a, b) => a - b), info.outside)
        ? null : '[Q] 未恰好用完该线索雷数，或组外格结论不符';
    }
    if (rule.type === 'quad-overlap-quota') {
      const source = clues.find(c => c.cell === rule.source?.cell && c.value === rule.source?.value);
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.quad && quadOverlapInfo(N, st, source, clue, rule.tops, adj);
      return info && concl.every(x => x.val === MINE) &&
        sameCells(concl.map(x => x.cell).sort((a, b) => a - b), info.rest)
        ? null : '[Q] 格组不能给共有格提供足够的雷数上界，或结论格不符';
    }
    if (rule.type === 'quad-joint-quota') {
      const source = clues.find(c => c.cell === rule.source?.cell && c.value === rule.source?.value);
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.quad && quadJointInfo(N, st, source, clue, rule, adj);
      const sorted = concl.slice().sort((a, b) => a.cell - b.cell);
      return info && sorted.length === info.conclusions.length &&
        sorted.every((x, i) => x.cell === info.conclusions[i].cell && x.val === info.conclusions[i].val)
        ? null : '[Q] 两对方块没有满足共有格与雷数限制，或结论格不符';
    }
    if (rule.type === 'clue-unit') {
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      if (info.U.length === 0) return '线索没有未知邻格';
      const us = new Set(info.U);
      if (rule.mode === 'all-safe') {
        if (!(info.m === c.value)) return '线索实际未满足，不能推出其余格全为空';
        if (concl.length !== info.U.length) return '结论格数量与未知邻格数不符';
        for (const x of concl) {
          if (!us.has(x.cell)) return '结论格不是该线索的未知邻格';
          if (x.val !== SAFE) return '结论值应为空';
          us.delete(x.cell);
        }
        if (us.size) return '遗漏未知邻格';
        return null;
      }
      if (rule.mode === 'all-mine') {
        if (!(info.m + info.U.length === c.value)) return '线索实际未到“缺口等于未知格数”的状态';
        if (concl.length !== info.U.length) return '结论格数量与未知邻格数不符';
        for (const x of concl) {
          if (!us.has(x.cell)) return '结论格不是该线索的未知邻格';
          if (x.val !== MINE) return '结论值应为雷';
          us.delete(x.cell);
        }
        if (us.size) return '遗漏未知邻格';
        return null;
      }
      return '未知线索单元模式';
    }
    if (rule.type === 'total-unit') {
      if (ctx.total == null) return '证据中没有 [R] 总雷数约束';
      if (rule.total !== ctx.total) return '总雷数与证据不符';
      let mt = 0; const Ut = [];
      for (let i = 0; i < n; i++) {
        if (st[i] === MINE) mt++;
        else if (st[i] === UNK) Ut.push(i);
      }
      const us = new Set(Ut);
      if (concl.length !== Ut.length) return '结论格数量应为当前全部未知格';
      for (const x of concl) {
        if (!us.has(x.cell)) return '结论格不是当前未知格';
        if (rule.mode === 'all-safe' && x.val !== SAFE) return '结论值应为空';
        if (rule.mode === 'all-mine' && x.val !== MINE) return '结论值应为雷';
        us.delete(x.cell);
      }
      if (us.size) return '遗漏未知格';
      if (rule.mode === 'all-safe') {
        if (!(mt === ctx.total)) return '盘面已知雷数未达到总雷数，不能推出其余格全为空';
        return null;
      }
      if (rule.mode === 'all-mine') {
        if (!(mt + Ut.length === ctx.total)) return '已知雷数加未知格数不等于总雷数，不能推出未知格全为雷';
        return null;
      }
      return '未知总雷数单元模式';
    }
    if (rule.type === 'conn-cut') {
      if (!conn) return '未启用 [C] 限制';
      const v = rule.cell;
      if (concl.length !== 1 || concl[0].cell !== v || concl[0].val !== MINE) return '结论应为该格必为雷';
      if (st[v] !== UNK) return '该格不是未知格';
      const mines = knownMinesArr(st);
      if (mines.length < 2) return '已知雷少于 2 颗，无法用割点推出必雷';
      const comp0 = connComps(st, -1, adj, n);
      for (const m of mines) if (comp0[m] !== comp0[mines[0]]) return '当前已知雷在非安全图中已不连通（应直接判冲突）';
      const comp1 = connComps(st, v, adj, n);
      let a = rule.pair && rule.pair[0], b = rule.pair && rule.pair[1];
      if (a == null || b == null) {
        const ida = comp1[mines[0]]; a = mines[0]; b = mines.find(x => comp1[x] !== ida);
      }
      if (a == null || b == null || a === b) return '缺少分离见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return '见证格不是已知雷';
      if (comp1[a] === comp1[b]) return '去掉该格后见证雷仍连通，不是分离割点';
      return null;
    }
    if (rule.type === 'clue-cut') {
      if (!conn) return '未启用 [C] 限制';
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      const x = rule.cell;
      const S = Array.isArray(rule.S) ? rule.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return '鸽巢格组无效（至少 2 个不同格子）';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return '鸽巢格不是该线索的当前未知邻格';
      if (st[x] !== UNK) return '结论格不是未知格';
      const need = c.value - info.m;
      if (rule.m !== info.m || rule.u !== info.U.length) return '线索的已知雷数或未知邻格数与盘面不符';
      if (need < 1) return '线索已满足，无法推出鸽巢组至少一雷';
      if (!(need > info.U.length - S.length)) return '鸽巢格组之外的未知邻格足以容纳所需雷数，无法推出该组至少有一雷';
      // Older proofs only use x in S and don't record a particular witness.
      const anchor = rule.anchor ?? (Sset.has(x) ? knownMinesArr(st)[0] : undefined);
      if (!Number.isInteger(anchor) || st[anchor] !== MINE) return '连通见证格不是已知雷';
      const compX = connComps(st, x, adj, n);
      for (const y of S) {
        if (y !== x && compX[y] === compX[anchor]) return '格组中存在可绕过结论格连到见证雷的格子';
      }
      if (concl.length !== 1 || concl[0].cell !== x || concl[0].val !== MINE) return '结论应为该格必为雷';
      return null;
    }
    if (rule.type === 'clue-overlap-unit') {
      const source = clues.find(c => c.cell === rule.source.cell && c.value === rule.source.value);
      const clue = clues.find(c => c.cell === rule.clue.cell && c.value === rule.clue.value);
      if (!source || !clue || source.cell === clue.cell) return '需要两条不同的证据线索';
      const info = overlapUnitInfo(st, source, clue, adj);
      if (!info) return '共有格中必有的雷数未用尽另一条线索的余量';
      if (rule.m !== info.m || rule.need !== info.need || !Array.isArray(rule.S) ||
          rule.S.length !== info.S.length || info.S.some((cell, i) => rule.S[i] !== cell)) {
        return '共有格或雷数与盘面不符';
      }
      const rest = new Set(info.rest);
      if (concl.length !== rest.size || concl.some(c => c.val !== SAFE || !rest.delete(c.cell))) {
        return '结论应为共有格以外的未知邻格全为空';
      }
      return null;
    }
    if (isPathCaseSplit(rule)) {
      if (!conn) return '未启用 [C] 限制';
      if (concl.length !== 1 || concl[0].val !== SAFE) return '结论应为某格必为空';
      const x = concl[0].cell;
      if (!Number.isInteger(x) || st[x] !== UNK) return '结论格不是未知格';
      if (!Array.isArray(rule.pair) || rule.pair.length !== 2) return '缺少连通路径两端的已知雷';
      const [a, b] = rule.pair;
      if (!Number.isInteger(a) || !Number.isInteger(b) || a === b || st[a] !== MINE || st[b] !== MINE) return '路径端点不是两颗不同的已知雷';
      const evidenceClue = rc => clues.find(c => c.cell === rc?.cell && c.value === rc.value);
      let cases = [];
      if (rule.type === 'path-quota') {
        const clue = evidenceClue(rule.clue), source = evidenceClue(rule.source);
        if (!clue || !source || clue.cell === source.cell) return '缺少两条不同的证据线索';
        const outer = pathSplitCase(st, clue, x, adj);
        const info = outer && pathQuotaInfo(st, outer, source, adj);
        if (!info) return '线索未形成不含目标格的定额格组';
        if (rule.m !== outer.m || rule.exact !== info.exact || rule.remaining !== info.remaining ||
            !sameCells(rule.group, info.group) || !sameCells(rule.rest, info.rest)) {
          return '分类讨论的雷数或圈选格与盘面不符';
        }
        cases = pathQuotaCaps(info);
      } else {
        if (!Array.isArray(rule.clues) || !rule.clues.length || rule.clues.length > adj[x].length) return '分类讨论的线索数量无效';
        const seen = new Set();
        for (const rc of rule.clues) {
          const c = evidenceClue(rc);
          if (!c) return '分类讨论中的线索不在证据中';
          if (seen.has(c.cell)) return '分类讨论中的线索重复';
          seen.add(c.cell);
          const actual = pathSplitCase(st, c, x, adj);
          if (!actual) return '该线索无法形成目标格之外的路径分类';
          if (rc.m !== actual.m || rc.need !== actual.need || !sameCells(rc.outside, actual.outside)) {
            return '分类讨论的雷数或圈选格与盘面不符';
          }
          cases.push(actual);
        }
      }
      const comp = connComps(st, -1, adj, n);
      if (comp[a] !== comp[b]) return '两个路径端点在非安全图中已不连通';
      const reached = pathSplitReachable(st, a, cases, adj, { left: PATH_SPLIT_BUDGET }, [b]);
      if (!reached) return '路径覆盖校验超出搜索预算';
      if (reached[b]) return '存在一条路径未达到任一组的门槛，分类讨论未覆盖所有路径';
      if (rule.reachable != null && !sameCells(rule.reachable, reachableCells(reached))) return '路径覆盖图的可达格与计算结果不符';
      return null;
    }
    if (rule.type === 'corridor-unit') {
      if (!conn) return '未启用 [C] 限制';
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      const S = Array.isArray(rule.S) ? rule.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return '瓶颈格组无效（至少 2 个不同格子）';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return '瓶颈格不是该线索的当前未知邻格';
      const a = rule.pair && rule.pair[0], b = rule.pair && rule.pair[1];
      if (a == null || b == null || a === b) return '缺少分离见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return '见证格不是已知雷';
      const comp = connComps(st, Sset, adj, n);
      if (comp[a] === comp[b]) return '去掉瓶颈格组后见证雷仍连通，不构成瓶颈';
      if (!(info.m + 1 === c.value)) return '线索已有雷数与瓶颈组不匹配（需 已有雷数+1=线索值）';
      const rest = info.U.filter(x => !Sset.has(x));
      if (concl.length !== rest.length) return '结论格数量应为瓶颈组以外的全部未知邻格';
      const restSet = new Set(rest);
      for (const x of concl) {
        if (!restSet.has(x.cell)) return '结论格不在瓶颈组以外的未知邻格中';
        if (x.val !== SAFE) return '结论值应为空';
      }
      return null;
    }
    if (rule.type === 'clue-diff') {
      const c1 = clues.find(x => x.cell === rule.c1.cell && x.value === rule.c1.value);
      const c2 = clues.find(x => x.cell === rule.c2.cell && x.value === rule.c2.value);
      if (!c1 || !c2) return '线索不在证据中';
      if (c1.cell === c2.cell) return '两条线索不能相同';
      const d = diffInfo(st, c1, c2, adj);
      if (!d.feasible) return '两线索联立不可行（应作为冲突）';
      const expMap = new Map();
      for (const key of ['A', 'B', 'S']) {
        const v = d.forced[key];
        if (v === MINE || v === SAFE) for (const cell of d[key]) expMap.set(cell, v);
      }
      if (expMap.size === 0) return '该步并未强制任何格子';
      if (concl.length !== expMap.size) return '结论总量与线索联立可强制的格子数不符';
      for (const x of concl) {
        if (!expMap.has(x.cell)) return '结论格不在可强制集合中';
        if (expMap.get(x.cell) !== x.val) return '结论值与联立推导值不符';
      }
      return null;
    }
    return '未知规则类型 ' + rule.type;
  }

  function verifyConflict(ctx, cf, st, path) {
    const { N, n, clues, conn, adj } = ctx;
    if (!cf || !cf.type) return path + ': 缺少矛盾依据';
    if (cf.type === 'liar-clue-conflict') {
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue?.value);
      return ctx.liar && clue && !numericClueInfo(ctx, st, clue).need.length ? null : path + ': [L] 线索仍可满足';
    }
    if (cf.type === 'liar-pair-conflict') {
      const info = inspectLiarPair(ctx, st, cf);
      return info && !info.common.length ? null : path + ': [L] 两条线索仍可满足';
    }
    if (cf.type === 'weighted-clue-conflict') {
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue?.value);
      return ctx.multi && !ctx.liar && clue && !weightedInfo(N, st, clue, adj).possible
        ? null : path + ': 加权线索仍可满足';
    }
    if ((ctx.multi || ctx.liar) && !['quad-conflict', 'total-conflict', 'conn-conflict'].includes(cf.type)) return path + ': 当前模式不可用普通线索矛盾';
    if (cf.type === 'quad-conflict') {
      if (!ctx.quad) return path + ': 未启用 [Q] 无方';
      const block = E.quadBlock(N, cf.top);
      return block && block.every(i => st[i] === SAFE) ? null : path + ': [Q] 没有出现全空的 2×2 区域';
    }
    if (cf.type === 'quad-quota-conflict') {
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue?.value);
      const info = ctx.quad && quadPackingInfo(N, st, clue, cf.tops, adj);
      return info && info.groups.length > info.need ? null : path + ': [Q] 格组未超出线索的剩余雷数';
    }
    if (cf.type === 'clue-conflict') {
      const c = clues.find(x => x.cell === cf.clue.cell && x.value === cf.clue.value);
      if (!c) return path + ': 冲突线索不在证据中';
      const info = clueInfo(st, c, adj);
      if (cf.kind === 'too-many') return info.m > c.value ? null : path + ': 线索实际没有超过雷数';
      if (cf.kind === 'too-few') return info.m + info.U.length < c.value ? null : path + ': 线索实际没有缺少雷数';
      return path + ': 未知线索冲突类型';
    }
    if (cf.type === 'conn-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const mines = knownMinesArr(st);
      if (mines.length < 2) return path + ': 已知雷少于 2 颗';
      const comp = connComps(st, -1, adj, n);
      let a = cf.pair && cf.pair[0], b = cf.pair && cf.pair[1];
      if (a == null || b == null) { a = mines[0]; b = mines.find(x => comp[x] !== comp[a]); }
      if (a == null || b == null || a === b) return path + ': 缺少不连通见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return path + ': 见证格不是已知雷';
      if (comp[a] === comp[b]) return path + ': 见证雷在非安全图中仍然连通';
      return null;
    }
    if (cf.type === 'path-clue-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue.value);
      if (!clue) return path + ': 冲突线索不在证据中';
      if (!Array.isArray(cf.pair) || cf.pair.length !== 2) return path + ': 缺少路径端点';
      const [a, b] = cf.pair;
      if (!Number.isInteger(a) || !Number.isInteger(b) || a === b || st[a] !== MINE || st[b] !== MINE) {
        return path + ': 路径端点不是两颗不同的已知雷';
      }
      const { m, U } = clueInfo(st, clue, adj);
      if (cf.m !== m || !sameCells(cf.group, U)) return path + ': 线索的已知雷数或圈选格与盘面不符';
      const remaining = clue.value - m;
      if (remaining < 1 || remaining >= U.length) return path + ': 该线索无法形成正的路径雷数上限';
      const min = cluePathDistances(st, a, U, adj)[b];
      if (min < 0) return path + ': 两端在非安全图中已经不连通';
      if (min <= remaining) return path + ': 存在不超过线索雷数上限的路径';
      if (cf.min !== min) return path + ': 最短路的计数与盘面不符';
      return null;
    }
    if (cf.type === 'total-conflict') {
      if (ctx.total == null) return path + ': 证据中没有 [R] 总雷数约束';
      if (cf.total !== ctx.total) return path + ': 总雷数与证据不符';
      let mt = 0, ut = 0;
      for (let i = 0; i < n; i++) { if (st[i] === MINE) mt++; else if (st[i] === UNK) ut++; }
      if (cf.kind === 'too-many') return mt > ctx.total ? null : path + ': 盘面已知雷数实际未超过总雷数';
      if (cf.kind === 'too-few') return mt + ut < ctx.total ? null : path + ': 盘面最多可放雷数实际未少于总雷数';
      return path + ': 未知总雷数冲突类型';
    }
    if (cf.type === 'corridor-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const c = clues.find(x => x.cell === cf.clue.cell && x.value === cf.clue.value);
      if (!c) return path + ': 冲突线索不在证据中';
      const info = clueInfo(st, c, adj);
      const S = Array.isArray(cf.S) ? cf.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return path + ': 瓶颈格组无效';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return path + ': 瓶颈格不是该线索的当前未知邻格';
      const a = cf.pair && cf.pair[0], b = cf.pair && cf.pair[1];
      if (a == null || b == null || a === b) return path + ': 缺少不连通见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return path + ': 见证格不是已知雷';
      const comp = connComps(st, Sset, adj, n);
      if (comp[a] === comp[b]) return path + ': 去掉瓶颈格组后见证雷仍连通';
      if (!(info.m + 1 > c.value)) return path + ': 线索尚有容纳瓶颈组雷的余量，不构成矛盾';
      return null;
    }
    if (cf.type === 'clue-diff-conflict') {
      const c1 = clues.find(x => x.cell === cf.c1.cell && x.value === cf.c1.value);
      const c2 = clues.find(x => x.cell === cf.c2.cell && x.value === cf.c2.value);
      if (!c1 || !c2) return path + ': 冲突线索不在证据中';
      const d = diffInfo(st, c1, c2, adj);
      return d.feasible ? path + ': 两线索联立实际可行' : null;
    }
    if (cf.type === 'assume-conflict') return path + ': 反设未与进入该证明节点前的事实冲突';
    return path + ': 未知冲突类型 ' + cf.type;
  }

  // ---------- visual proof renderer (figures + letter tags, no coordinates) ----------
  const PATH_COLORS = [
    ['蓝', '#4ea3ff'], ['橙', '#ff9f43'], ['青', '#2fe0c8'], ['紫', '#c08cff'],
    ['粉', '#ff87b3'], ['绿', '#93d65b'], ['黄', '#e9c85b'], ['灰', '#b7c4d5'],
  ];
  function caseBadge(i) { return String.fromCharCode(0x2460 + i); }
  function isPathCaseSplit(rule) { return rule?.type === 'path-split' || rule?.type === 'path-quota'; }

  function describePathQuota(rule, { source, clue, group, rest, ends, target, line, part = (_, text) => text }) {
    const { exact, remaining, m } = rule;
    const miss = remaining === 1 ? `避开${rest}` : `在${rest}中经过不足 ${remaining} 格`;
    const hit = remaining === 1 ? `经过${rest}中的一格` : `在${rest}中经过至少 ${remaining} 格`;
    const exceed = exact + 1 === rule.group.length ? `走遍${group}` : `在${group}中经过至少 ${exact + 1} 格`;
    return part('分类讨论', `由线索${source}，${group}恰有 ${exact} 颗雷。线索${clue}扣掉已知的 ${m} 颗雷和这 ${exact} 颗雷，${rest}与 ${target} 合计只剩 ${remaining} 颗雷。${line}由 [C] 八连通，${ends}之间必有雷路：`) +
      part('情况①', `若${miss}，就必须${exceed}，超过线索${source}允许的雷数；`) +
      part('情况②', `否则雷路${hit}，用完线索${clue}的余量，所以 ${target} 必为空。`);
  }

  function describeCluePathConflict(cf, ends, group, clue) {
    return `矛盾：由 [C] 八连通，${ends}之间必须有雷路。只数${group}，最省的雷路也至少要经过 ${cf.min} 格；但${clue}最多还容许 ${cf.clue.value - cf.m} 颗雷。`;
  }

  function pathSplitFrontier(N, state, reached) {
    const adj = buildAdj(N), frontier = new Set();
    for (const v of reached) {
      for (const u of adj[v]) if (state[u] !== SAFE && !reached.has(u)) frontier.add(u);
    }
    return frontier;
  }

  function pathSplitCaps(clues) {
    return clues.every(rc => rc.need === clues[0].need)
      ? `每组至多经过 ${clues[0].need - 1} 格`
      : clues.map((rc, i) => `组${caseBadge(i)}至多经过 ${rc.need - 1} 格`).join('、');
  }

  function escHtml(s) {
    return String(s).replace(/[&<>"']/g, m => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[m]));
  }

  function baseChar(proof, i) {
    const row = proof.rows[Math.floor(i / proof.N)];
    return row[i % proof.N];
  }

  function evidenceSet(proof) {
    const st = new Set();
    for (const c of proof.clues) st.add(c.cell);
    return st;
  }

  // Each card assigns its own letters starting from A, in the order the cards introduce
  // the cells (earlier = more important). A cell is not forced to keep a letter across cards.
  function labeler(cells) {
    const map = new Map();
    for (const c of cells) {
      if (c == null || map.has(c)) continue;
      const k = map.size;
      map.set(c, String.fromCharCode(65 + (k % 26)) + (k >= 26 ? String(Math.floor(k / 26)) : ''));
    }
    return {
      map,
      of: (c) => {
        if (!map.has(c)) {
          const k = map.size;
          map.set(c, String.fromCharCode(65 + (k % 26)) + (k >= 26 ? String(Math.floor(k / 26)) : ''));
        }
        return map.get(c);
      },
    };
  }

  // Render one miniature board figure of `state`.
  function renderFigure(proof, state, opts) {
    opts = opts || {};
    const N = proof.N;
    const evSet = evidenceSet(proof);
    const letters = opts.letters || new Map();
    const clueBadges = opts.clueBadges || new Map();
    const useCells = opts.useCells || new Set();
    const newCells = opts.newCells || new Set();
    const badCells = opts.badCells || new Set();
    const focusCells = opts.focusCells || new Set();
    const cutsetCells = opts.cutsetCells || new Set();
    const sharedCells = opts.sharedCells || new Set();
    const routeColors = new Map();
    if (opts.routeSets) {
      opts.routeSets.forEach((set, idx) => {
        for (const c of set) {
          if (!routeColors.has(c)) routeColors.set(c, []);
          routeColors.get(c).push(PATH_COLORS[idx][1]);
        }
      });
    }
    const assumedSet = new Set(opts.assumedCells || []);
    // Bottleneck "≥1" regions. If a region's cells form a filled axis-aligned rectangle
    // (e.g. a 2x1 pair), draw one big purple "≥1" overlay; otherwise outline each cell.
    const rawRegions = [];
    if (opts.cutsetRegions) for (const reg of opts.cutsetRegions) rawRegions.push(reg);
    if (cutsetCells.size) rawRegions.push([...cutsetCells]);
    const seenReg = new Set();
    const regionCells = new Set();
    const regionRects = [];
    // "groupRegions" are pigeonhole groups shown as a purple "≥1" box even when a member
    // cell has just been assigned (e.g. clue-cut: S={A,B} has ≥1 mine, and A just became a mine).
    for (const grp of (opts.groupRegions || [])) {
      if (!grp || grp.length < 2) continue;
      const cells = grp.slice();
      const key = cells.slice().sort((a, b) => a - b).join(',');
      if (seenReg.has(key)) continue;
      seenReg.add(key);
      let r0 = N, r1 = -1, c0 = N, c1 = -1;
      for (const c of cells) {
        const r = Math.floor(c / N), cc = c % N;
        if (r < r0) r0 = r; if (r > r1) r1 = r;
        if (cc < c0) c0 = cc; if (cc > c1) c1 = cc;
      }
      if ((r1 - r0 + 1) * (c1 - c0 + 1) === cells.length) regionRects.push({ r0, r1, c0, c1, label: null });
      else for (const c of cells) regionCells.add(c);
    }
    const cutsetLabels = opts.cutsetLabels || new Map(); // sorted-cell-key -> single group letter
    const groupBadge = new Map();
    for (const reg of rawRegions) {
      if (!reg || reg.length < 2) continue;
      const cells = reg.filter(c => state[c] === UNK);
      if (cells.length !== reg.length) continue; // region resolved/changed: stop showing it
      const key = cells.slice().sort((a, b) => a - b).join(',');
      if (seenReg.has(key)) continue;
      seenReg.add(key);
      const label = cutsetLabels.get(key) || null;
      let r0 = N, r1 = -1, c0 = N, c1 = -1;
      for (const c of cells) {
        const r = Math.floor(c / N), cc = c % N;
        if (r < r0) r0 = r; if (r > r1) r1 = r;
        if (cc < c0) c0 = cc; if (cc > c1) c1 = cc;
      }
      if ((r1 - r0 + 1) * (c1 - c0 + 1) === cells.length) regionRects.push({ r0, r1, c0, c1, label });
      else {
        for (const c of cells) regionCells.add(c);
        if (label) groupBadge.set(cells.slice().sort((a, b) => a - b)[0], label);
      }
    }
    const { r0: row0, r1: row1, c0: col0, c1: col1 } = opts.viewport || { r0: 0, r1: N - 1, c0: 0, c1: N - 1 };
    let html = `<div class="pfig" style="grid-template-columns:repeat(${col1 - col0 + 1},1fr)">`;
    for (let i = 0; i < N * N; i++) {
      const r = Math.floor(i / N), c = i % N;
      if (r < row0 || r > row1 || c < col0 || c > col1) continue;
      const ch = baseChar(proof, i);
      const st = state[i];
      let cls = 'pc', txt = '';
      if (E.clueValue(ch) >= 0) {
        txt = String(E.clueValue(ch)); cls += evSet.has(i) ? ' hl' : ' known';
      } else if (ch === '?') {
        txt = '?'; cls += ' q';
      } else if (ch === 'F') {
        txt = '⚑'; cls += ' flag';
      } else if (st === MINE) {
        txt = '雷'; cls += ' mine';
      } else if (st === SAFE) {
        txt = '空'; cls += ' safe';
      } else {
        txt = ''; cls += ' blank';
      }
      if (opts.targetCell === i) {
        cls += ' target';
        if (st === UNK) txt = '!';
      }
      if (opts.comps && opts.comps.has(i)) cls += ' pcomp' + (opts.comps.get(i) % 4);
      if (sharedCells.has(i)) cls += ' shared';
      if (opts.regionColors?.has(i)) cls += ' wr wr-' + opts.regionColors.get(i);
      if (opts.pathReached?.has(i)) cls += ' preached';
      if (opts.pathFrontier?.has(i)) cls += ' pfrontier';
      if (regionCells.has(i)) cls += ' cutset';
      if (useCells.has(i)) cls += ' use';
      if (focusCells.has(i)) cls += ' focus';
      if (newCells.has(i)) cls += ' new';
      if (badCells.has(i)) cls += ' bad';
      if (assumedSet.has(i)) cls += ' assumed';
      if (opts.boundCells?.has(i)) cls += ' pbound';
      let badges = '';
      if (clueBadges.has(i)) badges += `<span class="pbadge c${opts.insetClueBadges ? ' pinset' : ''}">${escHtml(clueBadges.get(i))}</span>`;
      let letter = letters.get(i);
      if (letter == null && groupBadge.has(i)) letter = groupBadge.get(i);
      if (letter != null) badges += `<span class="pbadge">${escHtml(letter)}</span>`;
      const regionMark = opts.regionMarks?.get(i);
      if (regionMark) badges += `<span class="pregmark">${escHtml(regionMark)}</span>`;
      if (E.mineWeight(r, c, proof.multi) === 2) cls += ' weight-two';
      const colors = routeColors.get(i);
      // Only add this fallback if no cell marker or group outline already identifies the cell.
      if (opts.outlineUnmarkedLetters && letters.has(i) && cls === 'pc blank' && !colors &&
          !regionRects.some(({ r0, r1, c0, c1 }) => r0 <= r && r <= r1 && c0 <= c && c <= c1)) {
        cls += ' pcountref';
      }
      const route = colors ? `<span class="proute" aria-hidden="true" style="box-shadow:${colors.map((color, j) => `inset 0 0 0 ${j + 1}px ${color}`).join(',')}"></span>` : '';
      const regionLabel = opts.regionLabels?.get(i);
      const title = regionLabel ? ` title="${escHtml(regionLabel)} ${cellName(N, i)}"` : '';
      html += `<div class="${cls}" style="grid-row:${r - row0 + 1};grid-column:${c - col0 + 1}"${title}>${badges}${escHtml(txt)}${route}</div>`;
    }
    for (const rect of regionRects) {
      if (rect.r0 < row0 || rect.r1 > row1 || rect.c0 < col0 || rect.c1 > col1) continue;
      const labHtml = rect.label ? `<span class="pcutletter">${escHtml(rect.label)}</span>` : '';
      html += `<div class="pcutset" style="grid-row:${rect.r0 - row0 + 1}/${rect.r1 - row0 + 2};grid-column:${rect.c0 - col0 + 1}/${rect.c1 - col0 + 2}">${labHtml}<span class="pcutcnt">≥1</span></div>`;
    }
    (opts.quadTops || []).forEach((top, i) => {
      const row = Math.floor(top / N), col = top % N;
      if (row < row0 || row + 1 > row1 || col < col0 || col + 1 > col1) return;
      const r = row - row0 + 1, c = col - col0 + 1;
      html += `<div class="pquadbox" style="grid-row:${r}/${r + 2};grid-column:${c}/${c + 2}"><span>${i + 1}</span></div>`;
    });
    return html + '</div>';
  }

  function cardHtml(fig, text, cls, footer = '') {
    return `<div class="pstep${cls ? ' ' + cls : ''}"><div class="pstep-fig">${fig}</div><div class="pstep-text">${text}</div>${footer}</div>`;
  }

  function conclusionCard(figure, number, lines, className, details = '') {
    return cardHtml(figure, `<b>结论 ${number}</b><br>${lines.join('<br>')}`, className, details);
  }

  function lettersList(cells, lab) {
    return cells.map(c => `<b>${escHtml(lab.of(c))}</b>`).join('、');
  }

  function countWords(fact) {
    if (fact.side === 'max' && fact.value === 0) return '没有雷';
    if (fact.side === 'min' && fact.value === fact.cells.length) return fact.cells.length === 1 ? '必为雷' : '全为雷';
    return `${fact.side === 'min' ? '至少' : '至多'}有 ${fact.value} 颗雷`;
  }

  function sumOf(cells, nameCell) { return cells.map(nameCell).join(' + ') || '0'; }

  function scaledSum(cells, k, nameSum) {
    const s = nameSum(cells);
    return k === 1 ? s : `${k} × ${cells.length === 1 ? s : `(${s})`}`;
  }

  function linearNotation(nameCell, region) {
    const parts = region ? region.summands
      : terms => terms.map(([c, k]) => k === 1 ? nameCell(c) : `${k} × ${nameCell(c)}`);
    const sum = terms => parts(terms).join(' + ') || '0';
    const negation = form => ({ terms: form.terms.map(([c, k]) => [c, -k]), min: -form.min });
    const expression = terms => {
      const pos = terms.filter(([, k]) => k > 0);
      const neg = terms.filter(([, k]) => k < 0).map(([c, k]) => [c, -k]);
      const sub = parts(neg);
      const minus = sub.length > 1 ? `(${sub.join(' + ')})` : sub[0];
      return pos.length ? sum(pos) + (neg.length ? ` − ${minus}` : '') : neg.length ? `−${minus}` : '0';
    };
    const formula = (form, equal = false) => {
      const pos = form.terms.filter(([, k]) => k > 0);
      const neg = form.terms.filter(([, k]) => k < 0);
      if (!pos.length && neg.length) return `${sum(negation(form).terms)} ${equal ? '=' : '≤'} ${-form.min}`;
      if (!equal && form.min === 0 && neg.length) return `${sum(pos)} ≥ ${sum(neg.map(([c, k]) => [c, -k]))}`;
      return `${expression(form.terms)} ${equal ? '=' : '≥'} ${form.min}`;
    };
    return { negation, expression, formula };
  }

  // Show the identity on the left side and then substitute the exact
  // clue sum. The residual can contain negatives if a clue neighbor was
  // not covered by any of the squares.
  function describeSquareSubtraction(squares, caps, capNames, nameCell, br, region) {
    const { negation, expression } = linearNotation(nameCell, region);
    const cover = Linear.add(squares);
    const cap = negation(Linear.add(caps));
    const leftover = Linear.add([...squares, ...caps]);
    const part = form => `(${expression(form.terms)})`;
    const expanded = squares.map(p => part(Linear.add([p]))).join(' + ');
    const indexed = squares.map((p, i) => `[${i + 1}]${p.factor > 1 ? `（乘 ${p.factor}）` : ''}`);
    const source = caps.length === 1 && !(caps[0].factor > 1) ? `${capNames[0]}的等式`
      : capNames.map((name, i) => `${name}的等式${caps[i].factor > 1 ? `（乘 ${caps[i].factor}）` : ''}`).join('、') + '相加得到的等式';
    const capCoeffs = new Map(cap.terms), coverCoeffs = new Map(cover.terms);
    const origins = !region && caps.length === 1 && leftover.terms.length <= 4
      ? leftover.terms.filter(([, k]) => k > 0).map(([c]) => {
        const k = capCoeffs.get(c);
        return k ? `${nameCell(c)} 在方块和里计 ${coverCoeffs.get(c)} 次，等式里只计 ${k} 次`
          : `${nameCell(c)} 不在这个等式的计数范围内`;
      }) : [];
    const rest = expression(leftover.terms);
    if (region) {
      return `方块合计：${expression(cover.terms)} ≥ ${cover.min}。${br}` +
        `减去${source} ${expression(cap.terms)} = ${cap.min}，得 ${rest} ≥ ${cover.min} − ${cap.min} = ${leftover.min}。`;
    }
    return `${squares.length === 1 ? `用方块 ${indexed[0]} 的下界` : `将方块 ${indexed.join('、')} 的下界相加`}：${cover.min} ≤ ${expanded}${br}` +
      `= ${part(cap)} + ${part(leftover)}。${br}` +
      (origins.length ? `其中 ${origins.join('；')}。${br}` : '') +
      `代入${source} ${expression(cap.terms)} = ${cap.min}，得 ${cover.min} ≤ ${cap.min} + ${part(leftover)}。${br}` +
      `两边减去 ${cap.min}，得 ${rest} ≥ ${cover.min} − ${cap.min} = ${leftover.min}。`;
  }

  function describeLinearStep(step, info, nameCell, nameClue, br, region) {
    const { negation, expression, formula } = linearNotation(nameCell, region);
    const title = step.conclusions
      ? region ? [MINE, SAFE].map(val => {
        const cells = step.conclusions.filter(x => x.val === val).map(x => x.cell);
        return cells.length && `${region.group(cells)} 必${cells.length > 1 ? '全' : ''}为${valText(val)}`;
      }).filter(Boolean).join('；')
        : step.conclusions.map(x => `${nameCell(x.cell)} 必为${valText(x.val)}`).join('；')
      : formula(step.bound);
    const locals = info.sources.filter(p => p.ref.kind !== 'linear');
    const prior = info.sources.filter(p => p.ref.kind === 'linear');
    const clues = locals.filter(p => p.ref.kind === 'clue' || p.ref.kind === 'total');
    const squares = locals.filter(p => p.ref.kind === 'quad');
    const clueName = p => p.ref.kind === 'total' ? '[R] 总雷数' : nameClue(p.ref.cell);
    const times = p => p.factor === 1 ? '' : `（此式乘 ${p.factor}）`;
    const lines = [];
    if (clues.length) {
      lines.push(clues.map(p => {
        const form = p.ref.side === 'min' ? p.form : negation(p.form);
        return `${p.ref.kind === 'total' ? '[R] 扣除已知雷' : nameClue(p.ref.cell, form.min)}：${formula(form, true)}${times(p)}`;
      }).join('；') + '。');
    }
    if (squares.length) {
      lines.push(`按 [Q]，每个编号方块至少有一雷：${br}` +
        squares.map((p, i) => `[${i + 1}] ${formula(p.form)}${times(p)}`).join('；') + '。');
    }
    const local = Linear.add(locals);
    const bothEquations = locals.length === 2 && clues.length === 2 && clues[0].ref.side !== clues[1].ref.side;
    if (squares.length && clues.length && clues.every(p => p.ref.side === 'max')) {
      lines.push(describeSquareSubtraction(squares, clues, clues.map(clueName), nameCell, br, region));
    } else if (locals.length > 1) {
      const word = bothEquations ? '两式相减并抵消同项' : '合并各式并抵消同项';
      lines.push(`${word}，得 ${formula(local, bothEquations)}。`);
    }
    const cells = new Set([...step.bound.terms.map(([c]) => c), ...prior.flatMap(p => p.form.terms.map(([c]) => c))]);
    const localProjection = Linear.project(local, cells);
    const explainDrop = p => `每格的雷值是 0 或 1，因此 ${expression(p.dropped)} ≤ ${p.max}，所以 ${formula(p.bound)}。`;
    if (localProjection.dropped.length) lines.push(explainDrop(localProjection));
    if (prior.length) {
      const refs = prior.map(p => `结论 ${p.ref.id}（${formula(p.form)}）${times(p)}`).join('、');
      const merged = Linear.add([{ form: localProjection.bound }, ...prior]);
      const projected = Linear.project(merged, new Set(step.bound.terms.map(([c]) => c)));
      lines.push(`${locals.length ? '再加上' : '合并'}${refs}，得 ${formula(merged)}。`);
      if (projected.dropped.length) lines.push(explainDrop(projected));
    }
    if (info.divisor > 1) {
      lines.push(`将 ${formula(info.beforeRounding)} 两边除以 ${info.divisor}。每格雷值非负，系数向上取整只会增大左边；左边成为整数后，右边也可向上取整，得 ${formula(step.bound)}。`);
    }
    if (step.conclusions) lines.push(region ? `每区的雷数是整数，最多等于格数，所以 ${title}。`
      : `每格的雷值只能为 0 或 1，所以 ${title}。`);
    return { title, text: lines.join(br) };
  }

  function describeLinearRegions(proof, step, st, ctx, info, lab, clueName) {
    const regionColors = new Map();
    const paint = (cells, color) => cells.forEach(c => regionColors.set(c, color));
    const { name, candidates, letters, focusCells } = mineCellLabels(proof.target.cell, lab);
    const figure = { regionColors, focusCells, letters };
    const result = step.conclusions || [];
    if (!result.length) {
      const comparison = Linear.regionComparison(info);
      if (!comparison) return null;
      const { small, large, shared, smaller, larger, gap, cell, triggers } = comparison;
      const flags = part => ctx.adj[part.ref.cell].filter(c => st[c] === MINE);
      const lowFlags = flags(small), highFlags = flags(large);
      const common = shared.concat(lowFlags.filter(c => highFlags.includes(c)));
      paint(common, 'shared');
      paint(smaller, 'blue');
      paint(larger, 'orange');
      const subject = name(cell), marked = candidates(triggers);
      const low = clueName(small.ref.cell), high = clueName(large.ref.cell);
      const blue = regionToken('blue'), orange = regionToken('orange');
      const overlap = common.length ? `${low}和${high}都数${regionToken('shared')}，这片区域的雷对两边贡献相同。`
        : `${low}和${high}各数自己的区域。`;
      const known = sameCells(lowFlags, highFlags) ? '' :
        `各自计入已知雷后，${low}还有 ${-small.form.min} 颗雷未找到，${high}还有 ${large.form.min} 颗。`;
      const difference = gap ? `${orange}比${blue}多 ${gap} 颗雷` : `${orange}和${blue}雷数相同`;
      const comparisonText = adjacentClues(ctx.N, small.ref.cell, large.ref.cell)
        ? `${known}将${high}和${low}${known ? '的剩余雷数' : ''}相减，得${difference}。`
        : `${overlap}${known}所以${difference}。`;
      const blueLimit = triggers.length > 1 ? `${orange}填满时，${blue}也只有一颗雷。` : '';
      const text = `${comparisonText}<br>` +
        `只要${blue}有雷，${orange}就至少需要 ${larger.length} 颗雷，必须填满它的 ${larger.length} 格，其中包括${subject}。<br>` +
        `<b>结论 ${step.id}：</b>${marked}${triggers.length > 1 ? '中任意一格' : ''}有雷，${subject}就一定有雷。${blueLimit}`;
      return { figure, text, cls: 'plinear-compare' };
    }
    if (result.length !== 1 || result[0].val !== MINE) return null;
    const cell = result[0].cell;
    const cover = Linear.regionCover(info, cell);
    if (!cover) return null;
    const { cap, budget, groups, containsCell, reasons } = cover;
    const subject = name(cell);
    const required = coverCells(cover, cell);
    paint(coverRemainder(budget, required), 'gold');
    const marked = candidates(required);
    const total = cap.ref.kind === 'total';
    const description = describeMineCover(linearCoverQuota(cover, required, ctx, st), {
      marked, names: groups.map((_, i) => `方块 [${i + 1}]`), squares: true, area: regionToken('gold'),
      source: total ? ' [R] 总雷数' : clueName(cap.ref.cell), br: '<br>',
    });
    const references = reasons.map(id => `结论 ${id}`).join('、');
    const closes = !references ? '' : `${marked}${required.length === 1 ? '有雷' : '中至少有一颗雷'}。由${references}，` +
      `${containsCell ? '即使雷在其他格，也能推出' : '这些格里哪格有雷，都能推出'}${subject}有雷。<br>`;
    const text = `${description}<br>${closes}<b>结论 ${step.id}：${subject}必为雷。</b>`;
    return { figure, text, cls: 'plinear-cover' };
  }

  function renderLinearCard(proof, step, st, assumedCells, ctx, established, lab, clueLabels) {
    const info = Linear.inspect(step, ctx, st, established);
    const cells = info.sources.flatMap(p => p.form.terms.map(([c]) => c));
    const clues = [...new Set(info.sources.filter(p => p.ref.kind === 'clue').map(p => p.ref.cell))];
    const quadTops = info.sources.filter(p => p.ref.kind === 'quad').map(p => p.ref.top);
    const clueBadges = new Map(clues.map(c => [c, clueLabels.get(c)]));
    const clueName = c => `线索${clueLabels.get(c)}（${ctx.clues.find(x => x.cell === c).value}）`;
    const next = st.slice();
    const newCells = new Set();
    for (const x of step.conclusions || []) {
      next[x.cell] = x.val;
      newCells.add(x.cell);
    }
    const regions = describeLinearRegions(proof, step, st, ctx, info, lab, clueName);
    if (regions) {
      newCells.delete(proof.target.cell);
      const figure = renderFigure(proof, next, {
        targetCell: proof.target.cell, assumedCells, useCells: new Set(clues), clueBadges, quadTops, newCells, ...regions.figure,
      });
      return cardHtml(figure, regions.text, regions.cls);
    }
    const nameCell = c => `<b>${escHtml(lab.of(c))}</b>`;
    const nameClue = (c, remaining) => {
      const value = ctx.clues.find(x => x.cell === c).value;
      return `${clueName(c)}${remaining != null && value !== remaining
        ? `扣除 ${value - remaining} ${proof.multi ? '点已知雷权重' : '颗已知雷'}` : ''}`;
    };
    const detail = describeLinearStep(step, info, nameCell, nameClue, '<br>');
    const opts = { targetCell: proof.target.cell, assumedCells, useCells: new Set(clues), clueBadges, quadTops, newCells };
    const detailFigure = renderFigure(proof, next, {
      ...opts, letters: new Map(cells.map(c => [c, lab.of(c)])), outlineUnmarkedLetters: true,
      boundCells: step.conclusions ? null : new Set(step.bound.terms.map(([c]) => c)),
    });
    const footer = formulaDetails(detailFigure, `<b>结论 ${step.id}：</b>${detail.title}<br>${detail.text}`);
    const wholeMines = ctx.multi && describeWholeMineQuota(ctx, step, info, clueName);
    if (wholeMines) {
      return conclusionCard(renderFigure(proof, next, { ...opts, ...wholeMines.figure }),
        step.id, [wholeMines.text], 'pformula pweighted-whole-mines', footer);
    }
    const combination = ctx.multi && describeWeightedCombination(ctx, step, info, clueName, '<br>');
    if (combination) {
      return conclusionCard(renderFigure(proof, next, { ...opts, ...combination.figure }),
        step.id, [combination.text], 'pformula pweighted-combination', footer);
    }
    const quota = ctx.multi && describeWeightedQuota(step, info, ctx, nameClue);
    if (quota) {
      return conclusionCard(renderFigure(proof, next, { ...opts, ...quota.figure }),
        step.id, [quota.text], 'pformula pweighted-quota', footer);
    }
    const region = formulaRegions([step.bound.terms, ...info.sources.map(p => p.form.terms),
      ...[MINE, SAFE].map(val => unitTerms((step.conclusions || []).filter(x => x.val === val).map(x => x.cell)))], proof.target.cell);
    const figure = renderFigure(proof, next, { ...opts, ...region.figure });
    const { title, text } = describeLinearStep(step, info, nameCell, nameClue, '<br>', region);
    return cardHtml(figure, `<b>结论 ${step.id}：</b>${title}<br>${text}`, 'pformula', footer);
  }

  function describeWholeMineQuota(ctx, step, info, nameClue, nameCell) {
    const { sources, dropped, max, divisor, beforeRounding } = info;
    const sep = nameCell ? ' ' : '';
    const remaining = p => p.ref.side === 'min' ? p.form.min : -p.form.min;
    const afterKnown = parts => parts.some(p => remaining(p) !== ctx.clues.find(c => c.cell === p.ref.cell).value)
      ? '扣除已知雷后' : '';
    const groupName = (cells, region) => nameCell ? cellsName(ctx.N, cells) : region.group(cells);
    if (!step.conclusions) {
      const [source] = sources;
      if (sources.length !== 1 || source.ref.kind !== 'clue' || source.ref.side !== 'min' || source.factor !== 1 ||
          step.bound.min <= 0 || step.bound.terms.some(([, k]) => k !== 1)) return null;
      const cells = step.bound.terms.map(([c]) => c);
      const outside = dropped.map(([c]) => c);
      const region = nameCell ? null : formulaRegions([cells, outside].map(unitTerms), null, ['violet', 'blue']);
      const group = groupName(cells, region);
      const need = beforeRounding.min;
      const limit = outside.length ? `，${nameCell ? '这组格以外的未知邻格' : region.group(outside)}最多提供 ${max} 点` : '';
      const perMine = need > 1 && divisor > 1 ? `，而每颗雷最多计 ${divisor} 点` : '';
      return { figure: region?.figure, text: `${nameClue(source.ref.cell)}${sep}${afterKnown([source])}需计 ${remaining(source)} 点${limit}。` +
        `${group}${sep}至少要提供 ${need} 点${perMine}，所以至少有 ${step.bound.min} 颗雷。` };
    }
    if (divisor !== 1 || step.conclusions.length !== 1 || step.conclusions[0].val !== SAFE) return null;
    const [prior] = sources.filter(p => p.ref.kind === 'linear');
    const caps = sources.filter(p => p.ref.kind === 'clue' && p.ref.side === 'max' && p.factor === 1);
    if (!prior || caps.length < 2 || caps.length + 1 !== sources.length ||
        prior.form.min <= 0 || !prior.form.terms.length || prior.form.terms.some(([, k]) => k !== 1)) return null;
    const cell = step.conclusions[0].cell;
    const cells = prior.form.terms.map(([c]) => c);
    const cap = Linear.add(caps);
    const costs = new Map(cap.terms.map(([c, k]) => [c, -k]));
    if (cells.includes(cell) || cells.some(c => (costs.get(c) || 0) < prior.factor)) return null;
    const budget = -cap.min, charge = costs.get(cell);
    const used = prior.factor * prior.form.min, limit = budget - used;
    if (!charge || limit < 0 || limit >= charge) return null;
    const region = nameCell ? null : formulaRegions([cells, [cell]].map(unitTerms), cell, ['violet', 'mint']);
    const group = groupName(cells, region), target = nameCell ? nameCell(cell) : '绿框格';
    const names = caps.map(p => nameClue(p.ref.cell)).join(' + ');
    const spend = prior.form.min === 1 ? '' : `（合计至少 ${used} 点）`;
    return { figure: region?.figure, text: `${names}${sep}${afterKnown(caps)}合计 ${budget} 点。` +
      `由结论 ${prior.ref.id}，${group}${sep}至少有 ${prior.form.min} 颗雷，每颗至少占 ${prior.factor} 点${spend}。` +
      `${target}${sep}最多分到 ${budget} − ${used} = ${limit} 点，而有雷要占 ${charge} 点，所以必为空。` };
  }

  function describeWeightedCombination(ctx, step, { sources, raw }, nameClue, br, nameCell) {
    if (step.conclusions?.length !== 1 || sources.length < 3 ||
        sources.some(p => p.ref.kind !== 'clue')) return null;
    const { cell, val } = step.conclusions[0];
    const k = raw.terms.find(([c]) => c === cell)?.[1];
    if (!k) return null;
    // Keep the target on the left and move negative terms to the right.
    const sign = Math.sign(k), charge = Math.abs(k), gap = sign * raw.min;
    const oriented = raw.terms.map(([c, n]) => [c, sign * n]);
    const left = oriented.filter(([, n]) => n > 0);
    const right = oriented.filter(([, n]) => n < 0).map(([c, n]) => [c, -n]);
    const asPoints = terms => terms.map(([c, n]) => [c, n / Weighted.weight(ctx.N, c)]);
    const region = nameCell ? null : formulaRegions([asPoints(left), asPoints(right), [[cell, 1]]], cell);
    const sum = (terms, constant) => [
      ...(constant ? [String(constant)] : []),
      ...(region ? region.summands(asPoints(terms)) : terms.map(([c, n]) => n === 1 ? nameCell(c) : `${n} × ${nameCell(c)}`)),
    ].join(' + ') || '0';
    const clueSum = side => {
      const names = sources.filter(p => (p.ref.side === 'min' ? sign : -sign) === side)
        .map(p => p.factor === 1 ? nameClue(p.ref.cell) : `${p.factor} × ${nameClue(p.ref.cell)}`);
      return names.length > 1 ? `（${names.join(' + ')}）` : names[0];
    };
    const plus = clueSum(1), minus = clueSum(-1);
    if (!plus || !minus) return null;
    const adjusted = sources.some(p => Math.abs(p.form.min) !== ctx.clues.find(c => c.cell === p.ref.cell).value);
    const intro = `${adjusted ? '各线索扣除已知雷后，' : ''}计算 ${plus} − ${minus}，同一格在两边各计一次就抵消一次，得：`;
    const leftOffset = Math.max(0, -gap), rightOffset = Math.max(0, gap);
    const eq = `${sum(left, leftOffset)} = ${sum(right, rightOffset)}。`;
    const target = nameCell ? nameCell(cell) : '绿框格';
    const capacity = terms => terms.reduce((total, [, n]) => total + n, 0);
    const rightCap = capacity(right), rightMax = rightOffset + rightCap;
    const rightLimit = rightOffset && rightCap ? `${rightOffset} + ${rightCap} = ${rightMax}` : rightMax;
    const budget = val === SAFE
      ? `右边最多计 ${rightLimit} 点${leftOffset
          ? `，扣掉左边固定的 ${leftOffset} 点，${target}最多分到 ${rightMax - leftOffset} 点` : ''}；` +
        `${target}有雷会计 ${charge} 点，所以必为空。`
      : `右边至少计 ${rightOffset} 点，左边除${target}外最多计 ${leftOffset + capacity(left) - charge} 点，` +
        `所以${target}至少要计 ${gap - capacity(left) + charge} 点，必为雷。`;
    return { text: [intro, eq, budget].join(br), figure: region?.figure };
  }

  function describeWeightedQuota(step, { sources, dropped }, ctx, nameClue) {
    if (sources.length !== 2 || sources.some(s => s.factor !== 1)) return null;
    const kept = step.bound.terms.map(([c]) => c);
    const sign = Math.sign(step.bound.terms[0][1]);
    const weighted = (terms, sign) => terms.every(([c, k]) => k === sign * Weighted.weight(ctx.N, c));
    if (!weighted(step.bound.terms, sign)) return null;
    const hasKnown = (cell, quota) => ctx.clues.find(c => c.cell === cell).value !== quota;
    const needText = (cell, quota) => `${nameClue(cell, quota)}${hasKnown(cell, quota) ? '后' : ''}还需 ${quota} 点`;
    const clue = side => sources.find(s => s.ref.kind === 'clue' && s.ref.side === side);
    const plus = clue('min'), minus = clue('max');
    if (!step.conclusions && plus && minus) {
      const [base, guide] = sign > 0 ? [plus, minus] : [minus, plus];
      const baseCells = new Set(base.form.terms.map(([c]) => c));
      const guideCells = new Set(guide.form.terms.map(([c]) => c));
      if (kept.some(c => !baseCells.has(c) || guideCells.has(c))) return null;
      const sharedCells = [...baseCells].filter(c => guideCells.has(c));
      if (!sharedCells.length) return null;
      const extra = sign > 0
        ? [...baseCells].filter(c => !guideCells.has(c) && !kept.includes(c))
        : [...guideCells].filter(c => !baseCells.has(c));
      const maxExtra = extra.reduce((m, c) => m + Weighted.weight(ctx.N, c), 0);
      const [need, quota] = [sign * base.form.min, -sign * guide.form.min];
      const region = formulaRegions([kept, sharedCells, extra].map(unitTerms), null, ['shared', 'gold', 'blue']);
      const [stripe, gold, blue] = [region.group(kept), region.group(sharedCells), region.group(extra)];
      if (sign > 0) {
        const limit = maxExtra ? `(${quota} + ${maxExtra})` : quota;
        return { figure: region.figure, text: `${stripe}至少计 <b>${step.bound.min}</b> 点。<br>` +
          `${gold}也由${nameClue(guide.ref.cell)}计入，${hasKnown(guide.ref.cell, quota) ? '扣除已知雷后' : ''}最多计 ${quota} 点` +
          (maxExtra ? `；${blue}最多计 ${maxExtra} 点。` : '。') +
          `${needText(base.ref.cell, need)}，除这${maxExtra ? '两' : '一'}区外只数${stripe}，所以条纹区至少计 ${need} − ${limit} = ${step.bound.min} 点。` };
      }
      const used = quota - maxExtra;
      const floor = maxExtra ? `${quota} − ${maxExtra} = ${used}` : used;
      return { figure: region.figure, text: `${stripe}最多计 <b>${-step.bound.min}</b> 点。<br>` +
        `${needText(guide.ref.cell, quota)}，` +
        (maxExtra ? `${blue}最多计 ${maxExtra} 点，所以` : '全由金区提供，所以') +
        `${gold}至少计 ${floor} 点。${needText(base.ref.cell, need)}，其中也数${gold}，${stripe}最多计 ${need} − ${used} = ${-step.bound.min} 点。` };
    }
    const consumer = sign > 0 ? plus : minus;
    const group = sources.find(s => s.ref.kind === 'linear');
    if (!consumer || !group || dropped.length || !step.conclusions?.length ||
        !weighted(group.form.terms, -sign)) return null;
    const counted = new Set(consumer.form.terms.map(([c]) => c));
    const shared = group.form.terms.map(([c]) => c);
    if (!shared.length || !shared.every(c => counted.has(c) && !kept.includes(c))) return null;
    const region = formulaRegions([shared, kept].map(unitTerms), null, ['shared', 'orange']);
    const stripe = region.group(shared), rest = region.group(kept);
    const quota = sign * consumer.form.min, used = -sign * group.form.min, limit = sign * step.bound.min;
    const partial = step.conclusions.length < kept.length;
    const subject = partial ? `${rest}的染色格` : rest;
    const one = partial ? '其中任意染色格' : kept.length === 1 ? '此格' : '其中任意一格';
    const least = Math.min(...step.conclusions.map(({ cell }) => Weighted.weight(ctx.N, cell)));
    const intro = `${needText(consumer.ref.cell, quota)}。由结论 ${group.ref.id}，${stripe}`;
    if (sign < 0) {
      return { figure: region.figure, text: `${subject}必为空。<br>` +
        `${intro}至少占 ${used} 点，所以${rest}最多计 ${quota} − ${used} = ${limit} 点。${one}有雷就至少计 ${least} 点。` };
    }
    const capacity = step.bound.terms.reduce((n, [, k]) => n + k, 0);
    return { figure: region.figure, text: `${subject}必为雷。<br>` +
      `${intro}最多占 ${used} 点，所以${rest}至少计 ${quota} − ${used} = ${limit} 点。` +
      `${rest}的容量是 ${capacity} 点；若${one}无雷，最多只剩 ${capacity - least} 点，达不到 ${limit} 点。` };
  }

  // The cover certificate guarantees that removing its candidates leaves
  // disjoint groups inside the budget. Present that check as a local assumption.
  function describeMineCover({ groups, cap, need, candidates }, { marked, names, area, source, squares = false, br = '' }) {
    const assumption = `如果${marked}${candidates.length > 1 ? '都' : ''}没有雷，`;
    const by = groups.every(g => g.ref.kind === 'quad') ? '按 [Q]，' : '';
    const excluded = new Set(candidates);
    const remaining = groups.map(g => g.cells.filter(c => !excluded.has(c)).length);
    const blocked = groups.findIndex((g, i) => remaining[i] < g.need);
    if (blocked >= 0) {
      return `${assumption}${by}${names[blocked]}最多只能放 ${remaining[blocked]} 颗雷，` +
        `但至少需要 ${groups[blocked].need} 颗雷，矛盾。`;
    }
    const list = squares ? '方块 ' + names.map((_, i) => `[${i + 1}]`).join('、') : names.join('、');
    const multiple = groups.length > 1;
    const first = groups[0].need;
    const needs = groups.every(g => g.need === first)
      ? `${list}仍${multiple ? '各' : ''}需要${first === 1 ? '一' : ' ' + first + ' '}颗雷`
      : groups.map((g, i) => `${names[i]}至少需要 ${g.need} 颗雷`).join('，');
    const balance = multiple ? `此时它们剩下的候选格都在${area}，且互不重叠，所以至少需要 ${need} 颗不同的雷。`
      : `此时剩下的候选格都在${area}。`;
    const known = cap.known?.length;
    const deduction = !known ? '' : cap.weighted ? '计入已知雷的权重后，' : `计入已知的 ${known} 颗雷后，`;
    return `${assumption}${by}${needs}。${br}${balance}` +
      `但按${source}，${deduction}只剩 ${cap.quota} 个雷名额，矛盾。`;
  }

  const coverCells = (cover, cell) => cover.containsCell ? [...cover.triggers, cell] : cover.triggers;

  function coverRemainder(budget, excluded) {
    const cells = new Set(excluded);
    return [...budget].filter(c => !cells.has(c));
  }

  function linearCoverQuota({ cap, quota, groups }, candidates, ctx, st) {
    const total = cap.ref.kind === 'total';
    const cells = total ? st.keys() : ctx.adj[cap.ref.cell];
    return {
      groups: groups.map(({ ref, form }) => ({ ref, cells: form.terms.map(([c]) => c), need: 1 })),
      cap: { quota, known: [...cells].filter(c => st[c] === MINE), weighted: !total && ctx.multi },
      need: groups.length, candidates,
    };
  }

  function mineCellLabels(main, lab) {
    const focusCells = new Set(), letters = new Map();
    const name = cell => {
      if (cell === main) return '绿框';
      letters.set(cell, lab.of(cell));
      return `<b>${escHtml(lab.of(cell))}</b> 格`;
    };
    const candidates = cells => {
      const others = cells.filter(c => c !== main);
      const names = others.length <= 2 ? others.map(name) : ['蓝色虚线框标出的格子'];
      if (others.length > 2) others.forEach(c => focusCells.add(c));
      if (cells.includes(main)) names.push('绿框');
      return names.length === 1 ? names[0] : names.slice(0, -1).join('、') + '和' + names.at(-1);
    };
    return { name, candidates, focusCells, letters };
  }

  function renderMineFactCard(proof, step, st, assumedCells, ctx, facts, lab, numbers, number) {
    const info = MineRules.inspect(step, ctx, st, facts);
    const main = proof.target.cell, { fact, rule } = step;
    const { name, candidates, focusCells, letters } = mineCellLabels(main, lab);
    const regionColors = new Map(), clueBadges = new Map(), quadTops = [];
    const paint = (cells, color) => cells.forEach(c => regionColors.set(c, color));
    const clueName = cell => {
      if (!clueBadges.has(cell)) clueBadges.set(cell, caseBadge(clueBadges.size));
      return `线索${clueBadges.get(cell)}（${ctx.clues.find(c => c.cell === cell).value}）`;
    };
    const groupClaim = cells => cells.length === 1 ? `${candidates(cells)}必为雷`
      : `${candidates(cells)}中至少有一颗雷`;
    const reference = id => `结论 ${numbers.get(id)}`;
    const sourceName = ({ kind, cell, top, id }) => {
      if (kind === 'clue') return `${clueName(cell)}的剩余候选格`;
      if (kind === 'total') return '[R] 的剩余候选格';
      if (kind === 'fact') return `${reference(id)}的格组`;
      return `方块 [${quadTops.push(top)}]`;
    };
    const conclusion = `<b>结论 ${number}：</b>`;
    let text;
    if (rule.type === 'clue-comparison') {
      const { small, large, shared, smaller, larger, gap } = info;
      const common = shared.concat(small.known.filter(c => large.known.includes(c)));
      paint(common, 'shared');
      paint(smaller, 'blue');
      paint(larger, 'orange');
      const low = clueName(small.ref.cell), high = clueName(large.ref.cell);
      const blue = regionToken('blue'), orange = regionToken('orange'), subject = name(fact.target);
      const overlap = common.length ? `${low}和${high}都数${regionToken('shared')}，这片区域的雷对两边贡献相同。`
        : `${low}和${high}各数自己的区域。`;
      const known = small.known.length === large.known.length ? '' :
        `各自计入已知雷后，${low}还缺 ${small.quota} 颗雷，${high}还缺 ${large.quota} 颗。`;
      const difference = gap ? `${orange}比${blue}多 ${gap} 颗雷` : `${orange}和${blue}雷数相同`;
      const comparisonText = adjacentClues(ctx.N, small.ref.cell, large.ref.cell)
        ? `${known}将${high}和${low}${known ? '的剩余雷数' : ''}相减，得${difference}。`
        : `${overlap}${known}所以${difference}。`;
      const trigger = fact.cells.length === 1 ? `${candidates(fact.cells)}有雷`
        : `${candidates(fact.cells)}中任意一格有雷`;
      text = `${comparisonText}<br>` +
        `只要${blue}有雷，${orange}就需要至少 ${larger.length} 颗雷，必须填满它的 ${larger.length} 格，其中包括${subject}。<br>` +
        `${conclusion}${trigger}，${subject}就一定有雷。`;
    } else if (rule.type === 'cover') {
      const { cap, groups } = info;
      paint(coverRemainder(cap.cells, info.candidates), 'gold');
      const names = groups.map(g => sourceName(g.ref));
      const source = cap.ref.kind === 'total' ? ' [R] 总雷数' : clueName(cap.ref.cell);
      const squares = groups.every(g => g.ref.kind === 'quad');
      const reason = describeMineCover(info, {
        marked: candidates(fact.cells), names, source, area: regionToken('gold'), br: '<br>', squares,
      });
      text = `${reason}<br>${conclusion}${groupClaim(fact.cells)}。`;
    } else if (rule.type === 'group-source') {
      const { ref } = info.source;
      const prefix = ref.kind === 'quad' ? '按 [Q]，' : '';
      const source = sourceName(ref);
      const remaining = ref.kind === 'quad' ? `这个方块里，只有${candidates(fact.cells)}还可能有雷。` : '';
      text = `${prefix}${source}至少有一颗雷。${remaining}<br>${conclusion}${groupClaim(fact.cells)}。`;
    } else {
      const { source, paths } = info;
      const head = `由${reference(rule.group)}，${groupClaim(source.cells)}。`;
      const lead = fact.cells.length === 1 && fact.cells[0] === main ? '绿框' : fact.cells.map(name).join('、');
      const indirect = paths.filter(r => r.path.length);
      const direct = paths.filter(r => !r.path.length);
      const singleEdge = indirect.length && indirect[0].path.length === 1 &&
        indirect.every(r => r.path.length === 1 && r.path[0].id === indirect[0].path[0].id);
      if (fact.cells.length === 1 && fact.cells[0] === main && direct.length && singleEdge) {
        const other = indirect.length === 1 ? name(indirect[0].start) : candidates(indirect.map(r => r.start)) + '中任意一格';
        text = `${head}即使雷在${other}${indirect.length === 1 ? '' : '里'}，由${reference(indirect[0].path[0].id)}，绿框也有雷。<br>` +
          `${conclusion}<b>绿框必为雷。</b>`;
      } else if (fact.cells.length === 1 && !direct.length && singleEdge) {
        const places = source.cells.length === 2
          ? `在${name(source.cells[0])}还是${name(source.cells[1])}` : '在哪个标出的格子里';
        text = `${head}<br>${conclusion}无论这颗雷${places}，由${reference(indirect[0].path[0].id)} 都能推出<b>${lead}必为雷。</b>`;
      } else {
        const cases = paths.map(({ start, path }) => path.length
          ? `${name(start)}有雷：${path.map(e => `由${reference(e.id)}推出${name(e.target)}有雷`).join('，再')}`
          : `${name(start)}有雷：已经在${lead}中`);
        const result = fact.cells.length === 1 ? `${lead}必为雷` : `${lead}中至少有一颗雷`;
        text = `${head}<br>无论是哪一格有雷，都能推出同一结论：<br>${cases.join('；<br>')}。<br>${conclusion}${result}。`;
      }
    }
    const next = st.slice();
    const newCells = new Set();
    for (const x of step.conclusions || []) {
      next[x.cell] = x.val;
      if (x.cell !== main) newCells.add(x.cell);
    }
    const figure = renderFigure(proof, next, {
      targetCell: main, assumedCells, regionColors, focusCells, letters, clueBadges, quadTops, newCells,
      useCells: new Set(clueBadges.keys()),
    });
    return cardHtml(figure, text, `pmine-${rule.type}`);
  }

  // Keep a negative delta off the page by ordering the larger remaining
  // clue first. With an empty side, only the nonempty sum needs to be shown.
  function nonnegativeDifference(pos, neg, delta, sum, arithmetic, moveAcross = false, wrap = sum) {
    if (!pos.length || !neg.length) {
      return `${sum(pos.length ? pos : neg)} = ${arithmetic}`;
    }
    if (moveAcross) return delta ? `${sum(pos)} = ${delta} + ${sum(neg)}（${arithmetic}）`
      : `${sum(pos)} = ${sum(neg)}`;
    return `${sum(pos)} − ${wrap(neg)} = ${arithmetic}`;
  }

  function describeClueSubtraction(left, right, original, nameClue, sum, { moveAcross, wrap, unit = '点' } = {}) {
    const reverse = original.need < 0;
    const [a, b] = reverse ? [right, left] : [left, right];
    const [pos, neg] = reverse ? [original.neg, original.pos] : [original.pos, original.neg];
    const delta = a.need - b.need;
    const adjusted = [a, b].filter(c => c.need !== c.value);
    const known = adjusted.length ? '扣除已知雷后，' +
      adjusted.map(c => `${nameClue(c.cell)}剩 ${c.value} − ${c.value - c.need} = ${c.need}${unit}`).join('，') + '。' : '';
    const source = `将${nameClue(a.cell)}和${nameClue(b.cell)}${adjusted.length ? '的剩余计数' : ''}相减，得 `;
    const number = `${a.need} − ${b.need} = ${delta}`;
    return `${known}${source}${nonnegativeDifference(pos, neg, delta, sum, number, moveAcross, wrap)}。`;
  }

  function weightedBalance({ pos, neg, need }, sum, wrap = sum) {
    return need < 0 || (!pos.length && neg.length)
      ? nonnegativeDifference(neg, pos, -need, sum, -need, false, wrap)
      : nonnegativeDifference(pos, neg, need, sum, need, false, wrap);
  }

  function weightedProjection(N, cells, { eq, projection: p }) {
    const isGrey = i => Weighted.weight(N, i) === 2;
    const grey = cells.every(isGrey), ordinary = cells.every(i => !isGrey(i));
    const side = p.sign > 0 ? eq.pos : eq.neg, opposite = p.sign > 0 ? eq.neg : eq.pos;
    const rest = side.filter(i => !cells.includes(i)), parity = Math.abs(eq.need) % 2;
    const uniqueParity = n => n >= parity && n < parity + 2;
    const limitIsOne = grey && p.lo === 0 && p.hi === 1;
    const obviousParity = (grey && !opposite.length && rest.length && rest.every(i => !isGrey(i)) &&
        uniqueParity(rest.length) && !limitIsOne) ||
      (ordinary && (rest.length || opposite.length) && p.otherStride === 2 && uniqueParity(cells.length));
    const offset = p.sign * eq.need;
    const oppositeOnly = !rest.length && opposite.length > 0;
    const oppositeMax = p.sign > 0 ? -p.minOther : p.maxOther;
    return { isGrey, grey, ordinary, rest, opposite, obviousParity, limitIsOne, offset, oppositeOnly, oppositeMax };
  }

  const shiftCount = offset => offset ? `，${offset > 0 ? '加上' : '减去'} ${Math.abs(offset)}` : '';

  function weightedTerms(N, cells, nameCell) {
    const grey = cells.filter(i => Weighted.weight(N, i) === 2);
    const ordinary = cells.filter(i => Weighted.weight(N, i) === 1);
    const sum = group => sumOf(group, nameCell);
    return [ordinary.length && sum(ordinary), grey.length && scaledSum(grey, 2, sum)].filter(Boolean).join(' + ') || '0';
  }

  function describeWeightedStep(N, step, info, nameCell, nameClue, br) {
    const { left, right, original, eq, used, projection: p } = info;
    const { cells, value } = step.count;
    const { grey, ordinary, rest, opposite, obviousParity, limitIsOne, offset, oppositeOnly, oppositeMax } = weightedProjection(N, cells, info);
    const terms = group => weightedTerms(N, group, nameCell);
    const wrap = group => group.length > 1 ? `(${terms(group)})` : terms(group);
    const group = terms(cells);
    const parityText = () => {
      const names = cells.map(nameCell).join('、');
      const subject = `${grey ? '灰格' : '未染色格'} ${names}`;
      return `由奇偶性，${subject}${step.conclusions
        ? ` 必${cells.length > 1 ? '全' : ''}为${valText(step.conclusions[0].val)}`
        : ` 恰有 ${grey ? value / 2 : value} 颗雷`}。`;
    };
    if (obviousParity && !right && !used.length) {
      const known = left.value !== left.need ? '扣除已知雷后，' : '';
      return `${nameClue(left.cell)}${known ? ` ${known}` : '的'}未知邻格加权雷数为 ${left.need}，${parityText()}`;
    }
    const clueLine = c => `${nameClue(c.cell)}：${terms(c.cells)} = ${c.value === c.need ? c.need : `${c.value} − ${c.value - c.need} = ${c.need}`}`;
    const adjacent = right && adjacentClues(N, left.cell, right.cell);
    const lines = adjacent ? [] : [clueLine(left) + (right ? '；' + clueLine(right) : '') + '。'];
    if (adjacent) {
      lines.push(describeClueSubtraction(left, right, original, nameClue, terms, { moveAcross: oppositeOnly && !used.length, wrap }));
    } else if (right) {
      const shared = left.cells.filter(i => right.cells.includes(i));
      lines.push(shared.length ? `相减抵消共有格 ${terms(shared)}，得 ${weightedBalance(original, terms, wrap)}。`
        : `两式相减，得 ${weightedBalance(original, terms, wrap)}。`);
    }
    if (used.length) {
      const counts = used.map(f => `结论 ${f.id}（${terms(f.cells)} = ${f.value}）`).join('、');
      lines.push(`代入${counts}，得 ${weightedBalance(eq, terms, wrap)}。`);
    }

    if (obviousParity) return [...lines, parityText()].join(br);
    if (limitIsOne) {
      lines.push(`${group} 至多为 1；灰格有雷就贡献 2，所以 ${group} = 0。`);
    } else if (rest.length || opposite.length) {
      const parityReason = grey ? '灰格贡献只能是偶数，' : p.otherStride === 2
        ? `其余格子的加权和为偶数，因此这组的加权和为${eq.need % 2 ? '奇' : '偶'}数，` : '';
      const range = oppositeOnly
        ? `另一组可计 0 至 ${oppositeMax} 点${shiftCount(offset)}`
        : !opposite.length ? `其余格可计 0 至 ${p.sign > 0 ? p.maxOther : -p.minOther} 点`
          : p.minOther === p.maxOther ? `其余项的和为 ${p.minOther}`
          : `其余项的和介于 ${p.minOther} 与 ${p.maxOther} 之间`;
      lines.push(p.lo === p.hi ? `${range}，结合本组容量，得 ${group} = ${value}。`
        : `${range}，得 ${p.lo} ≤ ${group} ≤ ${p.hi}；${parityReason}所以 ${group} = ${value}。`);
    }
    if (step.conclusions) {
      lines.push(`所以 ${cells.map(nameCell).join('、')} 必${cells.length > 1 ? '全' : ''}为${valText(step.conclusions[0].val)}。`);
    } else if (grey) {
      lines.push(`即 ${sumOf(cells, nameCell)} = ${value / 2}：这组灰格恰有 ${value / 2} 颗雷。`);
    } else if (ordinary) {
      lines.push(`这组未染色格恰有 ${value} 颗雷。`);
    } else {
      lines.push(`这组的加权和是 ${value}。`);
    }
    return lines.join(br);
  }

  const WEIGHTED_GROUP_COLORS = ['violet', 'mint', 'rose', 'gold', 'indigo', 'lime'];
  const PROOF_REGION_NAMES = {
    violet: '紫区', mint: '青区', rose: '粉区', gold: '金区', indigo: '靛区', lime: '绿区',
    blue: '蓝区', orange: '橙区', shared: '条纹区',
  };
  const regionToken = (color, text = PROOF_REGION_NAMES[color], target = false) =>
    `<span class="wr-token wr-${color}${target ? ' wr-target' : ''}">${escHtml(text)}</span>`;
  const FORMULA_COLORS = ['blue', 'orange', 'violet', 'mint', 'gold', 'shared', 'rose', 'indigo', 'lime'];
  const unitTerms = cells => cells.map(c => [c, 1]);

  // Partition by coefficient in every source and membership in every result.
  // Cells of one region can then be combined and cancelled as one operand.
  function formulaRegions(forms, target, palette = FORMULA_COLORS, options = {}) {
    const normalize = options.normalize || ((_, k) => k);
    const traces = new Map();
    forms.forEach((terms, i) => {
      for (const [c, k] of terms) {
        if (!traces.has(c)) traces.set(c, []);
        traces.get(c).push(`${i}:${normalize(c, k)}`);
      }
    });
    const regions = new Map(), byCell = new Map();
    for (const [c, signature] of traces) {
      const key = signature.join(',') + (c === target && options.isolateTarget ? ':target' : '');
      if (!regions.has(key)) regions.set(key, { cells: [], index: regions.size });
      const region = regions.get(key);
      region.cells.push(c);
      byCell.set(c, region);
    }
    const regionColors = new Map(), regionMarks = new Map(), seenColors = new Set();
    const arranged = [...regions.values()];
    if (options.rank) arranged.sort((a, b) => options.rank(a.cells) - options.rank(b.cells));
    for (const region of arranged) {
      const { index, cells } = region;
      const singleTarget = cells.length === 1 && cells[0] === target;
      const prefer = options.color?.(cells);
      const color = options.color
        ? (prefer && !seenColors.has(prefer) ? prefer : palette.find(c => !seenColors.has(c)) || palette[index % palette.length])
        : palette[index % palette.length];
      seenColors.add(color);
      const mark = regions.size <= palette.length ? PROOF_REGION_NAMES[color][0] : String(index + 1);
      const name = singleTarget ? (options.targetName || '绿框') : regions.size <= palette.length ? PROOF_REGION_NAMES[color] : `区 ${mark}`;
      Object.assign(region, { color, mark, name, singleTarget });
      region.token = regionToken(color, name, singleTarget);
      cells.forEach(c => {
        regionColors.set(c, color);
        if (!singleTarget) regionMarks.set(c, mark);
      });
    }
    const parts = terms => {
      const buckets = new Map();
      for (const [cell, coeff] of terms) {
        const k = normalize(cell, coeff);
        const region = byCell.get(cell);
        if (!buckets.has(region)) buckets.set(region, { k, size: 0 });
        const part = buckets.get(region);
        if (part.k !== k) throw new Error('区域内的格子在同一算式中系数不一致');
        part.size++;
      }
      return [...buckets].map(([region, { k, size }]) => {
        if (size !== region.cells.length) throw new Error('算式只引用了区域的部分格子');
        return { token: region.token, k };
      });
    };
    const groupParts = cells => parts(unitTerms(cells)).map(p => p.token);
    return {
      figure: { regionColors, regionMarks },
      regions: arranged,
      summands: terms => parts(terms).map(({ k, token }) => k === 1 ? token : `${k} × ${token}`),
      group: cells => groupParts(cells).join('、'),
      sum: cells => groupParts(cells).join(' + ') || '0',
      parts: groupParts,
    };
  }

  function formulaDetails(figure, text, summary = '逐格算式') {
    return `<details class="wr-details"><summary>${summary}</summary><div class="wr-detail-body"><div>${figure}</div><div>${text}</div></div></details>`;
  }

  function describeWeightedRegions(proof, step, info, shared, established, nameClue) {
    const { left, right, original, eq, used, projection: p } = info;
    const { cells, value } = step.count;
    const { grey, ordinary, rest, opposite, obviousParity, limitIsOne, offset, oppositeOnly, oppositeMax } = weightedProjection(proof.N, cells, info);
    const colors = new Map();
    const paint = (group, color) => group.forEach(c => colors.set(c, color));
    const stepColor = id => WEIGHTED_GROUP_COLORS[(id - 1) % WEIGHTED_GROUP_COLORS.length];
    const targetOnly = cells.length === 1 && cells[0] === proof.target.cell;
    // Keep the side whole when its count is used directly. The green outline singles out the target.
    const mergeTarget = targetOnly && !opposite.length && (obviousParity || (limitIsOne && Math.abs(eq.need) === 1));
    paint(shared, 'shared');
    paint(eq.pos, 'blue');
    paint(eq.neg, 'orange');
    for (const f of used) paint(f.cells, stepColor(f.id));
    if (!mergeTarget) paint(cells, stepColor(step.id));

    const tokens = group => [...new Set(group.map(c => colors.get(c)))].map(color => regionToken(color));
    const region = group => tokens(group).join('与');
    const sum = group => {
      const names = tokens(group);
      return names.length > 1 ? '(' + names.join(' + ') + ')' : names[0] || '0';
    };
    const clue = c => nameClue(c.cell);
    const remaining = c => `${clue(c)}扣除已知雷的 ${c.value - c.need} 点后余 ${c.need}`;
    const groupRef = targetOnly && step.conclusions ? '绿框格' : region(cells);
    const result = step.conclusions ? `${groupRef}必${cells.length > 1 ? '全' : ''}为${valText(step.conclusions[0].val)}`
      : grey ? `${groupRef}恰有 ${value / 2} 颗雷（计 ${value}）`
      : ordinary ? `${groupRef}恰有 ${value} 颗雷` : `${groupRef}计 ${value}`;
    const lines = [];
    if (right) {
      if (adjacentClues(proof.N, left.cell, right.cell)) {
        const replaceNegative = used.length === 1 && original.neg.length > 0 && !eq.neg.length;
        lines.push(describeClueSubtraction(left, right, original, nameClue, sum, {
          moveAcross: (oppositeOnly && !used.length) || replaceNegative,
        }));
      } else {
        const adjusted = [left, right].filter(c => c.value !== c.need).map(remaining);
        if (adjusted.length) lines.push(adjusted.join('，') + '。');
        const compare = shared.length ? `都数了${regionToken('shared')}，相减时这片抵消` : '没有共有的未知格，可直接相减';
        lines.push(`${clue(left)}和${clue(right)}${compare}：${weightedBalance(original, sum)}。`);
      }
    } else {
      if (!used.length && !step.conclusions && cells.length === left.cells.length) {
        const known = left.value - left.need;
        const deduction = known ? '扣除已知雷后，' : '的';
        const arithmetic = known ? `${left.value} − ${known} = ${value}` : value;
        return { colors, lines: [`${clue(left)}${deduction}剩余 ${cells.length} 格（${region(cells)}）恰好计 ${arithmetic} 点。`] };
      }
      const total = `${left.value === left.need ? clue(left) : remaining(left)}：${region(left.cells)}合计 ${left.need}`;
      if (obviousParity && !used.length) return { colors, lines: [`${total}，由奇偶性，${result}。`] };
      lines.push(total + '。');
    }
    if (used.length) {
      const prior = used.map(f => `结论 ${f.id} 已知${region(f.cells)}${f.cells.length < established.get(f.id).cells.length
        ? '的剩余未知格' : ''}计 ${f.value}`).join('，');
      let after = weightedBalance(eq, sum);
      if (used.length === 1) {
        const [f] = used;
        const positive = original.pos.includes(f.cells[0]);
        if (!eq.pos.length && positive) {
          after = `${region(eq.neg)}计 ${f.value} ${original.need < 0 ? '+' : '−'} ${Math.abs(original.need)} = ${-eq.need}`;
        } else if (!eq.neg.length) {
          const arithmetic = original.need < 0 ? `${f.value} − ${-original.need}`
            : `${original.need} ${positive ? '−' : '+'} ${f.value}`;
          after = `${region(eq.pos)}计 ${arithmetic} = ${eq.need}`;
        }
      }
      lines.push(`${prior}，所以${after}。`);
    }
    if (obviousParity) {
      lines.push(`由奇偶性，${result}。`);
    } else if (limitIsOne) {
      const bound = mergeTarget ? '绿框是灰格' : `${groupRef}至多计 1`;
      lines.push(`${bound}，有雷就计 2，所以${result}。`);
    } else {
      if (rest.length || opposite.length) {
        const range = p.lo === p.hi ? String(p.lo) : `${p.lo}～${p.hi}`;
        const otherPos = p.sign > 0 ? rest : opposite, otherNeg = p.sign > 0 ? opposite : rest;
        const limit = oppositeOnly
          ? `${region(opposite)}可计 0～${oppositeMax} 点${shiftCount(offset)}`
          : opposite.length
          ? `${sum(otherPos)} − ${sum(otherNeg)} 的范围是 ${p.minOther}～${p.maxOther}`
          : `${region(rest)}最多计 ${p.sign > 0 ? p.maxOther : -p.minOther}`;
        const parity = p.lo === p.hi ? '' : grey ? '，其中只有偶数可取'
          : p.otherStride === 2 ? `，其中只有${eq.need % 2 ? '奇' : '偶'}数可取` : '';
        lines.push(`${limit}，所以${groupRef}只能计 ${range}${parity}。`);
      }
      lines.push(`${result}。`);
    }
    return { colors, lines };
  }

  function renderWeightedCard(proof, step, st, assumedCells, ctx, established, lab, clueLabels) {
    const info = Weighted.inspect(step, ctx, st, established);
    const clues = [info.left, info.right].filter(Boolean);
    const badges = new Map(clues.map(c => [c.cell, clueLabels.get(c.cell)]));
    const shared = info.right ? info.left.cells.filter(c => info.right.cells.includes(c)) : [];
    const letters = new Map(clues.flatMap(c => c.cells.map(i => [i, lab.of(i)])));
    const next = st.slice();
    for (const x of step.conclusions || []) next[x.cell] = x.val;
    const opts = {
      targetCell: proof.target.cell, assumedCells, useCells: new Set(badges.keys()), clueBadges: badges,
      newCells: new Set((step.conclusions || []).map(x => x.cell)),
    };
    const nameClue = c => `线索${badges.get(c)}（${clues.find(x => x.cell === c).value}）`;
    const detailFigure = renderFigure(proof, next, {
      ...opts, letters, outlineUnmarkedLetters: true, sharedCells: new Set(shared),
      boundCells: step.conclusions ? null : new Set(step.count.cells),
    });
    const detailText = describeWeightedStep(ctx.N, step, info, c => `<b>${escHtml(lab.of(c))}</b>`, nameClue, '<br>');
    const { colors, lines } = describeWeightedRegions(proof, step, info, shared, established, nameClue);
    const figure = renderFigure(proof, next, { ...opts, regionColors: colors });
    const details = formulaDetails(detailFigure, detailText);
    return conclusionCard(figure, step.id, lines, 'pweighted', details);
  }

  const overlapRegions = { shared: 'shared', from: 'orange', rest: 'violet' };
  const isWeightedStep = s => s.kind === 'weighted-count' || s.kind === 'weighted-overlap';
  const isParityStep = s => s.kind === 'weighted-parity';

  const parityWord = value => value ? '奇数' : '偶数';
  const parityRuleText = '先扣去已知雷；染色格有雷只加 2 点，所以余点的奇偶只看未染色未知格。';
  const parityClueText = (clue, nameClue) => clue.liar
    ? `${nameClue(clue)}实际值与显示值奇偶相反${clue.need === clue.value ? '' : `，扣除已知的 ${clue.value - clue.need} ${clue.multi ? '点' : '颗雷'}`}，剩余的${clue.multi ? '点数' : '雷数'}为${parityWord(clue.parity)}`
    : `${nameClue(clue)}${clue.need === clue.value
    ? '是' : `扣除已知雷后剩 ${clue.need} 点，是`}${parityWord(clue.parity)}`;
  const paritySourceText = (clue, nameClue, names) =>
    `${parityClueText(clue, nameClue)}，所以 ${names(clue.cells)} 的雷数为${parityWord(clue.parity)}。`;

  function describeParityStep(step, info, nameCell, nameClue, view = null) {
    const names = cells => cells.map(nameCell).join('、');
    const relation = value => value ? '一雷一空' : '同雷同空';
    const source = (info.links || info.sources || [info.clue])[0];
    const ruleText = source.liar
      ? '[L] 线索加 1 和减 1 得到的数奇偶相同。' + (source.multi ? parityRuleText : '')
      : parityRuleText;
    const unknown = source.multi ? '未染色未知格' : '未知邻格';
    if (info.links) {
      const lines = [ruleText];
      for (const [i, clue] of info.links.entries()) {
        const pair = names(info.path.slice(i, i + 2));
        lines.push(`${parityClueText(clue, nameClue)}，它的${unknown}只有 ${pair}，所以两格${relation(clue.parity)}。`);
      }
      if (info.links.length > 1) {
        const flips = info.links.filter(c => c.parity).length;
        const reason = flips ? `沿链每遇到「一雷一空」就换一次状态，一共换 ${flips} 次，所以` : '串起这些关系，';
        lines.push(`${reason}${names(step.parity.cells)} ${relation(step.parity.value)}。`);
      }
      return lines;
    }
    const { cells, value } = step.parity;
    if (info.sources) {
      const lines = [ruleText];
      const group = view && cells.length > 1 ? view.group : names(cells);
      if (!view || info.sources.length === 1) {
        lines.push(...info.sources.map(c => paritySourceText(c, nameClue, names)));
      }
      if (info.sources.length > 1) {
        const odd = info.sources.filter(c => c.parity).length;
        lines.push(`把这 ${info.sources.length} 条线索的${source.multi ? '余点' : '剩余雷数'}相加，其中 ${odd} 条余奇数，总和为${parityWord(value)}。`);
        lines.push(`同一格每出现两次，合计只贡献 0 或 2 ${source.multi ? '点' : '颗雷'}，可以成对划掉。`);
        if (info.canceled.length) {
          const canceled = view ? view.canceled : names(info.canceled);
          lines.push(`${canceled}各出现偶数次，全部划掉。`);
        }
        lines.push(`剩下 ${group} 各出现一次，因此这组的雷数为${parityWord(value)}。`);
      }
      if (step.conclusions) lines.push(`只有一格，所以 ${group} 必为${valText(value)}。`);
      return lines;
    }
    const subject = nameCell(step.parity.cells[0]);
    const { clue, group } = info;
    const groupRef = view && group.cells.length > 2 ? view.group : names(group.cells);
    const count = group.cells.length === 2
      ? ` ${relation(group.value)}，${group.value ? '恰有 1 颗雷' : '合计 0 或 2 颗雷'}`
      : ` 的雷数为${parityWord(group.value)}`;
    const neighbors = view && group.cells.length > 2 ? `${groupRef} 和 ${subject}` : names(clue.cells);
    return [
      `${parityClueText(clue, nameClue)}，${unknown}只有 ${neighbors}。`,
      `由结论 ${step.rule.from}，${groupRef}${count}。要凑成${parityWord(clue.parity)}，${subject} 必为${valText(step.parity.value)}。`,
    ];
  }

  function renderParityCard(proof, step, st, assumedCells, info, lab, clueLabels) {
    const { name, letters } = mineCellLabels(proof.target.cell, lab);
    const usedClues = info.links || info.sources || [info.clue];
    const badges = new Map(usedClues.map(c => [c.cell, clueLabels.get(c.cell)]));
    const nameClue = c => `线索${badges.get(c.cell)}（${c.value}）`;
    const nameCell = c => c === proof.target.cell ? '绿框格' : name(c);
    const group = info.group?.cells || step.parity.cells;
    const canceled = info.canceled || info.path?.filter(c => !group.includes(c)) || [];
    const regionColors = new Map(canceled.map(c => [c, 'shared']));
    for (const c of group) if (c !== proof.target.cell || !step.conclusions) regionColors.set(c, 'violet');
    const lines = describeParityStep(step, info, nameCell, nameClue, {
      group: regionToken('violet'), canceled: regionToken('shared'),
    });
    const next = st.slice();
    for (const x of step.conclusions || []) next[x.cell] = x.val;
    const opts = {
      targetCell: proof.target.cell, assumedCells, regionColors,
      useCells: new Set(badges.keys()), clueBadges: badges, newCells: new Set((step.conclusions || []).map(x => x.cell)),
    };
    const figure = renderFigure(proof, next, { ...opts, letters });
    let details = '';
    if (info.sources?.length > 1) {
      const names = cells => cells.map(nameCell).join('、');
      const text = info.sources.map(c => paritySourceText(c, nameClue, names)).join('<br>');
      details = formulaDetails(renderFigure(proof, next, { ...opts, letters }), text, '逐条核对线索');
    }
    return conclusionCard(figure, step.id, lines, 'pweighted pweighted-parity', details);
  }

  function describeWeightedOverlap(N, step, info, nameClue, nameRegion, nameCell) {
    const { source, clue, from, sourceValues, clueValues, common, transfer, group, conclusions } = info;
    const { region } = step.rule;
    const a = nameClue(source.cell), b = nameClue(clue.cell);
    const s = nameRegion('shared', a), f = nameRegion('from', a), r = nameRegion('rest', b);
    const need = c => c.need === c.value ? c.need : `${c.value} − ${c.value - c.need} = ${c.need}`;
    const lines = [];
    if (nameCell) {
      for (const [c, name] of [[source, a], [clue, b]]) {
        lines.push(`${name}：${weightedTerms(N, c.cells, nameCell)} = ${need(c)}。`);
      }
    } else {
      const known = [[source, a], [clue, b]].filter(([c]) => c.need !== c.value)
        .map(([c, name]) => `${name}扣除已知雷后剩 ${need(c)} 点`);
      if (known.length) lines.push(known.join('，') + '。');
    }
    const val = conclusions[0].val;
    const end = `${nameRegion(region, region === 'from' ? a : b)}必${group.cells.length === 1 ? '' : '全'}为${valText(val)}。`;
    if (transfer) {
      const { lower, room, restMax, sharedMin } = transfer;
      lines.push(from.cells.length
        ? `${a}中，${f}最多计 ${from.cap} 点，所以${s}至少计 ${source.need} − ${from.cap} = ${lower} 点。`
        : `${a}的剩余邻格都在${s}，所以${s}计 ${lower} 点。`);
      const parity = room !== restMax ? `；${r}都是灰格，只能计偶数，所以最多计 ${restMax} 点` : '';
      lines.push(`这样${b}最多给${r}留下 ${clue.need} − ${lower} = ${room} 点${parity}。`);
      lines.push(`所以${s}至少计 ${clue.need} − ${restMax} = ${sharedMin} 点，已达到该区上限，${end}`);
    } else {
      const options = values => values.join(' 或 ');
      lines.push(`${a}允许${s}计 ${options(sourceValues)} 点；${b}允许${s}计 ${options(clueValues)} 点。`);
      const points = common[0];
      const sharedResult = `两条线索都允许的只有 ${points} 点`;
      if (region === 'shared') lines.push(`${sharedResult}，${end}`);
      else {
        const c = region === 'from' ? source : clue;
        const area = region === 'from' ? f : r;
        lines.push(`${sharedResult}，所以${area}计 ${c.need} − ${points} = ${c.need - points} 点，${end}`);
      }
    }
    if (nameCell) lines.push(`${conclusions.map(x => nameCell(x.cell)).join('、')} 必${group.cells.length > 1 ? '全' : ''}为${valText(val)}。`);
    return lines;
  }

  const plainOverlapRegion = (region, name) => region === 'shared' ? '共有格' : `${name}的独有格`;

  function renderWeightedOverlapCard(proof, step, st, assumedCells, ctx, lab, clueLabels, number) {
    const info = Weighted.inspectOverlap(step, ctx, st);
    const clues = [info.source, info.clue];
    const badges = new Map(clues.map(c => [c.cell, clueLabels.get(c.cell)]));
    const nameClue = c => `线索${badges.get(c)}（${clues.find(x => x.cell === c).value}）`;
    const next = st.slice();
    for (const x of step.conclusions) next[x.cell] = x.val;
    const opts = {
      targetCell: proof.target.cell, assumedCells, useCells: new Set(badges.keys()), clueBadges: badges,
      newCells: new Set(step.conclusions.map(x => x.cell)),
    };
    const regionColors = new Map(Object.entries(overlapRegions).flatMap(([k, color]) => info[k].cells.map(i => [i, color])));
    const figure = renderFigure(proof, next, { ...opts, regionColors });
    const lines = describeWeightedOverlap(ctx.N, step, info, nameClue, k => regionToken(overlapRegions[k]));
    const letters = new Map(clues.flatMap(c => c.cells.map(i => [i, lab.of(i)])));
    const detailFigure = renderFigure(proof, next, {
      ...opts, letters, outlineUnmarkedLetters: true, sharedCells: new Set(info.shared.cells),
    });
    const detail = describeWeightedOverlap(ctx.N, step, info, nameClue, plainOverlapRegion, c => `<b>${escHtml(lab.of(c))}</b>`);
    return conclusionCard(figure, number, lines, 'pweighted', formulaDetails(detailFigure, detail.join('<br>')));
  }

  function diffEquations(d, nameSum, clue1, clue2, br, region) {
    const b = nameSum(d.B), s = nameSum(d.S);
    const intro = region ? '两条线索剩余的雷数：' : '格子的雷值：有雷为 1，无雷为 0。扣除已确定的雷：';
    const wrap = cells => (region ? region.parts(cells).length : cells.length) > 1 ? `(${nameSum(cells)})` : nameSum(cells);
    if (d.adjacent) {
      const left = { ...d.c2, need: d.r2 }, right = { ...d.c1, need: d.r1 };
      const diff = { pos: d.B, neg: d.A, need: d.r2 - d.r1 };
      return describeClueSubtraction(left, right, diff, c => c === left.cell ? clue2 : clue1, nameSum, { wrap, unit: '颗' });
    }
    return intro + br +
      `${clue1}：${nameSum([...d.A, ...d.S])} = ${d.r1}；${clue2}：${nameSum([...d.B, ...d.S])} = ${d.r2}。${br}` +
      `${d.S.length ? `共有格 ${s} 相减抵消，` : '两式相减，'}独有格满足：${b} − ${wrap(d.A)} = ${d.r2 - d.r1}。`;
  }

  function describeClueDiff(d, nameCell, nameCells, clue1, clue2, br, region) {
    const nameSum = region ? region.sum : cells => sumOf(cells, nameCell);
    const a = nameSum(d.A), b = nameSum(d.B), s = nameSum(d.S), delta = d.r2 - d.r1;
    let reason;
    if (d.A.length && d.B.length && (delta === d.nB || delta === -d.nA)) {
      const [full, empty, size, remain] = delta === d.nB ? [b, a, d.nB, d.r1] : [a, b, d.nA, d.r2];
      reason = `要达到这个差值，只能一边取最大值、另一边取 0：${full} = ${size}，${empty} = 0。`;
      if (d.forced.S != null) reason += `代回得 ${s} = ${remain}。`;
    } else if (d.S.length) {
      reason = `两条线索的独有格分别只能放 0～${d.nA} 和 0～${d.nB} 颗雷。代入两式，得 ${d.sMin} ≤ ${s} ≤ ${d.sMax}；` +
        `独有格的雷数分别是 ${d.r1} − (${s}) 和 ${d.r2} − (${s})。`;
    } else {
      reason = '两组没有共有格，直接用各自线索的余量。';
    }
    const groups = ['A', 'B', 'S'].filter(key => d.forced[key] != null).map(key =>
      `${nameCells(d[key])} 必${d[key].length > 1 ? '全' : ''}为${valText(d.forced[key])}`);
    return diffEquations(d, nameSum, clue1, clue2, br, region) + br + reason + br + `所以 ${groups.join('；')}。`;
  }

  function describeQuadDiffCover(info, cell, nameCell, clue1, clue2, br, region) {
    const { d, groups, hits, targetHits, maxRepeat } = info;
    const nameSum = region ? region.sum : cells => sumOf(cells, nameCell);
    const t = nameCell(cell), a = nameSum(d.A);
    const rest = d.B.filter(c => c !== cell), capacity = rest.length;
    const compare = rest.length ? `其余独有格 ${nameSum(rest)} ≤ ${capacity}，所以 ` : '因此 ';
    const comparesTo = (region ? region.parts(d.A).length > 1 : d.A.length > 1) ? `(${a})` : a;
    const first = diffEquations(d, nameSum, clue1, clue2, br, region) + br + compare + `${t} ≥ ${comparesTo}。`;
    const extra = [...hits].filter(([, k]) => k > 1);
    const repeats = (region ? region.summands(extra.map(([c, k]) => [c, k - 1]))
      : extra.map(([i, k]) => scaledSum([i], k - 1, nameSum))).join(' + ');
    const targetSum = targetHits ? scaledSum([cell], targetHits, nameSum) : '';
    const extras = [repeats, targetSum].filter(Boolean).join(' + ');
    const squares = groups.map((g, i) => `[${i + 1}] ${nameSum(g)} ≥ 1`).join('；');
    const source = [...d.A, ...d.S].sort((a, b) => a - b);
    const known = d.m1 ? `${d.c1.value} − ${d.m1} = ${d.r1}` : d.r1;
    const squareForms = groups.map(g => ({ form: { terms: g.map(i => [i, 1]), min: 1 } }));
    const cap = { form: { terms: source.map(i => [i, -1]), min: -d.r1 } };
    const omitted = source.filter(i => !hits.has(i));
    const omitExplanation = omitted.length
      ? `未被方块计入的邻格 ${nameSum(omitted)} ≥ 0，所以 ${extras} ≥ ${groups.length - d.r1}。${br}` : '';
    const repBound = extra.length
      ? `重复计入的 ${repeats} ${extra.length === 1 && d.A.length === 1 ? '=' : '≤'} ${scaledSum(d.A, maxRepeat, nameSum)} ≤ ${scaledSum([cell], maxRepeat, nameSum)}，故 `
      : '故 ';
    const second = `按 [Q] 无方，每个编号的 2×2 框至少一雷：${br}${squares}。${br}` +
      `${clue1}的未知邻格和是 ${nameSum(source)} = ${known}。${br}` +
      describeSquareSubtraction(squareForms, [cap], [clue1], nameCell, br, region) + br + omitExplanation + repBound +
      `${scaledSum([cell], targetHits + maxRepeat, nameSum)} ≥ 1，所以 ${t} = 1，目标格必为雷。`;
    return [first, second];
  }

  function describeQuadQuotaConflict(info, clue, nameCell, clueName, br, region) {
    const { groups, need } = info;
    const nameSum = region ? region.sum : cells => sumOf(cells, nameCell);
    const sources = groups.map((g, i) => `[${i + 1}] ${nameSum(g)}${g.length === 1 ? ' 必为雷' : ' ≥ 1'}`);
    const known = clue.value - need;
    return `矛盾：按 [Q] 无方，每个编号方块至少一雷：${br}${sources.join('；')}。${br}` +
      `这些候选格互不重叠，且都在${clueName}的邻格里。它已经有 ${known} 颗雷，只剩 ${clue.value} − ${known} = ${need} 颗，` +
      `而方块至少需要 ${groups.length} 颗（${groups.length} > ${need}）。`;
  }

  function describeCountStep(step, ctx, st, bounds, nameCells, nameClue, nameResult, nameSum, br, region) {
    const isBound = step.kind === 'bound';
    const refs = isBound ? step.rule.from : [step.rule.from];
    const parents = refs.map(ref => Count.read(ref, ctx, st, bounds));
    const describe = (p, i) => {
      const ref = refs[i];
      if (ref.kind === 'total') return `按 [R]，全盘共 ${ctx.total} 颗雷，已确定 ${ctx.total - p.value} 颗，还剩 ${p.value} 颗`;
      const group = nameCells(p.cells);
      if (ref.kind === 'quad') return `按 [Q]，方块的候选格 ${group} ${countWords(p)}`;
      if (ref.kind === 'clue') return `线索${nameClue(ref.cell)}的未知邻格 ${group} 恰有 ${p.value} 颗雷`;
      if (ref.kind === 'bound') return `由结论 ${ref.id}，${group} ${countWords(p)}`;
      return `${group} 共 ${p.cells.length} 格，至多容纳 ${p.value} 颗雷`;
    };
    const sources = parents.map(describe).join('；');
    if (!isBound) {
      const cells = nameCells(step.conclusions.map(c => c.cell));
      return `${sources}，所以 ${cells} ${step.conclusions[0].val === MINE ? '必为雷' : '必为空'}。`;
    }
    const b = step.bound, first = parents[0].value;
    const sum = parents.slice(1).reduce((s, p) => s + p.value, 0);
    let reason;
    if (step.rule.type === 'sum') {
      reason = '这些格组互不重叠，雷数界限可以直接相加';
    } else if (step.rule.type === 'remainder') {
      if (refs[0].kind === 'total' && b.value === 0 && parents.length > 1) {
        reason = parents.length === 2 ? '这个格组占满了剩下的雷' : '这些格组互不重叠，合起来占满了剩下的雷';
      } else if (parents.length === 1) reason = '所求格组包含在这条线索的邻格内，沿用它的雷数上限';
      else if (b.side === 'max') reason = `从上限 ${first} 里扣除其他不重叠格组至少占用的 ${sum} 颗雷`;
      else reason = `这组至少要有 ${first} 颗雷，其他格合计最多容纳 ${sum} 颗`;
    } else {
      const prefix = region ? `${sources}。` : `${sources}。${br}格子的雷值：有雷为 1，无雷为 0。`;
      const result = `所以${nameResult(b.cells)}${countWords(b)}。`;
      const wrap = cells => region && region.parts(cells).length <= 1 ? nameSum(cells) : `(${nameSum(cells)})`;
      const times = (cells, k) => region ? (k === 1 ? nameSum(cells) : `${k} × ${wrap(cells)}`)
        : scaledSum(cells, k, nameSum);
      if (b.side === 'max') {
        const caps = parents.slice(0, -1), needed = parents.at(-1), k = caps.length;
        const shared = times(b.cells, k);
        const other = wrap(needed.cells);
        const combined = caps.map(p => wrap(p.cells)).join(' + ');
        const limit = caps.map(p => p.value).join(' + ');
        const room = caps.reduce((total, p) => total + p.value, 0) - needed.value;
        const equals = k === 2 && needed.cells.length === caps[0].cells.length + caps[1].cells.length - 2 * b.cells.length;
        return `${prefix}${br}共有格 ${nameCells(b.cells)} 在每组里都算一遍，共计 ${k} 次；${k === 2 ? '独有格' : '共有格以外的'} ${nameCells(needed.cells)} 至少算一次。${br}` +
          `${shared} + ${other} ${equals ? '=' : '≤'} ${combined} ≤ ${limit}。${br}` +
          `扣掉 ${other} ≥ ${needed.value}，得 ${shared} ≤ ${limit} − ${needed.value} = ${room}。${br}` +
          `除以 ${k} 并向下取整，得 ${nameSum(b.cells)} ≤ ${b.value}，${result}`;
      }
      const [a, c, cap] = parents;
      const union = step.rule.via === 'union', k = union ? 1 : 2;
      const shared = times(b.cells, k);
      const base = wrap(cap.cells), sum = a.value + c.value;
      const left = a.cells.filter(cell => !b.cells.includes(cell)), right = c.cells.filter(cell => !b.cells.includes(cell));
      const split = `第一组独有格：${nameCells(left) || '无'}；第二组独有格：${nameCells(right) || '无'}；共有格：${nameCells(b.cells)}。`;
      return `${prefix}${split}${br}两组相加时，共有格算两次。${br}` +
        `${wrap(a.cells)} + ${wrap(c.cells)} = ${base} + ${shared} ≥ ${sum}。${br}` +
        `${union ? '并集' : '两组独有格合计'} ${base} ≤ ${cap.value}，相减得 ${shared} ≥ ${sum} − ${cap.value} = ${sum - cap.value}。${br}` +
        (union ? result : `除以 2 并向上取整，得 ${nameSum(b.cells)} ≥ ${b.value}，${result}`);
    }
    return `${sources}。${reason}，所以${nameResult(b.cells)}${countWords(b)}。`;
  }

  function renderCountCard(proof, step, st, assumedCells, ctx, bounds) {
    const isBound = step.kind === 'bound';
    const refs = isBound ? step.rule.from : [step.rule.from];
    const cells = isBound ? step.bound.cells : step.conclusions.map(c => c.cell);
    const parents = refs.map(ref => Count.read(ref, ctx, st, bounds));
    const hasOneMine = fact => fact.side === 'min' && fact.value === 1 && fact.cells.length > 1;
    const groupRegions = parents.filter(hasOneMine).map(fact => fact.cells);
    const purpleResult = isBound && hasOneMine(step.bound);
    if (purpleResult) groupRegions.push(cells);
    const lab = labeler([...cells, ...parents.flatMap((p, i) =>
      refs[i].kind === 'total' && step.rule.type !== 'intersection' ? [] : p.cells)]);
    const use = [...new Set(refs.filter(r => r.kind === 'clue').map(r => r.cell))];
    const badges = new Map(use.map((c, i) => [c, caseBadge(i)]));
    const next = st.slice();
    for (const x of step.conclusions || []) next[x.cell] = x.val;
    const figure = renderFigure(proof, next, {
      targetCell: proof.target.cell, assumedCells, letters: lab.map,
      useCells: new Set(use), clueBadges: badges,
      groupRegions, outlineUnmarkedLetters: true, boundCells: isBound && !purpleResult ? new Set(cells) : null,
      newCells: new Set((step.conclusions || []).map(x => x.cell)),
    });
    const title = isBound ? `<b>结论 ${step.id}：</b>` : '';
    const text = describeCountStep(step, ctx, st, bounds,
      cells => lettersList(cells, lab), c => `<b>${badges.get(c)}</b>`,
      cells => purpleResult ? `紫框里的 ${lettersList(cells, lab)} ` : '蓝框',
      cells => sumOf(cells, c => `<b>${escHtml(lab.of(c))}</b>`), '<br>');
    if (step.rule.type !== 'intersection') return cardHtml(figure, title + text);
    const region = formulaRegions([cells, ...parents.map(p => p.cells)].map(unitTerms), proof.target.cell,
      ['shared', 'blue', 'orange', ...FORMULA_COLORS.filter(c => !['shared', 'blue', 'orange'].includes(c))]);
    const colorFigure = renderFigure(proof, next, {
      targetCell: proof.target.cell, assumedCells, useCells: new Set(use), clueBadges: badges,
      newCells: new Set((step.conclusions || []).map(x => x.cell)), ...region.figure,
    });
    const colorText = describeCountStep(step, ctx, st, bounds, region.group, c => `<b>${badges.get(c)}</b>`,
      cells => `${region.group(cells)} `, region.sum, '<br>', region);
    return cardHtml(colorFigure, title + colorText, 'pformula', formulaDetails(figure, title + text));
  }

  function minePairRef(a, b, assumedCells, lab, targetCell) {
    const La = lab.of(a), Lb = lab.of(b);
    const aAs = assumedCells.indexOf(a) >= 0, bAs = assumedCells.indexOf(b) >= 0;
    if (!aAs && !bAs) return `已知雷 <b>${escHtml(La)}</b> 与 <b>${escHtml(Lb)}</b>`;
    const desc = (c, L, as) => {
      if (!as) return `已知雷 <b>${escHtml(L)}</b>`;
      return (c === targetCell ? '反设为雷的目标格' : '假设为雷的') + ` <b>${escHtml(L)}</b>`;
    };
    return `${desc(a, La, aAs)} 与 ${desc(b, Lb, bAs)}`;
  }

  function renderDeriveCard(proof, step, stateBefore, assumedCells, regions) {
    const rule = step.rule, concl = step.conclusions;
    const stateAfter = stateBefore.slice();
    for (const c of concl) stateAfter[c.cell] = c.val;
    const opts = {
      newCells: new Set(concl.map(c => c.cell)),
      assumedCells,
      targetCell: proof.target.cell,
      cutsetRegions: (regions || []).slice(),
    };
    let text = '';
    if (rule.type === 'liar-clue-unit') {
      const lab = labeler(concl.map(c => c.cell));
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      const ctx = { N: proof.N, multi: proof.multi, liar: true, adj: buildAdj(proof.N) };
      text = describeLiarClue(ctx, rule.clue, numericClueInfo(ctx, stateBefore, rule.clue), '圈出的线索') +
        '。' + describeCellConclusions(concl, c => `<b>${escHtml(lab.of(c))}</b>`);
    } else if (rule.type === 'liar-pair-unit') {
      text = renderLiarPair(proof, stateBefore, rule, opts);
    } else if (rule.type === 'liar-pair-quota') {
      const ctx = { N: proof.N, clues: proof.clues, multi: proof.multi, liar: proof.liar, adj: buildAdj(proof.N) };
      const info = liarPairQuotaInfo(ctx, stateBefore, rule);
      const lab = labeler(info.covered.concat(info.projection?.rest ?? concl.map(c => c.cell)));
      opts.letters = lab.map;
      opts.clueBadges = new Map([rule.c1, rule.c2, rule.cap].map((c, i) => [c.cell, caseBadge(i)]));
      opts.insetClueBadges = true;
      opts.useCells = new Set(opts.clueBadges.keys());
      const colors = ['shared', 'orange', 'violet'];
      opts.regionColors = new Map([info.pair.shared, info.pair.a, info.pair.b]
        .flatMap((cells, i) => cells.map(c => [c, colors[i]])));
      text = describeLiarPairQuota(ctx, info, ['线索①', '线索②', '线索③'],
        [regionToken('shared', '公共区'), regionToken('orange'), regionToken('violet')], cells => lettersList(cells, lab), '<br>');
    } else if (rule.type === 'liar-count-chain' || rule.type === 'liar-overlap-bound') {
      const ctx = { N: proof.N, clues: proof.clues, multi: proof.multi, liar: proof.liar, adj: buildAdj(proof.N) };
      const chain = rule.type === 'liar-count-chain' ? rule : expandLegacyLiarBound(ctx, stateBefore, rule);
      return renderLiarCountChain(proof, ctx, chain, stateBefore, stateAfter, opts);
    } else if (rule.type === 'total-partition') {
      const ctx = { N: proof.N, multi: proof.multi, liar: proof.liar, total: proof.total, adj: buildAdj(proof.N) };
      const info = totalPartitionInfo(ctx, stateBefore, rule.clue);
      const lab = labeler(concl.map(c => c.cell));
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      opts.regionColors = new Map([...info.local.cells.map(c => [c, 'blue']), ...info.outside.map(c => [c, 'orange'])]);
      text = describeTotalPartition(ctx, info, `圈出的线索 ${rule.clue.value}`, regionToken('blue'),
        regionToken('orange')) + describeCellConclusions(concl, c => `<b>${escHtml(lab.of(c))}</b>`);
    } else if (rule.type === 'weighted-clue-unit') {
      const [x] = concl;
      opts.letters = labeler([x.cell]).map;
      opts.useCells = new Set([rule.clue.cell]);
      const info = weightedInfo(proof.N, stateBefore, rule.clue, buildAdj(proof.N), { cell: x.cell, val: 1 - x.val });
      text = `若 <b>A</b> 为${valText(1 - x.val)}，${weightedReason(rule.clue, info)}，所以 <b>A</b> 必为${valText(x.val)}。`;
    } else if (rule.type === 'clue-unit') {
      const lab = labeler(concl.map(c => c.cell));
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      const list = lettersList(concl.map(c => c.cell), lab);
      if (rule.mode === 'all-safe') {
        text = `由圈出的线索 ${rule.clue.value}：其邻格中已有 ${rule.m} 颗雷，恰好满足线索，因此其余 ${rule.u} 个未知邻格 ${list} 必为空。`;
      } else {
        text = `由圈出的线索 ${rule.clue.value}：其邻格中已知 ${rule.m} 颗雷，还需 ${rule.clue.value - rule.m} 颗但只剩 ${rule.u} 个未知邻格，因此 ${list} 必${concl.length > 1 ? '全' : ''}为雷。`;
      }
    } else if (rule.type === 'quad-unit') {
      const cell = concl[0].cell;
      opts.letters = labeler([cell]).map;
opts.groupRegions = [E.quadBlock(proof.N, rule.top)];
      text = '由 [Q] 无方，紫框内 2×2 区域的另外三格都已知安全，所以 <b>A</b> 必为雷。';
    } else if (rule.type === 'quad-diff-cover') {
      const cell = concl[0].cell;
      const info = quadDiffCoverInfo(proof.N, stateBefore, rule.c1, rule.c2, cell, rule.tops, buildAdj(proof.N));
      const { d, groups } = info;
      const lab = labeler([...d.A, cell, ...d.B, ...d.S]);
      const [first, second] = describeQuadDiffCover(info, cell, c => `<b>${escHtml(lab.of(c))}</b>`, '线索①', '线索②', '<br>');
      const clueBadges = new Map([[rule.c1.cell, '①'], [rule.c2.cell, '②']]);
      const sharedCells = new Set(d.S);
      const firstOpts = { ...opts, newCells: null, clueBadges, useCells: new Set(clueBadges.keys()) };
      const secondOpts = { ...opts, clueBadges: new Map([[rule.c1.cell, '①']]),
        useCells: new Set([rule.c1.cell]), quadTops: rule.tops };
      const details = { letters: lab.map, sharedCells, outlineUnmarkedLetters: true };
      const region = formulaRegions([d.A, d.B, d.S, [cell], ...groups].map(unitTerms), cell);
      const targetName = region.sum([cell]);
      const [firstColor, secondColor] = describeQuadDiffCover(info, cell, () => targetName,
        '线索①', '线索②', '<br>', region);
      const card = (state, base, title, text, oldText) => cardHtml(renderFigure(proof, state, { ...base, ...region.figure }),
        `${title}<br>${text}`, 'pformula', formulaDetails(renderFigure(proof, state, { ...base, ...details }), oldText));
      return card(stateBefore, firstOpts, `<b>结论 1：</b>${targetName} ≥ ${region.sum(d.A)}`, firstColor, first) +
        card(stateAfter, secondOpts, `<b>结论 2：</b>${targetName} 必为雷`, secondColor, second);
    } else if (rule.type === 'quad-quota') {
      const info = quadPackingInfo(proof.N, stateBefore, rule.clue, rule.tops, buildAdj(proof.N));
      const cells = concl.map(c => c.cell);
      const lab = labeler(cells);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      opts.groupRegions = info.groups;
      text = `由 [Q] 无方：图中 ${info.groups.length} 个紫框各来自一个 2×2 区域，框外的同方块格已为空。各组至少一雷且互不重叠，恰好用完线索 ${rule.clue.value} 剩下的 ${info.need} 颗雷，所以组外邻格 ${lettersList(cells, lab)} 全为空。`;
    } else if (rule.type === 'quad-overlap-quota') {
      const info = quadOverlapInfo(proof.N, stateBefore, rule.source, rule.clue, rule.tops, buildAdj(proof.N));
      const lab = labeler([...info.shared, ...info.rest]);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.source.cell, rule.clue.cell]);
      opts.clueBadges = new Map([[rule.source.cell, '①'], [rule.clue.cell, '②']]);
      opts.groupRegions = info.groups;
      text = `由 [Q] 无方，图中 ${info.groups.length} 个紫框各至少有一颗雷，且都在线索①的独有邻格中。线索①剩下的 ${info.need} 颗雷里，至多 ${info.limit} 颗能落在共有格 ${lettersList(info.shared, lab)}。线索②还要 ${info.r2} 颗雷，所以它的独有邻格 ${lettersList(info.rest, lab)} 全为雷。`;
    } else if (rule.type === 'quad-joint-quota') {
      const { first, second, p, q } = quadJointInfo(proof.N, stateBefore, rule.source, rule.clue, rule, buildAdj(proof.N));
      const lab = labeler([...first.shared, ...second.shared, ...second.wings]);
      const carry = lettersList(first.shared, lab), meet = lettersList(second.shared, lab);
      const mine = second.shared.length === 1 ? `，因此 ${meet} 必为雷` : '';
      const firstFig = renderFigure(proof, stateBefore, {
        ...opts, newCells: new Set(), letters: new Map(first.shared.map(c => [c, lab.of(c)])), useCells: new Set([rule.source.cell]),
        clueBadges: new Map([[rule.source.cell, '①']]), groupRegions: p.groups, routeSets: first.groups,
      });
      const secondFig = renderFigure(proof, stateAfter, {
        ...opts, letters: lab.map, useCells: new Set([rule.clue.cell]),
        clueBadges: new Map([[rule.clue.cell, '②']]), groupRegions: [first.shared, ...q.groups], routeSets: second.groups,
      });
      const pUsed = p.groups.length ? `，紫框合计至少占 ${p.groups.length} 颗` : '';
      const qUsed = q.groups.length ? `，另外的紫框合计至少占 ${q.groups.length} 颗` : '';
      return cardHtml(firstFig, `<b>先找共有雷。</b> 蓝、橙框分别圈出一个 2×2 方块的候选格；由 [Q]，每组都需要一雷。线索①还需 ${p.need} 颗雷${pUsed}，所以蓝、橙两组各自独有的格合计至多一雷。要同时满足两组，共有格 ${carry} 至少有一雷。`) +
        cardHtml(secondFig, `<b>再把这一雷计入线索②。</b> 线索②还需 ${q.need} 颗雷；${carry} 至少占一颗${qUsed}。这张图里，蓝、橙两组加起来至多有一雷。它们也各需一雷，这一雷只能在共有格 ${meet}${mine}；独有格 ${lettersList(second.wings, lab)} 全为空。`);
    } else if (rule.type === 'total-unit') {
      const lab = labeler(concl.map(c => c.cell));
      opts.letters = lab.map;
      const list = lettersList(concl.map(c => c.cell), lab);
      if (rule.mode === 'all-safe') {
        text = `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，恰好达到总雷数，因此其余 ${rule.u} 个未知格 ${list} 全为空。`;
      } else {
        text = `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，还差 ${rule.total - rule.m} 颗但只剩 ${rule.u} 个未知格，因此 ${list} 全为雷。`;
      }
    } else if (rule.type === 'conn-cut') {
      const v = rule.cell, a = rule.pair[0], b = rule.pair[1];
      const lab = labeler([v, a, b]);
      opts.letters = lab.map;
      const Lv = lab.of(v);
      text = `由 [C] 八连通：若 <b>${escHtml(Lv)}</b> 为空，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 将分属两个不同的非安全连通块——所有能把它们连起来的路径都必须经过 <b>${escHtml(Lv)}</b>，除此格之外已无其他通路；故 <b>${escHtml(Lv)}</b> 必为雷。`;
    } else if (rule.type === 'clue-cut') {
      const { cell: x, S, anchor } = rule;
      const others = S.filter(y => y !== x);
      const lab = labeler([x, ...others, anchor]);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      opts.groupRegions = (opts.groupRegions || []).concat([S]);
      const dest = anchor == null ? '其他已知雷'
        : (assumedCells.includes(anchor) ? '假设为雷的' : '已知雷') + ' ' + lettersList([anchor], lab);
      const gate = lettersList([x], lab);
      const Slist = lettersList(S, lab);
      const route = S.includes(x) ? `若组里的雷不在 ${gate}，它要连到` : '组里的雷要连到';
      const need = rule.clue.value - rule.m;
      const outside = rule.u - S.length;
      text = `由圈出的线索 ${rule.clue.value}：邻格还需 ${need} 颗雷，组外只有 ${outside} 个未知邻格，故 ${Slist} 中至少有一格是雷。${route}${dest}，必须经过 ${gate}。所以由 [C] 八连通，${gate} 必为雷。`;
    } else if (rule.type === 'clue-overlap-unit') {
      const rest = concl.map(c => c.cell);
      const lab = labeler([...rule.S, ...rest]);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.source.cell, rule.clue.cell]);
      opts.clueBadges = new Map([[rule.source.cell, '①'], [rule.clue.cell, '②']]);
      if (rule.need === 1) opts.groupRegions = [rule.S];
      else opts.sharedCells = new Set(rule.S);
      text = `由线索①，${lettersList(rule.S, lab)} 中至少有 ${rule.need} 颗雷。这些格也在线索②的邻格中，加上已知的 ${rule.m} 颗雷，恰好达到线索②的 ${rule.clue.value} 颗。因此其余未知邻格 ${lettersList(rest, lab)} 全为空。`;
    } else if (rule.type === 'path-quota') {
      const x = concl[0].cell, [a, b] = rule.pair;
      const lab = labeler([x, a, b]);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.source.cell, rule.clue.cell]);
      opts.clueBadges = new Map([[rule.source.cell, '①'], [rule.clue.cell, '②']]);
      opts.routeSets = [rule.group, rule.rest];
      text = describePathQuota(rule, {
        source: '①', clue: '②', group: '蓝框格', rest: '橙框格', target: lettersList([x], lab),
        ends: minePairRef(a, b, assumedCells, lab, proof.target.cell), line: '<br>', part: proofPart,
      });
    } else if (rule.type === 'path-split') {
      const x = concl[0].cell, a = rule.pair[0], b = rule.pair[1];
      const lab = labeler([x, a, b]);
      const [Lx, La, Lb] = [x, a, b].map(c => lettersList([c], lab));
      opts.letters = lab.map;
      opts.useCells = new Set(rule.clues.map(rc => rc.cell));
      opts.clueBadges = new Map(rule.clues.map((rc, i) => [rc.cell, caseBadge(i)]));
      opts.routeSets = rule.clues.map(rc => rc.outside || []);
      const parts = rule.clues.map((rc, i) =>
        proofPart(`情况${caseBadge(i)}`, `若雷路在${PATH_COLORS[i][0]}框组中经过至少 ${rc.need} 个不同格，就用完线索${caseBadge(i)}剩下的 ${rc.need} 颗雷。`));
      let cover = '';
      if (rule.reachable) {
        opts.pathReached = new Set(rule.reachable);
        opts.pathFrontier = pathSplitFrontier(proof.N, stateBefore, opts.pathReached);
        cover = `排除已知安全格后，若${pathSplitCaps(rule.clues)}，从 ${La} 只能到蓝底区域，抵达不了 ${Lb}。跨出该区域的格子用白色虚线标出。<br>`;
      }
      text = proofPart('分类讨论', `分类讨论（按 [C] 连通路径）：${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 之间必有一条雷路。彩框标出各线索除 ${Lx} 外的未知邻格，重合格同时计入各组。<br>${cover}所以至少有一种情况成立：`) +
        '<br>' + parts.map((part, i) => `情况${caseBadge(i)}：${part}`).join('<br>') + '<br>' +
        proofPart('合并各情况', `每种情况都用完了一条线索的余量，因此 ${Lx} 必为空。`);
    } else if (rule.type === 'corridor-unit') {
      const S = rule.S, a = rule.pair[0], b = rule.pair[1];
      const GP = '__GROUP__';
      const lab = labeler([GP, a, b, ...concl.map(c => c.cell)]);
      const Lg = lab.of(GP);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      opts.cutsetRegions = (regions || []).concat([S]);
      opts.cutsetLabels = new Map([[S.slice().sort((x, y) => x - y).join(','), Lg]]);
      const restList = lettersList(concl.map(c => c.cell), lab);
      text = `由 [C] 八连通：若瓶颈组 <b>${escHtml(Lg)}</b>（紫色框 ≥1 区域）全为空，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 将分属两个互不连通的非安全连通块——所有能把它们连起来的路径都必须经过这组格子，故瓶颈组 <b>${escHtml(Lg)}</b> 中至少有一格是雷；再由圈出的线索 ${rule.clue.value}：其邻格已有 ${rule.m} 颗雷，最多只剩 ${rule.clue.value - rule.m} 颗可放，这 1 颗只能落在瓶颈组里，因此瓶颈组之外的未知邻格 ${restList} 必为空。`;
    } else if (rule.type === 'clue-diff') {
      const info = diffInfo(stateBefore, rule.c1, rule.c2, buildAdj(proof.N));
      opts.clueBadges = new Map([[rule.c1.cell, '①'], [rule.c2.cell, '②']]);
      opts.useCells = new Set([rule.c1.cell, rule.c2.cell]);
      const lab = labeler([...info.A, ...info.B, ...info.S]);
      const nameCell = c => `<b>${escHtml(lab.of(c))}</b>`;
      const detailText = describeClueDiff(info, nameCell,
        cells => lettersList(cells, lab), '线索①', '线索②', '<br>');
      const detail = renderFigure(proof, stateAfter, {
        ...opts, letters: lab.map, sharedCells: new Set(info.S), outlineUnmarkedLetters: true,
      });
      const groups = [[info.A, 'blue'], [info.B, 'orange'], [info.S, 'shared']].filter(([cells]) => cells.length);
      const region = formulaRegions(groups.map(([cells]) => unitTerms(cells)), proof.target.cell, groups.map(([, color]) => color));
      const figure = renderFigure(proof, stateAfter, { ...opts, ...region.figure });
      text = describeClueDiff(info, nameCell, region.group, '线索①', '线索②', '<br>', region);
      return cardHtml(figure, text, 'pformula', formulaDetails(detail, detailText));
    } else {
      text = '（未知推导规则）';
    }
    // The search still permits the cell being proved safe, so show the state before this step.
    const figureState = opts.pathReached || rule.type === 'path-quota' ? stateBefore : stateAfter;
    return cardHtml(renderFigure(proof, figureState, opts), text);
  }

  // Section markers let the mod page through cases without splitting prose.
  function proofPart(label, text) { return `<span data-proof-part="${escHtml(label)}">${text}</span>`; }

  function weightedReason(clue, { known, need, singles, doubles }) {
    const prefix = `线索 ${clue.value} 的邻格已有权重 ${known}，还需 ${need}`;
    if (need < 0) return prefix + '，但已有权重超过了线索';
    if (need > singles + 2 * doubles) return prefix + `，但其余格最多只能贡献 ${singles + 2 * doubles}`;
    return prefix + '，但剩余未知邻格均为染色格，只能凑出偶数';
  }

  function describeLiarClue(ctx, clue, info, name) {
    const unit = ctx.multi ? '点' : '颗雷';
    const { allowed, sums, known, need } = info;
    const possible = sums.length > 2 && sums.at(-1) === sums.length - 1
      ? `${known} 到 ${known + sums.at(-1)}` : sums.map(v => v + known).join(' 或 ');
    const desc = `[L] ${name} ${clue.value} 要求实际值为 ${allowed.join(' 或 ')} ${unit}` +
      `；按当前盘面，实际值可为 ${possible} ${unit}`;
    if (!need.length) return desc + '，两者没有交集';
    if (!ctx.multi || need[0] === 0 || need[0] === sums.at(-1)) {
      return desc + `，所以剩余 ${info.cells.length} 格合计只能是 ${need.join(' 或 ')} ${unit}`;
    }
    return desc + `；逐格试填时，只有下列取值能凑出 ${need.join(' 或 ')} ${unit}`;
  }
  function describeCellConclusions(conclusions, name) {
    return [SAFE, MINE].flatMap(val => {
      const cells = conclusions.filter(x => x.val === val);
      return cells.length ? [`${cells.map(x => name(x.cell)).join('、')} 必${cells.length > 1 ? '全' : ''}为${valText(val)}。`] : [];
    }).join('');
  }

  function liarOverlapCountText(ctx) {
    const unit = ctx.multi ? '点' : '颗雷';
    const domain = counts => counts.join(' 或 ');
    const interval = values => values.length > 2 && values.at(-1) === values.length - 1
      ? `0 到 ${values.at(-1)}` : domain(values);
    const needText = (name, count, group = '未知邻格') => {
      const { allowed, known, need, sums } = count;
      const rest = allowed.map(v => v - known);
      const deduction = ctx.multi ? `扣去已知雷的 ${known} 点` : `扣去 ${known} 颗已知雷`;
      const base = `${name}实际为 ${domain(allowed)} ${unit}` + (known
        ? `，${deduction}，${group}的候选值为 ${domain(rest)} ${unit}` : '');
      if (sameCells(rest, need)) return base;
      const limit = sums.length === sums.at(-1) + 1 && rest.every(v => v >= 0)
        ? `${group}最多有 ${sums.at(-1)} ${unit}` : `${group}只能凑出 ${interval(sums)} ${unit}`;
      return `${base}；${limit}，所以${group}只可能有 ${domain(need)} ${unit}`;
    };
    return { unit, domain, interval, needText };
  }

  function describeChainCount(ctx, record, name, areas) {
    const { pair, outside, narrowed } = record.domain;
    const [source, focus] = record.from;
    const { unit, domain, interval, needText } = liarOverlapCountText(ctx);
    const { shared, left, right } = areas;
    const sourceRegion = [left, shared].filter(Boolean).join(' + ');
    const focusRegion = [shared, right].filter(Boolean).join(' + ');
    const leftOutside = groupSums(ctx, pair.a);
    const min = pair.left.need[0], max = pair.left.need.at(-1), cap = leftOutside.at(-1);
    const lo = min - cap, hi = max + outside.at(-1);
    const count = (item, group) => item.id
      ? `${name(item)}：${group}只能取 ${domain(item.count.need)} ${unit}` : needText(name(item), item.count, group);
    let reason;
    if (sameCells(pair.right.need.filter(v => v >= lo), narrowed)) {
      reason = left ? `${left}最多有 ${cap} ${unit}，因此 ${shared}至少有 ${min} − ${cap} = ${lo} ${unit}`
        : `${shared}就是前式所数的整片，至少有 ${lo} ${unit}`;
    } else if (sameCells(pair.right.need.filter(v => v <= hi), narrowed)) {
      reason = `${shared}在前式所数的区域内，最多有 ${max} ${unit}` + (right
        ? `；加上 ${right}最多 ${outside.at(-1)} ${unit}，所以两区合计最多 ${hi} ${unit}` : '');
    } else {
      reason = `${shared}在 ${interval(groupSums(ctx, pair.shared))} 中，只能取 ${domain(pair.ap)}：` + (left
        ? `加上 ${left}可取的 ${interval(leftOutside)}，才能凑出前式的 ${domain(pair.left.need)} ${unit}` : '它就是前式所数的整片');
      if (right) reason += `。再加上 ${right}可取的 ${interval(outside)}，两区合计可取 ${domain(sumCountDomains([pair.ap, outside]))} ${unit}`;
    }
    const ruledOut = pair.right.need.filter(v => !narrowed.includes(v));
    return { title: `用公共区收紧${name(focus)}`, lines: [
      `${count(source, sourceRegion)}。`, `${reason}。`, `${count(focus, focusRegion)}。`,
      `排除 ${domain(ruledOut)}，得 ${focusRegion} = ${domain(narrowed)} ${unit}。`,
    ] };
  }

  function describeProjectedCount(ctx, record, name, area) {
    const { regions, cases, insideCounts, caseSums, count } = record.region;
    const { unit, domain, interval, needText } = liarOverlapCountText(ctx);
    const labels = regions.map(g => {
      const inside = area(g.inside), outside = area(g.outsideCells);
      return { inside, outside, whole: [inside, outside].filter(Boolean).join(' + ') };
    });
    const shared = regions.length === 3 && labels[0].whole;
    const sources = regions.length === 1 ? [labels[0].whole]
      : [labels[1], labels[2]].map(g => [shared, g.whole].filter(Boolean).join(' + '));
    const lines = record.from.map((item, i) => {
      const { need, known, allowed } = item.count;
      const group = sources[i];
      if (item.id || (!known && sameCells(allowed, need))) return `${name(item)}：${group} 合计 ${domain(need)} ${unit}。`;
      return needText(name(item), item.count, group) + '。';
    });
    const explainSplit = (i, total, inside) => {
      const g = regions[i], label = labels[i];
      return `从 ${label.whole} 的 ${domain(total)} 扣掉 ${label.outside} 可取的 ${interval(g.outsideSums)}，` +
        `在 ${label.inside} 能取的 ${interval(g.insideSums)} 中留下 ${domain(inside)}`;
    };
    if (regions.length === 1) {
      lines.push(explainSplit(0, cases[0].totals[0], count.need) + ` ${unit}。`);
    } else {
      if (shared) {
        const supports = [1, 2].map(i => regions[0].sums.filter(s =>
          regions[i].sums.some(v => record.from[i - 1].count.need.includes(s + v))));
        lines.push(`公共部分 ${shared} 加上各自独有部分，须凑足各自的计数。` +
          `两条前提分别允许公共部分取 ${interval(supports[0])}、${interval(supports[1])}，取交集得 ${interval(cases.map(c => c.shared))} ${unit}。`);
      }
      // If the output is exactly the shared part, the intersection above
      // already explains it. Otherwise keep every sum within its own case.
      if (!shared || regions.slice(1).some(g => g.inside.length) || regions[0].outsideCells.length) {
        const grouped = new Map();
        cases.forEach(({ shared: s, totals }, k) => {
          const parts = labels.flatMap((g, i) => {
            if (!g.whole || (i === 0 && !g.outside)) return [];
            if (g.inside && g.outside) return [explainSplit(i, totals[i], insideCounts[k][i])];
            return g.inside ? [`${g.inside} 可取 ${domain(totals[i])}`] : [];
          });
          const selected = regions.filter(g => g.inside.length).length;
          const summary = selected > 1 || !parts.length ? `所求区域合计可取 ${domain(caseSums[k])}` : '';
          const line = [...parts, summary].filter(Boolean).join('；');
          if (!grouped.has(line)) grouped.set(line, []);
          grouped.get(line).push(s);
        });
        for (const [line, counts] of grouped) {
          const premise = shared ? `当 ${shared} 有 ${domain(counts)} ${unit}，` : '';
          lines.push(`${premise}${line} ${unit}。`);
        }
      }
    }
    const selected = labels.map(g => g.inside).filter(Boolean).join(' + ');
    lines.push(`${selected} 合计只能是 ${domain(count.need)} ${unit}。`);
    return { title: regions.length === 1 ? '扣出子区域的计数' : '从两个区域推出新的计数', lines };
  }

  // Opposite signs on two counts are one subtraction. Explain it with the
  // current candidate counts; the certificate only needs the lower endpoint.
  function describeChainDifference(ctx, record, name, math, canceled) {
    const { from, forms, raw, projection: { bound, dropped, max } } = record;
    if (from.length !== 2 || from.some(p => !p.count)) return null;
    const plus = forms.findIndex(f => f.terms[0]?.[1] > 0);
    const minus = forms.findIndex(f => f.terms[0]?.[1] < 0);
    if (plus < 0 || minus < 0) return null;
    const [left, right] = [from[plus], from[minus]];
    const { unit, domain } = liarOverlapCountText(ctx);
    const compact = values => values.length <= 5;
    const range = values => compact(values) ? domain(values) : `${values[0]} 到 ${values.at(-1)}`;
    const operand = item => {
      const label = item.id && item.clue ? `${name({ clue: item.clue }).trim()}（${name(item)}）` : name(item).trim();
      const { need } = item.count, known = !item.id && item.count.known;
      const adjust = known ? ctx.multi ? `扣去已知雷的 ${known} 点后` : `扣去 ${known} 颗已知雷后` : '';
      return `${label}${adjust} ${compact(need) ? `为 ${domain(need)}` : `在 ${range(need)} 之间`}`;
    };
    const [a, b] = [left.count.need, right.count.need];
    const values = sumCountDomains([a, b.map(v => -v)]);
    const term = ns => ns.length === 1 ? range(ns) : `(${range(ns)})`;
    const cancellation = canceled ? `${canceled}抵消，` : '';
    const computing = [a, b, values].every(compact)
      ? ` = ${term(a)} − ${term(b)}，差值只可能是 ${domain(values)} ${unit}`
      : ` 的差值在 ${values[0]} 到 ${values.at(-1)} ${unit}之间`;
    const premise = values.length === 1 ? `差值是 ${values[0]}`
      : raw.min === 0 ? '差值不小于 0' : `差值至少是 ${raw.min}`;
    let result = `${premise}，所以 ${math.formula(bound)}。`;
    if (dropped.length) {
      const positive = raw.terms.filter(([, k]) => k > 0);
      const opposite = terms => terms.filter(([, k]) => k < 0).map(([c, k]) => [c, -k]);
      if (max === 0 && raw.min === 0 && positive.length && opposite(bound.terms).length) {
        result = `${premise}，所以 ${math.expression(positive)} ≥ ${math.expression(opposite(raw.terms))} ≥ ${math.expression(opposite(bound.terms))}。`;
      } else {
        const capacity = max === 0
          ? `不再扣 ${math.expression(opposite(dropped))}，左边不会减小`
          : `${math.expression(dropped)} 最多计 ${max}`;
        result = `${premise}；${capacity}，所以 ${math.formula(bound)}。`;
      }
    }
    return { title: '作差法', lines: [
      `${operand(left)}，${operand(right)}（只数未知格）。`,
      `${cancellation}${math.expression(raw.terms)}${computing}。`,
      result,
    ] };
  }

  function describeChainBounds(ctx, record, name, math, canceled, explainClue) {
    const difference = describeChainDifference(ctx, record, name, math, canceled);
    if (difference) return difference;
    const { from, forms, raw, projection } = record;
    const { needText } = liarOverlapCountText(ctx);
    const lines = from.map((item, i) => {
      const prefix = item.id || !item.count || !explainClue(item) ? name(item) : needText(name(item), item.count);
      return `${prefix}：${math.formula(forms[i], item.count?.need.length === 1)}。`;
    });
    const { dropped, max, bound } = projection;
    const combined = canceled ? `${canceled}的项相互抵消` : '合并这些计数界';
    lines.push(`${combined}，得 ${math.formula(raw)}。`);
    if (dropped.length) lines.push(max === 0
      ? `去掉 ${math.expression(dropped.map(([c, k]) => [c, -k]))} 的非负贡献，仍有 ${math.formula(bound)}。`
      : `${math.expression(dropped)} 最多为 ${max}，因此 ${math.formula(bound)}。`);
    return { title: from.some(x => x.form) ? '合并中间结论' : canceled ? '消去共有项' : '合并计数界', lines };
  }

  function describeChainFill(ctx, record, { cell, val }, target) {
    const { unit, interval, domain } = liarOverlapCountText(ctx);
    let reason;
    if (record.form) reason = `${target}只可能是 0 或 1`;
    else {
      const { cells, need } = record.count;
      const rest = groupSums(ctx, cells.filter(c => c !== cell)), w = clueWeight(ctx, cell);
      if (cells.length === 1) {
        reason = `${target}只能贡献 ${val * w} ${unit}`;
      } else if (val === MINE && need[0] > rest.at(-1)) {
        reason = `${target}以外最多贡献 ${rest.at(-1)} ${unit}，达不到总数 ${domain(need)}`;
      } else if (val === SAFE && need.at(-1) < w) {
        reason = need.at(-1) === 0 ? `${target}所在的这片区域合计为 0 ${unit}`
          : `${target}的一颗雷就占 ${w} ${unit}，超过总数 ${domain(need)}`;
      } else {
        reason = `其余格可贡献 ${interval(rest)} ${unit}；要凑出总数 ${domain(need)}，${target}只能贡献 ${val * w} ${unit}`;
      }
    }
    return `${reason}，所以 ${target}必为${valText(val)}。`;
  }

  function renderLiarCountChain(proof, ctx, rule, st, after, opts) {
    const info = inspectLiarCountChain(ctx, st, rule);
    const { N } = ctx, target = rule.cell;
    const refs = [...new Set(info.log.flatMap(s => s.from.filter(x => !x.id).map(x => x.clue.cell)))];
    const clueBadges = new Map(refs.map((c, i) => [c, i < 20 ? caseBadge(i) : String(i + 1)]));
    const name = x => x.id ? `结论 ${x.id}` : `线索${clueBadges.get(x.clue.cell)}`;
    const visible = [target, ...refs, ...refs.flatMap(c => ctx.adj[c].filter(i => st[i] !== SAFE))];
    const detailLab = labeler(visible.filter(c => st[c] === UNK));
    const label = c => `<b>${escHtml(detailLab.of(c))}</b>`;
    const rows = visible.map(c => Math.floor(c / N)), cols = visible.map(c => c % N);
    const viewport = { r0: Math.min(...rows), r1: Math.max(...rows), c0: Math.min(...cols), c1: Math.max(...cols) };
    const carriers = new Map(), carriedRegions = [], disclosed = new Set();
    const key = cells => cells.slice().sort((a, b) => a - b).join(',');
    const withCell = (form, c) => form.terms.some(([i]) => i === c);
    return info.log.map((record, i) => {
      const last = i === info.log.length - 1;
      const explainClue = item => !disclosed.has(item.clue.cell);
      let groups, content;
      if (record.domain) {
        const { pair } = record.domain;
        groups = [['shared', pair.shared], ['blue', pair.a], ['violet', pair.b]].filter(([, cells]) => cells.length)
          .map(([color, cells]) => ({ color, cells, name: PROOF_REGION_NAMES[color], mark: PROOF_REGION_NAMES[color][0] }));
        content = describeChainCount(ctx, record, name, { shared: regionToken('shared'),
          left: pair.a.length ? regionToken('blue') : '', right: pair.b.length ? regionToken('violet') : '' });
      } else if (record.region) {
        const { regions } = record.region;
        const parts = regions.flatMap((g, j) => [
          { cells: g.inside, preferred: ['shared', 'blue', 'violet'][j], selected: true },
          { cells: g.outsideCells, preferred: g.inside.length ? ['gold', 'indigo', 'rose'][j] : ['shared', 'blue', 'violet'][j] },
        ]).filter(g => g.cells.length);
        const used = new Set();
        const spare = ['shared', 'blue', 'violet', 'gold', 'indigo', 'rose', 'orange', 'lime'];
        for (const part of parts) {
          if (part.cells.length === 1 && part.cells[0] === target) part.color = 'mint';
          else {
            const carried = carriers.get(key(part.cells));
            if (carried && !used.has(carried)) part.color = carried;
          }
          if (part.color) used.add(part.color);
        }
        for (const part of parts) if (!part.color) {
          // When a later step splits the result, keep its color on one piece.
          const parent = carriedRegions.find(g => !used.has(g.color) && part.cells.every(c => g.cells.includes(c)));
          if (parent) {
            part.color = parent.color;
            used.add(part.color);
          }
        }
        const reserved = new Set(carriedRegions.map(g => g.color));
        const available = c => !used.has(c);
        for (const part of [...parts.filter(p => p.selected), ...parts.filter(p => !p.selected)]) if (!part.color) {
          const fresh = c => available(c) && !reserved.has(c);
          part.color = (part.selected ? [part.preferred, ...spare].find(fresh) : null) ||
            (available(part.preferred) ? part.preferred : spare.find(available));
          used.add(part.color);
        }
        const tokens = new Map();
        groups = parts.map(({ cells, color, selected }) => {
          const singleTarget = color === 'mint', title = singleTarget ? '目标格' : PROOF_REGION_NAMES[color];
          tokens.set(key(cells), regionToken(color, title, singleTarget));
          if (selected && !singleTarget) {
            carriers.set(key(cells), color);
            carriedRegions.push({ cells, color });
          }
          return { color, cells, name: title, mark: title[0], singleTarget };
        });
        content = describeProjectedCount(ctx, record, name, cells => cells.length ? tokens.get(key(cells)) : '');
      } else {
        const { raw, form, forms } = record;
        const rank = cells => cells[0] === target ? 0 : carriers.has(key(cells)) ? 1
          : !withCell(raw, cells[0]) ? 2 : withCell(form, cells[0]) ? 3 : 4;
        const colors = ['blue', 'violet', 'orange', 'gold', 'shared', 'rose', 'indigo', 'lime', 'mint'];
        const region = formulaRegions([...forms, raw.terms, form.terms].map(x => x.terms || x), target, colors, {
          isolateTarget: true, targetName: '目标格', rank, normalize: (c, k) => c === target ? k : k / clueWeight(ctx, c),
          color: cells => ({ 0: 'mint', 1: carriers.get(key(cells)), 2: 'shared', 3: 'orange', 4: 'blue' })[rank(cells)],
        });
        groups = region.regions;
        const canceled = groups.filter(g => !withCell(raw, g.cells[0])).map(g => g.token).join('、');
        content = describeChainBounds(ctx, record, name, linearNotation(c => cellName(N, c), region), canceled, explainClue);
        for (const g of groups) if (!g.singleTarget && withCell(form, g.cells[0])) carriers.set(key(g.cells), g.color);
      }
      const active = new Set(record.from.filter(r => r.clue).map(r => r.clue.cell));
      const detail = describeLiarCountRecord(ctx, record, name, label, explainClue);
      active.forEach(c => disclosed.add(c));
      const state = last ? after : st;
      const stepOpts = { ...opts, viewport, newCells: last ? opts.newCells : null, useCells: active,
        clueBadges: new Map([...clueBadges].filter(([c]) => active.has(c))) };
      const figure = renderCountChainFigure(proof, state, ctx, stepOpts, target, groups);
      const letters = new Map(groups.flatMap(g => g.cells.map(c => [c, detailLab.of(c)])));
      const detailFigure = renderFigure(proof, state, { ...stepOpts, letters, outlineUnmarkedLetters: true });
      const cardLines = (view, targetName) => {
        const [first, ...rest] = view.lines;
        if (last) rest.push(describeChainFill(ctx, record, info.conclusions[0], targetName));
        return [`${view.title}：${first}`, ...rest];
      };
      return conclusionCard(figure, record.id, cardLines(content, regionToken('mint', '目标格', true)),
        'pformula pcount-chain', formulaDetails(detailFigure, cardLines(detail, label(target)).join('<br>')));
    }).join('');
  }

  function renderCountChainFigure(proof, st, ctx, opts, target, groups) {
    const regionColors = new Map(), regionMarks = new Map(), regionLabels = new Map([[target, '目标格']]);
    for (const { color, cells, name, mark, singleTarget } of groups) {
      const remaining = new Set(cells);
      for (const c of cells) {
        regionColors.set(c, color);
        regionLabels.set(c, name + (c === target && !singleTarget ? ' · 目标格' : ''));
        if (singleTarget || !remaining.delete(c)) continue;
        // Label each connected piece once, while counting all pieces together.
        const component = [c];
        for (const i of component) for (const j of ctx.adj[i]) {
          if ((Math.floor(i / ctx.N) === Math.floor(j / ctx.N) || i % ctx.N === j % ctx.N) && remaining.delete(j)) component.push(j);
        }
        regionMarks.set(component.find(i => i !== target) ?? c, mark);
      }
    }
    return renderFigure(proof, st, { ...opts, regionColors, regionMarks, regionLabels });
  }

  function describeLiarCountRecord(ctx, record, name, cn, explainClue) {
    const { domain, raw, forms, region } = record;
    const area = cells => cells.length > 1 ? `(${sumOf(cells, cn)})` : cells.map(cn).join('');
    if (domain) return describeChainCount(ctx, record, name, { shared: area(domain.pair.shared),
      left: area(domain.pair.a), right: area(domain.pair.b) });
    if (region) return describeProjectedCount(ctx, record, name, area);
    const kept = new Set(raw.terms.map(([c]) => c));
    const canceled = [...new Set(forms.flatMap(f => f.terms.map(([c]) => c)))].filter(c => !kept.has(c));
    return describeChainBounds(ctx, record, name, linearNotation(cn), canceled.map(cn).join('、'), explainClue);
  }

  function describeLiarCountChain(ctx, st, rule, cn) {
    const info = inspectLiarCountChain(ctx, st, rule);
    const name = x => x.id ? `结论 ${x.id}` : `线索 ${cn(x.clue.cell)} `;
    const disclosed = new Set();
    return info.log.flatMap(record => {
      const desc = describeLiarCountRecord(ctx, record, name, cn, item => !disclosed.has(item.clue.cell));
      for (const item of record.from) if (item.clue) disclosed.add(item.clue.cell);
      desc.lines[desc.lines.length - 1] = `结论 ${record.id}：${desc.lines.at(-1)}`;
      return desc.lines;
    }).concat(describeChainFill(ctx, info.log.at(-1), info.conclusions[0], cn(rule.cell))).join('\n  ');
  }

  function describeLiarPairQuota(ctx, info, clues, regions, nameCells, br) {
    const { pair, budget, cases, covered, conclusions, quota } = info;
    const { multi } = ctx;
    const unit = multi ? '点' : '颗雷', quantity = multi ? '点数' : '雷数';
    const domain = counts => counts.join(' 或 ');
    const possible = sums => sums.length > 3 && sums.at(-1) - sums[0] === sums.length - 1
      ? `${sums[0]} 到 ${sums.at(-1)}` : domain(sums);
    const subtract = (minuends, subtrahends) => distinctCounts(minuends.flatMap(n => subtrahends.map(v => n - v)));
    const capacity = (cells, sums = groupSums(ctx, cells)) => {
      const ones = multi ? cells.filter(c => clueWeight(ctx, c) === 1).length : cells.length;
      const sizes = multi
        ? [ones && `${ones} 个 1 点格`, cells.length > ones && `${cells.length - ones} 个 2 点格`].filter(Boolean).join('和 ')
        : `${ones} 格`;
      return `${sizes}可取 ${possible(sums)} ${unit}`;
    };
    const afterKnown = clue => clue.allowed.map(v => v - clue.known);
    const clueActual = (i, clue) => clue.allowed.length === 1
      ? `${clues[i]}显示 0，实际值非负，只能是 1 ${unit}`
      : `${clues[i]}实际为 ${domain(clue.allowed)} ${unit}`;
    const deduction = clue => multi ? `扣去已知雷的 ${clue.known} 点` : `扣去 ${clue.known} 颗已知雷`;
    const clueNeed = (i, clue) => clueActual(i, clue) + (clue.known
      ? `，${deduction(clue)}，未知邻格需 ${domain(afterKnown(clue))} ${unit}` : '');
    const sourceClues = [pair.left, pair.right], exclusiveGroups = [pair.a, pair.b];
    const sharedSums = groupSums(ctx, pair.shared);
    const projected = [pair.ap, pair.bp];
    // A clue whose projection contains the other's adds no restriction here.
    const oneSide = [0, 1].filter(i => sameCells(pair.common, projected[i]))
      .sort((i, j) => exclusiveGroups[i].length - exclusiveGroups[j].length)[0];
    const sharedSides = sameCells(pair.common, sharedSums) ? [] : oneSide == null ? [0, 1] : [oneSide];
    const projectShared = i => {
      const clue = sourceClues[i], outside = exclusiveGroups[i], need = afterKnown(clue);
      const prefix = clueNeed(i, clue);
      if (!outside.length) {
        const limit = sameCells(need, projected[i]) ? '' : `，而公共区 ${capacity(pair.shared, sharedSums)}`;
        const origin = limit || !clue.known ? prefix : `${clueActual(i, clue)}，${deduction(clue)}`;
        return `${origin}；未知邻格全在${regions[0]}${limit}，所以公共区只可能有 ${domain(projected[i])} ${unit}。`;
      }
      const outsideSums = groupSums(ctx, outside);
      const differences = subtract(need, outsideSums);
      const trim = sameCells(differences, projected[i]) ? '' : `，再按公共区 ${capacity(pair.shared, sharedSums)} 筛选`;
      return `${prefix}；${regions[i + 1]}（${clues[i]}独有）有 ${capacity(outside, outsideSums)}。从未知邻格所需的数中扣去这一区的贡献${trim}，` +
        `公共区只可能有 ${domain(projected[i])} ${unit}。`;
    };
    const shared = sharedSides.length ? [
      ...sharedSides.map(projectShared),
      ...(sharedSides.length > 1 ? [`取交集，公共区只可能有 ${domain(pair.common)} ${unit}。`] : []),
    ].join(br) : `${regions[0]}有 ${capacity(pair.shared, sharedSums)}。`;
    const stated = new Set(sharedSides);
    const setup = exclusiveGroups.flatMap((_, j) => {
      if (stated.has(j)) return [];
      const i = j + 1;
      const used = cases.filter((c, k) => info.projection
        ? !sameCells(info.projection.insideCounts[k][i], info.projection.regions[i].insideSums)
        : c.parts.some(p => p.i === i));
      if (used.length < 2) return [];
      stated.add(j);
      return [clueNeed(j, sourceClues[j]) + '。'];
    }).join('');
    const exclusiveText = (i, count, totals) => {
      const area = regions[i + 1], cells = exclusiveGroups[i];
      const need = afterKnown(sourceClues[i]).map(v => v - count);
      const source = stated.has(i) ? `按${clues[i]}，` : clueNeed(i, sourceClues[i]) + '；';
      const lead = `${source}扣去公共区计数，独有的${area}需 ${domain(need)} ${unit}`;
      if (!multi && totals.length === 1 && totals[0] === cells.length) {
        return lead + (sameCells(need, totals) ? '，且该区恰有' : '，但该区只有') + ` ${cells.length} 格`;
      }
      if (sameCells(need, totals)) return lead;
      return lead + `；该区 ${capacity(cells)}，只剩 ${domain(totals)} ${unit}`;
    };
    const budgetText = () => {
      const lead = clueNeed(2, budget);
      return (sameCells(afterKnown(budget), budget.need) ? lead
        : lead + `；未知邻格共 ${capacity(budget.cells)}，只保留 ${domain(budget.need)} ${unit}`) + '。';
    };
    const caseName = count => `公共区有 ${count} ${unit}时，`;
    const all = (cells, val) => `${nameCells(cells)} ${cells.length > 1 ? '全' : '必'}为${valText(val)}`;
    if (info.projection) {
      const { regions: groups, insideCounts, caseSums, occupied, remaining, rest } = info.projection;
      const coveredNames = nameCells(covered), restNames = nameCells(rest);
      const active = groups.filter(g => g.inside.length);
      const contributions = insideCounts.map(counts => {
        const narrowed = [], free = [];
        for (const g of active) {
          if (sameCells(counts[g.i], g.insideSums)) free.push(...g.inside);
          else narrowed.push(g);
        }
        const weights = free.map(cell => clueWeight(ctx, cell)).sort((a, b) => a - b);
        return { narrowed, free, weights, subtotal: sumCountDomains(narrowed.map(g => counts[g.i])) };
      });
      const first = contributions[0];
      // With the same free weights in every case, add their possible contribution
      // once, after taking the union of the narrowed subtotals.
      const combineFree = cases.length > 1 && first.free.length > 0 &&
        contributions.every(({ weights }) => sameCells(weights, first.weights));
      const branchTotals = combineFree ? contributions.map(c => c.subtotal) : caseSums;
      const union = combineFree ? distinctCounts(branchTotals.flat()) : occupied;
      const hasCaseTotals = branchTotals.some(sums => !sameCells(sums, union));
      const splits = cases.flatMap(({ shared: count, totals }, k) => {
        const { narrowed, free } = contributions[k];
        const parts = narrowed.map(g => {
          const { i } = g;
          const cells = nameCells(g.inside), values = insideCounts[k][i], area = regions[i];
          const from = i ? exclusiveText(i - 1, count, totals[i]) : '';
          const full = totals[i].length === 1 && totals[i][0] === g.capacity;
          if (full || (totals[i].length === 1 && totals[i][0] === 0)) {
            const limit = multi ? `${area}最多计 ${g.capacity} 点` : `${area}恰有 ${g.cells.length} 格`;
            const reason = i ? from + (full && multi ? `，恰好达到 ${g.capacity} 点上限` : '')
              : full ? limit : '';
            return reason ? `${reason}，所以 ${all(g.inside, Number(full))}` : all(g.inside, Number(full));
          }
          const prefix = from ? from + '；' : '';
          if (!g.outside) return `${prefix}${cells} 就是整个${area}，合计为 ${domain(values)} ${unit}`;
          const differences = subtract(totals[i], g.outsideSums);
          const trim = sameCells(differences, values) ? '' : `（只保留这些格能取到的 ${possible(g.insideSums)} 中的数）`;
          return `${prefix}用${area}的 ${domain(totals[i])} ${unit}扣去 ${cells} 之外可取的 ${possible(g.outsideSums)} ${unit}，` +
            `${cells} 只可能有 ${domain(values)} ${unit}${trim}`;
        });
        if (!combineFree && free.length) parts.push(`${nameCells(free)} 共 ${capacity(free)}`);
        if (!parts.length) return [];
        const add = hasCaseTotals && parts.length > 1
          ? `，${combineFree ? '受限部分' : ''}相加得 ${domain(branchTotals[k])} ${unit}` : '';
        return [`${caseName(count)}${parts.join('；')}${add}。`];
      });
      const near = `${clues[2]}旁的 ${coveredNames}`;
      const occupiedText = combineFree
        ? splits.length
          ? `${hasCaseTotals ? '合并各情况，受限格共' : '各情况的受限格均计'} ${domain(union)} ${unit}，其余 ${capacity(first.free)}，相加得 ${coveredNames} 合计 ${domain(occupied)} ${unit}。`
          : `${near} 共 ${capacity(first.free)}。`
        : `${hasCaseTotals ? '合并各情况' : active.length > 1 ? '把各组相加' : '由此'}，${near} 合计只能是 ${domain(occupied)} ${unit}。`;
      const differences = subtract(budget.need, occupied);
      const restSums = groupSums(ctx, rest);
      const trim = sameCells(differences, remaining) ? ''
        : sameCells(differences.filter(n => n >= 0), remaining) ? `，去掉负数只剩 ${domain(remaining)}`
        : `，${restNames} 这 ${capacity(rest, restSums)}，只剩 ${domain(remaining)} ${unit}`;
      const result = `扣掉 ${coveredNames} 的贡献，${restNames} 的${quantity}是 ${domain(budget.need)} 减去 ${domain(occupied)}，` +
        `得 ${possible(differences)}${trim}`;
      const last = remaining.length === 1 && (remaining[0] === 0 || remaining[0] === restSums.at(-1))
        ? `，${remaining[0] ? '已达上限，' : ''}所以 ${all(rest, Number(remaining[0] > 0))}。`
        : '。' + br + conclusions.map(({ cell, val }) => {
          const name = nameCells([cell]), weight = clueWeight(ctx, cell);
          const others = rest.filter(c => c !== cell), sums = groupSums(ctx, others);
          const contribution = val === SAFE ? weight : 0;
          return `若 ${name} 为${valText(1 - val)}（${contribution} 点），其余 ${capacity(others, sums)}，` +
            `总计 ${domain(sums.map(s => s + contribution))} 点，凑不出 ${domain(remaining)} 点，所以 ${all([cell], val)}。`;
        }).join(br);
      return [shared, setup, ...splits, occupiedText, budgetText() + result + last].filter(Boolean).join(br);
    }
    const options = cases.map(({ shared: count, totals, parts, min }) => {
      const lines = parts.map(p => {
        const name = regions[p.i], cells = nameCells(p.inside);
        const from = p.i ? exclusiveText(p.i - 1, count, totals[p.i]) + '，' : '';
        if (p.demand === p.capacity) {
          const limit = multi ? `${name}已满 ${p.capacity} 点，` : p.i ? '' : `${name}恰有 ${p.cells.length} 格，`;
          return `${from}${limit}所以 ${all(p.inside, MINE)}`;
        }
        if (!p.outside) return `${from}${name}这些格都邻接${clues[2]}，所以 ${cells} 中至少有 ${p.insideMin} ${unit}`;
        return `${from}${name}至少有 ${p.demand} ${unit}，其中不邻接${clues[2]}的格最多有 ${p.outside} ${unit}，` +
          `相减得 ${cells} 中至少有 ${p.insideMin} ${unit}`;
      }).join('；');
      return caseName(count) + lines + '。' +
        (parts.length > 1 ? `把这些互不重叠的格的下限相加，至少有 ${min} ${unit}。` : '');
    });
    return [shared, setup, ...options, budgetText() +
      `${nameCells(covered)} 中至少有 ${quota} ${unit}，已用完${clues[2]}的余量，所以 ${all(conclusions.map(c => c.cell), SAFE)}。`].filter(Boolean).join(br);
  }
  function describeTotalPartition(ctx, info, clue, inside, outside) {
    const { local, localCounts, known, remaining, insideCount, outsideCount } = info;
    const unit = ctx.multi ? '点' : '颗雷', size = info.outside.length;
    const exact = localCounts.length === 1;
    const reason = ctx.liar
      ? `按 [L]，${clue}实际计数为 ${local.allowed.join(' 或 ')} ${unit}`
      : `${clue}要求邻域合计 ${local.allowed[0]} ${unit}`;
    const adjust = local.known ? `扣去邻域已知的 ${local.known} ${unit}，` : '';
    return `${reason}；${adjust}${ctx.multi ? '按格子权重换算，' : ''}${inside}${exact ? '恰有' : '可有'} ${localCounts.join(' 或 ')} 颗雷。` +
      `由 [R]，${inside}与${outside}合计 ${ctx.total} − ${known} = ${remaining} 颗雷。` +
      (exact
        ? `所以${outside}的 ${size} 格合计 ${outsideCount} 颗雷。`
        : `${outside}只有 ${size} 格，可行分配只有${inside} ${insideCount} 颗、${outside} ${outsideCount} 颗。`);
  }
  function describeLiarPair(info, multi, names) {
    const unit = multi ? '点' : '颗雷', values = v => v.join(' 或 ');
    const [a, b, shared, left, right] = names;
    const side = (clue, domain, projected, outside) => `${clue}的未知邻格合计须是 ${values(domain)} ${unit}` +
      `${outside.length ? '；扣除各自独有的邻格后' : ''}，${shared}可为 ${values(projected)} ${unit}。`;
    const text = side(a, info.left.need, info.ap, info.a) + side(b, info.right.need, info.bp, info.b);
    if (!info.common.length) return text + `矛盾：${shared}没有同时满足两条线索的值。`;
    const lines = [text, `取交集，${shared}只能有 ${values(info.common)} ${unit}。`];
    const settles = cells => info.conclusions.some(c => cells.includes(c.cell));
    const outside = (name, cells, need, result) => {
      const rest = [...new Set(need.flatMap(n => info.common.map(s => n - s)))]
        .filter(v => v >= 0).sort((a, b) => a - b);
      const sharedCount = info.common.length === 1 ? `的 ${info.common[0]} ${unit}` : '的计数';
      const after = `扣去公共区${sharedCount}，${name}`;
      if (rest.length === 1) return `${after}合计为 ${values(result)} ${unit}。`;
      const limit = multi ? '按区内各格的计数权重' : `该区只有 ${cells.length} 格`;
      return `${after}还需 ${values(rest)} ${unit}；${limit}，只能是 ${values(result)} ${unit}。`;
    };
    if (settles(info.a)) lines.push(outside(left, info.a, info.left.need, info.av));
    if (settles(info.b)) lines.push(outside(right, info.b, info.right.need, info.bv));
    return lines.join('');
  }
  function describeLiarDifference(info, diff, multi, [a, b, left, right], conclusions) {
    const oneArea = !info.a.length || !info.b.length, reverse = !info.a.length && info.b.length > 0;
    const clues = [`${a}（${info.left.allowed.join(' 或 ')}）`, `${b}（${info.right.allowed.join(' 或 ')}）`];
    const known = reverse ? -diff.known : diff.known;
    const allowed = reverse ? diff.allowed.map(v => -v).reverse() : diff.allowed;
    const quantity = multi ? '点数' : '雷数', unit = multi ? '点' : '颗雷';
    const adjust = !known ? '' : multi
      ? `，${known > 0 ? '扣去' : '加回'}已知雷的 ${Math.abs(known)} ${unit}差额`
      : `，${known > 0 ? '扣去多出的' : '加回少算的'} ${Math.abs(known)} 颗已知雷`;
    const lead = `${(reverse ? clues.reverse() : clues).join('和')}作差${adjust}，得`;
    const values = allowed.join(' 或 ');
    const finish = conclusions ? `所以 ${conclusions}` : '无法满足，矛盾。';
    const size = info.a.length || info.b.length;
    if (!size) return `${lead}独有未知格的${quantity}之差为 ${values}。两边都没有独有的未知格，${finish}`;
    if (oneArea) {
      const area = reverse ? right : left;
      const limit = multi ? '按区内各格权重' : `这一区只有 ${size} 格`;
      return `${lead}${area}的${quantity}为 ${values}。${limit}，${finish}`;
    }
    const limit = multi ? '按两区各格的权重' : `两区分别只有 ${info.a.length} 格和 ${info.b.length} 格`;
    return `${lead}${left}的${quantity}减${right}的${quantity}为 ${values}。${limit}，${finish}`;
  }
  function renderLiarPair(proof, state, rule, opts) {
    const ctx = { N: proof.N, clues: proof.clues, multi: proof.multi, liar: proof.liar, adj: buildAdj(proof.N) };
    const info = inspectLiarPair(ctx, state, rule);
    const diff = liarPairDifference(ctx, info);
    const lab = labeler(info.conclusions.map(c => c.cell));
    opts.letters = lab.map;
    opts.clueBadges = new Map([[rule.c1.cell, '①'], [rule.c2.cell, '②']]);
    opts.useCells = new Set(opts.clueBadges.keys());
    opts.regionColors = new Map([...(info.shared.map(c => [c, 'shared'])),
      ...(info.a.map(c => [c, 'orange'])), ...(info.b.map(c => [c, 'violet']))]);
    const conclusions = describeCellConclusions(info.conclusions, c => `<b>${escHtml(lab.of(c))}</b>`);
    if (diff) return describeLiarDifference(info, diff, proof.multi,
      ['线索①', '线索②', regionToken('orange'), regionToken('violet')], conclusions);
    const a = `线索①（${rule.c1.value}）`, b = `线索②（${rule.c2.value}）`;
    return describeLiarPair(info, proof.multi, [a, b, regionToken('shared') + '公共区', '①' + regionToken('orange'), '②' + regionToken('violet')]) + conclusions;
  }

  function renderConflictCard(proof, cf, state, assumedCells, regions) {
    const N = proof.N, n = N * N;
    const opts = { assumedCells, targetCell: proof.target.cell, cutsetRegions: (regions || []).slice() };
    let text = '';
    if (cf.type === 'liar-clue-conflict') {
      opts.badCells = new Set([cf.clue.cell]);
      const ctx = { N, multi: proof.multi, liar: true, adj: buildAdj(N) };
      text = `矛盾：${describeLiarClue(ctx, cf.clue, numericClueInfo(ctx, state, cf.clue), '圈出的线索')}。`;
    } else if (cf.type === 'liar-pair-conflict') {
      text = renderLiarPair(proof, state, cf, opts);
    } else if (cf.type === 'weighted-clue-conflict') {
      opts.badCells = new Set([cf.clue.cell]);
      text = `矛盾：${weightedReason(cf.clue, weightedInfo(N, state, cf.clue, buildAdj(N)))}。`;
    } else if (cf.type === 'clue-conflict') {
      opts.badCells = new Set([cf.clue.cell]);
      const cl = `圈出的线索 ${cf.clue.value}`;
      if (cf.kind === 'too-many') text = `矛盾：${cl} 的邻格中已确定有 ${cf.m} 颗雷，超过线索值 ${cf.clue.value}。`;
      else text = `矛盾：${cl} 最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知邻格），达不到线索值 ${cf.clue.value}。`;
    } else if (cf.type === 'quad-conflict') {
      opts.badCells = new Set(E.quadBlock(N, cf.top));
      text = '矛盾：红框内的 2×2 区域四格全空，违反 [Q] 无方。';
    } else if (cf.type === 'quad-quota-conflict') {
      const info = quadPackingInfo(N, state, cf.clue, cf.tops, buildAdj(N));
      const lab = labeler(info.groups.flat());
      opts.quadTops = cf.tops;
      opts.badCells = new Set([cf.clue.cell]);
      const nameCell = c => `<b>${escHtml(lab.of(c))}</b>`;
      const clue = `线索 ${cf.clue.value}`;
      const region = formulaRegions(info.groups.map(unitTerms), proof.target.cell);
      const figure = renderFigure(proof, state, { ...opts, ...region.figure });
      const detail = renderFigure(proof, state, { ...opts, letters: lab.map });
      const detailText = describeQuadQuotaConflict(info, cf.clue, nameCell, clue, '<br>');
      text = describeQuadQuotaConflict(info, cf.clue, nameCell, clue, '<br>', region);
      return cardHtml(figure, text, 'pconflict pformula', formulaDetails(detail, detailText));
    } else if (cf.type === 'conn-conflict') {
      const a = cf.pair[0], b = cf.pair[1];
      const adj = buildAdj(N);
      const comp = connComps(state, -1, adj, n);
      const mines = knownMinesArr(state);
      const ids = [...new Set(mines.map(m => comp[m]))];
      const comps = new Map();
      for (const m of mines) comps.set(m, ids.indexOf(comp[m]));
      opts.comps = comps;
      const lab = labeler([a, b]);
      opts.letters = lab.map;
      opts.badCells = new Set([a, b]);
      text = `矛盾：由 [C] 八连通，排除所有已确定为安全的格子后，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 分属两个互不连通的区域（图中不同底色），已无任何可用格能把它们连起来，与 [C] 矛盾。`;
    } else if (cf.type === 'path-clue-conflict') {
      const [a, b] = cf.pair;
      const lab = labeler([a, b]);
      const remaining = cf.clue.value - cf.m;
      const dist = cluePathDistances(state, a, cf.group, buildAdj(N));
      opts.letters = lab.map;
      opts.useCells = new Set([cf.clue.cell]);
      opts.routeSets = [[], cf.group];
      opts.pathReached = new Set(reachableCells(dist.map(d => Number(d >= 0 && d <= remaining))));
      opts.pathFrontier = pathSplitFrontier(N, state, opts.pathReached);
      const ends = minePairRef(a, b, assumedCells, lab, proof.target.cell);
      text = describeCluePathConflict(cf, ends, '经过的橙框格', `线索 ${cf.clue.value}`) +
        `<br>按这条线索的上限，从 ${lettersList([a], lab)} 只能到蓝底区域，连不到 ${lettersList([b], lab)}。`;
    } else if (cf.type === 'total-conflict') {
      const cl = `[R] 总雷数=${cf.total}`;
      if (cf.kind === 'too-many') text = `矛盾：由 ${cl}，盘面已确定有 ${cf.m} 颗雷，超过总雷数。`;
      else text = `矛盾：由 ${cl}，盘面最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知格），达不到总雷数。`;
    } else if (cf.type === 'corridor-conflict') {
      const S = cf.S, a = cf.pair[0], b = cf.pair[1];
      const GP = '__GROUP__';
      const lab = labeler([GP, a, b]);
      const Lg = lab.of(GP);
      opts.letters = lab.map;
      opts.useCells = new Set([cf.clue.cell]);
      opts.cutsetRegions = (regions || []).concat([S]);
      opts.cutsetLabels = new Map([[S.slice().sort((x, y) => x - y).join(','), Lg]]);
      opts.badCells = new Set([a, b]);
      text = `矛盾：由 [C] 八连通，若瓶颈组 <b>${escHtml(Lg)}</b>（紫色框 ≥1 区域）全为空，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 将不连通，故瓶颈组 <b>${escHtml(Lg)}</b> 中至少有一格是雷；但圈出的线索 ${cf.clue.value} 的邻格中已有 ${cf.m} 颗雷，已达到线索值上限，无法再容纳瓶颈组里的雷，与 [C] 矛盾。`;
    } else if (cf.type === 'clue-diff-conflict') {
      opts.clueBadges = new Map([[cf.c1.cell, '①'], [cf.c2.cell, '②']]);
      opts.badCells = new Set([cf.c1.cell, cf.c2.cell]);
      text = `矛盾：线索①与②联立后，两线索共有格所需雷数同时要求 ≥ ${cf.info.sMin} 且 ≤ ${cf.info.sMax}，无解。`;
    } else if (cf.type === 'assume-conflict') {
      opts.badCells = new Set([cf.cell]);
      text = '矛盾：反设与已有赋值直接矛盾。';
    } else {
      text = '矛盾。';
    }
    return cardHtml(renderFigure(proof, state, opts), text, 'pconflict');
  }

  function renderNodeCards(proof, node, stateBefore, assumedCells, regions) {
    const st = stateBefore.slice();
    const assume = node.assume;
    const assumed = assumedCells.slice();
    const regs = (regions || []).slice();
    const regKey = (arr) => arr.slice().sort((a, b) => a - b).join(',');
    const regSeen = new Set(regs.map(regKey));
    const addRegion = (S) => {
      const k = regKey(S);
      if (!regSeen.has(k)) { regSeen.add(k); regs.push(S.slice()); }
    };
    if (assume) {
      if (st[assume.cell] === UNK) st[assume.cell] = assume.val;
      if (assumed.indexOf(assume.cell) < 0) assumed.push(assume.cell);
    }
    if (node.conflict && node.conflict.type === 'assume-conflict') {
      return renderConflictCard(proof, node.conflict, st, assumed, regs);
    }
    let html = '';
    const bounds = new Map();
    const weighted = new Map();
    const parity = new Map(), parityLab = labeler([]);
    const linear = new Map();
    const mineFacts = new Map(), mineNumbers = new Map();
    const mineLab = labeler([]);
    const countCtx = { N: proof.N, clues: proof.clues, quad: proof.quad, multi: proof.multi, liar: proof.liar, total: proof.total, adj: buildAdj(proof.N) };
    const linearRefs = node.steps.filter(s => s.kind === 'linear-bound').flatMap(s => s.rule.from);
    const linearClues = [...new Set(linearRefs.filter(p => p.kind === 'clue').map(p => p.cell))].sort((a, b) => a - b);
    const linearCells = linearClues.flatMap(c => countCtx.adj[c]).concat(linearRefs
      .filter(p => p.kind === 'quad').flatMap(p => E.quadBlock(proof.N, p.top)));
    const linearLab = labeler([proof.target.cell, ...linearCells.filter(c => st[c] === UNK).sort((a, b) => a - b)]);
    const linearClueLabels = new Map(linearClues.map((c, i) => [c, caseBadge(i)]));
    const weightedClues = [...new Set(node.steps.filter(s => isWeightedStep(s) || isParityStep(s))
      .flatMap(s => s.rule.clues ?? [s.rule.clue, s.rule.minus, s.rule.source].filter(c => c != null)))].sort((a, b) => a - b);
    const weightedCells = weightedClues.flatMap(c => countCtx.adj[c]);
    const clueLabels = new Map(weightedClues.map((c, i) => [c, i < 20 ? caseBadge(i) : String(i + 1)]));
    const weightedLab = labeler([proof.target.cell, ...weightedCells.filter(c => st[c] === UNK).sort((a, b) => a - b)]);
    for (const [i, step] of node.steps.entries()) {
      if (step.kind === 'mine-fact') {
        html += renderMineFactCard(proof, step, st, assumed, countCtx, mineFacts, mineLab, mineNumbers, i + 1);
        mineFacts.set(step.id, step.fact);
        mineNumbers.set(step.id, i + 1);
        for (const x of step.conclusions || []) st[x.cell] = x.val;
      } else if (step.kind === 'linear-bound') {
        html += renderLinearCard(proof, step, st, assumed, countCtx, linear, linearLab, linearClueLabels);
        linear.set(step.id, step.bound);
        for (const x of step.conclusions || []) st[x.cell] = x.val;
      } else if (step.kind === 'weighted-count') {
        html += renderWeightedCard(proof, step, st, assumed, countCtx, weighted, weightedLab, clueLabels);
        weighted.set(step.id, step.count);
        for (const x of step.conclusions || []) st[x.cell] = x.val;
      } else if (step.kind === 'weighted-overlap') {
        html += renderWeightedOverlapCard(proof, step, st, assumed, countCtx, weightedLab, clueLabels, i + 1);
        for (const x of step.conclusions) st[x.cell] = x.val;
      } else if (isParityStep(step)) {
        const info = Weighted.inspectParity(step, countCtx, st, parity);
        html += renderParityCard(proof, step, st, assumed, info, parityLab, clueLabels);
        parity.set(step.id, step.parity);
        for (const x of step.conclusions || []) st[x.cell] = x.val;
      } else if (step.kind === 'bound') {
        html += renderCountCard(proof, step, st, assumed, countCtx, bounds);
        bounds.set(step.id, step.bound);
        for (const x of step.conclusions || []) st[x.cell] = x.val;
      } else if (step.kind === 'derive') {
        html += step.rule.type === 'count-fill' ? renderCountCard(proof, step, st, assumed, countCtx, bounds)
          : renderDeriveCard(proof, step, st, assumed, regs);
        if (step.rule && step.rule.type === 'corridor-unit') addRegion(step.rule.S);
        for (const c of step.conclusions) st[c.cell] = c.val;
      } else if (step.kind === 'lemma') {
        html += renderLemmaCard(proof, step, st, assumed, regs);
        st[step.cell] = step.val;
      }
    }
    if (node.conflict) html += renderConflictCard(proof, node.conflict, st, assumed, regs);
    return html;
  }

  function renderLemmaCard(proof, step, stateBefore, assumedCells, regions) {
    const cell = step.cell, val = step.val;
    const lab = labeler([cell]);
    const L = lab.of(cell);
    const locOpts = {
      letters: lab.map,
      focusCells: new Set([cell]),
      assumedCells,
      targetCell: proof.target.cell,
      cutsetRegions: (regions || []).slice(),
    };
    const locFig = renderFigure(proof, stateBefore, locOpts);
    const subCards = renderNodeCards(proof, step.subproof, stateBefore, assumedCells, regions);
    const headText = `<b>引理（分情况证明：先反证该格取另一值，再在主分支继续）</b>：<b>${escHtml(L)}</b> 格必为${valText(val)}。<br>` +
      `证明（反证）：假设 <b>${escHtml(L)}</b> 格为${valText(1 - val)}（虚线蓝框；下面每一步的字母都从 A 重新编号，只在该步的图里有效）：`;
    return `<div class="pstep plemma"><div class="pstep-fig">${locFig}</div><div class="pstep-text">${headText}</div></div>` +
      `<div class="pl-sub">${subCards}<div class="pl-subend">上述反设推出矛盾，故 <b>${escHtml(L)}</b> 格必为${valText(val)}，引理得证。</div></div>`;
  }

  function proofComplexity(proof) {
    let steps = 0, branches = 0;
    const pending = [proof.root];
    while (pending.length) {
      const node = pending.pop();
      if (node.conflict) steps++;
      for (const step of node.steps) {
        if (step.kind === 'lemma') {
          // Count the expanded subproof, not the lemma heading or its restated conclusion.
          branches++;
          pending.push(step.subproof);
        } else if (step.kind === 'bound' || isWeightedStep(step) || isParityStep(step) || step.kind === 'linear-bound' || step.kind === 'mine-fact') {
          steps++;
        } else if (step.kind === 'derive') {
          steps += ['quad-diff-cover', 'liar-pair-quota'].includes(step.rule.type) ? 2 : 1;
          if (step.rule.type === 'liar-overlap-bound') steps += 1 + Number(step.rule.close != null);
          if (step.rule.type === 'liar-count-chain') steps += step.rule.ops.length - 1;
          if (step.rule.type === 'liar-pair-quota' && step.rule.cases.length > 1) branches += step.rule.cases.length;
          if (step.rule.type === 'path-split' && step.rule.clues.length > 1) branches += step.rule.clues.length;
          if (step.rule.type === 'path-quota') branches += 2;
        }
      }
    }
    return { steps, branches };
  }

  function renderProofHtml(proof) {
    const facts = Int8Array.from(proof.facts);
    const target = proof.target;
    const direct = proof.mode === 'direct' || (proof.root && proof.root.direct);
    const rootAssume = direct ? null : proof.root.assume;
    const evParts = [];
    if (proof.clues.length) evParts.push('图中橄榄底的证据线索格');
    if (proof.conn) evParts.push('[C] 八连通');
    if (proof.quad) evParts.push('[Q] 无方');
    if (proof.total != null) evParts.push(`[R] 总雷数=${proof.total}`);
    let html = '<div class="phtml">';
    html += `<div class="ptheorem"><b>定理</b>：在提示证据 [ ${evParts.join(' + ') || '无'} ] 与盘面已知事实（⚑=已知雷；已翻开的数字格与 ? 格=已知安全格）下，${target.value === MINE ? '<b>绿框目标格必为雷</b>' : '<b>绿框目标格必为空</b>'}。</div>`;
    if (proof.multi) html += '<p>[M] 多雷：灰底或灰色顶边标出染色格，里面的雷在线索中计 2；[R] 总雷数按雷格计。</p>';
    if (proof.liar) html += '<p>[L] 误差：每条线索允许的实际值是显示值减 1 或加 1。</p>';
    const initFig = renderFigure(proof, facts, { targetCell: target.cell });
    const hasPathSplit = direct && proof.root.steps.some(s => isPathCaseSplit(s.rule));
    const hasWeightedCounts = proof.root.steps.some(isWeightedStep);
    const hasLinearBounds = proof.root.steps.some(s => s.kind === 'linear-bound');
    const hasOverlapBound = proof.root.steps.some(s => ['liar-count-chain', 'liar-overlap-bound'].includes(s.rule?.type));
    const hasRegionalProjection = proof.root.steps.some(s =>
      s.rule?.type === 'liar-count-chain' && s.rule.ops.some(op => op.kind === 'project-count'));
    const hasRegionFormulas = hasLinearBounds || hasWeightedCounts || proof.root.steps.some(s =>
      ['clue-diff', 'quad-diff-cover', 'intersection'].includes(s.rule?.type));
    const hasBounds = hasWeightedCounts || proof.root.steps.some(s => s.kind === 'bound');
    const hasQuadCover = proof.root.steps.some(s => s.rule?.type === 'quad-diff-cover');
    const hasLocalCover = proof.root.steps.some(s => s.kind === 'mine-fact' && s.rule.type === 'cover');
    const modeText = direct ? (hasPathSplit ? '下面用分类讨论直接证明。' : hasLocalCover ? '下面分步推导。' : '下面直接证明。')
      : '下面用反证法证明。';
    const legendTail = direct
      ? '白色描边=这一步引用的线索，紫色框 ≥1=至少有一雷的格组。' +
        (hasBounds
          ? '蓝色细框标出本步算出的其他格组雷数界限，框内的「雷」或「空」表示该格已确定。其余新推出的格子用黄色描边。'
          : '黄色描边=这一步新推出的格子。' +
            (hasPathSplit ? '图中细框=各分类情况涉及的线索邻格。'
              : hasQuadCover ? '编号紫框=参与计数的 2×2 方块。' : ''))
      : '黄色描边=这一步新推出的格子，白色描边=这一步引用的线索，紫框 ≥1=至少有一雷的格组，编号紫框=参与计数的 2×2 方块，红色描边=冲突所在，虚线蓝框=反证假设格。';
    const lettersNote = hasQuadCover || hasLinearBounds || hasWeightedCounts
      ? '步骤图若使用字母，同一字母代表同一格；算式中有雷为 1，无雷为 0。'
        : '每一步都从 A 开始重新编号，字母只在该步自己的图里有效。';
    const linearLegend = hasLinearBounds ? '编号紫框是参与推导的 2×2 方块。' : '';
    const onlyWeighted = direct && proof.root.steps.length && proof.root.steps.every(s => isWeightedStep(s) || isParityStep(s));
    const onlyMineFacts = direct && proof.root.steps.length && proof.root.steps.every(s => s.kind === 'mine-fact');
    const guide = hasOverlapBound ? '白框标出本步引用的线索。每张图按本步重新划区，色区表示整片区域的' +
      (proof.multi ? '总点数（染色雷计 2 点）' : '总雷数') + (hasRegionalProjection && proof.multi
        ? '。目标格按点数计时遵循同样的权重；算式里若把它写成格子状态，空为 0、雷为 1。'
        : '；单独写「目标格」时，空为 0、雷为 1。')
      : onlyMineFacts ? '步骤图中，白框标出本步用到的线索，编号紫框标出用到的 2×2 方块；各步的同一字母代表同一格。'
      : onlyWeighted ? '步骤图中，白框标出本步用到的线索。' +
        (proof.root.steps.some(isParityStep) ? '各步的同一字母代表同一格。' : '')
      : `每一步左侧都是当时的盘面，字母 <b>A、B、C…</b> 对应图中同字母标记的格子。${lettersNote}${legendTail}${linearLegend}`;
    const regionGuide = hasRegionFormulas
      ? `算式里的色区只对应本步盘面，表示该区的雷数${proof.multi ? '；加权时按点计' : ''}。需要时可展开「逐格算式」。` : '';
    html += cardHtml(initFig, `<b>提示局面</b>：橄榄底=提示证据线索，绿框 <b>!</b> = 目标格。${modeText}${regionGuide}${guide}`, 'poverview');
    if (!direct) {
      const st = facts.slice();
      st[rootAssume.cell] = rootAssume.val;
      const assumeFig = renderFigure(proof, st, { assumedCells: [rootAssume.cell], targetCell: target.cell });
      html += cardHtml(assumeFig, `<b>反证假设</b>：绿框目标格为${valText(rootAssume.val)}（虚线蓝框）。`, 'passumption');
    }
    html += renderNodeCards(proof, proof.root, facts, []);
    if (direct) {
      html += `<div class="pconclude">综上，绿框目标格必为${valText(target.value)}。 ∎</div>`;
    } else {
      html += `<div class="pconclude">因此反设不成立，故绿框目标格必为${valText(target.value)}。 ∎</div>`;
    }
    html += '</div>';
    return html;
  }

  // ---------- legacy coordinate-only text proof (debugging aid) ----------
  function renderProofText(proof) {
    const N = proof.N;
    const cn = (i) => cellName(N, i);
    const target = proof.target;
    const evParts = [];
    for (const c of proof.clues) evParts.push(`${cn(c.cell)}=${c.value}`);
    if (proof.conn) evParts.push('[C] 八连通');
    if (proof.quad) evParts.push('[Q] 无方');
    if (proof.total != null) evParts.push(`[R] 总雷数=${proof.total}`);
    if (proof.multi) evParts.push('[M] 染色格在线索中计 2，[R] 仍按雷格计');
    if (proof.liar) evParts.push('[L] 每条线索的实际值为显示值减 1 或加 1');
    const clueRef = (c) => `${cn(c.cell)}=${c.value}`;
    const liarCtx = { N, clues: proof.clues, multi: proof.multi, liar: proof.liar, total: proof.total, adj: buildAdj(N) };
    const textLiarClue = (clue, state) => describeLiarClue(liarCtx, clue, numericClueInfo(liarCtx, state, clue), cn(clue.cell)) + '。';
    const textLiarPair = (rule, state) => {
      const info = inspectLiarPair(liarCtx, state, rule);
      const diff = liarPairDifference(liarCtx, info);
      const conclusions = describeCellConclusions(info.conclusions, cn);
      if (diff) return describeLiarDifference(info, diff, proof.multi, [`线索 ${cn(rule.c1.cell)}`, `线索 ${cn(rule.c2.cell)}`,
        info.a.length === 1 ? cn(info.a[0]) : '第一条线索独有的未知格',
        info.b.length === 1 ? cn(info.b[0]) : '第二条线索独有的未知格'], conclusions);
      return describeLiarPair(info, proof.multi, [`线索 ${clueRef(rule.c1)}`, `线索 ${clueRef(rule.c2)}`,
        '公共区 ' + cellsName(N, info.shared), '第一条线索独有的邻格', '第二条线索独有的邻格']) + conclusions;
    };
    function textDerive(rule, concl, stateBefore) {
      if (rule.type === 'liar-clue-unit') return textLiarClue(rule.clue, stateBefore) + describeCellConclusions(concl, cn);
      if (rule.type === 'liar-pair-unit') return textLiarPair(rule, stateBefore);
      if (rule.type === 'liar-pair-quota') {
        const info = liarPairQuotaInfo(liarCtx, stateBefore, rule);
        return describeLiarPairQuota(liarCtx, info, [rule.c1, rule.c2, rule.cap].map(c => `线索 ${cn(c.cell)}`),
          [`公共区（${cellsName(N, info.pair.shared)}）`, '甲区', '乙区'], cells => cellsName(N, cells), '\n  ');
      }
      if (rule.type === 'liar-count-chain' || rule.type === 'liar-overlap-bound') {
        const chain = rule.type === 'liar-count-chain' ? rule : expandLegacyLiarBound(liarCtx, stateBefore, rule);
        return describeLiarCountChain(liarCtx, stateBefore, chain, cn);
      }
      if (rule.type === 'total-partition') {
        const info = totalPartitionInfo(liarCtx, stateBefore, rule.clue);
        return describeTotalPartition(liarCtx, info, `线索 ${clueRef(rule.clue)}`, '未知邻格', '其余未知格') + describeCellConclusions(concl, cn);
      }
      if (rule.type === 'weighted-clue-unit') {
        const [x] = concl;
        const info = weightedInfo(N, stateBefore, rule.clue, buildAdj(N), { cell: x.cell, val: 1 - x.val });
        return `若 ${cn(x.cell)} 为${valText(1 - x.val)}，${weightedReason(rule.clue, info)}，故该格必为${valText(x.val)}。`;
      }
      if (rule.type === 'quad-unit') {
        return `由 [Q] 无方：以 ${cn(rule.top)} 为左上角的 2×2 区域中，其余三格都已知为空，故 ${cn(concl[0].cell)} 必为雷。`;
      }
      if (rule.type === 'quad-diff-cover') {
        const cell = concl[0].cell;
        const info = quadDiffCoverInfo(N, stateBefore, rule.c1, rule.c2, cell, rule.tops, buildAdj(N));
        return describeQuadDiffCover(info, cell, cn, `线索 ${clueRef(rule.c1)}`, `线索 ${clueRef(rule.c2)}`, ' ').join('\n   ');
      }
      if (rule.type === 'quad-quota') {
        const info = quadPackingInfo(N, stateBefore, rule.clue, rule.tops, buildAdj(N));
        const groups = info.groups.map(g => `{${cellsName(N, g)}}`).join('、');
        return `由 [Q] 无方：互不重叠的 ${groups} 各至少有一颗雷，恰好用完线索 ${clueRef(rule.clue)} 剩下的 ${info.need} 颗雷，故 ${cellsName(N, info.outside)} 全为空。`;
      }
      if (rule.type === 'quad-overlap-quota') {
        const info = quadOverlapInfo(N, stateBefore, rule.source, rule.clue, rule.tops, buildAdj(N));
        const groups = info.groups.map(g => `{${cellsName(N, g)}}`).join('、');
        return `由 [Q] 无方，${info.groups.length === 1 ? '格组' : '各格组'} ${groups} 至少有一颗雷，且只属于线索 ${clueRef(rule.source)} 的邻格。因此两条线索的共有格 ${cellsName(N, info.shared)} 至多有 ${info.limit} 颗雷。线索 ${clueRef(rule.clue)} 还需 ${info.r2} 颗雷，故其独有邻格 ${cellsName(N, info.rest)} 全为雷。`;
      }
      if (rule.type === 'quad-joint-quota') {
        const { first, second, p, q } = quadJointInfo(N, stateBefore, rule.source, rule.clue, rule, buildAdj(N));
        const groups = arr => arr.map(g => `{${cellsName(N, g)}}`).join('、');
        const carry = cellsName(N, first.shared), meet = cellsName(N, second.shared);
        const pUsed = p.groups.length ? `，先扣除 ${groups(p.groups)} 各至少一雷` : '';
        const qUsed = q.groups.length ? `，再扣除 ${groups(q.groups)} 各至少一雷` : '';
        return `由 [Q]，${groups(first.groups)} 各需要一雷。线索 ${clueRef(rule.source)} 还需 ${p.need} 颗雷${pUsed}，两组独有格 ${cellsName(N, first.wings)} 合计至多一雷，因此共有格 ${carry} 至少有一雷。` +
          `线索 ${clueRef(rule.clue)} 还需 ${q.need} 颗雷，扣掉 ${carry} 的至少一雷${qUsed}，给 ${groups(second.groups)} 合计至多留一雷。两组各需一雷，这颗雷就在共有格 ${meet}${second.shared.length === 1 ? '（该格必为雷）' : ' 中'}，独有格 ${cellsName(N, second.wings)} 全为空。`;
      }
      if (rule.type === 'clue-unit') {
        const cells = cellsName(N, concl.map(x => x.cell));
        if (rule.mode === 'all-safe') {
          return `由线索 ${clueRef(rule.clue)}：邻格已有 ${rule.m} 颗雷，恰好满足线索，故其余 ${rule.u} 个未知邻格 ${cells} 全为空。`;
        }
        return `由线索 ${clueRef(rule.clue)}：邻格已有 ${rule.m} 颗雷，还需 ${rule.clue.value - rule.m} 颗但只剩 ${rule.u} 个未知邻格，故 ${cells} 全为雷。`;
      }
      if (rule.type === 'total-unit') {
        const cells = cellsName(N, concl.map(x => x.cell));
        if (rule.mode === 'all-safe') {
          return `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，恰好达到总雷数，故其余 ${rule.u} 个未知格 ${cells} 全为空。`;
        }
        return `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，还差 ${rule.total - rule.m} 颗但只剩 ${rule.u} 个未知格，故 ${cells} 全为雷。`;
      }
      if (rule.type === 'conn-cut') {
        const v = rule.cell, a = rule.pair[0], b = rule.pair[1];
        return `由 [C] 八连通：若 ${cn(v)} 为空，${cn(a)} 与 ${cn(b)} 两颗雷将分属两个互不连通的非安全连通块（所有连通路径必经 ${cn(v)}），故 ${cn(v)} 必为雷。`;
      }
      if (rule.type === 'clue-cut') {
        const { cell: x, S, anchor } = rule;
        const route = S.includes(x) ? `若组里的雷不在 ${cn(x)}，它要连到` : '组里的雷要连到';
        const dest = anchor == null ? '其他已知雷' : `雷 ${cn(anchor)}`;
        const need = rule.clue.value - rule.m;
        const outside = rule.u - S.length;
        return `由线索 ${clueRef(rule.clue)}：邻格还需 ${need} 颗雷，组外只有 ${outside} 个未知邻格，故 ${cellsName(N, S)} 中至少有一格是雷。${route}${dest}，必须经过 ${cn(x)}。所以由 [C] 八连通，${cn(x)} 必为雷。`;
      }
      if (rule.type === 'clue-overlap-unit') {
        const cells = cellsName(N, concl.map(c => c.cell));
        return `由线索 ${clueRef(rule.source)}，${cellsName(N, rule.S)} 中至少有 ${rule.need} 颗雷。这些格也在线索 ${clueRef(rule.clue)} 的邻格中，加上已知的 ${rule.m} 颗雷，恰好达到线索要求的 ${rule.clue.value} 颗。因此其余未知邻格 ${cells} 全为空。`;
      }
      if (rule.type === 'path-quota') {
        const [a, b] = rule.pair;
        return describePathQuota(rule, {
          source: ` ${clueRef(rule.source)}`, clue: ` ${clueRef(rule.clue)}`,
          group: cellsName(N, rule.group), rest: cellsName(N, rule.rest),
          ends: `雷 ${cn(a)} 与 ${cn(b)}`, target: cn(concl[0].cell), line: '',
        });
      }
      if (rule.type === 'path-split') {
        const x = concl[0].cell, a = rule.pair[0], b = rule.pair[1];
        const parts = rule.clues.map((rc, i) => {
          return `情况${caseBadge(i)}：在线索 ${clueRef(rc)} 的未知邻格（除 ${cn(x)} 外）中经过至少 ${rc.need} 个不同格，用完这条线索的余量`;
        });
        let cover = '';
        if (rule.reachable) {
          const frontier = [...pathSplitFrontier(N, stateBefore, new Set(rule.reachable))].sort((a, b) => a - b);
          cover = `若${pathSplitCaps(rule.clues)}，从 ${cn(a)} 可到的 ${rule.reachable.length} 格不含 ${cn(b)}。` +
            (frontier.length && frontier.length <= 8 ? `离开该区域须经过 ${cellsName(N, frontier)} 中的一格。` : '');
        }
        return `分类讨论（按 [C] 连通路径）：已知雷 ${cn(a)} 与 ${cn(b)} 之间必有一条雷路。${cover}至少有一种情况成立：${parts.join('；')}。因此 ${cn(x)} 必为空。`;
      }
      if (rule.type === 'corridor-unit') {
        const S = rule.S, a = rule.pair[0], b = rule.pair[1];
        return `由 [C] 八连通：若瓶颈组 ${cellsName(N, S)} 全为空，${cn(a)} 与 ${cn(b)} 两颗雷将分属两个互不连通的非安全连通块（路径必经这组格子），故瓶颈组中至少有一格是雷；再由线索 ${clueRef(rule.clue)}：邻格已有 ${rule.m} 颗雷，恰好只剩 1 颗可放，必落在瓶颈组里，故其余 ${concl.length} 个未知邻格 ${cellsName(N, concl.map(x => x.cell))} 全为空。`;
      }
      if (rule.type === 'clue-diff') {
        const info = diffInfo(stateBefore, rule.c1, rule.c2, buildAdj(N));
        return describeClueDiff(info, cn, cells => cellsName(N, cells), `线索 ${clueRef(rule.c1)}`, `线索 ${clueRef(rule.c2)}`, ' ');
      }
      return '（未知推导规则）';
    }
    function textConflict(cf, state) {
      if (cf.type === 'liar-clue-conflict') return '矛盾：' + textLiarClue(cf.clue, state);
      if (cf.type === 'liar-pair-conflict') return textLiarPair(cf, state);
      if (cf.type === 'weighted-clue-conflict') return `矛盾：${weightedReason(cf.clue, weightedInfo(N, state, cf.clue, buildAdj(N)))}。`;
      if (cf.type === 'quad-conflict') return `矛盾：以 ${cn(cf.top)} 为左上角的 2×2 区域四格全空，违反 [Q] 无方。`;
      if (cf.type === 'quad-quota-conflict') {
        const info = quadPackingInfo(N, state, cf.clue, cf.tops, buildAdj(N));
        return describeQuadQuotaConflict(info, cf.clue, cn, `线索 ${clueRef(cf.clue)}`, ' ');
      }
      if (cf.type === 'clue-conflict') {
        if (cf.kind === 'too-many') return `矛盾：线索 ${clueRef(cf.clue)} 的邻格中已确定 ${cf.m} 颗雷，超过线索值 ${cf.clue.value}。`;
        return `矛盾：线索 ${clueRef(cf.clue)} 最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知邻格），达不到线索值 ${cf.clue.value}。`;
      }
      if (cf.type === 'total-conflict') {
        if (cf.kind === 'too-many') return `矛盾：由 [R] 总雷数=${cf.total}，盘面已确定有 ${cf.m} 颗雷，超过总雷数。`;
        return `矛盾：由 [R] 总雷数=${cf.total}，盘面最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知格），达不到总雷数。`;
      }
      if (cf.type === 'conn-conflict') {
        const a = cf.pair[0], b = cf.pair[1];
        return `矛盾：由 [C] 八连通，排除所有已确定为安全的格子后，已知雷 ${cn(a)} 与 ${cn(b)} 分属两个互不连通的区域，已无任何可用格能把它们连起来，与 [C] 矛盾。`;
      }
      if (cf.type === 'path-clue-conflict') {
        const [a, b] = cf.pair;
        return describeCluePathConflict(cf, `雷 ${cn(a)} 与 ${cn(b)} `, `经过的 ${cellsName(N, cf.group)}`, `线索 ${clueRef(cf.clue)} `);
      }
      if (cf.type === 'corridor-conflict') {
        const a = cf.pair[0], b = cf.pair[1];
        return `矛盾：由 [C] 八连通，若瓶颈组 ${cellsName(N, cf.S)} 全为空，${cn(a)} 与 ${cn(b)} 两颗雷将不连通，故瓶颈组中至少有一格是雷；但线索 ${clueRef(cf.clue)} 的邻格已有 ${cf.m} 颗雷，已达上限、无法再容纳瓶颈组里的雷，矛盾。`;
      }
      if (cf.type === 'clue-diff-conflict') {
        return `矛盾：线索 ${clueRef(cf.c1)} 与 ${clueRef(cf.c2)} 联立后，两线索共有格所需雷数同时要求 ≥ ${cf.info.sMin} 且 ≤ ${cf.info.sMax}，无解。`;
      }
      if (cf.type === 'assume-conflict') {
        return `矛盾：反设 ${cn(cf.cell)} 为${valText(cf.val)} 与已有赋值直接矛盾。`;
      }
      return '矛盾。';
    }
    const lines = [];
    const countCtx = { N, clues: proof.clues, quad: proof.quad, multi: proof.multi, liar: proof.liar, total: proof.total, adj: buildAdj(N) };
    const direct = proof.mode === 'direct' || (proof.root && proof.root.direct);
    lines.push(`定理：在提示证据 [ ${evParts.join(' + ') || '无'} ] 与盘面已知事实下，${cn(target.cell)} 必为${valText(target.value)}。`);
    if (direct) {
      const hasPathSplit = proof.root.steps.some(s => isPathCaseSplit(s.rule));
      lines.push(hasPathSplit ? '证明（分类讨论，直接证明）：' : '证明（直接证明）：');
    } else {
      lines.push(`证明（反证）：假设 ${cn(proof.root.assume.cell)} 为${valText(proof.root.assume.val)}。`);
    }
    function emitNode(node, depth, state0) {
      const st = state0.slice();
      if (node.assume && st[node.assume.cell] === UNK) st[node.assume.cell] = node.assume.val;
      const pad = '  '.repeat(depth);
      if (node.conflict && node.conflict.type === 'assume-conflict') {
        lines.push(pad + textConflict(node.conflict, st));
        return;
      }
      let n = 0;
      const bounds = new Map();
      const weighted = new Map();
      const parity = new Map();
      const linear = new Map();
      const mineFacts = new Map(), mineNumbers = new Map();
      const countText = step => describeCountStep(step, countCtx, st, bounds,
        cells => cellsName(N, cells), c => ` ${clueRef(countCtx.clues.find(clue => clue.cell === c))} `, cells => `格组 ${cellsName(N, cells)} `,
        cells => sumOf(cells, cn), ' ');
      for (const step of node.steps) {
        if (step.kind === 'mine-fact') {
          const { fact, rule } = step;
          const info = MineRules.inspect(step, countCtx, st, mineFacts);
          const claim = fact.type === 'implication'
            ? `${cellsName(N, fact.cells)}${fact.cells.length > 1 ? ' 中任意一格' : ''} 有雷，则 ${cn(fact.target)} 有雷`
            : fact.cells.length === 1 ? `${cn(fact.cells[0])} 必为雷`
              : `${cellsName(N, fact.cells)} 中至少有一格是雷`;
          const ref = id => `结论 ${mineNumbers.get(id)}`;
          const sourceName = s => s.kind === 'quad' ? `[Q] 方块（左上角 ${cn(s.top)}）`
            : s.kind === 'clue' ? `线索 ${clueRef(countCtx.clues.find(c => c.cell === s.cell))}`
              : s.kind === 'total' ? '[R] 总雷数' : ref(s.id);
          let reason;
          if (rule.type === 'clue-comparison') {
            const { small, large, larger, smaller, gap } = info;
            reason = `${sourceName(large.ref)}的独有格 ${cellsName(N, larger)} 比${sourceName(small.ref)}的独有格 ${cellsName(N, smaller)} 多 ${gap} 颗雷；后者有雷就会填满前者。`;
          } else if (rule.type === 'cover') {
            const source = sourceName(info.cap.ref);
            const names = info.groups.map(g => sourceName(g.ref));
            reason = describeMineCover(info, {
              marked: fact.cells.map(cn).join('、'), names, source: ' ' + source,
              area: info.cap.ref.kind === 'total' ? '盘面上' : `${source}的邻格内`,
            });
          } else if (rule.type === 'group-source') {
            reason = `由${sourceName(info.source.ref)}。`;
          } else {
            reason = `由${ref(rule.group)}，无论哪格有雷：${info.paths.map(({ start, path }) =>
              path.length ? `${cn(start)} 经${path.map(e => ref(e.id)).join('、')}` : `${cn(start)} 本身在结论格组中`).join('；')}。`;
          }
          lines.push(pad + `${++n}. ${reason} 结论 ${n}：${claim}。`);
          mineFacts.set(step.id, fact);
          mineNumbers.set(step.id, n);
          for (const x of step.conclusions || []) st[x.cell] = x.val;
        } else if (step.kind === 'linear-bound') {
          const info = Linear.inspect(step, countCtx, st, linear);
          const nameClue = c => `线索 ${clueRef(countCtx.clues.find(x => x.cell === c))}`;
          const result = step.conclusions;
          const cell = result?.length === 1 && result[0].val === MINE ? result[0].cell : null;
          const cover = cell == null ? null : Linear.regionCover(info, cell);
          const wholeMines = proof.multi && describeWholeMineQuota(countCtx, step, info, nameClue, cn);
          const combination = proof.multi && describeWeightedCombination(countCtx, step, info, nameClue, ' ', cn);
          if (wholeMines) {
            lines.push(pad + `${++n}. ${wholeMines.text}`);
          } else if (combination) {
            lines.push(pad + `${++n}. ${combination.text}`);
          } else if (cover) {
            const cells = coverCells(cover, cell);
            const total = cover.cap.ref.kind === 'total';
            const source = total ? '[R] 总雷数' : nameClue(cover.cap.ref.cell);
            const names = cover.groups.map(({ ref }) => `方块（左上角 ${cn(ref.top)}）`);
            const text = describeMineCover(linearCoverQuota(cover, cells, countCtx, st), {
              marked: cellsName(N, cells), names, source: ' ' + source, area: total ? '盘面上' : `${source}的邻格内`,
            });
            const prior = cover.reasons.length ? `这些格中至少有一雷；由结论 ${cover.reasons.join('、')}，无论雷在哪格，都能推出 ${cn(cell)} 有雷。 ` : '';
            lines.push(pad + `${++n}. ${text} ${prior}结论 ${step.id}：${cn(cell)} 必为雷。`);
          } else {
            const { title, text } = describeLinearStep(step, info, cn, nameClue, ' ');
            lines.push(pad + `${++n}. 结论 ${step.id}：${title}。 ${text}`);
          }
          linear.set(step.id, step.bound);
          for (const x of step.conclusions || []) st[x.cell] = x.val;
        } else if (step.kind === 'weighted-count') {
          const info = Weighted.inspect(step, countCtx, st, weighted);
          const text = describeWeightedStep(N, step, info, cn, c => `线索 ${clueRef(countCtx.clues.find(x => x.cell === c))}`, ' ');
          lines.push(pad + `${++n}. 结论 ${step.id}：` + text);
          weighted.set(step.id, step.count);
          for (const x of step.conclusions || []) st[x.cell] = x.val;
        } else if (step.kind === 'weighted-overlap') {
          const info = Weighted.inspectOverlap(step, countCtx, st);
          const nameClue = c => `线索 ${clueRef(countCtx.clues.find(x => x.cell === c))}`;
          const text = describeWeightedOverlap(N, step, info, nameClue, plainOverlapRegion, cn).join(' ');
          lines.push(pad + `${++n}. 结论 ${n}：` + text);
          for (const x of step.conclusions) st[x.cell] = x.val;
        } else if (isParityStep(step)) {
          const info = Weighted.inspectParity(step, countCtx, st, parity);
          const text = describeParityStep(step, info, cn, c => `线索 ${clueRef(c)} `).join(' ');
          lines.push(pad + `${++n}. 结论 ${step.id}：${text}`);
          parity.set(step.id, step.parity);
          for (const x of step.conclusions || []) st[x.cell] = x.val;
        } else if (step.kind === 'bound') {
          lines.push(pad + `${++n}. 结论 ${step.id}：` + countText(step));
          bounds.set(step.id, step.bound);
          for (const x of step.conclusions || []) st[x.cell] = x.val;
        } else if (step.kind === 'derive') {
          n++;
          lines.push(pad + `${n}. ` + (step.rule.type === 'count-fill' ? countText(step) : textDerive(step.rule, step.conclusions, st)));
          for (const c of step.conclusions) st[c.cell] = c.val;
        } else if (step.kind === 'lemma') {
          n++;
          lines.push(pad + `${n}. 引理：先证 ${cn(step.cell)} 必为${valText(step.val)}（反证其反值）：`);
          const sa = { ...step.subproof, assume: step.subproof.assume };
          lines.push(pad + `   反证假设：假设 ${cn(sa.assume.cell)} 为${valText(sa.assume.val)}。`);
          emitNode(sa, depth + 2, st);
          st[step.cell] = step.val;
          lines.push(pad + `   故 ${cn(step.cell)} 必为${valText(step.val)}。`);
        }
      }
      n++;
      if (node.conflict) lines.push(pad + `${n}. ` + textConflict(node.conflict, st));
    }
    emitNode(proof.root, 0, Int8Array.from(proof.facts));
    if (direct) lines.push(`故 ${cn(target.cell)} 必为${valText(target.value)}。 ∎`);
    else lines.push(`因此反设不成立，故 ${cn(target.cell)} 必为${valText(target.value)}。 ∎`);
    return lines.join('\n');
  }

  return { proveHint, hasOneStepProof, verifyProof, proofComplexity, renderProofHtml, renderProofText, parseRows, cellName };
});
