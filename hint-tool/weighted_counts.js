/* Group counts for [M] and parity for [M]/[L]. Each cell has a fixed weight across clues. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintWeightedCounts = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const UNK = -1, MINE = 1;
  const MAX_CARDS = 6, MAX_WORK = 6500, MAX_PARITY_LINKS = 4;

  const weight = (N, i) => E.mineWeight(Math.floor(i / N), i % N, true);
  const capacity = (N, cells) => cells.reduce((sum, i) => sum + weight(N, i), 0);
  const inGroup = (cells, group) => group.every(i => cells.includes(i));
  const without = (cells, group) => cells.filter(i => !group.includes(i));

  function clueFact(ctx, st, clue) {
    const neighbors = ctx.adj[clue.cell];
    const need = clue.value - capacity(ctx.N, neighbors.filter(i => st[i] === MINE));
    return { ...clue, cells: neighbors.filter(i => st[i] === UNK), need };
  }

  const parityWeight = (ctx, i) => ctx.multi === false ? 1 : weight(ctx.N, i);
  function clueParity(ctx, st, clue) {
    const neighbors = ctx.adj[clue.cell];
    const known = neighbors.reduce((sum, i) => sum + (st[i] === MINE ? parityWeight(ctx, i) : 0), 0);
    const need = clue.value - known;
    const cells = neighbors.filter(i => st[i] === UNK && parityWeight(ctx, i) === 1);
    // Both values allowed by [L] have the opposite parity to the display.
    return { ...clue, cells, need, parity: (need - Number(!!ctx.liar)) & 1, liar: !!ctx.liar, multi: ctx.multi !== false };
  }

  function inspectParity(step, ctx, st, established) {
    const { parity, rule } = step;
    if (step.id !== established.size + 1 || !rule || ![0, 1].includes(parity?.value) ||
        !Array.isArray(parity.cells) || !parity.cells.length || parity.cells.length > st.length ||
        parity.cells.some((c, i) => !Number.isInteger(c) || st[c] !== UNK ||
          parityWeight(ctx, c) !== 1 || (i && c <= parity.cells[i - 1]))) return null;
    const read = cell => {
      const clue = ctx.clues.find(c => c.cell === cell);
      return clue && clueParity(ctx, st, clue);
    };
    if (rule.type === 'parity-chain') {
      // A readable presentation of a combination whose two-cell rows form a path.
      if (parity.cells.length !== 2 || !Array.isArray(rule.clues) ||
          !rule.clues.length || rule.clues.length > MAX_PARITY_LINKS) return null;
      const [start, end] = parity.cells;
      const path = [start], links = [];
      let head = start, value = 0;
      for (const cell of rule.clues) {
        const link = read(cell);
        if (link?.cells.length !== 2 || !link.cells.includes(head)) return null;
        head = link.cells.find(c => c !== head);
        if (path.includes(head)) return null;
        path.push(head);
        links.push(link);
        value ^= link.parity;
      }
      return head === end && value === parity.value ? { links, path, conclusions: [] } : null;
    }
    if (rule.type === 'parity-combination') {
      if (!Array.isArray(rule.clues) || !rule.clues.length || rule.clues.length > ctx.clues.length ||
          new Set(rule.clues).size !== rule.clues.length) return null;
      const sources = [], seen = new Set(), remaining = new Set();
      let value = 0;
      for (const id of rule.clues) {
        const clue = read(id);
        if (!clue?.cells.length) return null;
        sources.push(clue);
        value ^= clue.parity;
        for (const c of clue.cells) {
          seen.add(c);
          if (!remaining.delete(c)) remaining.add(c);
        }
      }
      if (value !== parity.value || remaining.size !== parity.cells.length ||
          parity.cells.some(c => !remaining.has(c))) return null;
      return { sources, canceled: [...seen].filter(c => !remaining.has(c)),
        conclusions: parity.cells.length === 1 ? [{ cell: parity.cells[0], val: value }] : [] };
    }
    if (rule.type !== 'parity-transfer' || parity.cells.length !== 1) return null;
    const clue = read(rule.clue), group = established.get(rule.from);
    const [cell] = parity.cells;
    if (!clue || !group || clue.cells.length !== group.cells.length + 1 || group.cells.includes(cell) ||
        !clue.cells.includes(cell) || !inGroup(clue.cells, group.cells) ||
        (clue.parity ^ group.value) !== parity.value) return null;
    return { clue, group, conclusions: [{ cell, val: parity.value }] };
  }

  // Reduce the clue parities over GF(2). Pivot on the target last so a
  // singleton target row appears iff its parity follows by cancellation.
  // Keep the source rows with each pivot; the verifier replays their sum.
  function isolateParity(clues, target, cellCount) {
    const bit = c => 1n << BigInt(c);
    const goal = bit(cellCount);
    const byCell = new Map(), pivots = new Map();
    for (const clue of clues) {
      for (const cell of clue.cells) {
        if (!byCell.has(cell)) byCell.set(cell, []);
        byCell.get(cell).push(clue);
      }
    }
    // Visit the target's component in order of overlap, to favor local proofs.
    const queue = (byCell.get(target) || []).slice(), seen = new Set(queue);
    for (const clue of queue) {
      let mask = clue.cells.reduce((m, c) => m | (c === target ? goal : bit(c)), 0n);
      let refs = bit(clue.cell), value = clue.parity;
      while (mask) {
        if (mask === goal) return { value, sources: queue.filter(c => refs & bit(c.cell)) };
        const key = mask & -mask, pivot = pivots.get(key);
        if (!pivot) {
          pivots.set(key, { mask, refs, value });
          break;
        }
        mask ^= pivot.mask;
        refs ^= pivot.refs;
        value ^= pivot.value;
      }
      for (const c of clue.cells) for (const next of byCell.get(c)) {
        if (seen.has(next)) continue;
        seen.add(next);
        queue.push(next);
      }
    }
    return null;
  }

  function parityChainOrder(sources, cells) {
    if (cells.length !== 2 || sources.length > MAX_PARITY_LINKS || sources.some(c => c.cells.length !== 2)) return null;
    const pending = sources.slice(), links = [], visited = new Set(cells.slice(0, 1));
    let head = cells[0];
    while (pending.length) {
      const i = pending.findIndex(c => c.cells.includes(head));
      if (i < 0) return null;
      const [link] = pending.splice(i, 1);
      head = link.cells.find(c => c !== head);
      if (visited.has(head)) return null;
      visited.add(head);
      links.push(link.cell);
    }
    return head === cells[1] ? links : null;
  }

  function proveParity(ctx, st, target) {
    if (parityWeight(ctx, target.cell) !== 1) return null;
    const clues = ctx.clues.map(c => clueParity(ctx, st, c)).sort((a, b) => a.cell - b.cell);
    const result = isolateParity(clues, target.cell, st.length);
    if (!result || result.value !== target.value) return null;
    const { sources } = result;
    const clue = sources.filter(c => c.cells.includes(target.cell)).sort((a, b) => a.cells.length - b.cells.length)[0];
    const cells = without(clue.cells, [target.cell]);
    const final = { kind: 'weighted-parity', id: cells.length ? 2 : 1,
      parity: { cells: [target.cell], value: target.value }, conclusions: [{ cell: target.cell, val: target.value }] };
    if (!cells.length) return { assume: null, direct: true, steps: [
      { ...final, rule: { type: 'parity-combination', clues: [clue.cell] } },
    ] };
    const rest = sources.filter(c => c !== clue), chain = parityChainOrder(rest, cells);
    return { assume: null, direct: true, steps: [
      { kind: 'weighted-parity', id: 1, parity: { cells, value: target.value ^ clue.parity },
        rule: chain ? { type: 'parity-chain', clues: chain }
          : { type: 'parity-combination', clues: rest.map(c => c.cell) } },
      { ...final, rule: { type: 'parity-transfer', clue: clue.cell, from: 1 } },
    ] };
  }

  function difference(left, right) {
    return right
      ? { pos: without(left.cells, right.cells), neg: without(right.cells, left.cells), need: left.need - right.need }
      : { pos: left.cells, neg: [], need: left.need };
  }

  function deduct(eq, fact) {
    if (!fact.cells.length) return null;
    if (inGroup(eq.pos, fact.cells)) return { ...eq, pos: without(eq.pos, fact.cells), need: eq.need - fact.value };
    if (inGroup(eq.neg, fact.cells)) return { ...eq, neg: without(eq.neg, fact.cells), need: eq.need + fact.value };
    return null;
  }

  // Signed sums of 1s and 2s fill their whole interval if there is a
  // weight-1 cell; otherwise all and only the even values are possible.
  function project(N, eq, cells) {
    const sign = inGroup(eq.pos, cells) ? 1 : inGroup(eq.neg, cells) ? -1 : 0;
    if (!sign || !cells.length) return null;
    const otherPos = sign > 0 ? without(eq.pos, cells) : eq.pos;
    const otherNeg = sign < 0 ? without(eq.neg, cells) : eq.neg;
    const minOther = -capacity(N, otherNeg), maxOther = capacity(N, otherPos);
    const hasOne = group => group.some(i => weight(N, i) === 1);
    const groupCap = capacity(N, cells), stride = hasOne(cells) ? 1 : 2;
    const otherStride = hasOne(otherPos) || hasOne(otherNeg) ? 1 : 2;
    const lo = Math.max(0, sign > 0 ? eq.need - maxOther : minOther - eq.need);
    const hi = Math.min(groupCap, sign > 0 ? eq.need - minOther : maxOther - eq.need);
    const values = [];
    for (let v = lo; v <= hi; v++) {
      if (v % stride === 0 && (eq.need - sign * v) % otherStride === 0) values.push(v);
    }
    return { sign, minOther, maxOther, otherStride, lo, hi, values };
  }

  function fill(ctx, count) {
    const val = count.value === 0 ? 0 : count.value === capacity(ctx.N, count.cells) ? MINE : UNK;
    return val === UNK ? [] : count.cells.map(cell => ({ cell, val }));
  }

  function overlapInfo(N, source, clue) {
    const group = cells => ({ cells, cap: capacity(N, cells) });
    const shared = group(source.cells.filter(i => clue.cells.includes(i)));
    if (!shared.cells.length) return null;
    const from = group(without(source.cells, shared.cells)), rest = group(without(clue.cells, shared.cells));
    const sourceValues = project(N, difference(source), shared.cells).values;
    const clueValues = project(N, difference(clue), shared.cells).values;
    const common = sourceValues.filter(v => clueValues.includes(v));
    if (!common.length) return null;
    return { source, clue, shared, from, rest, sourceValues, clueValues, common };
  }

  function overlapDeduction(N, info, method, region) {
    const { source, clue, shared, from, rest, common } = info;
    const group = { shared, from, rest }[region];
    if (!group.cells.length) return null;
    let value, transfer;
    if (method === 'bound-transfer') {
      if (region !== 'shared') return null;
      const lower = source.need - from.cap;
      if (lower <= Math.max(0, clue.need - rest.cap)) return null;
      // The shared lower bound reduces the other clue's exclusive budget.
      // A region with only weight-2 cells cannot use the last odd point.
      const room = clue.need - lower;
      const restMax = rest.cells.every(i => weight(N, i) === 2) ? room - room % 2 : room;
      const sharedMin = clue.need - restMax;
      if (sharedMin !== shared.cap) return null;
      transfer = { lower, room, restMax, sharedMin };
      value = sharedMin;
    } else {
      // A whole region can be full or empty only if the shared sum is unique.
      if (common.length !== 1) return null;
      const need = region === 'from' ? source.need : clue.need;
      value = region === 'shared' ? common[0] : need - common[0];
    }
    const conclusions = fill({ N }, { cells: group.cells, value });
    return conclusions.length ? { ...info, group, transfer, conclusions } : null;
  }

  function inspectOverlap(step, ctx, st) {
    const r = step.rule;
    if (r?.type !== 'weighted-overlap' || r.source === r.clue ||
        !['bound-transfer', 'domain-intersection'].includes(r.method) ||
        !['shared', 'from', 'rest'].includes(r.region)) return null;
    const source = ctx.clues.find(c => c.cell === r.source), clue = ctx.clues.find(c => c.cell === r.clue);
    if (!source || !clue) return null;
    const info = overlapInfo(ctx.N, clueFact(ctx, st, source), clueFact(ctx, st, clue));
    return info && overlapDeduction(ctx.N, info, r.method, r.region);
  }

  function proveOverlap(ctx, given, target) {
    const byCell = new Map(given.map(c => [c.cell, c]));
    let intersection = null;
    for (const clue of given) {
      if (!clue.cells.includes(target.cell)) continue;
      const near = new Set(clue.cells.flatMap(i => ctx.adj[i]));
      for (const cell of near) {
        const other = byCell.get(cell);
        if (!other || other === clue) continue;
        const directions = [[other, clue], [clue, other]];
        for (const [a, b] of directions) {
          const info = overlapInfo(ctx.N, a, b);
          if (!info) continue;
          const region = info.shared.cells.includes(target.cell) ? 'shared' : a === clue ? 'from' : 'rest';
          for (const method of ['bound-transfer', 'domain-intersection']) {
            if (method === 'domain-intersection' && intersection) continue;
            const d = overlapDeduction(ctx.N, info, method, region);
            if (!d || d.conclusions[0].val !== target.value) continue;
            const rule = { type: 'weighted-overlap', source: a.cell, clue: b.cell, method, region };
            const proof = { assume: null, direct: true, steps: [{ kind: 'weighted-overlap', rule, conclusions: d.conclusions }] };
            if (method === 'bound-transfer') return proof;
            intersection = proof;
          }
        }
      }
    }
    return intersection;
  }

  function inspect(step, ctx, st, established) {
    const { rule, count } = step;
    if (step.id !== established.size + 1 || rule?.type !== 'weighted-balance' || !Array.isArray(count?.cells) ||
        !count.cells.length || count.cells.length > 8 || !Number.isInteger(count.value) ||
        count.cells.some((i, k) => !Number.isInteger(i) || st[i] !== UNK || (k > 0 && i <= count.cells[k - 1])) ||
        !Array.isArray(rule.subtract) || rule.subtract.length > 16 || new Set(rule.subtract).size !== rule.subtract.length) return null;
    const getClue = i => ctx.clues.find(c => c.cell === i);
    const a = getClue(rule.clue), b = getClue(rule.minus);
    if (!a || (rule.minus != null && (!b || a === b))) return null;
    const left = clueFact(ctx, st, a), right = b && clueFact(ctx, st, b);
    const original = difference(left, right);
    let eq = original;
    const used = [];
    for (const id of rule.subtract) {
      const prior = established.get(id);
      if (!prior) return null;
      const cells = prior.cells.filter(i => st[i] === UNK);
      const value = prior.value - capacity(ctx.N, prior.cells.filter(i => st[i] === MINE));
      eq = deduct(eq, { cells, value });
      if (!eq) return null;
      used.push({ id, cells, value });
    }
    const projection = project(ctx.N, eq, count.cells);
    if (projection?.values.length !== 1 || projection.values[0] !== count.value) return null;
    return { left, right, original, eq, used, projection };
  }

  function prove(ctx, st, target, limit = MAX_CARDS) {
    const { N, clues } = ctx;
    if (!clues.length) return null;
    const given = clues.map(c => clueFact(ctx, st, c));
    const bases = given.map(left => ({ left, eq: difference(left) }));
    for (let i = 0; i < given.length; i++) for (let j = i + 1; j < given.length; j++) {
      let left = given[i], right = given[j];
      if (!left.cells.some(c => right.cells.includes(c))) continue;
      if (left.need < right.need) [left, right] = [right, left];
      const eq = difference(left, right);
      if (eq.pos.length || eq.neg.length) bases.push({ left, right, eq });
    }
    const known = new Map();
    let best = null, work = MAX_WORK;
    // At equal card counts, keep comparisons local so a visible clue can
    // provide the intermediate count before any subtraction is needed.
    const better = (item, old) => !old || item.cost < old.cost ||
      (item.cost === old.cost && item.distant < old.distant);
    for (let round = 0; round < limit && work > 0; round++) {
      // Only use groups obtained in earlier rounds. A count may have multiple
      // uses, so measure a proof by its distinct cards rather than its tree.
      const snapshot = [...known.values()];
      let changed = false;
      for (const { left, right, eq } of bases) {
        if (work <= 0) break;
        const comparesDistant = right && !ctx.adj[left.cell].includes(right.cell) ? 1 : 0;
        const candidates = snapshot.filter(f => inGroup(eq.pos, f.count.cells) || inGroup(eq.neg, f.count.cells));
        function explore(balance, start, sources, ancestors) {
          if (work-- <= 0 || ancestors.size >= (best?.cost ?? limit)) return;
          let distant = comparesDistant;
          for (const fact of ancestors) distant += fact.comparesDistant;
          for (const side of [balance.pos, balance.neg]) {
            if (!side.length) continue;
            const single = side.filter(i => weight(N, i) === 1);
            const groups = [side, ...(single.length > 0 && single.length < side.length
              ? [single, without(side, single)] : [])];
            for (const cells of groups) {
              const p = project(N, balance, cells);
              if (p?.values.length !== 1) continue;
              const count = { cells, value: p.values[0] };
              const cost = 1 + ancestors.size, key = cells.join(',');
              const item = { count, sources, ancestors, cost, distant, comparesDistant, clue: left.cell, minus: right?.cell };
              if (!better(item, known.get(key))) continue;
              known.set(key, item);
              changed = true;
              if (cells.includes(target.cell) && fill(ctx, count).some(c => c.val === target.value) &&
                  better(item, best)) best = item;
            }
          }
          for (let i = start; i < candidates.length && work > 0; i++) {
            const source = candidates[i];
            const next = deduct(balance, source.count);
            if (!next) continue;
            const used = new Set([...ancestors, source, ...source.ancestors]);
            if (used.size < (best?.cost ?? limit)) explore(next, i + 1, [...sources, source], used);
          }
        }
        explore(eq, 0, [], new Set());
        if (best?.cost === 1 && best.distant === 0) break;
      }
      // Preserve a single equation or subtraction when it already suffices.
      if (round === 0 && !best) {
        const overlap = proveOverlap(ctx, given, target);
        if (overlap) return overlap;
      }
      if (!changed || (best && best.cost <= round + 1)) break;
    }
    if (!best) return null;
    const steps = [], ids = new Map();
    function emit(fact) {
      if (ids.has(fact)) return ids.get(fact);
      const subtract = fact.sources.map(emit);
      const id = steps.length + 1;
      ids.set(fact, id);
      steps.push({
        kind: 'weighted-count', id, count: fact.count,
        rule: { type: 'weighted-balance', clue: fact.clue, ...(fact.minus != null ? { minus: fact.minus } : {}), subtract },
        ...(fact === best ? { conclusions: fill(ctx, fact.count) } : {}),
      });
      return id;
    }
    emit(best);
    return { assume: null, direct: true, steps };
  }

  return { prove, proveParity, inspect, inspectParity, inspectOverlap, fill, weight };
});
