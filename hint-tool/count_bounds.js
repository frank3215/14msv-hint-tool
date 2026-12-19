/* Forward proofs about the number of mines in small sets of cells. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintCountBounds = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const UNK = -1, MINE = 1;
  const MAX_GROUP = 8, MAX_ROUNDS = 12, MAX_WORK = 60000;
  const bits = cells => cells.reduce((m, cell) => m | (1n << BigInt(cell)), 0n);
  const members = mask => {
    const cells = [];
    while (mask) {
      const bit = mask & -mask;
      cells.push(bit.toString(2).length - 1);
      mask ^= bit;
    }
    return cells;
  };
  const fits = (small, large) => (small & large) === small;
  const opposite = side => side === 'min' ? 'max' : 'min';
  const isSide = side => side === 'min' || side === 'max';
  const makeFact = (cells, side, value) => ({ cells, side, value });
  function validCells(cells, n) {
    if (!Array.isArray(cells) || !cells.length || cells.length > n) return false;
    for (let i = 0; i < cells.length; i++) {
      const c = cells[i];
      if (!Number.isInteger(c) || c < 0 || c >= n || (i && cells[i - 1] >= c)) return false;
    }
    return true;
  }
  function clueFacts(st, clue, adj) {
    const U = adj[clue.cell].filter(i => st[i] === UNK);
    const need = clue.value - adj[clue.cell].filter(i => st[i] === MINE).length;
    return { U, need };
  }
  function squareCells(st, block) {
    return block && !block.some(i => st[i] === MINE) ? block.filter(i => st[i] === UNK) : [];
  }

  // Evidence refs are verified on the board. Other refs can only point to a
  // bound previously established in this proof node.
  function read(ref, ctx, st, established) {
    if (!ref) return null;
    if (ref.kind === 'bound') return established.get(ref.id) || null;
    if (ref.kind === 'clue' && isSide(ref.side)) {
      const clue = ctx.clues.find(c => c.cell === ref.cell);
      if (!clue) return null;
      const { U, need } = clueFacts(st, clue, ctx.adj);
      if (U.length && need >= 0 && need <= U.length) return makeFact(U, ref.side, need);
    }
    if (ref.kind === 'quad' && ctx.quad) {
      const cells = squareCells(st, E.quadBlock(ctx.N, ref.top));
      if (cells.length) return makeFact(cells, 'min', 1);
    }
    if (ref.kind === 'total' && Number.isInteger(ctx.total)) {
      const cells = [];
      let remaining = ctx.total;
      for (let i = 0; i < st.length; i++) {
        if (st[i] === UNK) cells.push(i);
        else if (st[i] === MINE) remaining--;
      }
      if (cells.length && remaining >= 0 && remaining <= cells.length) return makeFact(cells, 'max', remaining);
    }
    if (ref.kind === 'capacity' && validCells(ref.cells, st.length)) {
      return makeFact(ref.cells, 'max', ref.cells.length);
    }
    return null;
  }

  // Check identities on sets, not the numerical claims of the search.
  function verify(step, ctx, st, established) {
    const { bound: b, rule } = step;
    if (step.id !== established.size + 1 || !b || !rule || !isSide(b.side) ||
        !validCells(b.cells, st.length) || !Number.isInteger(b.value) || b.value < 0 || b.value > b.cells.length ||
        !Array.isArray(rule.from) || !rule.from.length || rule.from.length > st.length + 1) return false;
    const parents = Array.from(rule.from, ref => read(ref, ctx, st, established));
    if (parents.some(p => !p)) return false;
    const S = bits(b.cells);
    const sum = list => list.reduce((total, p) => total + p.value, 0);
    const disjointUnion = list => {
      let union = 0n;
      for (const p of list) {
        const s = bits(p.cells);
        if (union & s) return null;
        union |= s;
      }
      return union;
    };
    if (rule.type === 'sum') {
      return parents.every(p => p.side === b.side) && disjointUnion(parents) === S && b.value === sum(parents);
    }
    if (rule.type === 'remainder') {
      const [base, ...parts] = parents, whole = bits(base.cells), used = disjointUnion(parts);
      if (base.side !== b.side || parts.some(p => p.side !== opposite(b.side)) || used === null ||
          (used & S) || !fits(used | S, whole)) return false;
      // For a lower bound all other cells must be paid for. For an upper
      // bound any uncounted cells can be dropped since mine counts are >= 0.
      if (b.side === 'min' && (used | S) !== whole) return false;
      return b.value === base.value - sum(parts);
    }
    if (rule.type === 'intersection' && b.side === 'max' && parents.length >= 3) {
      const caps = parents.slice(0, -1), floor = parents.at(-1);
      if (rule.via !== 'exclusive' || floor.side !== 'min' || caps.some(p => p.side !== 'max')) return false;
      const masks = caps.map(p => bits(p.cells));
      if (new Set(masks).size !== masks.length) return false;
      const shared = masks.reduce((p, q) => p & q), union = masks.reduce((p, q) => p | q);
      // Each shared mine counts once per cap. A mine anywhere else in the
      // union counts at least once, even if it belongs to several caps.
      return shared === S && fits(bits(floor.cells), union ^ shared) &&
        b.value === Math.floor((sum(caps) - floor.value) / caps.length);
    }
    if (rule.type === 'intersection' && b.side === 'min' && parents.length === 3) {
      const [a, c, other] = parents, A = bits(a.cells), C = bits(c.cells);
      if (a.side !== 'min' || c.side !== 'min' || other.side !== 'max' || (A & C) !== S) return false;
      // m(A)+m(C)=m(A∪C)+m(A∩C)=m(A△C)+2m(A∩C).
      const difference = a.value + c.value - other.value, D = bits(other.cells);
      if (rule.via === 'union') return D === (A | C) && b.value === difference;
      if (rule.via === 'exclusive') return D === (A ^ C) && b.value === Math.ceil(difference / 2);
    }
    return false;
  }

  function fill(ref, ctx, st, established) {
    const fact = read(ref, ctx, st, established);
    if (!fact) return null;
    const val = fact.side === 'min' && fact.value === fact.cells.length ? MINE
      : fact.side === 'max' && fact.value === 0 ? 0 : UNK;
    if (val === UNK || fact.cells.some(c => st[c] !== UNK && st[c] !== val)) return null;
    return fact.cells.filter(c => st[c] === UNK).map(cell => ({ cell, val }));
  }

  function prove(ctx, st, target) {
    if (!ctx.clues.length) return null;
    let work = MAX_WORK;
    const spend = () => --work >= 0;
    const make = (mask, side, value, ref, type, parents = [], via) => ({
      mask, side, value, ref, type, parents, via,
      cost: ref ? 0 : 1 + parents.reduce((s, p) => s + p.cost, 0),
    });
    // At the same proof cost prefer the argument that counts the whole union.
    const whole = t => t.type === 'intersection' && t.via === 'union';
    const better = (a, b) => !b || (a.value === b.value
      ? a.cost < b.cost || (a.cost === b.cost && whole(a) && !whole(b))
      : a.side === 'min' ? a.value > b.value : a.value < b.value);
    const lower = new Map(), seeds = [];
    const remember = (list, term) => {
      if (!better(term, list.get(term.mask))) return false;
      list.set(term.mask, term);
      return true;
    };
    let active = 0n;
    for (const clue of ctx.clues) {
      const { U, need } = clueFacts(st, clue, ctx.adj);
      if (!U.length || need < 0 || need > U.length) continue;
      const mask = bits(U);
      active |= mask;
      seeds.push({ U, cap: make(mask, 'max', need, { kind: 'clue', cell: clue.cell, side: 'max' }) });
      if (need) remember(lower, make(mask, 'min', need, { kind: 'clue', cell: clue.cell, side: 'min' }));
    }
    const targetBit = 1n << BigInt(target.cell);
    if (ctx.quad) for (const block of E.quadBlocks(ctx.N)) {
      const cells = squareCells(st, block), mask = bits(cells);
      if (mask & (active | targetBit)) remember(lower, make(mask, 'min', 1, { kind: 'quad', top: block[0] }));
    }
    const capacity = mask => {
      const cells = members(mask);
      return make(mask, 'max', cells.length, { kind: 'capacity', cells });
    };
    const emit = term => {
      const steps = [], seen = new Map();
      function ref(p) {
        if (p.ref) return p.ref;
        if (!seen.has(p)) {
          const from = p.parents.map(ref);
          const id = steps.length + 1;
          steps.push({
            kind: 'bound', id, bound: makeFact(members(p.mask), p.side, p.value),
            rule: { type: p.type, from, ...(p.via && { via: p.via }) },
          });
          seen.set(p, { kind: 'bound', id });
        }
        return seen.get(p);
      }
      const from = ref(term);
      const conclusions = members(term.mask).map(cell => ({ cell, val: target.value }));
      if (from.kind === 'bound') steps.at(-1).conclusions = conclusions;
      else steps.push({ kind: 'derive', rule: { type: 'count-fill', from }, conclusions });
      return { assume: null, direct: true, steps };
    };
    const choose = (terms, side) => {
      let best;
      for (const t of terms) {
        if (!(t.mask & targetBit) || (side === 'min' ? t.value !== members(t.mask).length : t.value !== 0)) continue;
        if (!best || t.cost < best.cost || (t.cost === best.cost && fits(best.mask, t.mask))) best = t;
      }
      return best;
    };

    const add = (index, key, term) => {
      if (!index.has(key)) index.set(key, []);
      index.get(key).push(term);
    };
    // Pack disjoint lower bounds within a mask. To exhaust a known budget
    // we can stop at the requested count; intersections need the best packing.
    function minPacker(terms, budget) {
      const byFirst = new Map(), cache = new Map();
      for (const p of terms) add(byFirst, p.mask & -p.mask, p);
      return function pack(mask, goal = Infinity) {
        if (cache.has(mask)) return cache.get(mask);
        let best;
        for (let left = mask; left && budget.left > 0; left &= left - 1n) {
          for (const p of byFirst.get(left & -left) || []) {
            if (--budget.left < 0) break;
            if (!fits(p.mask, mask)) continue;
            const rest = p.value < goal && p.mask !== mask && pack(mask ^ p.mask, goal - p.value);
            const term = rest ? make(p.mask | rest.mask, 'min', p.value + rest.value, null, 'sum', [p, rest]) : p;
            if (term.value >= goal) return term;
            if (better(term, best)) best = term;
          }
        }
        if (budget.left > 0) cache.set(mask, best);
        return best;
      };
    }
    const sumParts = p => p.type === 'sum' ? p.parents.flatMap(sumParts) : [p];
    const totalRef = { kind: 'total' };
    const remaining = target.value === 0 && read(totalRef, ctx, st);
    const totalCap = remaining?.value > 0 && make(bits(remaining.cells), 'max', remaining.value, totalRef);
    const overlapBudget = Math.floor(MAX_WORK / MAX_ROUNDS);
    const totalBudget = { left: overlapBudget };
    const overlapUpper = new Map();
    for (let round = 0; round < MAX_ROUNDS && work > 0; round++) {
      const snapshot = [...lower.values()];
      const directMine = target.value === MINE && choose(snapshot, 'min');
      if (directMine) return emit(directMine);
      const upper = new Map(overlapUpper);
      // Pack lower bounds in each clue's known complement. Only the <=8
      // neighbors of an actual clue are enumerated, never whole board subsets.
      for (const { U, cap } of seeds) {
        const cellBits = U.map(c => 1n << BigInt(c)), size = 1 << U.length;
        const global = Array(size).fill(0n), local = new Map();
        for (let m = 1; m < size; m++) {
          const bit = m & -m;
          global[m] = global[m ^ bit] | cellBits[31 - Math.clz32(bit)];
          local.set(global[m], m);
        }
        const groups = Array.from({ length: U.length }, () => []);
        for (const p of snapshot) {
          const m = local.get(p.mask);
          if (!m) continue;
          for (let i = 0; i < U.length; i++) if (m & (1 << i)) groups[i].push({ m, p });
        }
        const dp = [{ value: 0, cost: 0, parts: [] }];
        for (let m = 1; m < size; m++) {
          if (!spend()) return null;
          const bit = m & -m;
          let best = dp[m ^ bit];
          for (const { m: g, p } of groups[31 - Math.clz32(bit)]) {
            if ((m & g) !== g) continue;
            const rest = dp[m ^ g], value = p.value + rest.value, cost = 1 + p.cost + rest.cost;
            if (value > best.value || (value === best.value && cost < best.cost)) best = { value, cost, parts: [p, ...rest.parts] };
          }
          dp[m] = best;
        }
        for (let m = 1; m < size; m++) {
          const pack = dp[(size - 1) ^ m], value = cap.value - pack.value;
          if (value < 0 || value >= members(global[m]).length) continue;
          remember(upper, m === size - 1 ? cap : make(global[m], 'max', value, null, 'remainder', [cap, ...pack.parts]));
        }
      }
      const directSafe = target.value === 0 && choose(upper.values(), 'max');
      if (directSafe) return emit(directSafe);

      if (totalCap && totalBudget.left > 0) {
        const outside = totalCap.mask & ~targetBit;
        const candidates = snapshot.filter(p => fits(p.mask, outside));
        if (candidates.reduce((sum, p) => sum + p.value, 0) >= totalCap.value) {
          const witness = minPacker(candidates, totalBudget)(outside, totalCap.value);
          if (witness?.value === totalCap.value) {
            return emit(make(totalCap.mask ^ witness.mask, 'max', 0, null, 'remainder', [totalCap, ...sumParts(witness)]));
          }
        }
      }

      let changed = false;
      // Look at the target's groups first and keep other useful caps for
      // later deductions. Each arity has its own quota for groups and witnesses.
      const overlapWork = { left: overlapBudget };
      const outsideMin = minPacker(snapshot, overlapWork);
      const byBit = new Map();
      const aimed = p => target.value === 0 && (p.mask & targetBit) ? 1 : 0;
      const caps = [...upper.values()].sort((a, b) => aimed(b) - aimed(a) || a.value - b.value || a.cost - b.cost);
      let foundSafe = false;
      function tightenOverlap(groups, shared, union) {
        const limit = Math.min(...groups.map(p => p.value), members(shared).length);
        if (!limit) return;
        const witness = outsideMin(union ^ shared);
        if (!witness) return;
        const value = Math.floor((groups.reduce((total, p) => total + p.value, 0) - witness.value) / groups.length);
        if (value < 0 || value >= limit) return;
        const cap = make(shared, 'max', value, null, 'intersection', [...groups, witness], 'exclusive');
        if (remember(upper, cap) && remember(overlapUpper, cap)) {
          changed = true;
          if (value === 0 && aimed(cap)) foundSafe = true;
        }
      }
      for (const b of caps) {
        if (overlapWork.left <= 0 || (foundSafe && !aimed(b))) break;
        const peers = new Set();
        for (let mask = b.mask; mask; mask &= mask - 1n) {
          const bit = mask & -mask;
          for (const a of byBit.get(bit) || []) peers.add(a);
          add(byBit, bit, b);
        }
        for (const a of peers) {
          if (--overlapWork.left < 0) break;
          const shared = a.mask & b.mask;
          if (shared === a.mask || shared === b.mask) continue;
          tightenOverlap([a, b], shared, a.mask | b.mask);
        }
      }
      if (foundSafe) return emit(choose(upper.values(), 'max'));

      // Triples must share a cell. Visit each only at its target (if any) or
      // first common cell, without enumerating triples across the board.
      overlapWork.left = overlapBudget;
      const triplesByBit = new Map();
      const tripleCaps = caps.filter(p => p.value > 0).sort((a, b) => a.cost - b.cost || a.value - b.value);
      for (const p of tripleCaps) {
        for (let mask = p.mask; mask; mask &= mask - 1n) add(triplesByBit, mask & -mask, p);
      }
      const anchors = [...triplesByBit.keys()];
      if (target.value === 0 && triplesByBit.has(targetBit)) {
        anchors.splice(anchors.indexOf(targetBit), 1);
        anchors.unshift(targetBit);
      }
      for (const bit of anchors) {
if (overlapWork.left <= 0) break;
        const terms = triplesByBit.get(bit);
        for (let j = 2; j < terms.length && overlapWork.left > 0; j++) {
          const c = terms[j];
          for (let i = 1; i < j && overlapWork.left > 0; i++) {
            const b = terms[i], common = b.mask & c.mask, union = b.mask | c.mask;
            for (let k = 0; k < i && overlapWork.left > 0; k++) {
              overlapWork.left--;
              const a = terms[k], shared = common & a.mask;
              const anchor = target.value === 0 && (shared & targetBit) ? targetBit : shared & -shared;
              if (anchor === bit) tightenOverlap([a, b, c], shared, union | a.mask);
            }
          }
        }
        if (foundSafe) return emit(choose(upper.values(), 'max'));
      }

      // A query may cover cells from several clues. Combine bounds only on
      // disjoint parts; the unbounded remainder contributes its cell count.
      const ceilingCache = new Map();
      function ceiling(S) {
        if (ceilingCache.has(S)) return ceilingCache.get(S);
        let best = upper.get(S) || capacity(S);
        const relevant = S & active;
        if (best.value > 0 && relevant && members(S).length <= MAX_GROUP && work > 0) {
          for (let part = relevant === S ? (S - 1n) & S : relevant; part; part = (part - 1n) & relevant) {
            if (!spend()) break;
            const a = upper.get(part);
            if (!a || a.value > best.value) continue;
            const b = ceiling(S ^ part);
            if (a.value + b.value > best.value) continue;
            const t = make(S, 'max', a.value + b.value, null, 'sum', [a, b]);
            if (better(t, best)) best = t;
          }
        }
        ceilingCache.set(S, best);
        return best;
      }
      const tighten = t => {
        if (t.value > 0 && t.value <= members(t.mask).length && remember(lower, t)) changed = true;
      };
      // Project useful lower bounds to smaller sets with limited complements.
      for (const a of snapshot) for (let S = (a.mask - 1n) & a.mask; S; S = (S - 1n) & a.mask) {
        if (!spend()) break;
        const cap = ceiling(a.mask ^ S);
        const value = a.value - cap.value;
        if (value > 0) tighten(make(S, 'min', value, null, 'remainder', [a, cap]));
      }
      const byCell = new Map();
      for (let j = 0; j < snapshot.length && work > 0; j++) {
        const b = snapshot[j];
        const peers = new Set();
        for (const cell of members(b.mask)) {
          if (!byCell.has(cell)) byCell.set(cell, []);
          for (const a of byCell.get(cell)) peers.add(a);
          byCell.get(cell).push(b);
        }
        for (const a of peers) {
          if (!spend()) break;
          const shared = a.mask & b.mask;
          if (shared === a.mask || shared === b.mask) continue; // remainder already handles containment
          const total = a.value + b.value;
          const have = lower.get(shared);
          if (have && have.value === members(shared).length && have.cost === 0) continue;
          for (const [via, part] of [['union', a.mask | b.mask], ['exclusive', a.mask ^ b.mask]]) {
            const cap = ceiling(part);
            const value = via === 'union' ? total - cap.value : Math.ceil((total - cap.value) / 2);
            if (value > 0) tighten(make(shared, 'min', value, null, 'intersection', [a, b, cap], via));
          }
        }
      }
      const inferredMine = target.value === MINE && choose(lower.values(), 'min');
      if (inferredMine) return emit(inferredMine);
      if (!changed) break;
    }
    return null;
  }

  return { read, verify, fill, prove };
});
