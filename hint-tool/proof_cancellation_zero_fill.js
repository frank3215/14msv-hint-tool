/* Discovery for a direct "all remaining positions are mines" remainder.
 *
 * General relation: let W be one current-scope unknown-cell group known to
 * contain at least k mines (or exactly k), and let C_1, ..., C_m be pairwise
 * disjoint subgroups of W with known upper bounds b_1, ..., b_m. If the cells
 * of W outside all C_i number exactly k - sum(b_i), then every cell in that
 * complement is a mine.
 *
 * The sizes of W, k, m, every C_i and every b_i may vary. W can be the whole
 * board from the authorized total or any previously published lower/exact
 * count fact. Each C_i is an already published upper/exact count fact, such as
 * the count upper bound derived from a zero-clue checker balance.
 *
 * This module only discovers certificates. It emits ordinary v2 `remainder`
 * count bounds whose premises are existing facts or authorized raw evidence;
 * the public proof verifier remains the sole checker.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintProofCancellationZeroFill = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const VARIANT = 'cancellation-zero-fill';
  const WORK = 4096;       // discovery budget only, independent of board size
  const MAX_PACKINGS = 32; // retained distinct fill witnesses per whole
  const MAX_CANDIDATES = 8;
  const UNK = -1;

  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const factKey = fact => JSON.stringify([fact.cells, fact.side, fact.value]);
  const groupKey = group => JSON.stringify([group.cells, group.value]);

  function snapshotFact(raw, state, scope) {
    if (!raw || raw.scope !== scope) return null;
    let body, ref;
    if (raw.kind === 'bound') {
      body = raw.content || raw.bound;
      ref = { kind: 'bound', scope: raw.scope, id: raw.id };
    } else if (raw.kind === 'prop' && raw.content?.theory === 'count') {
      body = raw.content.body;
      ref = { kind: 'prop', scope: raw.scope, id: raw.id };
    } else {
      return null;
    }
    if (!body || !Array.isArray(body.cells) || !body.cells.length ||
        !['min', 'max', 'exact'].includes(body.side) ||
        !Number.isInteger(body.value)) return null;
    if (body.cells.some(cell => !Number.isInteger(cell) ||
        cell < 0 || cell >= state.length || state[cell] !== UNK)) return null;
    const cells = sorted(body.cells);
    if (new Set(cells).size !== cells.length ||
        body.value < 0 || body.value > cells.length) return null;
    return { cells, side: body.side, value: body.value, ref };
  }

  function collect(ctx, snapshot, target) {
    const state = snapshot.st, n = state.length;
    if (!target || !Number.isInteger(target.cell) ||
        target.cell < 0 || target.cell >= n || target.value !== 1 ||
        state[target.cell] !== UNK) return null;

    const published = new Map();
    for (const raw of snapshot.facts || []) {
      const fact = snapshotFact(raw, state, snapshot.scope);
      if (fact && !published.has(factKey(fact))) published.set(factKey(fact), fact);
    }

    const unknown = sorted(state.flatMap((value, cell) => value === UNK ? [cell] : []));
    const wholes = [];
    const wholeKeys = new Set();
    const addWhole = fact => {
      if (!['min', 'exact'].includes(fact.side) || fact.value < 1 ||
          fact.value >= fact.cells.length) return;
      const key = factKey(fact);
      if (!wholeKeys.has(key)) {
        wholeKeys.add(key);
        wholes.push(fact);
      }
    };
    if (Number.isInteger(ctx?.total) && unknown.length) {
      const flags = state.filter(value => value === 1).length;
      const value = ctx.total - flags;
      if (value >= 1 && value < unknown.length)
        addWhole({ cells: unknown, side: 'exact', value, ref: { kind: 'total' } });
    }
    for (const fact of published.values()) addWhole(fact);
    if (!wholes.length) return null;

    const uppers = new Map();
    for (const fact of published.values()) {
      if (!['max', 'exact'].includes(fact.side) || fact.value >= fact.cells.length) continue;
      const group = { cells: fact.cells, value: fact.value, ref: fact.ref };
      const key = groupKey(group);
      if (!uppers.has(key)) uppers.set(key, group);
    }
    if (!uppers.size) return null;
    return { target, wholes, uppers: [...uppers.values()] };
  }

  function* packings(whole, uppers, target, workBudget) {
    // W needs k mines and therefore has at most |W| - k safe cells. Each C_i
    // with at most b_i mines already guarantees |C_i| - b_i safe cells. The
    // complement is forced to all mines exactly when those guaranteed safe
    // slots fill every safe slot W can have.
    const safeSlots = whole.cells.length - whole.value;
    if (safeSlots < 1) return;
    const inWhole = new Set(whole.cells);
    const seen = new Set();
    const candidates = [];
    for (const group of uppers) {
      if (group.cells.length >= whole.cells.length ||
          group.cells.includes(target.cell) ||
          !group.cells.every(cell => inWhole.has(cell))) continue;
      const deficit = group.cells.length - group.value;
      if (deficit < 1 || deficit > safeSlots) continue;
      const key = groupKey(group);
      if (seen.has(key)) continue;
      seen.add(key);
      let mask = 0n;
      for (const cell of group.cells) mask |= 1n << BigInt(cell);
      candidates.push({ ...group, deficit, mask });
    }
    candidates.sort((a, b) =>
      b.deficit - a.deficit ||
      b.cells.length - a.cells.length ||
      a.cells.join(',').localeCompare(b.cells.join(',')) ||
      JSON.stringify(a.ref).localeCompare(JSON.stringify(b.ref)));
    if (!candidates.length) return;

    const suffix = new Array(candidates.length + 1).fill(0);
    for (let i = candidates.length - 1; i >= 0; i--)
      suffix[i] = suffix[i + 1] + candidates[i].deficit;

    let work = 0;
    const best = [];
    const score = packing => [
      packing.groups.length,
      packing.outside.length,
      packing.groups.map(group => group.cells.join(',')).join('|'),
      JSON.stringify(packing.groups.map(group => group.ref)),
    ];
    const better = (a, b) => {
      for (let i = 0; i < a.length; i++) {
        if (a[i] === b[i]) continue;
        return typeof a[i] === 'number' ? a[i] < b[i] : String(a[i]) < String(b[i]);
      }
      return false;
    };
    function record(used, chosen) {
      const outside = whole.cells.filter(cell => !(used & (1n << BigInt(cell))));
      if (!outside.includes(target.cell)) return;
      const cap = chosen.reduce((sum, group) => sum + group.value, 0);
      if (outside.length !== whole.value - cap) return;
      const packing = { whole, groups: chosen.slice(), outside };
      const ranking = score(packing);
      if (best.length >= MAX_PACKINGS) {
        const worst = best[best.length - 1];
        if (!better(ranking, score(worst))) return;
      }
      best.push(packing);
      best.sort((a, b) => {
        const left = score(a), right = score(b);
        for (let i = 0; i < left.length; i++) {
          if (left[i] === right[i]) continue;
          return typeof left[i] === 'number'
            ? left[i] - right[i]
            : String(left[i]).localeCompare(String(right[i]));
        }
        return 0;
      });
      if (best.length > MAX_PACKINGS) best.pop();
    }
    function search(start, used, totalDeficit, chosen) {
      if (work++ > workBudget) return;
      if (totalDeficit === safeSlots) {
        record(used, chosen);
        return;
      }
      if (totalDeficit > safeSlots ||
          totalDeficit + suffix[start] < safeSlots) return;
      for (let i = start; i < candidates.length; i++) {
        if (work++ > workBudget) return;
        const group = candidates[i];
        if (totalDeficit + group.deficit > safeSlots) continue;
        if (used & group.mask) continue;
        chosen.push(group);
        search(i + 1, used | group.mask, totalDeficit + group.deficit, chosen);
        chosen.pop();
      }
    }
    search(0, 0n, 0, []);
    for (const packing of best) yield packing;
  }

  function* propose(ctx, snapshot, targetArg) {
    if (!snapshot || snapshot.version !== 2 || !Array.isArray(snapshot.facts)) return;
    const target = targetArg || ctx?.target;
    const data = collect(ctx, snapshot, target);
    if (!data) return;
    const nextBoundId = (snapshot.facts || [])
      .filter(fact => fact.kind === 'bound' && fact.scope === snapshot.scope)
      .reduce((max, fact) => Math.max(max, fact.id || 0), 0) + 1;
    const streams = data.wholes.map(whole => ({
      whole,
      iterator: packings(whole, data.uppers, target, WORK),
    }));
    let emitted = 0;
    while (streams.length) {
      for (let i = 0; i < streams.length;) {
        if (emitted >= MAX_CANDIDATES) return;
        const stream = streams[i];
        const next = stream.iterator.next();
        if (next.done) {
          streams.splice(i, 1);
          continue;
        }
        const packing = next.value;
        const outside = packing.outside.slice();
        const cap = packing.groups.reduce((sum, group) => sum + group.value, 0);
        const step = {
          kind: 'bound',
          id: nextBoundId + emitted,
          bound: { cells: outside, side: 'min', value: stream.whole.value - cap },
          rule: {
            type: 'remainder',
            from: [stream.whole.ref, ...packing.groups.map(group => group.ref)],
          },
          conclusions: outside.map(cell => ({ cell, val: 1 })),
        };
        emitted++;
        yield { steps: [step], provider: 'composition', variant: VARIANT, discoveryEffort: 1 };
        i++;
      }
    }
  }

  return Object.freeze({
    VARIANT, WORK, MAX_PACKINGS, MAX_CANDIDATES,
    collect, propose,
  });
});
