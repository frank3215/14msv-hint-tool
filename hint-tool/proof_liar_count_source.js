/* One authorized [L] clue -> ordinary counts on its unknown neighbors.
 * No target region, superset theorem, composition, certificate or search import.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintProofLiarCountSource = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const OPERATOR = 'l.count-source';
  const SOURCE_WORK = 256; // Discovery budget, independent of the theorem.
  const fields = (x, keys) => x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(k => keys.includes(k));
  const same = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((c, i) => c === b[i]);
  function neighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      const rr = r + dr, cc = c + dc;
      if ((dr || dc) && rr >= 0 && rr < N && cc >= 0 && cc < N) out.push(rr * N + cc);
    }
    return out;
  }
  function analyze(ctx, snapshot, clue) {
    const st = snapshot?.st, N = ctx?.N;
    if (ctx?.liar !== true || ctx.multi || ctx.wall || ctx.cross || ctx.cancellation ||
        !Number.isInteger(N) || N < 1 || st?.length !== N * N ||
        !st.every(v => v === -1 || v === 0 || v === 1) ||
        !fields(clue, ['cell', 'value']) || !Number.isInteger(clue.cell) ||
        clue.cell < 0 || clue.cell >= st.length || st[clue.cell] !== 0 ||
        !Number.isInteger(clue.value) || clue.value < 0 || clue.value > 9 ||
        !Array.isArray(ctx.clues) || ctx.clues.filter(c => c.cell === clue.cell).length !== 1 ||
        !ctx.clues.some(c => c.cell === clue.cell && c.value === clue.value)) return null;
    // The public certificate checker validates rows before constructing its
    // context and passes authorized clues + parsed facts, without rows.
    // When rows are available, also reject a mismatching supplied digit.
    const ch = ctx.rows?.[Math.floor(clue.cell / N)]?.[clue.cell % N];
    if (ctx.rows && ch !== '?' && E.clueValue(ch) !== clue.value) return null;
    // Rebuild physical eight-neighbor geometry, not a supplied adjacency list.
    const all = neighbors(N, clue.cell), cells = all.filter(c => st[c] === -1);
    const flags = all.filter(c => st[c] === 1);
    const allowed = [clue.value - 1, clue.value + 1]
      .filter(actual => actual >= flags.length && actual <= flags.length + cells.length);
    if (!cells.length || !allowed.length) return null;
    const remaining = allowed.map(actual => actual - flags.length);
    const counts = [{ cells, side: 'min', value: remaining[0] },
      { cells, side: 'max', value: remaining.at(-1) }];
    if (remaining.length === 1) counts.push({ cells, side: 'exact', value: remaining[0] });
    return { cells, flags, allowed, remaining, counts,
      reads: [clue.cell, ...all].sort((a, b) => a - b).map(cell => ({ cell, val: st[cell] })) };
  }
  function check(ctx, snapshot, { step, claims, premises }) {
    if (!fields(step.args, ['clue']) || premises.length !== 0 || claims.length === 0) return false;
    const info = analyze(ctx, snapshot, step.args.clue);
    if (!info) return false;
    const sides = new Set();
    for (const { prop } of claims) {
      const b = prop?.body;
      if (prop?.theory !== 'count' || !fields(b, ['cells', 'side', 'value']) ||
          !same(b.cells, info.cells) || sides.has(b.side) ||
          !info.counts.some(c => c.side === b.side && c.value === b.value)) return false;
      sides.add(b.side);
    }
    return { reads: info.reads };
  }
  function* generate(ctx, snapshot) {
    let work = SOURCE_WORK;
    for (const c of ctx.clues || []) {
      if (work-- <= 0) return;
      const clue = { cell: c.cell, value: c.value }, info = analyze(ctx, snapshot, clue);
      if (!info) continue;
      const next = 1 + Math.max(0, ...snapshot.facts
        .filter(f => f.kind === 'prop' && f.scope === snapshot.scope).map(f => f.id));
      const props = info.counts.map(body => ({ theory: 'count', body }))
        .filter(prop => !snapshot.facts.some(f => f.kind === 'prop' &&
          JSON.stringify(f.content) === JSON.stringify(prop)));
      if (!props.length) continue;
      yield { steps: [{ kind: 'operator', op: OPERATOR, args: { clue }, premises: [],
        claims: props.map((prop, i) => ({ id: next + i, prop })), children: [] }],
      provider: 'composition', variant: OPERATOR };
    }
  }
  const operators = Object.freeze({ [OPERATOR]: Object.freeze({ check, generate }) });
  const extension = Object.freeze({ operators });
  return Object.freeze({ OPERATOR, analyze, check, generate, operators, extension,
    budgets: Object.freeze({ sources: SOURCE_WORK }) });
});
