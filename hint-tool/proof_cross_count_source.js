/* One authorized [X] clue -> ordinary exact count on its unknown cross cells.
 * Only engine is imported. Geometry and known flags are computed independently
 * of ctx.adj and of the legacy ordinary-clue readers.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintProofCrossCountSource = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const OPERATOR = 'x.count-source';
  const SOURCE_WORK = 256; // Discovery budget, independent of the theorem.
  const fields = (x, keys) => x && typeof x === 'object' && !Array.isArray(x) &&
    Object.keys(x).every(k => keys.includes(k));
  const same = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((c, i) => c === b[i]);

  function validBoard(ctx, snapshot) {
    const N = ctx?.N, st = snapshot?.st;
    if (!Number.isInteger(N) || N < 1 || !st || st.length !== N * N) return false;
    for (let i = 0; i < st.length; i++)
      if (st[i] !== -1 && st[i] !== 0 && st[i] !== 1) return false;
    return true;
  }

  function authorizedClue(ctx, clue) {
    if (!fields(clue, ['cell', 'value']) ||
        !Number.isInteger(clue.cell) || !Number.isInteger(clue.value) ||
        !Array.isArray(ctx?.clues)) return null;
    const matches = ctx.clues.filter(c => c && c.cell === clue.cell);
    if (matches.length !== 1) return null;
    const auth = matches[0];
    if (auth.value !== clue.value) return null;
    return auth;
  }

  function analyze(ctx, snapshot, clue) {
    const N = ctx?.N, st = snapshot?.st;
    if (!validBoard(ctx, snapshot) || ctx.cross !== true ||
        ctx.multi || ctx.liar || ctx.wall || ctx.cancellation ||
        !fields(clue, ['cell', 'value']) || !Number.isInteger(clue.cell) ||
        clue.cell < 0 || clue.cell >= st.length || st[clue.cell] !== 0 ||
        !Number.isInteger(clue.value) || clue.value < 0) return null;
    const auth = authorizedClue(ctx, clue);
    if (!auth) return null;
    if (ctx.rows !== undefined) {
      if (!Array.isArray(ctx.rows) || ctx.rows.length !== N) return null;
      const ch = ctx.rows[Math.floor(clue.cell / N)]?.[clue.cell % N];
      if (E.clueValue(ch) !== clue.value) return null;
    }
    const reach = auth.reach ?? ctx.reach ?? 2;
    if (!Number.isInteger(reach) || reach < 1 || reach > Math.max(N, 2)) return null;

    // Rebuild the cross region from engine geometry. A caller-supplied
    // adjacency list is never consulted, so ordinary eight-neighbour guards
    // remain intact.
    const all = E.crossRegion(N, clue.cell, reach);
    const cells = [], flags = [];
    let known = 0;
    for (const cell of all) {
      if (cell === clue.cell) continue;
      if (st[cell] === 1) { known++; flags.push(cell); }
      else if (st[cell] === -1) cells.push(cell);
    }
    const need = clue.value - known;
    if (!cells.length || need < 0 || need > cells.length) return null;
    return {
      clue: { cell: clue.cell, value: clue.value },
      reach, all, cells, flags, known, count: clue.value, need,
      reads: all.map(cell => ({ cell, val: st[cell] })),
    };
  }

  function check(ctx, snapshot, { step, claims, premises }) {
    if (!fields(step.args, ['clue']) || premises.length !== 0 || claims.length !== 1) return false;
    const info = analyze(ctx, snapshot, step.args.clue);
    if (!info) return false;
    const prop = claims[0].prop, body = prop?.body;
    if (!fields(prop, ['theory', 'body']) || prop.theory !== 'count' ||
        !fields(body, ['cells', 'side', 'value']) || body.side !== 'exact' ||
        !same(body.cells, info.cells) || body.value !== info.need) return false;
    return { reads: info.reads };
  }

  function hasExact(snapshot, body) {
    return snapshot.facts.some(f => {
      const q = f.kind === 'prop' && f.content?.theory === 'count' ? f.content.body
        : f.kind === 'bound' ? f.content || f.bound : null;
      return q && fields(q, ['cells', 'side', 'value']) &&
        same(q.cells, body.cells) && q.side === body.side && q.value === body.value;
    });
  }

  function* generate(ctx, snapshot) {
    if (!validBoard(ctx, snapshot) || ctx.cross !== true ||
        ctx.multi || ctx.liar || ctx.wall || ctx.cancellation) return;
    let work = SOURCE_WORK, id = 1 + Math.max(0, ...snapshot.facts
      .filter(f => f.kind === 'prop' && f.scope === snapshot.scope).map(f => f.id));
    for (const auth of ctx.clues || []) {
      if (work-- <= 0) return;
      if (!auth || !Number.isInteger(auth.cell) || !Number.isInteger(auth.value)) continue;
      const clue = { cell: auth.cell, value: auth.value };
      const info = analyze(ctx, snapshot, clue);
      if (!info) continue;
      const body = { cells: info.cells, side: 'exact', value: info.need };
      if (hasExact(snapshot, body)) continue;
      yield {
        steps: [{
          kind: 'operator', op: OPERATOR, args: { clue }, premises: [],
          claims: [{ id: id++, prop: { theory: 'count', body } }], children: [],
        }],
        provider: 'composition', variant: OPERATOR,
      };
    }
  }

  const operators = Object.freeze({ [OPERATOR]: Object.freeze({ check, generate }) });
  const extension = Object.freeze({ operators });
  return Object.freeze({
    OPERATOR, analyze, check, generate, operators, extension,
    budgets: Object.freeze({ sources: SOURCE_WORK }),
  });
});
