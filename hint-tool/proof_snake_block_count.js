/* [S] count source only. Every axis-aligned 2x2 contains at most three mines.
 * Full cells (including flags) are retained for existing reduce-known steps.
 * This module has no clue reader, total reader, search queue or UI dependency.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintProofSnakeBlockCount = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const OPERATOR = 'count.snake-block-max3';
  const BLOCK_SCAN_WORK = 4096; // Proposal budget only, never a checker limit.
  const fields = (value, keys) => value && typeof value === 'object' &&
    !Array.isArray(value) && Object.keys(value).every(key => keys.includes(key));
  const same = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, i) => cell === b[i]);

  function valid(ctx, snap) {
    return ctx?.snake === true && Number.isSafeInteger(ctx.N) && ctx.N > 0 &&
      Number.isSafeInteger(ctx.N * ctx.N) && snap?.version === 2 &&
      Array.isArray(snap.st) && snap.st.length === ctx.N * ctx.N &&
      snap.st.every(value => value === -1 || value === 0 || value === 1);
  }

  // Independent geometry reconstruction. In particular, top+1 may not wrap
  // to the next row and a bottom-edge cell cannot be a top-left corner.
  function blockAt(N, top) {
    if (!Number.isSafeInteger(N) || N < 2 || !Number.isSafeInteger(top) ||
        top < 0 || Math.floor(top / N) >= N - 1 || top % N >= N - 1) return null;
    return [top, top + 1, top + N, top + N + 1];
  }

  function inspectBlock(N, snap, top) {
    const cells = blockAt(N, top);
    if (!cells || cells.filter(cell => snap.st[cell] === 1).length > 3) return null;
    return {
      top, cells,
      physicalUpper: cells.filter(cell => snap.st[cell] !== 0).length,
      prop: { theory: 'count', body: { cells: cells.slice(), side: 'max', value: 3 } },
      reads: cells.map(cell => ({ cell, val: snap.st[cell] })),
    };
  }

  function analyze(ctx, snap, top) {
    return valid(ctx, snap) ? inspectBlock(ctx.N, snap, top) : null;
  }

  function claimOK(claim, cells) {
    return fields(claim, ['id', 'prop']) && Number.isSafeInteger(claim.id) &&
      claim.id > 0 && fields(claim.prop, ['theory', 'body']) &&
      claim.prop.theory === 'count' &&
      fields(claim.prop.body, ['cells', 'side', 'value']) &&
      same(claim.prop.body.cells, cells) &&
      claim.prop.body.side === 'max' && claim.prop.body.value === 3;
  }

  function check(ctx, snap, request) {
    if (!request || !valid(ctx, snap)) return false;
    const { step, claims, premises } = request;
    if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== OPERATOR ||
        !fields(step.args, ['top']) ||
        !Array.isArray(step.premises) || step.premises.length !== 0 ||
        !Array.isArray(premises) || premises.length !== 0 ||
        !Array.isArray(step.children) || step.children.length !== 0 ||
        !Array.isArray(step.claims) || step.claims.length !== 1 ||
        !Array.isArray(claims) || claims.length !== 1) return false;
    const info = inspectBlock(ctx.N, snap, step.args.top);
    if (!info || !claimOK(step.claims[0], info.cells) ||
        !claimOK(claims[0], info.cells) || step.claims[0].id !== claims[0].id) return false;
    // A known-safe cell makes this source unnecessary, but not invalid.
    return { reads: info.reads };
  }

  function published(snap, info) {
    return snap.facts.some(fact => {
      const b = fact?.kind === 'prop' && fact.content?.theory === 'count'
        ? fact.content.body : fact?.kind === 'bound' ? fact.content || fact.bound : null;
      return b && (b.side === 'max' || b.side === 'exact') &&
        Number.isInteger(b.value) && b.value >= 0 && b.value <= 3 &&
        same(b.cells, info.cells);
    });
  }

  function* generate(ctx, snap, objective, options = {}) {
    if (!valid(ctx, snap) || !Array.isArray(snap.facts)) return;
    const workLimit = options.workLimit === undefined ? BLOCK_SCAN_WORK : options.workLimit;
    if (!Number.isSafeInteger(workLimit) || workLimit < 0) return;
    const next = 1 + snap.facts.reduce((max, fact) =>
      fact?.kind === 'prop' && fact.scope === snap.scope &&
        Number.isSafeInteger(fact.id) ? Math.max(max, fact.id) : max, 0);
    if (!Number.isSafeInteger(next)) return;
    let work = 0;
    // Scan all orientations at all positions. No goal, level id, clue source,
    // fixed number of blocks, or theorem size cap chooses the candidates.
    for (let r = 0; r < ctx.N - 1; r++) for (let c = 0; c < ctx.N - 1; c++) {
      if (work++ >= workLimit) return;
      const info = inspectBlock(ctx.N, snap, r * ctx.N + c);
      if (!info || info.physicalUpper <= 3 || published(snap, info)) continue;
      yield {
        kind: 'operator', op: OPERATOR, args: { top: info.top }, premises: [],
        claims: [{ id: next, prop: info.prop }], children: [],
      };
    }
  }

  const operator = Object.freeze({ check, generate });
  const operators = Object.freeze({ [OPERATOR]: operator });
  // Parent integration merges this extension. Importing the module itself
  // does not mutate Composition.registry or any production entry point.
  return Object.freeze({
    OPERATOR, blockAt, analyze, check, generate, operator, operators,
    extension: Object.freeze({ operators }),
    budgets: Object.freeze({ blockScanWork: BLOCK_SCAN_WORK }),
  });
});
