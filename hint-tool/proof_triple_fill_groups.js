/* Discovery of whole-group mine fills under the authorized [T] rule.
 *
 * General relation: suppose one clue sees only unknown cells W and leaves
 * exactly e empty cells. If W contains e pairwise disjoint groups, and each
 * group is guaranteed to contain at least one empty cell (here by [T]), then
 * every cell in W outside those groups is a mine.
 *
 * The finder only composes the existing `source` and `remainder` operators.
 * It registers no new geometric operator or checker. Public replay remains
 * the authority for every emitted step.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./count_bounds_core.js'));
  else root.HintProofTripleFillGroups = factory(root.HintEngine, root.HintCountBoundsCore);
})(typeof self !== 'undefined' ? self : this, function (E, Count) {
  'use strict';

  const PROPOSITION =
    '若一条线索看到的未知格里只剩固定数量的空格，且这些未知格中有同样多互不相交的格组各至少含一个空格，则其余线索邻格全是雷。';
  const OPERATORS = Object.freeze(['source', 'remainder']);
  const BUDGETS = Object.freeze({ tripleBlocks: 4096, groupChoices: 4096 });
  const UNK = -1;

  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const sameCells = (a, b) => a.length === b.length && a.every((cell, i) => cell === b[i]);
  const keyOf = cells => sorted(cells).join(',');
  const maskOf = cells => cells.reduce((mask, cell) => mask | (1n << BigInt(cell)), 0n);

  function ordinary(ctx) {
    return ctx && ctx.triple === true && !ctx.multi && !ctx.liar && !ctx.wall &&
      !ctx.cancellation && !ctx.cross && !ctx.p && !ctx.e &&
      Number.isInteger(ctx.N) && ctx.N > 0;
  }

  function physicalClue(ctx, st, clueCell) {
    // Count.physicalClue does not exclude every nonordinary clue mode.
    // Guard this exported entry as well as prove/inspectSolution.
    if (!ordinary(ctx) || !Array.isArray(ctx.clues)) return null;
    const clue = ctx.clues.find(item => item && item.cell === clueCell);
    if (!clue || !Number.isInteger(clue.value)) return null;
    return Count.physicalClue(ctx, st, clueCell);
  }

  function candidateGroups(ctx, st, clueInfo, work) {
    const inClue = new Set(clueInfo.cells);
    const byCells = new Map();
    for (const block of E.tripleBlocks(ctx.N)) {
      if (--work.left < 0) break;
      const ref = { kind: 'triple', cells: block.slice() };
      const bound = Count.read(ref, ctx, st, new Map());
      if (!bound || !bound.cells.length) continue;
      const cells = sorted(bound.cells);
      if (cells.some(cell => !inClue.has(cell))) continue;
      // This source contributes exactly one guaranteed empty cell.
      if (bound.value !== cells.length - 1) continue;
      const key = keyOf(cells);
      if (byCells.has(key)) continue;
      const knownMines = block.filter(cell => st[cell] === 1).length;
      byCells.set(key, { block: block.slice(), cells, cap: bound.value, knownMines });
    }
    return [...byCells.values()].sort((a, b) =>
      a.knownMines - b.knownMines || a.cells.length - b.cells.length ||
      a.cells.join(',').localeCompare(b.cells.join(',')));
  }

  function pickGroups(candidates, wanted, targetCell, work) {
    const chosen = [];
    function visit(start, left, used) {
      if (--work.left < 0) return null;
      if (left === 0) return chosen.slice();
      if (candidates.length - start < left) return null;
      for (let i = start; i < candidates.length; i++) {
        const group = candidates[i];
        if (group.cells.includes(targetCell)) continue;
        if (group.mask & used) continue;
        chosen.push(group);
        const found = visit(i + 1, left - 1, used | group.mask);
        if (found) return found;
        chosen.pop();
      }
      return null;
    }
    return visit(0, wanted, 0n);
  }

  function buildRoot(ctx, st, target, clueInfo, groups) {
    const covered = new Set(groups.flatMap(group => group.cells));
    const rest = sorted(clueInfo.cells.filter(cell => !covered.has(cell)));
    if (!rest.includes(target.cell) || rest.length !== clueInfo.need - groups.reduce((n, g) => n + g.cap, 0)) return null;
    const steps = [], established = new Map();
    for (const group of groups) {
      const id = established.size + 1;
      const bound = { cells: group.cells.slice(), side: 'max', value: group.cap };
      const step = {
        kind: 'bound', id, bound,
        rule: { type: 'source', from: [{ kind: 'triple', cells: group.block.slice() }] },
      };
      if (!Count.verify(step, ctx, st, established)) return null;
      steps.push(step);
      established.set(id, bound);
    }
    const id = established.size + 1;
    const bound = { cells: rest, side: 'min', value: rest.length };
    const finalStep = {
      kind: 'bound', id, bound,
      rule: {
        type: 'remainder',
        from: [
          { kind: 'clue', cell: clueInfo.clue.cell, side: 'min' },
          ...steps.map(step => ({ kind: 'bound', id: step.id })),
        ],
      },
      conclusions: rest.map(cell => ({ cell, val: 1 })),
    };
    if (!Count.verify(finalStep, ctx, st, established)) return null;
    steps.push(finalStep);
    return { direct: true, assume: null, steps };
  }

  function prove(ctx, st, target) {
    if (!ordinary(ctx) || !target || target.value !== 1 || !Array.isArray(ctx.clues) ||
        !st || st.length !== ctx.N * ctx.N || st[target.cell] !== UNK) return null;
    const blockWork = { left: BUDGETS.tripleBlocks };
    for (const clue of ctx.clues) {
      if (blockWork.left <= 0) break;
      const info = physicalClue(ctx, st, clue.cell);
      if (!info || !info.cells.includes(target.cell)) continue;
      const emptyTotal = info.cells.length - info.need;
      if (emptyTotal < 1 || emptyTotal > info.cells.length) continue;
      const candidates = candidateGroups(ctx, st, info, blockWork)
        .map(group => ({ ...group, mask: maskOf(group.cells) }));
      if (candidates.length < emptyTotal) continue;
      const choiceWork = { left: BUDGETS.groupChoices };
      const groups = pickGroups(candidates, emptyTotal, target.cell, choiceWork);
      if (!groups) continue;
      const root = buildRoot(ctx, st, target, info, groups);
      if (root) return root;
    }
    return null;
  }

  function inspectSolution(root, ctx, st, target) {
    if (!ordinary(ctx) || !root?.direct || !Array.isArray(root.steps) || root.steps.length < 2 ||
        !target || target.value !== 1 || st[target.cell] !== UNK) return null;
    const prior = new Map(), sources = [];
    for (const step of root.steps.slice(0, -1)) {
      if (step.kind !== 'bound' || step.rule?.type !== 'source' ||
          step.rule.from?.length !== 1 || step.rule.from[0]?.kind !== 'triple' ||
          step.bound?.side !== 'max' || step.bound.value !== step.bound.cells.length - 1 ||
          !Count.verify(step, ctx, st, prior)) return null;
      prior.set(step.id, step.bound);
      sources.push(step);
    }
    const last = root.steps.at(-1);
    if (last.kind !== 'bound' || last.rule?.type !== 'remainder' ||
        last.rule.from?.[0]?.kind !== 'clue' || last.bound?.side !== 'min' ||
        last.bound.value !== last.bound.cells.length || !Count.verify(last, ctx, st, prior)) return null;
    const refs = last.rule.from.slice(1).map(ref => ref.kind === 'bound' ? ref.id : null);
    if (!sameCells(refs, sources.map(step => step.id))) return null;
    const covered = new Set();
    for (const step of sources) for (const cell of step.bound.cells) {
      if (covered.has(cell)) return null;
      covered.add(cell);
    }
    const conclusions = last.conclusions || [];
    if (!sameCells(sorted(conclusions.map(item => item.cell)), last.bound.cells) ||
        conclusions.some(item => item.val !== 1)) return null;
    const clueInfo = physicalClue(ctx, st, last.rule.from[0].cell);
    if (!clueInfo || !clueInfo.cells.includes(target.cell)) return null;
    const expectedRest = clueInfo.cells.filter(cell => !covered.has(cell));
    if (!sameCells(last.bound.cells, expectedRest) || !expectedRest.includes(target.cell) ||
        clueInfo.cells.length - clueInfo.need !== sources.length) return null;
    return { clue: clueInfo.clue, clueInfo, sources, last };
  }

  return Object.freeze({
    PROPOSITION, OPERATORS, BUDGETS,
    physicalClue, candidateGroups, prove, inspectSolution,
  });
});
