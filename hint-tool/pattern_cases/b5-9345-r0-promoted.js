'use strict';

/*
 * Genuine four-line promotion for b.equal-line-floor.
 *
 * A and B are two disjoint published source groups with exact counts 4 and 5.
 * Their combined count fact D >= 9 spans columns 1, 2, 3 and 4, so each line
 * has at least ceil(9/4) = 3 mines. The target line has four unknown cells and
 * a published subset of three cells with exact count 2; subtracting it leaves
 * the target with lower bound 1. The no-options public Prover.proveHint entry
 * generates this proof. Removing either source clue, lowering D to 8,
 * dropping [B], or dropping any one of the four columns changes the result.
 */
module.exports = {
  id: 'promotion:B:8x8/equal-line-floor-four-columns',
  board: {
    N: 8,
    rows: [
      '.????...',
      '.....?2?',
      '..4..???',
      '.?.?....',
      '........',
      '...5....',
      '....?...',
      '........',
    ],
    balance: true,
    clues: [
      { cell: 18, value: 4 },
      { cell: 43, value: 5 },
      { cell: 14, value: 2 },
    ],
    evidence: [
      { kind: 'clue', cell: 18, value: 4 },
      { kind: 'clue', cell: 43, value: 5 },
      { kind: 'clue', cell: 14, value: 2 },
      { kind: 'balance' },
    ],
    target: { cell: 0, value: 1 },
  },
  uses: [
    'count.source',
    'count.sum',
    'b.equal-line-floor',
    'count.remainder',
    'count.fill',
  ],
  expectedOps: [
    'count.source',
    'count.source',
    'count.sum',
    'b.equal-line-floor',
    'count.source',
    'count.remainder',
    'count.fill',
  ],
  maxSteps: 10,
  expect: {
    floor: {
      derivedFromClues: [
        { cell: 18, value: 4 },
        { cell: 43, value: 5 },
      ],
      groupCells: [9, 10, 11, 17, 19, 26, 34, 35, 36, 42, 44, 50, 51],
      cover: { kind: 'column', indexes: [1, 2, 3, 4] },
      line: { kind: 'row', index: 0 },
      lower: 9,
      floor: 3,
      claimCells: [0, 5, 6, 7],
      claimValue: 3,
    },
    remainderCells: [5, 6, 7],
    remainderValue: 2,
  },
  find(ctx, initial, target) {
    return require('./b5-9345-r0-support').find(module.exports, ctx, initial, target);
  },
};
