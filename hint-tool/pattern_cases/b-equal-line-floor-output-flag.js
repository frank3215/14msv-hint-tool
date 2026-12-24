'use strict';

/*
 * Output-line flag promotion for b.equal-line-floor.
 *
 * This is the four-column promotion with cell 5 changed from an unknown cell
 * to a known flag. Cell 5 is outside the published group D and its four
 * covering columns. The output row therefore has three mines overall, one
 * existing flag, and a remaining lower bound of two mines among unknown cells
 * {0, 6, 7}. Clue 14 sees that flag and leaves exactly one mine in {6, 7}, so
 * subtracting the shared unknown cells leaves a one-mine lower bound for A.
 *
 * The no-options production Prover.proveHint entry supplies the certificate.
 */
module.exports = {
  id: 'promotion:B:8x8/equal-line-floor-output-row-flag',
  board: {
    N: 8,
    rows: [
      '.????F..',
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
      unknownCells: [0, 6, 7],
      claimValue: 2,
      flagCells: [5],
      flags: 1,
    },
    part: {
      clue: { cell: 14, value: 2 },
      cells: [6, 7],
      value: 1,
    },
    remainderCells: [0],
    remainderValue: 1,
  },
  find(ctx, initial, target) {
    return require('./b-equal-line-floor-output-flag-support')
      .find(module.exports, ctx, initial, target);
  },
};
