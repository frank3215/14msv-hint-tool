'use strict';

/*
 * Genuine counting promotion for count.domino-partner-exclusion.
 *
 * Four ordinary clues of value 1 give exact counts on {7,18}, {18,26},
 * {16,26} and {8,16}. The independent recipe composes three public
 * count.compare steps to cancel the shared cells and reach the zero
 * difference 8 = 7, then bool.difference-implication publishes 7 mine => 8
 * mine without uniqueSource geometry. Cells 7 and 8 are orthogonally
 * adjacent, and cell 1 is another unknown neighbour of 7 whose only unknown
 * neighbour is 7. The exclusion atom publishes {1,7} <= 1 and the existing
 * partner-cover atom finishes cell 1 safe. Public replay is verified by
 * ./d5-9834-r13-support.js as an independent atom/recipe fixture. The default
 * entry on this board still chooses a shorter v1 chain, so the default-entry
 * count-derived promotion fixture is d5-9834-r13-promoted-count.js.
 */
module.exports = {
  id: 'promotion:D:6x6/count-derived-partner-exclusion',
  board: {
    N: 6,
    rows: ['?.????', '?..1??', '1???.?', '.1?1??', '??.???', '??F???'],
    domino: true,
    clues: [
      { cell: 12, value: 1 },
      { cell: 19, value: 1 },
      { cell: 21, value: 1 },
      { cell: 9, value: 1 },
    ],
    target: { cell: 1, value: 0 },
  },
  evidence: [
    { kind: 'clue', cell: 12, value: 1 },
    { kind: 'clue', cell: 19, value: 1 },
    { kind: 'clue', cell: 21, value: 1 },
    { kind: 'clue', cell: 9, value: 1 },
    { kind: 'domino' },
  ],
  uses: [
    'count.source',
    'count.compare',
    'bool.difference-implication',
    'count.domino-partner-exclusion',
    'bool.domino-partner-cover-safe',
  ],
  maxSteps: 10,
  expect: {
    implication: { when: 7, then: 8 },
    partnerExclusionPair: [1, 7],
    sourceCells: [[7, 18], [18, 26], [16, 26], [8, 16]],
    model: [7, 8, 26, 32],
    alternativeClue: 21,
    alternativeReading: 2,
  },
};
