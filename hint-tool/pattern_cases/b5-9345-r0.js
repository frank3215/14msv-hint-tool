'use strict';

/*
 * Exact frozen input for normal:B:5x5/[B]5x5-10-9345@r0.
 *
 * Only clues 18=4 and 19=3 plus [B] are authorized. The no-options public
 * Prover.proveHint entry generates this proof after the atom is registered in
 * Composition and the leaf recipe is connected through Operators;
 * b5-9345-r0-support.js verifies the real production entry and replay.
 */
module.exports = {
  id: 'normal:B:5x5/[B]5x5-10-9345@r0',
  source: {
    label: '[B]5x5-10-9345',
    line: 22,
    file: '/home/cgf/文档/GitHub/14msv-proof-scan-data/b-scan-e57ed28/B-5/hints.jsonl',
  },
  board: {
    N: 5,
    rows: [
      '.....',
      '..4.2',
      '.....',
      '...43',
      '.....',
    ],
    balance: true,
    clues: [
      { cell: 18, value: 4 },
      { cell: 19, value: 3 },
    ],
    evidence: [
      { kind: 'clue', cell: 18, value: 4 },
      { kind: 'clue', cell: 19, value: 3 },
      { kind: 'balance' },
    ],
    target: { cell: 2, value: 1 },
  },
  uses: [
    'count.source',
    'b.equal-line-floor',
    'count.remainder',
    'count.fill',
  ],
  expectedOps: [
    'count.source',
    'b.equal-line-floor',
    'count.source',
    'count.remainder',
    'count.remainder',
    'count.fill',
  ],
  maxSteps: 8,
  expect: {
    floor: {
      premiseClue: { cell: 18, value: 4 },
      groupCells: [12, 13, 14, 17, 22, 23, 24],
      cover: { kind: 'row', indexes: [2, 3, 4] },
      line: { kind: 'column', index: 2 },
      lower: 4,
      floor: 2,
      claimCells: [2, 12, 17, 22],
      claimValue: 2,
    },
    remainderCells: [12, 17, 22],
    remainderValue: 1,
  },
  find(ctx, initial, target) {
    return require('./b5-9345-r0-support').find(module.exports, ctx, initial, target);
  },
};
