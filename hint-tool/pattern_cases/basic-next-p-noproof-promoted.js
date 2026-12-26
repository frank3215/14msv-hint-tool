'use strict';
const Simple = require('../proof_wall2_simple');

module.exports = {
  board: {
    rows: [
      '.1.??',
      '?..F?',
      '??2??',
      '?????',
      '?????',
    ],
    p: true,
    clues: [{ cell: 1, value: 1 }, { cell: 12, value: 2 }],
    target: { cell: 0, value: 0 },
  },
  op: Simple.SHARED_CHAIN_SAFE,
  expected: [{ cell: 0, val: 0 }, { cell: 2, val: 0 }, { cell: 7, val: 0 }],
  expectedArgs: {
    a: { cell: 1, value: 1 },
    b: { cell: 12, value: 2 },
    chain: [6, 7],
    flag: 8,
  },
  uses: [Simple.SHARED_CHAIN_SAFE],
  maxSteps: 1,
  // Remove the known-safe cut at cell 5. The target cell 0 then joins the
  // opposite side of the shared chain, so the old step claiming 0 safe must
  // be rejected even though the two clue readings stay unchanged.
  reject: {
    op: Simple.SHARED_CHAIN_SAFE,
    change(board) {
      board.rows[1] = '...F?';
    },
  },
  find: (ctx, initial, target) =>
    require('./basic-next-p-noproof-support').find(ctx, initial, target),
};
