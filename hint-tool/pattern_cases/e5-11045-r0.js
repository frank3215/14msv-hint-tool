'use strict';
const Prefix = require('../proof_eye_prefix');
module.exports = {
  id: 'normal:E:5x5/[E]5x5-10-11045@r0',
  source: { file: 'pes-first-E.json', rank: 1, fallback: false },
  board: {
    rows: ['.....', '...7.', '2....', '.....', '....4'],
    e: true,
    clues: [{ cell: 8, value: 7 }],
    target: { cell: 7, value: 0 },
  },
  op: Prefix.OP_PREFIX_SAFE,
  expected: [{ cell: 7, val: 0 }, { cell: 13, val: 0 }],
  find: (ctx, initial, target) => require('./e-prefix-support').find(ctx, initial, target),
  uses: [Prefix.OP_PREFIX_SAFE],
  reject: {
    op: Prefix.OP_PREFIX_SAFE,
    change: board => {
      board.rows[1] = '...6.';
      board.clues[0].value = 6;
    },
    oppositeMines: [7],
  },
};
