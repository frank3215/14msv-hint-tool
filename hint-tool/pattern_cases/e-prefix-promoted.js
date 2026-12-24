'use strict';
const Prefix = require('../proof_eye_prefix');
module.exports = {
  id: 'e-visible-prefix-promoted',
  board: {
    rows: ['.....', '...6.', '2....', '...F.', '....4'],
    e: true,
    clues: [{ cell: 8, value: 6 }],
    target: { cell: 6, value: 0 },
  },
  op: Prefix.OP_PREFIX_SAFE,
  expected: [{ cell: 6, val: 0 }, { cell: 7, val: 0 }],
  find: (ctx, initial, target) => require('./e-prefix-support').find(ctx, initial, target),
  uses: [Prefix.OP_PREFIX_SAFE],
  reject: {
    op: Prefix.OP_PREFIX_SAFE,
    change: board => { board.rows[3] = '.....'; },
    oppositeMines: [6, 7],
  },
};
