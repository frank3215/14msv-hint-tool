'use strict';
const Simple = require('../proof_wall2_simple');
module.exports = {
  board: { rows: ['.?.', '?0?', '.?.'], p: true,
    clues: [{ cell: 4, value: 0 }], target: { cell: 2, value: 0 } },
  op: Simple.ZERO_SAFE,
  expected: [{ cell: 0, val: 0 }, { cell: 2, val: 0 }, { cell: 6, val: 0 }, { cell: 8, val: 0 }],
  find: (ctx, initial, target) => require('./p-simple-support').find(ctx, initial, target),
  uses: [Simple.ZERO_SAFE],
};
