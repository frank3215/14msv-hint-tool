'use strict';
const Simple = require('../proof_wall2_simple');
module.exports = {
  board: { rows: ['0.', '??'], p: true,
    clues: [{ cell: 0, value: 0 }], target: { cell: 1, value: 0 } },
  op: Simple.ZERO_SAFE,
  expected: [{ cell: 1, val: 0 }],
  find: (ctx, initial, target) => require('./p-simple-support').find(ctx, initial, target),
  uses: [Simple.ZERO_SAFE],
};
