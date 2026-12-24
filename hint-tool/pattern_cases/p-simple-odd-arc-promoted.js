'use strict';
const Simple = require('../proof_wall2_simple');
module.exports = {
  board: { rows: ['...?', '?3.?', '??.?', '????'], p: true,
    clues: [{ cell: 5, value: 3 }], target: { cell: 6, value: 0 } },
  op: Simple.ODD_ARC_FILL, arc: [0, 1, 2, 6, 10],
  expected: [{ cell: 0, val: 1 }, { cell: 1, val: 0 }, { cell: 2, val: 1 },
    { cell: 6, val: 0 }, { cell: 10, val: 1 }],
  weaken: 9,
  find: (ctx, initial, target) => require('./p-simple-support').find(ctx, initial, target),
  uses: [Simple.ODD_ARC_FILL],
};
