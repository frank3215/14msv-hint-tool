'use strict';
const Simple = require('../proof_wall2_simple');
module.exports = {
  board: { rows: ['...', '?2?', '???'], p: true,
    clues: [{ cell: 4, value: 2 }], target: { cell: 1, value: 0 } },
  op: Simple.ODD_ARC_FILL, arc: [0, 1, 2],
  expected: [{ cell: 0, val: 1 }, { cell: 1, val: 0 }, { cell: 2, val: 1 }],
  weaken: 3,
  find: (ctx, initial, target) => require('./p-simple-support').find(ctx, initial, target),
  uses: [Simple.ODD_ARC_FILL],
};
