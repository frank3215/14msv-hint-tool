'use strict';

const P = require('../proof_p_segment_groups.js');

// Changed key conditions: one cut, one seven-cell segment, reading 1, and
// two flags separated by two unknown cells. This is not a rotation of r7.
module.exports = {
  board: {
    rows: ['?F.', '.1.', '..F'],
    p: true,
    clues: [{ cell: 4, value: 1 }],
    target: { cell: 2, value: 1 },
  },
  uses: [P.OP_SEGMENTS, P.OP_FILL],
  maxSteps: 2,
  // Removing the last flag keeps the exact-one segment fact valid but leaves
  // no pair of flags to bracket the target.
  reject: {
    op: P.OP_FILL,
    change(board) {
      board.rows[2] = '...';
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r7-segment-support').findPromoted(ctx, initial, target),
};
