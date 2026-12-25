'use strict';

const P = require('../proof_p_segment_groups.js');

// Changed key conditions: 3x3 instead of 5x5, reading 2 instead of 1,
// two occupied segments, three segments total, and a new target geometry.
module.exports = {
  board: {
    rows: ['?F.', '.2.', '?F?'],
    p: true,
    clues: [{ cell: 4, value: 2 }],
    target: { cell: 3, value: 0 },
  },
  uses: [P.OP_SEGMENTS, P.OP_EMPTY],
  maxSteps: 2,
  // Weakening the reading from two groups to one leaves two occupied
  // segments, so the exact allocation must be refused.
  reject: {
    op: P.OP_SEGMENTS,
    change(board) {
      board.rows[1] = '.1.';
      board.clues[0].value = 1;
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r5-segment-support').findPromoted(ctx, initial, target),
};
