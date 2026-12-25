'use strict';

const P = require('../proof_p_segment_groups.js');

// Exact frozen input for normal:P:5x5/[P]5x5-10-8092@r7.
module.exports = {
  source: {
    id: 'normal:P:5x5/[P]5x5-10-8092@r7',
    data: '/home/cgf/文档/GitHub/14msv-proof-scan-data/next-sp-gap-dispatch-5fd42c8.json',
    parentCommit: '5fd42c88b28f0bc3e710a14c783306db49e7efe3',
  },
  board: {
    rows: ['..211', '1.2F.', '.2.2F', '...F3', '1..?F'],
    p: true,
    clues: [{ cell: 13, value: 2 }],
    target: { cell: 9, value: 1 },
  },
  uses: [P.OP_SEGMENTS, P.OP_FILL],
  maxSteps: 2,
  // There is still one segment and the same exact-one fact, but removing
  // flag 8 leaves only flag 14; the fill consumer must reject.
  reject: {
    op: P.OP_FILL,
    change(board) {
      board.rows[1] = '1.2..';
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r7-segment-support').find(ctx, initial, target),
};
