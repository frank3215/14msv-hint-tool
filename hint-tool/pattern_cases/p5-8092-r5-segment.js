'use strict';

const P = require('../proof_p_segment_groups.js');

// Exact frozen input for normal:P:5x5/[P]5x5-10-8092@r5.
module.exports = {
  source: {
    id: 'normal:P:5x5/[P]5x5-10-8092@r5',
    data: '/home/cgf/文档/GitHub/14msv-proof-scan-data/next-sp-gap-dispatch-5fd42c8.json',
    parentCommit: '5fd42c88b28f0bc3e710a14c783306db49e7efe3',
  },
  board: {
    rows: ['...11', '1.2..', '.2.2F', '...F3', '1..?F'],
    p: true,
    clues: [
      { cell: 3, value: 1 },
      { cell: 4, value: 1 },
    ],
    target: { cell: 2, value: 0 },
  },
  uses: [P.OP_MINE_SOURCE, P.OP_SEGMENTS, P.OP_EMPTY],
  maxSteps: 3,
  // Clue 4 still publishes {8,9} min 1. Raising clue 3 from one group to
  // two leaves only one occupied segment, so the allocation step is refused.
  reject: {
    op: P.OP_SEGMENTS,
    change(board) {
      board.rows[0] = '...21';
      board.clues[0].value = 2;
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r5-segment-support').find(ctx, initial, target),
};
