'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  board: {
    rows: ['..F', '?4?', 'F..'],
    p: true,
    clues: [{ cell: 4, value: 4 }],
    target: { cell: 8, value: 1 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 0, val: 1 },
    { cell: 1, val: 0 },
    { cell: 7, val: 0 },
    { cell: 8, val: 1 },
  ],
  fixedRuns: [],
  arcs: [[0, 1, 2], [8, 7, 6]],
  mixedArcs: [[0, 1, 2], [8, 7, 6]],
  totalMax: 4,
  uses: [Saturation.OP],
  maxSteps: 1,
  // Move one segment's flag to position two. Both three-cell segments retain
  // their length and the reading remains four, but the maximum is unreachable.
  reject: {
    op: Saturation.OP,
    change(board) {
      board.rows[0] = '.F.';
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r3-mixed-support').find(ctx, initial, target),
};
