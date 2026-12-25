'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  board: {
    rows: ['?F?', '.4.', '.F.'],
    p: true,
    clues: [{ cell: 4, value: 4 }],
    target: { cell: 8, value: 0 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 3, val: 1 },
    { cell: 5, val: 1 },
    { cell: 6, val: 0 },
    { cell: 8, val: 0 },
  ],
  fixedRuns: [[1]],
  arcs: [[5, 8, 7, 6, 3]],
  mixedArcs: [[5, 8, 7, 6, 3]],
  totalMax: 4,
  uses: [Saturation.OP],
  maxSteps: 1,
  // Move the mixed segment's flag from its compatible third position to its
  // fourth position. The segment and reading are unchanged, but attainment of
  // the maximum becomes impossible.
  reject: {
    op: Saturation.OP,
    change(board) {
      board.rows[2] = 'F..';
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r3-mixed-support').find(ctx, initial, target),
};
