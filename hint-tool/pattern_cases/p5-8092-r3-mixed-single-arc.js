'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  board: {
    rows: ['?F.', '.4.', '.F.'],
    p: true,
    clues: [{ cell: 4, value: 4 }],
    target: { cell: 8, value: 0 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 2, val: 0 },
    { cell: 3, val: 1 },
    { cell: 5, val: 1 },
    { cell: 6, val: 0 },
    { cell: 8, val: 0 },
  ],
  fixedRuns: [],
  arcs: [[1, 2, 5, 8, 7, 6, 3]],
  mixedArcs: [[1, 2, 5, 8, 7, 6, 3]],
  totalMax: 4,
  uses: [Saturation.OP],
  maxSteps: 1,
  // Move the first flag from the first position to the second position. This
  // is a single seven-cell mixed segment with no separate fixed run.
  reject: {
    op: Saturation.OP,
    change(board) {
      board.rows[0] = '?.F';
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r3-mixed-support').find(ctx, initial, target),
};
