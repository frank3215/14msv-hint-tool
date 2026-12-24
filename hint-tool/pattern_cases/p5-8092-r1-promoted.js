'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  // Changed key conditions: three open arcs instead of two, lengths 1/3/1,
  // reading 4 instead of 3, and a safe middle cell as the target instead of
  // a mine in an isolated one-cell arc.
  board: {
    rows: ['.?.', '?4.', '.?.'],
    p: true,
    clues: [{ cell: 4, value: 4 }],
    target: { cell: 5, value: 0 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 0, val: 1 },
    { cell: 2, val: 1 },
    { cell: 5, val: 0 },
    { cell: 6, val: 1 },
    { cell: 8, val: 1 },
  ],
  arcs: [[0], [2, 5, 8], [6]],
  totalMax: 4,
  uses: [Saturation.OP],
  maxSteps: 1,
  find: (ctx, initial, target) => require('./p5-8092-r1-support').find(ctx, initial, target),
};
