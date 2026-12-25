'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  board: {
    rows: ['?F?', 'F4.', '?..'],
    p: true,
    clues: [{ cell: 4, value: 4 }],
    target: { cell: 8, value: 0 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 5, val: 1 },
    { cell: 7, val: 1 },
    { cell: 8, val: 0 },
  ],
  fixedRuns: [[1], [3]],
  arcs: [[5, 8, 7]],
  totalMax: 4,
  uses: [Saturation.OP],
  maxSteps: 1,
  find: (ctx, initial, target) =>
    require('./p5-8092-r2-next-support').find(ctx, initial, target),
};
