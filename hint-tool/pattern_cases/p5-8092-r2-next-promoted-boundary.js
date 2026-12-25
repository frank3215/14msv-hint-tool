'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  // Known mines at ring slots 7 and 0 meet across the array boundary and
  // must be counted as one fixed run.
  board: {
    rows: ['F?.', 'F3.', '??.'],
    p: true,
    clues: [{ cell: 4, value: 3 }],
    target: { cell: 8, value: 1 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 2, val: 1 },
    { cell: 5, val: 0 },
    { cell: 8, val: 1 },
  ],
  fixedRuns: [[3, 0]],
  arcs: [[2, 5, 8]],
  totalMax: 3,
  uses: [Saturation.OP],
  maxSteps: 1,
  find: (ctx, initial, target) =>
    require('./p5-8092-r2-next-support').find(ctx, initial, target),
};
