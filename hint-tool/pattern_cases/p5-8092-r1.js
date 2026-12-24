'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  source: {
    id: 'normal:P:5x5/[P]5x5-10-8092@r1',
    line: 2,
    evidenceSha256: '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691',
  },
  board: {
    rows: ['...11', '1.2..', '.2.2.', '....3', '1....'],
    p: true,
    clues: [{ cell: 19, value: 3 }],
    target: { cell: 14, value: 1 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 14, val: 1 },
    { cell: 18, val: 1 },
    { cell: 23, val: 0 },
    { cell: 24, val: 1 },
  ],
  arcs: [[14], [24, 23, 18]],
  totalMax: 3,
  uses: [Saturation.OP],
  maxSteps: 1,
  // Keep clue 19 authorized at 3, but make cell 24 a known-safe cut.
  // The remaining open arcs can contribute at most 2 runs, so saturation fails.
  reject: {
    op: Saturation.OP,
    change(b) { b.rows[4] = '1...?'; },
  },
  find: (ctx, initial, target) => require('./p5-8092-r1-support').find(ctx, initial, target),
};
