'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  source: {
    id: 'normal:P:5x5/[P]5x5-10-8092@r2',
    line: 3,
    evidenceSha256: '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691',
  },
  board: {
    rows: ['...11', '1.2..', '.2.2F', '....3', '1....'],
    p: true,
    clues: [{ cell: 19, value: 3 }],
    target: { cell: 18, value: 1 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 18, val: 1 },
    { cell: 23, val: 0 },
    { cell: 24, val: 1 },
  ],
  fixedRuns: [[14]],
  arcs: [[24, 23, 18]],
  totalMax: 3,
  uses: [Saturation.OP],
  maxSteps: 1,
  // Turn safe cell 13 into an unknown cell. It then joins flag 14 and the
  // three-cell unknown arc into one mixed known-mine/unknown segment.
  reject: {
    op: Saturation.OP,
    change(board) { board.rows[2] = '.2..F'; },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r2-next-support').find(ctx, initial, target),
};
