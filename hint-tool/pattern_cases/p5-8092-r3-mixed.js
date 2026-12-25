'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  source: {
    id: 'normal:P:5x5/[P]5x5-10-8092@r3',
    line: 4,
    inputSha256: '437e356daa0fde862cd616f0bf00ebeece4f566944323a24ecdbea7243bc691c',
    evidenceSha256: '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691',
  },
  board: {
    rows: ['...11', '1.2..', '.2.2F', '...F3', '1....'],
    p: true,
    clues: [{ cell: 19, value: 3 }],
    target: { cell: 23, value: 0 },
  },
  op: Saturation.OP,
  expected: [
    { cell: 23, val: 0 },
    { cell: 24, val: 1 },
  ],
  fixedRuns: [[14]],
  arcs: [[24, 23, 18]],
  mixedArcs: [[24, 23, 18]],
  totalMax: 3,
  uses: [Saturation.OP],
  maxSteps: 1,
  // Keep the same three-cell segment, but lower the authorized reading below
  // the sum of all segment maxima.
  reject: {
    op: Saturation.OP,
    change(board) {
      board.rows[3] = '...F2';
      board.clues[0].value = 2;
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r3-mixed-support').find(ctx, initial, target),
};
