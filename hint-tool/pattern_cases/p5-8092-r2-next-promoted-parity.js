'use strict';
const Saturation = require('../proof_p_arc_saturation');

module.exports = {
  board: {
    rows: ['?FF', '.3?', '?..'],
    p: true,
    clues: [{ cell: 4, value: 3 }],
    target: { cell: 3, value: 1 },
  },
  op: Saturation.OP,
  expected: [{ cell: 3, val: 1 }],
  fixedRuns: [[1, 2]],
  arcs: [[8, 7], [3]],
  totalMax: 3,
  uses: [Saturation.OP],
  maxSteps: 1,
  // Keep the same two adjacent known flags, but weaken the authorized reading
  // so the known groups plus unknown-arc maxima no longer fit the clue.
  reject: {
    op: Saturation.OP,
    change(board) {
      board.rows[1] = '.2?';
      board.clues[0].value = 2;
    },
  },
  find: (ctx, initial, target) =>
    require('./p5-8092-r2-next-support').find(ctx, initial, target),
};
