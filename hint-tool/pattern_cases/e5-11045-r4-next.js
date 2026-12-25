'use strict';
const Relation = require('../proof_eye_visible_relation.js');

module.exports = {
  id: 'normal:E:5x5/[E]5x5-10-11045@r4-next',
  board: {
    rows: ['.....', '..77.', '2F5?.', '.....', '....4'],
    e: true,
    clues: [{ cell: 7, value: 7 }, { cell: 12, value: 5 }],
    target: { cell: 6, value: 0 },
  },
  op: Relation.OP_LENGTH_LOWER,
  expected: [{ cell: 6, val: 0 }],
  find: (ctx, initial, target) =>
    require('./e5-11045-r4-next-support').findProduction(ctx, initial, target),
  uses: [
    Relation.OP_DIFFERENCE,
    Relation.OP_LENGTH_LOWER,
    Relation.OP_PREFIX_SAFE,
  ],
  maxSteps: 3,
  reject: {
    op: Relation.OP_LENGTH_LOWER,
    change: board => { board.rows[2] = '2F5..'; },
  },
};
