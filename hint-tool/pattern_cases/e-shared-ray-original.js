'use strict';
const Relation = require('../proof_eye_visible_relation.js');

module.exports = {
  id: 'normal:E:5x5/[E]5x5-10-7079@r1',
  board: {
    rows: ['....2', '.....', '.....', '...?6', '.....'],
    e: true,
    clues: [{ cell: 4, value: 2 }, { cell: 19, value: 6 }],
    target: { cell: 16, value: 0 },
  },
  op: Relation.OP_LOWER_READING,
  expected: [{ cell: 16, val: 0 }],
  find: (ctx, initial, target) =>
    require('./e-shared-ray-count-positive-support').findProduction(ctx, initial, target),
  uses: [
    Relation.OP_UPPER,
    Relation.OP_PREFIX_POSITIVE,
    Relation.OP_UPPER_FROM_POSITIVE,
    Relation.OP_LOWER_READING,
    Relation.OP_PREFIX_SAFE,
  ],
  maxSteps: 5,
};
