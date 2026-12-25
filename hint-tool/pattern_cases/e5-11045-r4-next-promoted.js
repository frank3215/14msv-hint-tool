'use strict';
const Relation = require('../proof_eye_visible_relation.js');

module.exports = {
  id: 'normal:E:7x7/[E]7x7-r4-next-gap2-difference3',
  board: {
    rows: [
      '??.????',
      '..8..F.',
      '???????',
      '???????',
      '?F5....',
      '??.????',
      '??.????',
    ],
    e: true,
    clues: [{ cell: 9, value: 8 }, { cell: 30, value: 5 }],
    target: { cell: 8, value: 0 },
  },
  op: Relation.OP_LENGTH_LOWER,
  expected: [{ cell: 8, val: 0 }],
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
    change: board => { board.rows[1] = '..8....'; },
  },
};
