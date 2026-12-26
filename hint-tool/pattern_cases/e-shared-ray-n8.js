'use strict';
const Relation = require('../proof_eye_visible_relation.js');

module.exports = {
  id: 'e-shared-ray-n8',
  board: {
    rows: [
      '.......3',
      '........',
      '........',
      '.......6',
      '........',
      '.......F',
      '........',
      '........',
    ],
    e: true,
    clues: [{ cell: 7, value: 3 }, { cell: 31, value: 6 }],
    target: { cell: 28, value: 0 },
  },
  op: Relation.OP_LOWER_READING,
  expected: [{ cell: 28, val: 0 }],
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
  reject: {
    op: Relation.OP_LOWER_READING,
    // Remove the sealing flag 47. Steps 1-3 stay valid; step 4's claimed
    // left min 3 must be rejected because the down upper bound becomes 4.
    change: board => { board.rows[5] = '........'; },
  },
};
