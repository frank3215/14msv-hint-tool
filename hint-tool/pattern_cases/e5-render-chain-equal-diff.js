'use strict';
const Relation = require('../proof_eye_visible_relation.js');
const EyeExtreme = require('../proof_eye_extreme.js');

module.exports = {
  id: 'normal:E:5x5/[E]5x5-10-9471@r15',
  source: { replay: 'e5-render-errors-5fd42c8', id: 'normal:E:5x5/[E]5x5-10-9471@r15' },
  board: {
    rows: ['656??', '?F?..', 'FFF..', '.555.', 'F3?F.'],
    e: true,
    clues: [{ cell: 16, value: 5 }, { cell: 18, value: 5 }],
    target: { cell: 8, value: 1 },
  },
  op: EyeExtreme.OP_END_MINE,
  expected: [8],
  find: (ctx, initial, target) =>
    require('./e5-render-chain-support').findProduction(ctx, initial, target),
  uses: [
    Relation.OP_DIFFERENCE,
    Relation.OP_LENGTH_LOWER,
    Relation.OP_PREFIX_SAFE,
    EyeExtreme.OP_END_MINE,
  ],
  maxSteps: 4,
  reject: {
    op: EyeExtreme.OP_END_MINE,
    // Removing the known-safe gap after cell 8 still leaves the first three
    // steps valid, but cell 8 is no longer forced to stop the ray.
    change: board => { board.rows[0] = '656.?'; },
  },
};
