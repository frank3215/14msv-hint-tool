'use strict';
const Relation = require('../proof_eye_visible_relation.js');
const EyeExtreme = require('../proof_eye_extreme.js');

module.exports = {
  id: 'normal:E:5x5/[E]5x5-10-7064@r1',
  source: { replay: 'e5-render-errors-5fd42c8', id: 'normal:E:5x5/[E]5x5-10-7064@r1' },
  board: {
    rows: ['..5..', '.....', '....3', '.....', '...34'],
    e: true,
    clues: [{ cell: 23, value: 3 }, { cell: 24, value: 4 }],
    target: { cell: 9, value: 1 },
  },
  op: EyeExtreme.OP_END_MINE,
  expected: [{ cell: 9, val: 1 }, { cell: 22, val: 1 }],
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
    // Cell 22 is already a known mine, so the same final step can no longer
    // claim the full two-cell mine group.
    change: board => { board.rows[4] = '..F34'; },
  },
};
