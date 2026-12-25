'use strict';
const Relation = require('../proof_eye_visible_relation.js');
const EyePrefix = require('../proof_eye_prefix.js');
const EyeExtreme = require('../proof_eye_extreme.js');

module.exports = {
  id: 'normal:E:5x5/[E]5x5-10-7465@r4',
  source: { replay: 'e5-render-errors-5fd42c8', id: 'normal:E:5x5/[E]5x5-10-7465@r4' },
  board: {
    rows: ['...2F', '....4', '.....', '...?5', '...45'],
    e: true,
    clues: [{ cell: 23, value: 4 }, { cell: 24, value: 5 }],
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
    EyePrefix.OP_PREFIX_SAFE,
  ],
  maxSteps: 6,
  reject: {
    op: EyeExtreme.OP_END_MINE,
    // Making cell 22 known safe keeps the first three relation steps valid
    // but removes the mine at the end of clue 24's left ray.
    change: board => { board.rows[4] = '..?45'; },
  },
};
