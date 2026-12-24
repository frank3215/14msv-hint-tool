'use strict';
const Local = require('../proof_snake_local');
module.exports = {
  board: { rows: ['3F?', '.F.', '?.?'], snake: true,
    clues: [{ cell: 0, value: 3 }], target: { cell: 5, value: 0 } },
  op: Local.DEGREE_SAFE,
  mine: 4,
  derived: { cell: 3, val: 1, clue: 0 },
  find: (ctx, initial, target) => require('./s-local-support').find(ctx, initial, target),
  uses: [Local.DEGREE_SAFE],
};
