'use strict';
const Local = require('../proof_snake_local');
module.exports = {
  board: { rows: ['?F?', 'FF.', '?.?'], snake: true, clues: [],
    target: { cell: 5, value: 0 } },
  op: Local.DEGREE_SAFE,
  mine: 4,
  find: (ctx, initial, target) => require('./s-local-support').find(ctx, initial, target),
  uses: [Local.DEGREE_SAFE],
};
