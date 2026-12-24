'use strict';
const Local = require('../proof_snake_local');
module.exports = {
  board: { rows: ['F.', '??'], snake: true, clues: [],
    target: { cell: 1, value: 1 } },
  op: Local.ONLY_PARTNER,
  mine: 0,
  find: (ctx, initial, target) => require('./s-local-support').find(ctx, initial, target),
  uses: [Local.ONLY_PARTNER],
};
