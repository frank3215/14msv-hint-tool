'use strict';
const Local = require('../proof_snake_local');
module.exports = {
  board: { rows: ['F.?', '.??', '0??'], snake: true,
    clues: [{ cell: 6, value: 0 }], target: { cell: 1, value: 1 } },
  op: Local.ONLY_PARTNER,
  mine: 0,
  derived: { cell: 3, val: 0, clue: 6 },
  find: (ctx, initial, target) => require('./s-local-support').find(ctx, initial, target),
  uses: [Local.ONLY_PARTNER],
};
