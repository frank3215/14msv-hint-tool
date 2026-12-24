'use strict';
const Extreme = require('../proof_eye_extreme');
module.exports = {
  id: 'e-end-gap-promoted',
  board: {
    rows: ['4?.??', '.....', '.....', '.....', '.....'],
    e: true,
    clues: [{ cell: 0, value: 4 }],
    target: { cell: 2, value: 1 },
  },
  op: Extreme.OP_END_MINE,
  clue: { cell: 0, value: 4 },
  minimum: 2,
  maximum: 9,
  delta: 2,
  prefixes: [0, 0, 0, 1],
  gaps: [0, 0, 0, 2],
  gapMine: [false, false, false, true],
  limits: [2, 2, 2, 3],
  expected: [2],
  reads: [{ cell: 0, val: 0 }, { cell: 1, val: 0 }, { cell: 2, val: -1 },
    { cell: 3, val: 0 }, { cell: 4, val: 0 }],
  cardLines: ['右方最多只能看 3 格', '下一格A未定，A后面紧接 2 格已知为空',
    '共 4 格', '视线只能在A停下，A是雷'],
  removals: [
    { message: '去掉推广例目标后的第二格已知空（格 4）',
      change: board => { board.rows[0] = '4?.?.'; } },
    { message: '去掉推广例目标后的第一格已知空（格 3）',
      change: board => { board.rows[0] = '4?..?'; } },
    { message: '去掉推广例数字与目标之间的已知空（格 1）',
      change: board => { board.rows[0] = '4..??'; } },
  ],
  find: (ctx, initial, target) => require('./e-end-gap-support').find(ctx, initial, target),
  uses: [Extreme.OP_END_MINE],
  reject: {
    op: Extreme.OP_END_MINE,
    // Remove only the farthest known-safe cell 4 after target 2. One known
    // gap cell remains, which is not enough for delta = 2.
    change: board => { board.rows[0] = '4?.?.'; },
  },
};
