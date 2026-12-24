'use strict';
const Extreme = require('../proof_eye_extreme');
module.exports = {
  id: 'normal:E:5x5/[E]5x5-10-11045@r2',
  source: { file: 'supplemental-5439f06/E-5/gaps.jsonl', rank: 1, fallback: false },
  board: {
    rows: ['.....', '..77.', '2.5..', '.....', '....4'],
    e: true,
    clues: [{ cell: 10, value: 2 }],
    target: { cell: 11, value: 1 },
  },
  op: Extreme.OP_END_MINE,
  clue: { cell: 10, value: 2 },
  minimum: 1,
  maximum: 9,
  delta: 1,
  prefixes: [0, 0, 0, 0],
  gaps: [0, 0, 0, 1],
  gapMine: [false, false, false, true],
  limits: [1, 1, 1, 1],
  expected: [11],
  reads: [{ cell: 10, val: 0 }, { cell: 11, val: -1 }, { cell: 12, val: 0 }],
  cardLines: ['右方最多只能看 1 格', 'A后面紧接 1 格已知为空',
    '共 2 格', '视线只能在A停下，A是雷'],
  otherDigits: board => {
    board.rows[1] = '..88.';
    board.rows[2] = '2.8..';
    board.rows[4] = '....6';
  },
  removals: [{
    message: '去掉原例格 12 的已知空',
    change: board => { board.rows[2] = '2....'; },
  }],
  find: (ctx, initial, target) => require('./e-end-gap-support').find(ctx, initial, target),
  uses: [Extreme.OP_END_MINE],
  reject: {
    op: Extreme.OP_END_MINE,
    // Remove the known-safe cell 12 immediately after target 11. The old
    // certificate must be rejected, and a complete layout with 11 safe exists.
    change: board => { board.rows[2] = '2....'; },
  },
};
