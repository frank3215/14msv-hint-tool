'use strict';
const support = require('./n-color-difference-support');
const ColorDifference = require('../proof_color_difference');

function find(ctx, initial, target) {
  return support.find(ctx, initial, target);
}

module.exports = {
  // The 6x6 board changes the square size, total mine count, flag difference
  // (1 -> 2) and unknown color-group sizes (2/2 -> 3/2) from the original.
  board: {
    rows: [
      '??????',
      '?.F.??',
      '?F0.??',
      '?..???',
      '??????',
      '??????',
    ],
    cancellation: true,
    coloring: 'checker',
    total: 6,
    clues: [{ cell: 14, value: 0 }],
    target: { cell: 7, value: 1 },
  },
  find,
  uses: [ColorDifference.OP_BALANCE, ColorDifference.OP_UPPER_BOUND],
  expect: {
    difference: 2, positiveSize: 3, negativeSize: 2, upperValue: 1,
    balanceTitle: '蓝区比橙区多 2 颗雷',
    boundTitle: '橙区至少有 1 个空格',
  },
  reject: {
    op: ColorDifference.OP_BALANCE,
    change: board => {
      board.rows[2] = '?F1.??';
      board.clues[0].value = 1;
    },
  },
};
