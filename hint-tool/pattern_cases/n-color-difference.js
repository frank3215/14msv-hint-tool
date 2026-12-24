'use strict';
const support = require('./n-color-difference-support');
const ColorDifference = require('../proof_color_difference');

function find(ctx, initial, target) {
  return support.find(ctx, initial, target);
}

const sample = {
  board: {
    rows: [
      '012F.',
      '??F0.',
      '01F..',
      '00F1.',
      '012F.',
    ],
    cancellation: true,
    coloring: 'checker',
    total: 10,
    clues: [{ cell: 8, value: 0 }],
    target: { cell: 4, value: 1 },
  },
  find,
  uses: [ColorDifference.OP_BALANCE, ColorDifference.OP_UPPER_BOUND],
  expect: {
    difference: 1, positiveSize: 2, negativeSize: 2, upperValue: 1,
    balanceTitle: '蓝区比橙区多 1 颗雷',
    boundTitle: '橙区至少有 1 个空格',
  },
  reject: {
    op: ColorDifference.OP_BALANCE,
    change: board => {
      board.rows[1] = '??F1.';
      board.clues[0].value = 1;
    },
  },
};

module.exports = sample;

if (require.main === module) {
  support.run([
    ['n-color-difference', sample],
    ['n-color-difference-general', require('./n-color-difference-general')],
  ]);
}
