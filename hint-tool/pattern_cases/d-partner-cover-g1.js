'use strict';

// G1 主真推广：U28={19,35}⊂U26={17,18,19,25,33,34,35}，余数 A={17,18,25,33,34}
// exact1；新原子 B={17,25,33}，P(18)={17}、P(34)={33}；线索 24=1 经
// bool.unique-intersection 推出 16、32 安全。默认 P.proveHint 无 options 自行
// 找到三步，三条线索 24/26/28 全部进入目标依赖链。

const Support = require('./d-partner-cover-support.js');

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: 'G1：target=16 空，证据仅 clue24=1、clue26=2、clue28=1 与 [D]，无总雷数；默认生产三步含新原子',
  },
  board: Support.G1_BOARD,
  find(ctx, initial, target) {
    return Support.find(Support.G1_BOARD, Support.G1_EXPECTED, ctx, initial, target);
  },
  uses: [Support.REMAINDER, Support.OP, Support.UNIQUE],
  maxSteps: 3,
  reject: {
    op: Support.UNIQUE,
    change: board => {
      board.clues = board.clues.filter(clue => clue.cell !== 24);
    },
  },
};
