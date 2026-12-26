'use strict';

// 原盘：count-positive A={18,19,20,34,35} min1（非恰1），B={18,19,34,35}，
// P(20)={19}（12 贴旗 13、28 贴旗 29、21 安全）。默认 P.proveHint 无 options
// 自行找到 contact-cap → remainder → 新原子 → bool.unique-intersection 四步。

const Support = require('./d-partner-cover-support.js');

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: '原盘：target=17 空，证据仅 clue26=1、clue27=2 与 [D]，无总雷数；默认生产四步含新原子',
  },
  board: Support.ORIGINAL_BOARD,
  find(ctx, initial, target) {
    return Support.find(Support.ORIGINAL_BOARD, Support.ORIGINAL_EXPECTED, ctx, initial, target);
  },
  uses: [Support.CONTACT, Support.REMAINDER, Support.OP, Support.UNIQUE],
  maxSteps: 4,
};
