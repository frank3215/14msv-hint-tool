'use strict';
// [D] 共享搭档候选：T 的未知正交邻全部属于已知雷 M 的候选组。
// 原盘 [D]5x5-8-12172 round2 cell4=(0,4)：
//   T=4 的未知邻为 {3,9}；M=8 的未知邻为 {3,7,9}（13 已安全）。
//   3/9 若为雷，就必须是 M=8 的搭档，不能再与 T=4 配对，故 T 必空。
module.exports = {
  source: { rank: 1, note: '[D]5x5-8-12172 round2 cell4' },
  board: {
    rows: [
      '.....',
      '?..F.',
      'F33?.',
      'F?2F?',
      '112F?',
    ],
    domino: true,
    target: { cell: 4, value: 0 },
  },
  find: require('../proof_rules').proveDominoSharedPartnerGoal,
  uses: ['domino-shared-partner-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-shared-partner-safe',
    change: b => { b.rows[1] = b.rows[1].replace('F', '?'); },
  },
};
