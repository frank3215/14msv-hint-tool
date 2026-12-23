'use strict';
// [D] domino-quota-overflow 的最小推广：改变关键条件——
//   1) 缺口组 B={37,45} 改为竖直搭档对（原盘为水平）；
//   2) 容量线索 51=(6,3)=2 的邻域含一颗已知旗雷（m=1），扣除后 r1=1，
//      共享 S={43,44} 被压到至多 1；
//   3) 容量线索另有独有格 42（与盘外 34 成对），不参与上界。
// 任何单条线索都不能定 45：只看线索 36 时，43/44 可自成一对满足 2 雷，45 可为空。
module.exports = {
  source: { note: '最小推广：竖直出口对 + 已知旗调名额 + 容量线索独有格' },
  board: {
    rows: [
      '........',
      '........',
      '........',
      '..????..',
      '.?.?2.?.',
      '.?......',
      '.??2?...',
      '?FF??...',
    ],
    clues: [
      { cell: 51, value: 2 },
      { cell: 36, value: 2 },
    ],
    domino: true,
    target: { cell: 45, value: 1 },
  },
  find: require('../proof_rules').proveDominoQuotaOverflowGoal,
  uses: ['domino-quota-overflow'],
  maxSteps: 1,
  // 移除容量线索 51（含其已知旗名额关系）后，缺口线索单独可由 S 成对满足，算子拒绝。
  reject: {
    op: 'domino-quota-overflow',
    change: b => { b.clues = b.clues.filter(c => c.cell !== 51); },
  },
};
