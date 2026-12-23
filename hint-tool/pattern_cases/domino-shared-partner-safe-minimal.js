'use strict';
// [D] 共享搭档候选最小推广：T 与 M 对角，T 的两个未知邻恰好都是 M 的候选。
// 与原盘相比去掉 G 中额外候选 E；若把 M 改成安全格，该规律立即失效。
module.exports = {
  source: { rank: 1, note: 'minimal shared partner pool' },
  board: {
    rows: [
      '....',
      '.F?.',
      '..?.',
      '....',
    ],
    domino: true,
    target: { cell: 0, value: 0 },
  },
  find: require('../proof_rules').proveDominoSharedPartnerGoal,
  uses: ['domino-shared-partner-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-shared-partner-safe',
    change: b => { b.rows[1] = b.rows[1].replace('F', '?'); },
  },
};
