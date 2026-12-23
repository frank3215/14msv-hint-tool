'use strict';
// [D] 反向共享搭档原盘：[D]6x6-10-9261 cell10。
// 已知雷 cell3 的全部未知候选 {4,9} 都邻接目标 cell10。
module.exports = {
  source: { rank: 1, note: '[D]6x6-10-9261 cell10' },
  board: {
    rows: [
      '?23F..',
      '.F....',
      '......',
      '......',
      '......',
      '......',
    ],
    clues: [],
    domino: true,
    target: { cell: 10, value: 0 },
  },
  find: (ctx, st, goal) => {
    const step = require('../proof_rules').createLocalRules(ctx).capacityCandidates(st)
      .find(s => s.rule?.type === 'domino-reverse-shared-partner-safe' &&
        s.conclusions.some(c => c.cell === goal.cell && c.val === goal.value));
    return step ? { assume: null, direct: true, steps: [step] } : null;
  },
  uses: ['domino-reverse-shared-partner-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-reverse-shared-partner-safe',
    change: b => { b.rows[0] = '?23?..'; },
  },
};
