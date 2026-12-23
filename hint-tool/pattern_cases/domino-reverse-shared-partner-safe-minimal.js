'use strict';
// [D] 反向共享搭档最小推广：M 与 T 对角，M 的两个候选正是 2×2 中的另外两格。
module.exports = {
  source: { rank: 1, note: 'minimal reverse shared partner block' },
  board: {
    rows: [
      'F...',
      '....',
      '....',
      '....',
    ],
    clues: [],
    domino: true,
    target: { cell: 5, value: 0 },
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
    change: b => { b.rows[0] = '?...'; },
  },
};
