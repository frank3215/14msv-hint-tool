'use strict';
// [D] 角格封锁最小推广：4×4 中构造同样的 3×2 局部，旋转/缩放无关。
module.exports = {
  source: { rank: 1, note: 'minimal corner support block' },
  board: {
    rows: [
      '....',
      '....',
      '..?.',
      '12?.',
    ],
    clues: [{ cell: 12, value: 1 }],
    domino: true,
    target: { cell: 0, value: 0 },
  },
  find: (ctx, st, goal) => {
    const step = require('../proof_rules').createLocalRules(ctx).capacityCandidates(st)
      .find(s => s.rule?.type === 'domino-corner-support-safe' &&
        s.conclusions.some(c => c.cell === goal.cell && c.val === goal.value));
    return step ? { assume: null, direct: true, steps: [step] } : null;
  },
  uses: ['domino-corner-support-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-corner-support-safe',
    change: b => { b.clues = []; },
  },
};
