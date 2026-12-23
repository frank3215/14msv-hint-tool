'use strict';
// [D] run-spill 的 partner-deduction 饱和来源：
// clue12=4 的未知邻 {7,8,11,13,17} 还需 3；已知雷 16 的搭档组 {11,17} 恰有 1。
// 扣减后 {7,8,13} 恰需 2，构成饱和 L 块；臂 7 的唯一块外出口 2 与中心 8
// 共同覆盖目标 3，因此 3 必空。
module.exports = {
  source: { rank: 1, note: '[D]5x5-8-10076 round2 cell3' },
  board: {
    rows: [
      '.....',
      '.?...',
      '..4..',
      '2F.3.',
      '12...',
    ],
    clues: [{ cell: 12, value: 4 }],
    domino: true,
    target: { cell: 3, value: 0 },
  },
  find: (ctx, st, goal) => {
    const step = require('../proof_rules').createLocalRules(ctx).capacityCandidates(st)
      .find(s => s.rule?.type === 'domino-run-spill-safe' &&
        s.rule?.saturation?.source === 'partner-deduction' &&
        s.conclusions.some(c => c.cell === goal.cell && c.val === goal.value));
    return step ? { assume: null, direct: true, steps: [step] } : null;
  },
  uses: ['domino-run-spill-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-run-spill-safe',
    change: b => { b.clues = []; },
  },
};
