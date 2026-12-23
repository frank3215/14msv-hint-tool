'use strict';
// [D] 角格封锁原盘：[D]6x6-12495 cell0。
// 底部线索 1 限定 E/F 恰一雷；E/F 只能分别向上配 C/D。
// 左上角 T 的任何配对都会封死 C/D，使 E/F 无搭档。
module.exports = {
  source: { rank: 1, note: '[D]6x6-10-12495 cell0' },
  board: {
    rows: [
      '......',
      '......',
      '..?...',
      '12?...',
      '?2F?..',
      '02F?..',
    ],
    clues: [{ cell: 18, value: 1 }],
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
