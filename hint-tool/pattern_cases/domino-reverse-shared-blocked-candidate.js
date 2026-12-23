'use strict';
// [D] 反向共享的推广：锚点 M 的候选里有一格还贴着另一颗已知雷（被占住，不可能配 M），
// 剔除后剩下的可行候选恰好都邻接目标 T。没有这条“可行搭档”过滤时，旧口径会因被占候选
// 不邻接 T 而漏掉本证。
module.exports = {
  source: { rank: 1, note: 'blocked candidate excluded from viable partners' },
  board: {
    rows: [
      '..F..',
      '.....',
      '.?F..',
      '.....',
      '.....',
    ],
    clues: [],
    domino: true,
    target: { cell: 18, value: 0 },
  },
  find: (ctx, st, goal) => {
    const step = require('../proof_rules').createLocalRules(ctx).capacityCandidates(st)
      .find(s => s.rule?.type === 'domino-reverse-shared-partner-safe' &&
        s.rule.mine === 12 && s.rule.target === goal.cell);
    return step ? { assume: null, direct: true, steps: [step] } : null;
  },
  uses: ['domino-reverse-shared-partner-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-reverse-shared-partner-safe',
    // 拿掉挡住候选 7 的另一颗旗（cell2），7 重回可行集且不邻接目标，证书必须被拒。
    change: b => { b.rows[0] = '.....'; },
  },
};
