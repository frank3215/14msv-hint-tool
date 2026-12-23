'use strict';
// [D] 三连恰二封印代表样例：10014 r1，目标 cell35=(4,3) 必安全。
// 最小证据两条线索 (6,3)=4 与 (7,3)=2，公共邻格相消后独有横三连恰 2 雷。
module.exports = {
  source: { rank: 1, note: '10014 r1 run-two seal via clue difference' },
  board: {
    rows: [
      '........',
      '...3....',
      '........',
      '...3..4.',
      '.3......',
      '........',
      '...4....',
      '...2....',
    ],
    clues: [
      { cell: 51, value: 4 },
      { cell: 59, value: 2 },
    ],
    domino: true,
    target: { cell: 35, value: 0 },
  },
  find: (ctx, st, goal) =>
    require('../proof_rules').proveDominoRunTwoSealGoal(ctx, st, goal),
  uses: ['domino-run-two-seal-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-run-two-seal-safe',
    // 关键前提：删掉小线索 (7,3)=2，公共组“恰2”不再成立，三连恰2的差值消失，必须拒绝。
    change: b => { b.clues = b.clues.filter(c => c.cell !== 59); },
  },
};
