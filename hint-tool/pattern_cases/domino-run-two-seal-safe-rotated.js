'use strict';
// [D] 三连恰二封印的旋转推广：10014 r1 盘顺时针 90°，作差三连由横变竖，坐标随之旋转。
module.exports = {
  source: { rank: 2, note: '10014 r1 rotated 90°' },
  board: {
    rows: [
      '........',
      '...3....',
      '........',
      '24..3.3.',
      '........',
      '........',
      '....4...',
      '........',
    ],
    clues: [
      { cell: 25, value: 4 },
      { cell: 24, value: 2 },
    ],
    domino: true,
    target: { cell: 27, value: 0 },
  },
  find: (ctx, st, goal) =>
    require('../proof_rules').proveDominoRunTwoSealGoal(ctx, st, goal),
  uses: ['domino-run-two-seal-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-run-two-seal-safe',
    change: b => { b.clues = b.clues.filter(c => c.cell !== 24); },
  },
};
