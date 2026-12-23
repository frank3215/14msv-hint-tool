'use strict';
// [D] 共享搭档候选的多雷推广：T 的两个候选分别被两颗不同的未配对已知雷覆盖。
// 单颗 M 不能同时覆盖两个候选；任一候选为雷都会先成为对应已知雷的唯一搭档。
module.exports = {
  source: { rank: 1, note: 'multiple anchors cover T candidates' },
  board: {
    rows: [
      '..F..',
      '..?..',
      'F....',
      '?....',
      '.....',
    ],
    domino: true,
    target: { cell: 0, value: 0 },
  },
  find: require('../proof_rules').proveDominoSharedPartnerGoal,
  uses: ['domino-shared-partner-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-shared-partner-safe',
    change: b => { b.rows[0] = b.rows[0].replace('F', '?'); },
  },
};
