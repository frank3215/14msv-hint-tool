'use strict';
const Rules = require('../proof_rules');

module.exports = {
  board: {
    rows: [
      '........',
      '3.3.3.FF',
      '..213.42',
      '..3.3F?0',
      '......?1',
      '......F2',
      '.....4F?',
      '........',
    ],
    conn: true,
    clues: [{ cell: 8, value: 3 }, { cell: 12, value: 3 }],
    target: { cell: 9, value: 1 },
  },
  find: (ctx, st, target) => {
    const step = Rules.findConnGateQuotaStep(ctx, st, target);
    return step ? { direct: true, steps: [step] } : null;
  },
  uses: ['conn-gate-quota'],
  maxSteps: 1,
  reject: {
    op: 'conn-gate-quota',
    change: b => {
      b.rows[1] = '3.3.4.FF';
      b.clues[1].value = 4;
    },
  },
};
