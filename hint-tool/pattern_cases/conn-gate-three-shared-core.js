'use strict';
const Rules = require('../proof_rules');

module.exports = {
  board: {
    rows: [
      '????????',
      'F......F',
      '.??????.',
      '.??2???.',
      '........',
      '????????',
      '????????',
      '????????',
    ],
    conn: true,
    clues: [{ cell: 27, value: 2 }],
    target: { cell: 11, value: 1 },
  },
  find: (ctx, st, target) => {
    const step = Rules.findConnGateQuotaStep(ctx, st, target);
    return step ? { direct: true, steps: [step] } : null;
  },
  uses: ['conn-gate-quota'],
  maxSteps: 1,
};
