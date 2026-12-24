'use strict';

const Prover = require('../prover');

function find(ctx, st, target) {
  const evidence = (ctx.clues || []).map(({ cell, value }) => ({ kind: 'clue', cell, value }));
  if (ctx.domino) evidence.push({ kind: 'domino' });
  const result = Prover.proveHint(
    { N: ctx.N, rows: ctx.rows, evidence, target },
    { atomicOnly: true, ms: 10000, work: 500000, checks: 20000, maxDepth: 0, avoidRefutation: true }
  );
  if (!result.ok) throw new Error(result.error || '生产统一原子搜索未返回证明');
  return result.proof.root;
}

module.exports = {
  board: {
    rows: [
      'FF3..',
      '23..?',
      '02.4.',
      '??F..',
      '.....',
    ],
    domino: true,
    clues: [{ cell: 2, value: 3 }],
    target: { cell: 4, value: 0 },
  },
  find,
  uses: [
    'bool.domino-partner-implication',
    'bool.anchored-cover',
    'bool.domino-shared-partner-safe',
  ],
  reject: {
    op: 'bool.domino-partner-implication',
    change: board => { board.rows[3] = '???..'; },
  },
};
