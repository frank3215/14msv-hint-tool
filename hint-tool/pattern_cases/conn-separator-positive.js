'use strict';
const Search = require('../proof_search');

function find(ctx, st, target) {
  const evidence = (ctx.clues || []).map(({ cell, value }) => ({ kind: 'clue', cell, value }));
  if (ctx.conn) evidence.push({ kind: 'conn' });
  const result = Search.proveUnifiedHint(
    { N: ctx.N, rows: ctx.rows, evidence, target },
    { ms: 10000, work: 500000, checks: 20000, maxDepth: 0, avoidRefutation: true }
  );
  return result.ok ? result.proof.root : null;
}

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
  find,
  uses: ['count.conn-separator'],
  reject: {
    op: 'count.conn-separator',
    change: board => { board.conn = false; },
  },
};
