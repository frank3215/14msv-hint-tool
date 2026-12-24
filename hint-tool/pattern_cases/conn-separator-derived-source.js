'use strict';
const Search = require('../proof_search');

function find(ctx, st, target) {
  const evidence = (ctx.clues || []).map(({ cell, value }) => ({ kind: 'clue', cell, value }));
  if (ctx.conn) evidence.push({ kind: 'conn' });
  const result = Search.proveUnifiedHint(
    { N: ctx.N, rows: ctx.rows, evidence, target },
    { ms: 10000, work: 500000, checks: 20000, maxDepth: 0, avoidRefutation: true }
  );
  if (!result.ok) return null;
  const steps = result.proof.root.steps;
  const lower = steps.find(s => s.kind === 'bound' && s.rule?.type === 'remainder' &&
    s.bound?.side === 'min' && s.bound.value > 0 && s.bound.value < s.bound.cells.length);
  if (!lower) return null;
  const parents = new Map(steps.filter(s => s.kind === 'bound').map(s => [s.id, s]));
  const clues = lower.rule.from.map(ref => parents.get(ref.id)).filter(s =>
    s?.rule?.type === 'source' && s.rule.from?.length === 1 && s.rule.from[0].kind === 'clue');
  if (new Set(clues.map(s => s.rule.from[0].cell)).size !== 2) return null;
  const usesLower = steps.some(s => s.op === 'count.conn-separator' &&
    s.premises.some(ref => ref.kind === 'bound' && ref.id === lower.id));
  return usesLower ? result.proof.root : null;
}

module.exports = {
  board: {
    rows: [
      '????.1.???',
      '?1..2.????',
      '?.??.?????',
      '??F.??????',
      '??????????',
      '??????????',
      '??????????',
      '??????????',
      '??????????',
      '??????????',
    ],
    conn: true,
    clues: [{ cell: 5, value: 1 }, { cell: 11, value: 1 }, { cell: 14, value: 2 }],
    target: { cell: 33, value: 1 },
  },
  find,
  uses: ['remainder', 'count.conn-separator', 'intersection'],
};
