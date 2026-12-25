'use strict';

// Real default-search multi-relation ledger example: one authorized clue and
// [B] produce two line relations and two count.compare steps before the fill.
const Support = require('./b5-render-source-support.js');

const INPUT = {
  N: 5,
  rows: ['F?2?F', '2F..?', '24...', '2FF?2', 'F3?..'],
  target: { cell: 7, value: 0 },
  evidence: [
    { kind: 'clue', cell: 19, value: 2 },
    { kind: 'balance' },
  ],
  balance: true,
};

const fixture = {
  id: 'normal:B:5x5/[B]5x5-10-12072@r14',
  input: INPUT,
  board: {
    rows: INPUT.rows.slice(),
    balance: true,
    clues: [{ cell: 19, value: 2 }],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
  },
  expectedOps: [
    'count.source', 'b.line-difference', 'count.compare',
    'b.line-difference', 'count.compare',
    'n.difference-upper-bound', 'count.fill',
  ],
  uses: [
    'count.source', 'b.line-difference', 'count.compare',
    'n.difference-upper-bound', 'count.fill',
  ],
  maxSteps: 7,
  find(ctx, initial, target) {
    return Support.find(fixture, ctx, initial, target);
  },
};

module.exports = fixture;
