'use strict';

// Exact first frozen B5 render failure: no clue is authorized, [B] alone
// compares column 0 and row 0, cancels their shared flag, and empties A.
const Support = require('./b5-render-source-support.js');

const INPUT = {
  N: 5,
  rows: ['FF22?', '??..F', '2....', 'F....', '.....'],
  target: { cell: 20, value: 0 },
  evidence: [{ kind: 'balance' }],
  balance: true,
};

Support.assertOriginalHashes(JSON.stringify(INPUT), JSON.stringify(INPUT.evidence));

const fixture = {
  id: 'normal:B:5x5/[B]5x5-10-7172@r6',
  input: INPUT,
  board: {
    rows: INPUT.rows.slice(),
    balance: true,
    clues: [],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
  },
  expectedOps: ['b.line-difference', 'n.difference-upper-bound', 'count.fill'],
  uses: ['b.line-difference', 'n.difference-upper-bound', 'count.fill'],
  maxSteps: 3,
  find(ctx, initial, target) {
    return Support.find(fixture, ctx, initial, target);
  },
  reject: {
    op: 'b.line-difference',
    change(board) {
      board.balance = false;
    },
  },
};

module.exports = fixture;
