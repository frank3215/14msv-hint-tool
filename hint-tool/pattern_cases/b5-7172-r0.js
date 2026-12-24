'use strict';
const Source = require('../proof_balance_count_source');

module.exports = {
  id: 'normal:B:5x5/[B]5x5-10-7172@r0',
  savedFirstHint: true,
  source: {
    data: '14msv-proof-scan-data/all_puzzles_dedup.txt',
    line: 70315,
    label: '[B]5x5-10-7172',
    rank: 1,
    fallback: false,
  },
  board: {
    rows: ['..22?', '.....', '2....', '.....', '.....'],
    balance: true,
    clues: [{ cell: 10, value: 2 }],
    evidence: [
      { kind: 'clue', cell: 10, value: 2 },
      { kind: 'balance' },
    ],
    target: { cell: 0, value: 1 },
  },
  // Decoded from the downloaded normal [B] truth line. Acceptance checks it
  // independently against the file; proving code never reads this field.
  fullMines: [0, 1, 7, 9, 11, 13, 15, 18, 22, 24],
  op: Source.OP,
  expectedOps: [
    'count.source',
    Source.OP,
    'n.difference-upper-bound',
    'count.project',
    'count.remainder',
    Source.OP,
    'bool.difference-implication',
    'bool.cover',
  ],
  uses: [
    'count.source',
    Source.OP,
    'n.difference-upper-bound',
    'count.project',
    'count.remainder',
    'bool.difference-implication',
    'bool.cover',
  ],
  cardTitles: [
    '蓝区至多1颗雷',
    '蓝区至少有1颗雷',
    'A是雷',
  ],
  otherDigits: board => {
    board.rows[0] = '..56?';
  },
  find: (ctx, initial, target) =>
    require('./b-balance-support').find(ctx, initial, target, module.exports, 'b5-7172-r0'),
  reject: {
    op: Source.OP,
    change: board => { board.balance = false; },
  },
};
