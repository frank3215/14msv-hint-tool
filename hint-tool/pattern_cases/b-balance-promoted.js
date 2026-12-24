'use strict';
const Source = require('../proof_balance_count_source');

module.exports = {
  id: 'normal:B:5x5/[B]5x5-10-10250',
  source: {
    data: '14msv-proof-scan-data/all_puzzles_dedup.txt',
    line: 70149,
    label: '[B]5x5-10-10250',
    rank: 1,
    fallback: false,
  },
  board: {
    rows: ['.....', '...3.', '...4.', '....2', '?....'],
    balance: true,
    clues: [
      { cell: 13, value: 4 },
      { cell: 19, value: 2 },
    ],
    evidence: [
      { kind: 'clue', cell: 13, value: 4 },
      { kind: 'clue', cell: 19, value: 2 },
      { kind: 'balance' },
    ],
    target: { cell: 2, value: 0 },
  },
  // Decoded from the downloaded normal [B] truth line. Acceptance checks it
  // independently against the file; proving code never reads this field.
  fullMines: [0, 3, 5, 9, 11, 12, 17, 18, 21, 24],
  op: Source.OP,
  expectedOps: [
    'count.source',
    'count.source',
    'count.compare',
    Source.OP,
    'count.compare',
    'n.difference-upper-bound',
    'count.fill',
  ],
  uses: [
    'count.source',
    Source.OP,
    'count.compare',
    'n.difference-upper-bound',
    'count.fill',
  ],
  cardTitles: [
    '蓝区比橙区多2颗雷',
    '蓝区比A多2颗雷',
    'A是空',
  ],
  otherDigits: board => {
    board.rows[1] = '...7.';
  },
  find: (ctx, initial, target) =>
    require('./b-balance-support').find(ctx, initial, target, module.exports, 'b-balance-promoted'),
  reject: {
    op: Source.OP,
    change: board => { board.balance = false; },
  },
};
