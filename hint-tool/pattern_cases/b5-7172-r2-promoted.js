'use strict';

// Vertical complete line, three mines per line, and a published subgroup
// count built from two necessary clues. The target remains unknown until the
// final fill, so this is a different relation from rotating the original.
module.exports = {
  id: 'balance:line-fill:7x7-vertical-k3-published-count',
  board: {
    rows: [
      'F......',
      '3......',
      'F......',
      '?......',
      'F......',
      '3......',
      '?......',
    ],
    balance: true,
    clues: [
      { cell: 7, value: 3 },
      { cell: 35, value: 3 },
    ],
    evidence: [
      { kind: 'clue', cell: 7, value: 3 },
      { kind: 'clue', cell: 35, value: 3 },
      { kind: 'balance' },
    ],
    target: { cell: 22, value: 0 },
  },
  expectedOps: [
    'count.source',
    'count.source',
    'count.compare',
    'b.line-difference',
    'count.compare',
    'n.difference-upper-bound',
    'count.fill',
  ],
  uses: [
    'count.source',
    'count.compare',
    'b.line-difference',
    'n.difference-upper-bound',
    'count.fill',
  ],
  cardTitles: [
    'A是空',
  ],
  find: (ctx, initial, target) =>
    require('./b5-7172-r2-support').find(
      ctx, initial, target, module.exports, 'b5-7172-r2-promoted'
    ),
  reject: {
    op: 'b.line-difference',
    change: board => { board.balance = false; },
  },
};
