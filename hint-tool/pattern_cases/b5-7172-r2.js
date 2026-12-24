'use strict';

module.exports = {
  id: 'normal:B:5x5/[B]5x5-10-7172@r2',
  board: {
    rows: ['FF22?', '.....', '2....', '.....', '.....'],
    balance: true,
    clues: [{ cell: 3, value: 2 }],
    evidence: [
      { kind: 'clue', cell: 3, value: 2 },
      { kind: 'balance' },
    ],
    target: { cell: 5, value: 0 },
  },
  expectedOps: [
    'count.source',
    'b.line-difference',
    'count.compare',
    'n.difference-upper-bound',
    'count.fill',
  ],
  uses: [
    'count.source',
    'b.line-difference',
    'count.compare',
    'n.difference-upper-bound',
    'count.fill',
  ],
  cardTitles: [
    'A、B都是空',
  ],
  find: (ctx, initial, target) =>
    require('./b5-7172-r2-support').find(
      ctx, initial, target, module.exports, 'b5-7172-r2'
    ),
  reject: {
    op: 'b.line-difference',
    change: board => { board.balance = false; },
  },
};
