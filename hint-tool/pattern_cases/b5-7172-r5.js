'use strict';
module.exports = {
  id: 'normal:B:5x5/[B]5x5-10-7172@r5',
  board: {
    rows: ['FF22?', '??..F', '2....', '.....', '.....'],
    balance: true,
    clues: [{ cell: 10, value: 2 }],
    evidence: [{ kind: 'clue', cell: 10, value: 2 }, { kind: 'balance' }],
    target: { cell: 15, value: 1 },
  },
  source: { label: '[B]5x5-10-7172', line: 70315 },
  fullMines: [0, 1, 7, 9, 11, 13, 15, 18, 22, 24],
  expect: { shared: [11, 16], rest: [15], other: [21], maximum: 1 },
  uses: ['count.source', 'b.line-difference', 'n.difference-upper-bound',
    'count.remainder', 'count.fill'],
  find(ctx, initial, target) {
    return require('./b5-7172-r5-support').find(module.exports, ctx, initial, target);
  },
};
