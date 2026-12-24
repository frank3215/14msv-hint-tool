'use strict';
module.exports = {
  id: 'b-r5-three-shared-cells',
  board: {
    // Cell 6 becomes unknown and participates in both the clue and the column.
    // The shared group now has THREE cells; it still has at most one mine.
    rows: ['FF22?', '?...F', '2....', '.....', '.....'],
    balance: true,
    clues: [{ cell: 10, value: 2 }],
    evidence: [{ kind: 'clue', cell: 10, value: 2 }, { kind: 'balance' }],
    target: { cell: 15, value: 1 },
  },
  expect: { shared: [6, 11, 16], rest: [15], other: [21], maximum: 1 },
  uses: ['count.source', 'b.line-difference', 'n.difference-upper-bound',
    'count.remainder', 'count.fill'],
  find(ctx, initial, target) {
    return require('./b5-7172-r5-support').find(module.exports, ctx, initial, target);
  },
};
