'use strict';

const fixture = {
  // Fixture validation only; proof discovery receives no full layout.
  fullMines: [1, 3, 9, 11],
  derivedWhole: true,
};

module.exports = {
  board: {
    // The clue publishes its unknown neighbors as a whole count group.
    // Inside it, disjoint [Q] groups top 0 and top 8 each consume one mine.
    rows: ['....', '.2??', '..?.', '????'],
    quad: true,
    evidence: [
      { kind: 'quad' },
      { kind: 'clue', cell: 5, value: 2 },
    ],
    clues: [{ cell: 5, value: 2 }],
    target: { cell: 2, value: 0 },
  },
  fixture,
  find: (ctx, initial, target) =>
    require('./q6-7175-r17-support').find(ctx, initial, target, fixture),
  uses: ['source', 'remainder'],
  maxSteps: 4,
};
