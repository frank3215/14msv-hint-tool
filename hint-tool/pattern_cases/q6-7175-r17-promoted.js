'use strict';
const fixture = {
  // Fixture validation only; proof discovery never receives this layout.
  fullMines: [0, 2, 4, 12, 14, 16, 24, 26, 28],
  // The promoted fixture verifies that all five cited groups are essential.
  promotionCheck: true,
};
module.exports = {
  board: {
    // Five disjoint 2x2 groups need five of the unknown-cell mines.
    rows: ['......', '......', '....F1', '....2.', 'F2F2F1', '121211'],
    quad: true,
    total: 9,
    evidence: [{ kind: 'quad' }, { kind: 'total', value: 9 }],
    clues: [],
    target: { cell: 23, value: 0 },
  },
  fixture,
  find: (ctx, initial, target) =>
    require('./q6-7175-r17-support').find(ctx, initial, target, fixture),
  uses: ['remainder'],
  maxSteps: 1,
  reject: {
    op: 'remainder',
    change: board => {
      board.total = null;
      board.evidence = board.evidence.filter(entry => entry.kind !== 'total');
    },
  },
};
