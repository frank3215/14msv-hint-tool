'use strict';
const fixture = {
  // Fixture validation only; proof discovery never receives this layout.
  fullMines: [0, 1, 3, 4, 8, 13, 16, 18, 19, 21, 23, 26, 31, 34],
};
module.exports = {
  board: {
    rows: ['FF?FF.', '34F4..', '3F?3..', 'FF4F3.', '.4F33.', '1.2..?'],
    quad: true,
    total: 14,
    evidence: [{ kind: 'quad' }, { kind: 'total', value: 14 }],
    clues: [],
    target: { cell: 5, value: 0 },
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
