'use strict';

const fixture = {
  // Fixture validation only; proof discovery never receives this layout.
  fullMines: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14],
  expectedTitles: [
    '蓝区与橙区雷数相同',
    '橙区至少有 2 个空格',
    'A是雷',
  ],
  promotionCheck: true,
  expectedConditions: {
    N: 5,
    unknown: 10,
    flags: 5,
    total: 13,
    target: 3,
    positive: 2,
    negative: 4,
    upper: 2,
    outside: 6,
  },
};

module.exports = {
  board: {
    // The 5x5 promotion changes the board, total, flags, clue, both color
    // groups, the derived cap, and the target while keeping the same relation.
    rows: ['....F', 'F...F', 'F.0.F', '??.??', '?????'],
    cancellation: true,
    coloring: 'checker',
    total: 13,
    clues: [{ cell: 12, value: 0 }],
    target: { cell: 3, value: 1 },
    evidence: [
      { kind: 'clue', cell: 12, value: 0,
        cancellation: true, coloring: 'checker' },
      { kind: 'total', value: 13 },
    ],
  },
  fixture,
  find: (ctx, initial, target) =>
    require('./n6-11257-r17-support').find(ctx, initial, target, fixture),
  uses: ['n.color-balance', 'n.difference-upper-bound', 'remainder'],
  maxSteps: 3,
  reject: {
    op: 'remainder',
    change: board => {
      board.total = null;
      board.evidence = board.evidence.filter(entry => entry.kind !== 'total');
    },
  },
};
