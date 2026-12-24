'use strict';

const fixture = {
  // Fixture validation only; proof discovery never receives this layout.
  fullMines: [0, 1, 3, 4, 7, 8, 10, 11, 16, 24, 25, 27, 30, 31],
  expectedTitles: [
    'B与橙区雷数相同',
    '橙区至少有 2 个空格',
    'A是雷',
  ],
};

module.exports = {
  board: {
    rows: ['.F2FF1', '...1..', '?001F1', '.?2001', '.F1F10', '.F11??'],
    cancellation: true,
    coloring: 'checker',
    total: 14,
    clues: [{ cell: 13, value: 0 }],
    target: { cell: 0, value: 1 },
    evidence: [
      { kind: 'clue', cell: 13, value: 0,
        cancellation: true, coloring: 'checker' },
      { kind: 'total', value: 14 },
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
