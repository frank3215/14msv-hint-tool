'use strict';

// Genuine promotion for count.connected-small-region-empty.
// Neither authorized clue is a total. Their disjoint subgroup bounds are
// exact 3 and exact 2; only count.sum gives the whole-board lower bound 5
// that exceeds the four-cell target component. No flag or total is present.
module.exports = {
  id: 'S-connected-small-region-derived-lower-bound-promoted',
  board: {
    rows: ['..2...', '..3...', '234...', '......', '......', '.....2'],
    snake: true,
    clues: [
      { cell: 8, value: 3 },
      { cell: 35, value: 2 },
    ],
    evidence: [
      { kind: 'clue', cell: 8, value: 3 },
      { kind: 'clue', cell: 35, value: 2 },
      { kind: 'snake' },
    ],
    target: { cell: 0, value: 0 },
  },
  find: (ctx, initial, target) =>
    require('./s5-12508-r3-next-support').find(
      ctx, initial, target, module.exports
    ),
  uses: [
    'source',
    'source',
    'sum',
    'count.connected-small-region-empty',
    'count-fill',
  ],
  maxSteps: 5,
  reject: {
    op: 'count.connected-small-region-empty',
    change: board => { board.snake = false; },
  },
};
