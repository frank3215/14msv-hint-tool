'use strict';

// Original frozen row: normal:S:5x5/[S]5x5-10-12508@r3.
// The finder calls the public no-options Prover.proveHint, not a private recipe.
module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-12508@r3',
  board: {
    rows: ['..1..', '..1..', '11...', '.....', '.....'],
    snake: true,
    total: 10,
    clues: [],
    evidence: [
      { kind: 'snake' },
      { kind: 'total', value: 10 },
    ],
    target: { cell: 0, value: 0 },
  },
  find: (ctx, initial, target) =>
    require('./s5-12508-r3-next-support').find(
      ctx, initial, target, module.exports
    ),
  uses: [
    'source',
    'count.connected-small-region-empty',
    'count-fill',
  ],
  maxSteps: 3,
  reject: {
    op: 'count.connected-small-region-empty',
    change: board => { board.snake = false; },
  },
};
