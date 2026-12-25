'use strict';

// Exact frozen input for normal:S:5x5/[S]5x5-10-12508@r9.
module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-12508@r9',
  input: {
    N: 5,
    rows: ['??1..', '??1..', '11?3.', '.....', '.....'],
    target: { cell: 9, value: 1 },
    evidence: [{ kind: 'snake' }, { kind: 'total', value: 10 }],
    snake: true,
    total: 10,
  },
  board: {
    rows: ['??1..', '??1..', '11?3.', '.....', '.....'],
    snake: true,
    total: 10,
    clues: [],
    target: { cell: 9, value: 1 },
  },
  uses: [
    'count.source',
    'count.snake-block-max3',
    'count.sum',
    'count.remainder',
    'count.conn-separator',
    'count.fill',
  ],
  maxSteps: 10,
  find: (ctx, initial, target) =>
    require('./s5-12508-r9-composition-support.js').findOriginal(
      ctx, initial, target, module.exports),
};
