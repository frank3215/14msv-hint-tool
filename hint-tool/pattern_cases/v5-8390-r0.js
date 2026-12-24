'use strict';
const Count = require('../count_bounds_core.js');

module.exports = {
  source: { rank: 1, fallback: false },
  board: {
    rows: [
      '?..?.',
      '.....',
      '3?...',
      '.....',
      '1....',
    ],
    clues: [
      { cell: 10, value: 3 },
      { cell: 20, value: 1 },
    ],
    target: { cell: 5, value: 1 },
  },
  find: (ctx, st, target) => Count.prove(ctx, st, target),
  uses: ['remainder'],
};
