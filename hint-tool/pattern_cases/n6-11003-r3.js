'use strict';

const Support = require('./n-zero-pairs-support');

module.exports = {
  board: {
    rows: ['00...1', '00...1', '....11', '10....', '...1..', '..1...'],
    clues: [
      { cell: 1, value: 0 },
      { cell: 6, value: 0 },
      { cell: 7, value: 0 },
    ],
    cancellation: true,
    coloring: 'checker',
    target: { cell: 14, value: 0 },
  },
  uses: [
    'n.color-balance',
    'group-parity.combine',
    'group-parity.tight',
    'count-fill',
  ],
  maxSteps: 7,
  find(ctx, initial, target) {
    return Support.find(ctx, initial, target, {
      version: 2,
      steps: 7,
      ops: [
        'n.color-balance',
        'n.color-balance',
        'n.color-balance',
        'group-parity.combine',
        'group-parity.combine',
        'group-parity.tight',
        'count-fill',
      ],
    });
  },
};
