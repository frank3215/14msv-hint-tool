'use strict';

const Support = require('./n-zero-pairs-support');

module.exports = {
  board: {
    rows: ['?0???', '?...0', '?.0.?', '0.?.?', '?????'],
    clues: [
      { cell: 1, value: 0 },
      { cell: 9, value: 0 },
      { cell: 15, value: 0 },
      { cell: 12, value: 0 },
    ],
    cancellation: true,
    coloring: 'checker',
    target: { cell: 18, value: 0 },
  },
  uses: ['n-network-cancel'],
  maxSteps: 1,
  find(ctx, initial, target) {
    return Support.find(ctx, initial, target, {
      version: 1,
      steps: 1,
      ops: ['n-network-cancel'],
    });
  },
};
