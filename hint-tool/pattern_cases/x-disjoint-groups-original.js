'use strict';
// Original 6x6 board: three disjoint [X] unknown groups, each needing one
// mine, plus the authorized total. The default prover must emit one x-network
// step, and removing one clue must make that step invalid.
const Support = require('./x-disjoint-groups-support');

module.exports = {
  board: {
    N: 6,
    cross: true,
    reach: 2,
    total: 6,
    rows: [
      '2F..F2',
      '.????.',
      '.?.??.',
      '.?????',
      '.?????',
      '2F.???',
    ],
    clues: [
      { cell: 0, value: 2 },
      { cell: 5, value: 2 },
      { cell: 30, value: 2 },
    ],
    target: { cell: 14, value: 0 },
  },
  find: Support.find,
  uses: ['x-network'],
  maxSteps: 1,
  reject: {
    op: 'x-network',
    change(board) {
      board.clues.pop();
    },
  },
};
