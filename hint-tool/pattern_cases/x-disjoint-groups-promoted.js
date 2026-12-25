'use strict';
// Promotion: four disjoint [X] groups with different sizes (3, 2, 4, 3),
// readings (2, 3, 3, 4), and known-flag counts (1, 2, 0, 1). The fourth
// group has all three cells forced to mines; the target lies outside all four.
// The same default prover must emit one x-network step.
const Support = require('./x-disjoint-groups-support');

module.exports = {
  board: {
    N: 9,
    cross: true,
    reach: 2,
    total: 12,
    rows: [
      '2F.???FF3',
      '.???????.',
      '.???????.',
      '?????????',
      '????.????',
      '?????????',
      '.???????.',
      '.???????.',
      '3..???.F4',
    ],
    clues: [
      { cell: 0, value: 2 },
      { cell: 8, value: 3 },
      { cell: 72, value: 3 },
      { cell: 80, value: 4 },
    ],
    target: { cell: 40, value: 0 },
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
