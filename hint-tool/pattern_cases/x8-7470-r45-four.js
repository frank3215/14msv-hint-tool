'use strict';

/*
 * Four-source pagination promotion. Four crosses each read one, their union is
 * every unknown cell, and the total is four. Two source pages, one restated
 * page-bound summary, and three closing cards give six cards in total.
 */
module.exports = {
  id: 'promotion:X:9x9/x-source-union-tight-4x1',
  board: {
    N: 9,
    cross: true,
    reach: 2,
    total: 4,
    rows: [
      '?????????',
      '?????????',
      '??..?..??',
      '??..?..??',
      '..11.11..',
      '??..?..??',
      '??..?..??',
      '?????????',
      '?????????',
    ],
    clues: [
      { cell: 38, value: 1 },
      { cell: 39, value: 1 },
      { cell: 41, value: 1 },
      { cell: 42, value: 1 },
    ],
    target: { cell: 40, value: 0 },
  },
  find: require('./x8-7470-r45-support').find,
  uses: [
    'x.count-source',
    'source',
    'source-cover',
    'remainder',
    'bool.unique-intersection',
  ],
  maxSteps: 8,
  reject: {
    op: 'source',
    change(board) { board.total -= 1; },
  },
};
