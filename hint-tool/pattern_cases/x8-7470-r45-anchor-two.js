'use strict';

/*
 * Multi-mine anchor promotion. The anchor reading is two, so
 * bool.unique-intersection does not apply; the existing remainder chain must
 * still empty the overlap through a zero upper bound and count.fill.
 */
module.exports = {
  id: 'promotion:X:5x5/x-source-union-tight-anchor-two',
  board: {
    N: 5,
    cross: true,
    reach: 1,
    total: 4,
    rows: [
      '?????',
      '??.??',
      '?.2.?',
      '??.??',
      '?.2.?',
    ],
    clues: [
      { cell: 12, value: 2 },
      { cell: 22, value: 2 },
    ],
    target: { cell: 17, value: 0 },
  },
  find: require('./x8-7470-r45-support').find,
  uses: [
    'x.count-source',
    'source',
    'remainder',
    'count.fill',
  ],
  maxSteps: 6,
  reject: {
    op: 'source',
    change(board) { board.total -= 1; },
  },
};
