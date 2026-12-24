'use strict';

/*
 * Genuine outside=0 promotion. Both crosses cover every unknown cell, so the
 * total source is already the union exact count and there is no outside group,
 * empty capacity bound, or partition-tight step. Raising the total breaks the
 * tightness and must be rejected on the total source step.
 */
module.exports = {
  id: 'promotion:X:5x5/x-source-union-tight-outside-zero',
  board: {
    N: 5,
    cross: true,
    reach: 1,
    total: 2,
    rows: [
      '?????',
      '??.??',
      '?.1.?',
      '??.??',
      '?.1.?',
    ],
    clues: [
      { cell: 12, value: 1 },
      { cell: 22, value: 1 },
    ],
    target: { cell: 17, value: 0 },
  },
  find: require('./x8-7470-r45-support').find,
  uses: [
    'x.count-source',
    'source',
    'remainder',
    'bool.unique-intersection',
  ],
  maxSteps: 5,
  reject: {
    op: 'source',
    change(board) { board.total += 1; },
  },
};
