'use strict';

/*
 * Genuinely three-source promotion. The three crosses meet only at the target,
 * each has two exclusive unknown cells for a reading of one, and two outside
 * unknown cells bring the total to five. Any two sources plus the total still
 * allow the target to be either mine or empty; all three are required.
 */
module.exports = {
  id: 'promotion:X:9x9/x-source-union-tight-3x1',
  board: {
    N: 9,
    cross: true,
    reach: 2,
    total: 5,
    rows: [
      '????.????',
      '????.????',
      '????1????',
      '?????????',
      '..1?.?1..',
      '?????????',
      '?????????',
      '?????????',
      '???????..',
    ],
    clues: [
      { cell: 22, value: 1 },
      { cell: 38, value: 1 },
      { cell: 42, value: 1 },
    ],
    target: { cell: 40, value: 0 },
  },
  find: require('./x8-7470-r45-support').find,
  uses: [
    'x.count-source',
    'source-cover',
    'source',
    'partition-tight',
    'remainder',
    'bool.unique-intersection',
  ],
  maxSteps: 10,
  reject: {
    op: 'x.count-source',
    change(board) { board.rows[2] = '???.1????'; },
  },
};
