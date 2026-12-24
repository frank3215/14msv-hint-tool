'use strict';

/*
 * Six-source pagination promotion. All six crosses share the target, the
 * union covers every unknown cell, and each source has an exclusive cell so
 * source-cover reaches the full sum. The view pages two sources per source
 * card and computes six actual cards (three source pages plus three closing
 * cards), never eight colors on one card.
 */
module.exports = {
  id: 'promotion:X:9x9/x-source-union-tight-many6',
  board: {
    N: 9,
    cross: true,
    reach: 2,
    total: 6,
    rows: [
      '????.????',
      '????.????',
      '??..1..??',
      '??.....??',
      '..11.11..',
      '??.....??',
      '??..1..??',
      '????.????',
      '????.????',
    ],
    clues: [
      { cell: 38, value: 1 },
      { cell: 39, value: 1 },
      { cell: 41, value: 1 },
      { cell: 42, value: 1 },
      { cell: 22, value: 1 },
      { cell: 58, value: 1 },
    ],
    target: { cell: 40, value: 0 },
  },
  find: require('./x8-7470-r45-support').find,
  uses: [
    'x.count-source',
    'source-cover',
    'source',
    'remainder',
    'bool.unique-intersection',
  ],
  maxSteps: 10,
  reject: {
    op: 'source',
    change(board) { board.total += 1; },
  },
};
