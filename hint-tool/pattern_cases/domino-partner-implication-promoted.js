'use strict';

const original = require('./domino-partner-implication');

module.exports = {
  board: {
    rows: [
      '?????',
      '..?.?',
      '?4..?',
      '?...F',
      '?F??.',
    ],
    domino: true,
    clues: [{ cell: 11, value: 4 }],
    target: { cell: 8, value: 0 },
  },
  find: original.find,
  uses: [
    'bool.domino-partner-implication',
    'bool.anchored-cover',
    'bool.domino-shared-partner-safe',
  ],
  reject: {
    op: 'bool.domino-partner-implication',
    change: board => { board.rows[4] = '????.'; },
  },
};
