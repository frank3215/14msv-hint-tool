'use strict';
const { boardOf, find } = require('./s5-12508-r10-support');

module.exports = {
  board: boardOf({
    N: 5, rows: ['??1..', '??1..', '11?3.', '.....', '.....'],
    target: { cell: 14, value: 1 },
    evidence: [
      { kind: 'clue', cell: 2, value: 1 },
      { kind: 'clue', cell: 10, value: 1 },
      { kind: 'snake' },
    ],
    snake: true,
  }),
  find,
  uses: ['source', 'count.conn-separator', 'count-fill'],
  reject: {
    op: 'count.conn-separator',
    // Neither authorized source reads 13. Opening it adds a bypass past 14.
    change: board => { board.rows[2] = '11?..'; },
  },
};
