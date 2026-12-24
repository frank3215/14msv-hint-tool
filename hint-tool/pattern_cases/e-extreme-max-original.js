'use strict';
module.exports = {
  board: {
    rows: ['5..', '...', '...'], e: true,
    clues: [{ cell: 0, value: 5 }], target: { cell: 2, value: 0 },
  },
  op: 'bool.eye-visible-fill-safe',
  expected: [1, 2, 3, 6],
  reject: board => { board.rows[0] = '4..'; board.clues[0].value = 4; },
  witness: true,
};
