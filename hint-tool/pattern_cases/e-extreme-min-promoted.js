'use strict';
module.exports = {
  board: {
    rows: ['.....', '..?..', '..3..', '..?..', '.....'], e: true,
    clues: [{ cell: 12, value: 3 }], target: { cell: 2, value: 1 },
  },
  op: 'bool.eye-visible-end-mine',
  expected: [2, 11, 13, 22],
  // Remove an actual visible safe prefix. The distant target is still unknown,
  // but the old reading is no longer the minimum and can allow it to be safe.
  reject: board => { board.rows[1] = '.....'; },
  witness: true,
};
