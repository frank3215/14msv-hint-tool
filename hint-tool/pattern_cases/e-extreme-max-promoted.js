'use strict';
module.exports = {
  board: {
    rows: ['5.F.', '....', '....', '....'], e: true,
    clues: [{ cell: 0, value: 5 }], target: { cell: 12, value: 0 },
  },
  op: 'bool.eye-visible-fill-safe',
  expected: [1, 4, 8, 12],
  // The flag actually cuts the right ray. Without it the maximum becomes 7,
  // and reading 5 admits a mine at the formerly forced-safe target.
  reject: board => { board.rows[0] = '5...'; },
  witness: true,
};
