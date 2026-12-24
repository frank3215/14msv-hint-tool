'use strict';
module.exports = {
  board: {
    rows: ['...', '.1.', '...'], e: true,
    clues: [{ cell: 4, value: 1 }], target: { cell: 1, value: 1 },
  },
  op: 'bool.eye-visible-end-mine',
  expected: [1, 3, 5, 7],
  reject: board => { board.clues = []; },
};
if (require.main === module) require('./e-extreme-support').run();
