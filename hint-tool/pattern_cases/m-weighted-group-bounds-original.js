'use strict';

const Support = require('./m-weighted-group-bounds-support.js');

module.exports = {
  board: structuredClone(Support.ORIGINAL_BOARD),
  find: () => Support.findDefault(Support.ORIGINAL_BOARD),
  uses: ['weighted.group-bounds', 'count-fill'],
  maxSteps: 3,
  reject: {
    op: 'weighted.group-bounds',
    change(board) {
      board.rows[1] = '2.444';
      board.clues.find(clue => clue.cell === 9).value = 4;
    },
  },
};
