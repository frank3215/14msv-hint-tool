'use strict';

const Support = require('./m-weighted-group-bounds-support.js');

module.exports = {
  board: structuredClone(Support.K2_BOARD),
  find: () => Support.findDefault(Support.K2_BOARD),
  uses: ['weighted.group-bounds', 'count-fill'],
  maxSteps: 4,
  reject: {
    op: 'weighted.group-bounds',
    change(board) {
      board.rows[1] = '?1..???';
      board.clues.find(clue => clue.cell === 8).value = 1;
    },
  },
};
