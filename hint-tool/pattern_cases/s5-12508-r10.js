'use strict';
const { original, boardOf, find } = require('./s5-12508-r10-support');

module.exports = {
  board: boardOf(original),
  find,
  uses: ['source', 'count.conn-separator', 'count-fill'],
  reject: {
    op: 'count.conn-separator',
    change: board => { board.snake = false; },
  },
};
