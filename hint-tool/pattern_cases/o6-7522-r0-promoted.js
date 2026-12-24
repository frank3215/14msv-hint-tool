'use strict';

module.exports = {
  id: 'o6-7522-r0-promoted',
  source: {
    note: '推广盘：两条线索各覆盖目标的一个未知正交邻；去掉任一条，生产入口都找不到目标为空',
  },
  board: {
    rows: [
      '.....',
      '.1?1.',
      '.....',
      '..?..',
      '.....',
    ],
    outside: true,
    clues: [
      { cell: 6, value: 1 },
      { cell: 8, value: 1 },
    ],
    target: { cell: 12, value: 0 },
  },
  find: require('./o6-7522-r0-support').find,
  uses: ['bool.outside-neighbor-cover'],
  maxSteps: 1,
  reject: {
    op: 'bool.outside-neighbor-cover',
    // The second clue now allows two mines in its group. The target can pair
    // with the right neighbour, so the second at-most-one premise is missing.
    change: board => {
      board.rows[1] = '.1?2.';
      board.clues[1].value = 2;
    },
  },
};
