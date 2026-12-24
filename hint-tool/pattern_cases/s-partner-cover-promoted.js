'use strict';

const Support = require('./s-partner-cover-support');

const BOARD = {
  rows: [
    '1....',
    '.....',
    '..3..',
    '.....',
    '.?2?.',
  ],
  snake: true,
  domino: false,
  clues: [
    { cell: 0, value: 1 },
    { cell: 12, value: 3 },
    { cell: 22, value: 2 },
  ],
  target: { cell: 6, value: 0 },
};

const EXPECTED = {
  ops: ['source', 'source', 'source', 'remainder', Support.OP],
  clueCells: [0, 12, 22],
  coverFacts: [
    { cells: [1, 5, 6], side: 'exact', value: 1 },
    { cells: [6, 7, 8, 11, 13], side: 'exact', value: 1 },
  ],
  remainder: {
    fact: { cells: [6, 7, 8, 11, 13], side: 'exact', value: 1 },
    from: [
      { cells: [6, 7, 8, 11, 13, 16, 17, 18], side: 'exact', value: 3 },
      { cells: [16, 17, 18], side: 'exact', value: 2 },
    ],
  },
  partners: [1, 5, 7, 11],
};

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: '5×5 S 推广盘：target=6 空，需要直接计数与两条线索相减得到的计数共同覆盖四个邻格',
  },
  board: BOARD,
  find: (ctx, initial, target) =>
    Support.find(BOARD, EXPECTED, ctx, initial, target),
  uses: ['source', 'remainder', Support.OP],
  maxSteps: 5,
  reject: {
    op: Support.OP,
    change: board => { board.snake = false; },
  },
};
