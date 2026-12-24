'use strict';

const Support = require('./s-partner-cover-support');

const BOARD = {
  rows: [
    '.....',
    '.....',
    '.1...',
    '.....',
    '.....',
  ],
  snake: true,
  domino: false,
  clues: [{ cell: 11, value: 1 }],
  target: { cell: 10, value: 0 },
};

const EXPECTED = {
  ops: ['source', Support.OP],
  clueCells: [11],
  coverFacts: [
    { cells: [5, 6, 7, 10, 12, 15, 16, 17], side: 'exact', value: 1 },
  ],
  partners: [5, 15],
};

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: 'normal:S:5x5/[S]5x5-10-12508@r0：target=10 空，最小证据只有 clue 11=1 与 [S]',
  },
  board: BOARD,
  find: (ctx, initial, target) =>
    Support.find(BOARD, EXPECTED, ctx, initial, target),
  uses: ['source', Support.OP],
  maxSteps: 2,
  reject: {
    op: Support.OP,
    change: board => { board.snake = false; },
  },
};
