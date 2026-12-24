'use strict';

const { find } = require('./b5-7172-r3-support');

module.exports = {
  id: 'promotion:V:6x6/clue-overlap-unit-need-2',
  board: {
    rows: [
      '??????',
      '?..?.?',
      '?F53F?',
      '?....?',
      '??????',
      '??????',
    ],
    clues: [
      { cell: 14, value: 5 },
      { cell: 15, value: 3 },
    ],
    evidence: [
      { kind: 'clue', cell: 14, value: 5 },
      { kind: 'clue', cell: 15, value: 3 },
    ],
    target: { cell: 10, value: 0 },
  },
  find,
  uses: ['clue-overlap-unit'],
  maxSteps: 1,
  cardTitles: ['蓝区全为空'],
  expect: {
    source: 14,
    sourceValue: 5,
    clue: 15,
    clueValue: 3,
    sourceKnown: [13],
    targetKnown: [16],
    sourceExclusive: [7, 19],
    shared: [8, 20, 21],
    exclusive: [10, 22],
    sourceRemaining: 4,
    targetRemaining: 2,
    need: 2,
    cardTitle: '蓝区全为空',
  },
  reject: {
    op: 'clue-overlap-unit',
    change(board) {
      board.rows[2] = '?F53.?';
    },
  },
};
