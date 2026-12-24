'use strict';

const { find } = require('./b5-7172-r3-support');

module.exports = {
  id: 'normal:B:5x5/[B]5x5-10-7172@r3',
  source: {
    file: '/home/cgf/文档/GitHub/14msv-proof-scan-data/b-scan-e57ed28/B-5/hints.jsonl',
    rank: 1,
    fallback: false,
  },
  board: {
    rows: ['FF22?', '?....', '2....', '.....', '.....'],
    clues: [
      { cell: 2, value: 2 },
      { cell: 3, value: 2 },
    ],
    evidence: [
      { kind: 'clue', cell: 2, value: 2 },
      { kind: 'clue', cell: 3, value: 2 },
    ],
    target: { cell: 6, value: 0 },
  },
  find,
  uses: ['clue-overlap-unit'],
  maxSteps: 1,
  cardTitles: ['A是空'],
  expect: {
    source: 3,
    sourceValue: 2,
    clue: 2,
    clueValue: 2,
    sourceKnown: [],
    targetKnown: [1],
    sourceExclusive: [9],
    shared: [7, 8],
    exclusive: [6],
    sourceRemaining: 2,
    targetRemaining: 1,
    need: 1,
    cardTitle: 'A是空',
  },
  reject: {
    op: 'clue-overlap-unit',
    change(board) {
      board.rows[0] = 'F.22?';
    },
  },
};
