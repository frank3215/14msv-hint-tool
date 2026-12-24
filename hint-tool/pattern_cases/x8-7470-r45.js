'use strict';

module.exports = {
  id: 'normal:X:8x8/[X]8x8-26-7470@r45',
  source: {
    file: '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/22e56322e6e1d6c5.json',
    rank: 1,
    fallback: false,
  },
  board: {
    N: 8,
    cross: true,
    reach: 2,
    total: 26,
    rows: [
      '1F?F.3..',
      '?F34FF..',
      '24F3F4?1',
      '23213F?.',
      'FFF44FF.',
      'FF4225FF',
      '?.FF343F',
      '1?23FF3?',
    ],
    clues: [
      { cell: 5, value: 3 },
      { cell: 23, value: 1 },
    ],
    target: { cell: 7, value: 0 },
  },
  find: require('./x8-7470-r45-support').find,
  uses: [
    'x.count-source',
    'source-cover',
    'source',
    'partition-tight',
    'remainder',
    'bool.unique-intersection',
  ],
  maxSteps: 8,
  reject: {
    op: 'x.count-source',
    change(board) { board.reach = 1; },
  },
};
