'use strict';

module.exports = {
  id: 'normal:O:6x6/[O]6x6-14-7522@r0',
  source: {
    file: '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/569e8302b1a0b296.json',
    rank: 1,
    fallback: false,
    note: 'target=28 为空；最小证据只有线索 34=1 与 [O]，没有总雷数和其他数字读数',
  },
  board: {
    rows: [
      '......',
      '3.....',
      '......',
      '....?.',
      '?.3...',
      '....1.',
    ],
    outside: true,
    clues: [{ cell: 34, value: 1 }],
    target: { cell: 28, value: 0 },
  },
  find: require('./o6-7522-r0-support').find,
  uses: ['bool.outside-neighbor-cover'],
  maxSteps: 1,
  reject: {
    op: 'bool.outside-neighbor-cover',
    // Change the only authorized reading from 1 to 2. The remaining group now
    // can put a second mine beside the target, so the at-most-one premise is gone.
    change: board => {
      board.rows[5] = '....2.';
      board.clues[0].value = 2;
    },
  },
};
