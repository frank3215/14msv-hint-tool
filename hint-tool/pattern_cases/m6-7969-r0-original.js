'use strict';

module.exports = {
  id: 'normal:M:6x6/[M][@c]6x6-14-7969@r0',
  source: {
    file: '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/3470ea86eeba9bb7.json',
    rank: 1,
    fallback: false,
    note: 'target=6 为空；最小证据只有线索 13=2、14=4 与 [M]，不含总雷数和其他数字读数',
  },
  board: {
    rows: ['......', '......', '.24...', '...5..', '......', '.....?'],
    multi: true,
    clues: [
      { cell: 13, value: 2 },
      { cell: 14, value: 4 },
    ],
    evidence: [
      { kind: 'clue', cell: 13, value: 2 },
      { kind: 'clue', cell: 14, value: 4 },
    ],
    target: { cell: 6, value: 0 },
  },
  find: require('./m6-7969-r0-support').find,
  uses: ['m.exclusive-parity', 'm.weighted-side-fill'],
  maxSteps: 2,
  // Keep both readings even so the first parity step still holds; changing
  // 4 to 6 breaks only the saturated side comparison.
  reject: {
    op: 'm.weighted-side-fill',
    change: board => {
      board.rows[2] = '.26...';
      board.clues[1].value = 6;
      board.evidence[1].value = 6;
    },
  },
};
