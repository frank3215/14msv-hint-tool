'use strict';

module.exports = {
  id: 'normal:C:6x6/[C]6x6-14-12671@r6',
  source: {
    file: '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/7a9e5b480f766f7a.json',
    rank: 1,
    fallback: false,
  },
  board: {
    rows: ['.....1', '...3.1', '...111', '.443..', '......', '.....2'],
    conn: true,
    clues: [{ cell: 19, value: 4 }],
    evidence: [
      { kind: 'clue', cell: 19, value: 4 },
      { kind: 'conn' },
    ],
    target: { cell: 18, value: 1 },
  },
  partitionAudit: {
    clueValue: 4,
    componentSizes: [3, 3],
    sideSizes: [3, 3],
  },
  find: require('./c6-12671-r6-support').find,
  uses: ['source', 'remainder', 'count.conn-separator', 'count-fill'],
  maxSteps: 5,
  reject: {
    op: 'count.conn-separator',
    change: board => { board.conn = false; },
  },
};
