'use strict';
// Original case: 10 flags leave four unknown mines. Clue 28 leaves two mines
// in its four unknown neighbours, so the remaining eight unknown cells G
// contain two mines. With G-unknown cells removed and paths temporarily allowed
// through all other unknown cells, the flags lie in two components. G-cells adjacent to
// both are 14 and 20, while target 24 is adjacent only to 18,19,25,30,31.
module.exports = {
  board: {
    rows: ['F22?F1', '4F?F31', 'FF.F31', '...3..', '..?F4.', '..F3F.'],
    conn: true,
    total: 14,
    clues: [{ cell: 28, value: 4 }],
    target: { cell: 24, value: 0 },
    evidence: [
      { kind: 'clue', cell: 28, value: 4 },
      { kind: 'conn' },
      { kind: 'total', value: 14 },
    ],
    expectedConnectorAnalysis: {
      near: [18, 19, 25, 30, 31],
      common: [14, 20],
      connectors: [],
    },
    // Fixture validation only; discovery receives only the minimal evidence.
    fullMines: [0, 4, 7, 9, 12, 13, 15, 18, 20, 23, 27, 29, 32, 34],
  },
  find: require('./c6-7160-r19-support').find,
  uses: ['source', 'count.remainder', 'bool.conn-single-connector-safe'],
  reject: {
    op: 'bool.conn-single-connector-safe',
    change(board) { board.conn = false; },
  },
  rejectEvidence: {
    op: 'count.remainder',
    change(board) {
      board.total = null;
      board.evidence = board.evidence.filter(entry => entry.kind !== 'total');
    },
  },
};
