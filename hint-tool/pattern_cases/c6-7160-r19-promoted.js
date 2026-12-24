'use strict';
// Changed conditions: 5x5 instead of 6x6, three flags instead of ten and total
// seven instead of fourteen. In the relaxed graph the two known-mine blocks
// are touched separately by G-cells 6 and 7, so no single G-cell touches both;
// target 15 is isolated from the relaxed graph.
module.exports = {
  board: {
    rows: ['F???F', '?..F4', '???..', '..???', '..???'],
    conn: true,
    total: 7,
    clues: [{ cell: 9, value: 4 }],
    target: { cell: 15, value: 0 },
    evidence: [
      { kind: 'clue', cell: 9, value: 4 },
      { kind: 'conn' },
      { kind: 'total', value: 7 },
    ],
    expectedConnectorAnalysis: {
      near: [16, 20, 21],
      common: [],
      connectors: [],
    },
    // Fixture validation only; discovery receives only the minimal evidence.
    fullMines: [0, 4, 6, 7, 8, 13, 14],
  },
  find: require('./c6-7160-r19-support').find,
  uses: ['clue-unit', 'source', 'bool.conn-single-connector-safe'],
  reject: {
    op: 'bool.conn-single-connector-safe',
    change(board) { board.conn = false; },
  },
  rejectEvidence: {
    op: 'source',
    change(board) {
      board.total = null;
      board.evidence = board.evidence.filter(entry => entry.kind !== 'total');
    },
  },
};
