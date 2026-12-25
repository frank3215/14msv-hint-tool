'use strict';
// Frozen C5 failure normal:C:5x5/[C]5x5-10-7374@r1. Clue 5 sees only the
// four-cell blue group, which therefore has exactly one mine. Target 0 has no
// relaxed neighbour outside that group, and one remaining group mine cannot
// also connect target 0 to all known mines, so target 0 is safe.
module.exports = {
  board: {
    rows: ['..F..', '14...', '.....', '....1', '.....'],
    conn: true,
    clues: [{ cell: 5, value: 1 }],
    target: { cell: 0, value: 0 },
    evidence: [
      { kind: 'clue', cell: 5, value: 1 },
      { kind: 'conn' },
    ],
    expectedCountTitle: '蓝区恰有一颗雷',
    expectedConnectorAnalysis: {
      near: [1],
      common: [1, 10, 11],
      connectors: [],
    },
    // Fixture validation only; discovery receives only the minimal evidence.
    fullMines: [1, 2, 7, 12, 13],
  },
  find: require('./c5-render-source-support').find,
  uses: ['source', 'bool.conn-single-connector-safe'],
  reject: {
    op: 'bool.conn-single-connector-safe',
    change(board) { board.conn = false; },
  },
};
