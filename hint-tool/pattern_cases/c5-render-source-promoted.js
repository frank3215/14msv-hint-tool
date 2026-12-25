'use strict';
// Frozen C5 failure normal:C:5x5/[C]5x5-10-7234@r6. Clue 8 now leaves two
// mines among five unknown neighbours, so one further group mine could exist.
// Target 4's only group neighbour is 9, while the group cells touching the
// known-mine relaxed block are 12,13,14. No single cell can be both, so target
// 4 is safe. This also checks the two-set intersection branch and Wiki link.
module.exports = {
  board: {
    rows: ['F?0?.', '.412.', '.....', '.....', '..3..'],
    conn: true,
    clues: [{ cell: 8, value: 2 }],
    target: { cell: 4, value: 0 },
    evidence: [
      { kind: 'clue', cell: 8, value: 2 },
      { kind: 'conn' },
    ],
    expectedCountTitle: '蓝区恰有两颗雷',
    expectedConnectorAnalysis: {
      near: [9],
      common: [12, 13, 14],
      connectors: [],
    },
    // Fixture validation only; discovery receives only the minimal evidence.
    fullMines: [0, 5, 9, 10, 11, 14, 16, 17, 18],
  },
  find: require('./c5-render-source-support').find,
  uses: ['source', 'bool.conn-single-connector-safe'],
  reject: {
    op: 'bool.conn-single-connector-safe',
    change(board) { board.conn = false; },
  },
};
