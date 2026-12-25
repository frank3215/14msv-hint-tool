'use strict';

// Frozen original total-count + [S] required-path example.
// The default no-options prover must find 13 steps rendered as 5 human cards.
const Support = require('./snake-required-path-support');

const INPUT_TEXT =
  '{"N":5,"rows":["??1FF","??1?F","11?3F","..??F","....."],"target":{"cell":15,"value":0},"evidence":[{"kind":"snake"},{"kind":"total","value":10}],"snake":true,"total":10}';
const INPUT = JSON.parse(INPUT_TEXT);
const HASHES = Object.freeze({
  input: 'd70eaca8c035cd04d6f7f851cf80b1d57ee599d2060bb02048dcfc112eb45538',
  evidence: '9fac4a08f5d0939f42a4c589fa28b11c6ab3a25ede22cd0f573d49dfda7e9872',
});
Support.assertFrozen(INPUT_TEXT, INPUT, HASHES);

const EXPECTED = Object.freeze({
  N: 5,
  flags: 5,
  total: 10,
  steps: 13,
  cards: 5,
  cardRecordIndices: [
    [0, 1, 2],
    [3, 4, 5],
    [6, 7, 8],
    [9, 10, 11],
    [12],
  ],
  source: {
    cells: [15, 16, 20, 21, 22, 23, 24],
    value: 5,
  },
  firstCutFlag: 14,
  cutCells: [24, 23, 22, 21],
  reductions: [
    { cells: [15, 16, 20, 21, 22, 23], side: 'exact', value: 4 },
    { cells: [15, 16, 20, 21, 22], side: 'exact', value: 3 },
    { cells: [15, 16, 20, 21], side: 'exact', value: 2 },
  ],
  coverClaim: 5,
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-12508@r17',
  board: {
    rows: INPUT.rows.slice(),
    clues: [],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
    snake: true,
    total: INPUT.total,
  },
  find,
  uses: ['source', 'reduce-known', 'count.conn-separator', 'count-fill',
    'bool.domino-partner-cover-safe'],
  reject: {
    op: 'count.conn-separator',
    change(board) {
      board.snake = false;
    },
  },
};
