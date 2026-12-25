'use strict';

// True changed-condition promotion: a different board size, flag count, total,
// exact source group, and two cuts instead of four. The same default
// no-options prover finds 7 steps rendered as 3 human cards.
const Support = require('./snake-required-path-support');

const INPUT_TEXT =
  '{"N":4,"rows":["FF??","?..?","??..","??.."],"target":{"cell":15,"value":0},"evidence":[{"kind":"snake"},{"kind":"total","value":5}],"snake":true,"total":5}';
const INPUT = JSON.parse(INPUT_TEXT);
const HASHES = Object.freeze({
  input: '43ef31b65e3c2904bc4560f3b6fbd6598046ec0e86d7723c35fb30aead4d105e',
  evidence: 'd738eb9c603d57287177a8a91e9cbde470b94b218c73f31530a67557e6568044',
});
Support.assertFrozen(INPUT_TEXT, INPUT, HASHES);

const EXPECTED = Object.freeze({
  N: 4,
  flags: 2,
  total: 5,
  steps: 7,
  cards: 3,
  cardRecordIndices: [
    [0, 1, 2],
    [3, 4, 5],
    [6],
  ],
  source: {
    cells: [5, 6, 10, 11, 14, 15],
    value: 3,
  },
  firstCutFlag: 0,
  cutCells: [5, 6],
  reductions: [
    { cells: [6, 10, 11, 14, 15], side: 'exact', value: 2 },
  ],
  coverClaim: 3,
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'promoted-total5-required-path-two-cuts',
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
