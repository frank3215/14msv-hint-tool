'use strict';

// True changed-group promotion for the strict unique-intersection finish:
// the same authorized clue and fixed flag now produce a four-cell exact-1
// source [2,3,4,9] (instead of r9's three-cell [2,3,4]).  The real default
// no-options prover finds source -> separator -> unique-intersection itself.
const Support = require('./snake-separator-chain-support');

const INPUT_TEXT =
  '{"N":5,"rows":[".F...","..31.","..?00","..4??","....."],"target":{"cell":2,"value":1},"evidence":[{"kind":"clue","cell":8,"value":1},{"kind":"snake"}],"snake":true}';
const INPUT = JSON.parse(INPUT_TEXT);
const HASHES = Object.freeze({
  input: 'f156cc0c7d9a78f65cce7b36b69d8628175c4f38f6441b960feb11a8d306d700',
  evidence: '389fcccea59f24365854fc02b7740a4e650486e2de64f5b2a3175954c2e44e83',
});
Support.assertFrozen(INPUT_TEXT, INPUT, HASHES);

const EXPECTED = Object.freeze({
  ops: ['source', 'count.conn-separator', 'bool.unique-intersection'],
  target: 2,
  sources: [
    { clue: 8, count: 1, knownFlags: 0, bound: 1, cells: [2, 3, 4, 9] },
  ],
  sides: [
    { kind: 'flag', cells: [1] },
    { kind: 'source', cells: [2, 3, 4, 9] },
  ],
  groups: [[3, 4, 9]],
  singles: [1, 2],
  clues: [[8, 1]],
  badges: [[8, '①']],
  colors: [[3, 'blue'], [4, 'blue'], [9, 'blue']],
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'snake-separator-chain-unique-promoted-four-cell-source',
  board: {
    rows: INPUT.rows.slice(),
    clues: [{ cell: 8, value: 1 }],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
    snake: true,
  },
  find,
  uses: ['source', 'count.conn-separator', 'bool.unique-intersection'],
  maxSteps: 3,
  reject: {
    op: 'count.conn-separator',
    change(board) {
      // Remove the fixed flag while keeping the same authorized source true.
      board.rows[0] = '.....';
    },
  },
};
