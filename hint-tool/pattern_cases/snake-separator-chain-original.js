'use strict';

// Frozen first real S5 separator render error:
//   normal:S:5x5/[S]5x5-10-12508@r10
// The default no-options prover must find:
//   source -> count.conn-separator -> count-fill
const Support = require('./snake-separator-chain-support');

const INPUT_TEXT =
  '{"N":5,"rows":["??1..","??1.F","11?3.",".....","....."],"target":{"cell":14,"value":1},"evidence":[{"kind":"clue","cell":10,"value":1},{"kind":"snake"}],"snake":true}';
const INPUT = JSON.parse(INPUT_TEXT);
const HASHES = Object.freeze({
  input: '63a99d627ca81e62ae8356e182915919c40db35a94d4614fd5b07148fd8fefb5',
  evidence: '50fd8f7e437a918fa45b0c433995fc85df2a24f2a62c5626903557a5ae97a8c9',
});
Support.assertFrozen(INPUT_TEXT, INPUT, HASHES);

const EXPECTED = Object.freeze({
  ops: ['source', 'count.conn-separator', 'count-fill'],
  target: 14,
  sources: [
    { clue: 10, count: 1, knownFlags: 0, bound: 1, cells: [15, 16] },
  ],
  sides: [
    { kind: 'flag', cells: [9] },
    { kind: 'source', cells: [15, 16] },
  ],
  groups: [[15, 16]],
  singles: [9, 14],
  clues: [[10, 1]],
  badges: [[10, '①']],
  colors: [[15, 'blue'], [16, 'blue']],
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-12508@r10',
  board: {
    rows: INPUT.rows.slice(),
    clues: [{ cell: 10, value: 1 }],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
    snake: true,
  },
  find,
  uses: ['source', 'count.conn-separator', 'count-fill'],
  maxSteps: 3,
  reject: {
    op: 'count.conn-separator',
    change(board) {
      board.snake = false;
    },
  },
};
