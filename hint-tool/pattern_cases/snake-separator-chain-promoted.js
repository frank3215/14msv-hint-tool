'use strict';

// True changed-condition promotion for the same complete chain:
// no fixed flag, a second independently authorized clue, two exact count
// sources, and blue/orange regions in one final conclusion card.
const Support = require('./snake-separator-chain-support');

const INPUT_TEXT =
  '{"N":5,"rows":["??1..","??1..","11?3.",".....","....."],"target":{"cell":14,"value":1},"evidence":[{"kind":"clue","cell":2,"value":1},{"kind":"clue","cell":10,"value":1},{"kind":"snake"}],"snake":true}';
const INPUT = JSON.parse(INPUT_TEXT);
const HASHES = Object.freeze({
  input: 'd041b853a7e9c243e0b0a48a27cfb96765d13ccd1c616c31b897eee164ea4882',
  evidence: '023bb160c8b5a061915d33afb9c096299f5a4378286538d0b8ee066b38eb4bc3',
});
Support.assertFrozen(INPUT_TEXT, INPUT, HASHES);

const EXPECTED = Object.freeze({
  ops: ['source', 'source', 'count.conn-separator', 'count-fill'],
  target: 14,
  sources: [
    { clue: 10, count: 1, knownFlags: 0, bound: 1, cells: [15, 16] },
    { clue: 2, count: 1, knownFlags: 0, bound: 1, cells: [3, 8] },
  ],
  sides: [
    { kind: 'source', cells: [15, 16] },
    { kind: 'source', cells: [3, 8] },
  ],
  groups: [[15, 16], [3, 8]],
  singles: [14],
  clues: [[2, 1], [10, 1]],
  badges: [[2, '①'], [10, '②']],
  colors: [
    [15, 'blue'], [16, 'blue'],
    [3, 'orange'], [8, 'orange'],
  ],
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'snake-separator-chain-promoted-two-sources',
  board: {
    rows: INPUT.rows.slice(),
    clues: [
      { cell: 2, value: 1 },
      { cell: 10, value: 1 },
    ],
    evidence: structuredClone(INPUT.evidence),
    target: { ...INPUT.target },
    snake: true,
  },
  find,
  uses: ['source', 'count.conn-separator', 'count-fill'],
  maxSteps: 4,
  reject: {
    op: 'count.conn-separator',
    change(board) {
      // Open cell 13: both count sources stay true, but a four-neighbor
      // bypass from clue 2's side to [15,16] no longer crosses target 14.
      board.rows[2] = '11?..';
    },
  },
};
