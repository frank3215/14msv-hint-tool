'use strict';

// True changed-condition promotion from existing test_unique_intersection.js:
// 9839 uses three independent sources (total + clue 7 + clue 9), and all three
// are needed to determine target cell 3 (and for the full six-cell conclusion).
// The same no-options production entry also finds and replays the certificate
// for each of cells 0..5.
const Support = require('./unique-intersection-readable-support');

const INPUT_TEXT =
  '{"N":5,"rows":[".....",".F4?1","?F?22","?22FF","F11?2"],"target":{"cell":3,"value":0},"evidence":[{"kind":"clue","cell":7,"value":4},{"kind":"clue","cell":9,"value":1},{"kind":"total","value":10}]}';
const INPUT = JSON.parse(INPUT_TEXT);
const HASHES = Object.freeze({
  input: 'a8bfc5ce37c7517e5fb6735fe329c38c712b21dbb357cf31d0f7fa60a755fae6',
  evidence: 'fa0cebe44806ecce07f549b08a0b5be719252da5106ef74e37f8deb5c6090c67',
});
Support.assertFrozen(INPUT_TEXT, INPUT, HASHES);

const EXPECTED = Object.freeze({
  id: 'promoted:9839-three-source-unique-intersection',
  val: 0,
  facts: [
    { cells: [0, 1, 2, 3, 4, 5], side: 'exact', value: 5 },
    { cells: [1, 2, 3], side: 'exact', value: 2 },
    { cells: [3, 4], side: 'exact', value: 1 },
  ],
  common: [3],
  conclusions: [
    { cell: 0, val: 1 },
    { cell: 1, val: 1 },
    { cell: 2, val: 1 },
    { cell: 3, val: 0 },
    { cell: 4, val: 1 },
    { cell: 5, val: 1 },
  ],
  clues: [{ cell: 7, value: 4 }, { cell: 9, value: 1 }],
  total: 10,
  groups: [[0, 1, 2, 3, 4, 5], [1, 2, 3], [3, 4]],
  colors: [[0, 'blue'], [5, 'blue'], [1, 'orange'], [2, 'orange']],
  sixTargets: true,
  threeSourceMinimality: true,
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'promoted-9839-three-source-unique-intersection',
  board: {
    rows: INPUT.rows.slice(),
    clues: [
      { cell: 7, value: 4 },
      { cell: 9, value: 1 },
    ],
    target: { ...INPUT.target },
    evidence: structuredClone(INPUT.evidence),
    total: 10,
  },
  find,
  uses: ['bool.unique-intersection'],
  maxSteps: 1,
  reject: {
    op: 'bool.unique-intersection',
    change(board) {
      board.total = 9;
    },
  },
};
