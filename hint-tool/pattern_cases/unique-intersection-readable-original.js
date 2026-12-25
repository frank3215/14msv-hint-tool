'use strict';

// Frozen original T7 proof from:
//   normal:T:7x7/[T]7x7-20-10444@r42
// The no-options production search must return one bool.unique-intersection:
//   total(20) + clue 13(2) -> cell 4 is a mine.
const Support = require('./unique-intersection-readable-support');

const INPUT_TEXT =
  '{"N":7,"rows":["?F?F...","FF?F5?2","F443FF2","3F?F?5F","F2?FF?F","22334?2","?F2F?F1"],"target":{"cell":4,"value":1},"evidence":[{"kind":"clue","cell":13,"value":2},{"kind":"total","value":20}],"total":20}';
const INPUT = JSON.parse(INPUT_TEXT);
const HASHES = Object.freeze({
  input: 'd2ae8c8d0a599eeb698a7a2044a348f6de58daef263004cdaf41debf62e71b9f',
  evidence: '35d63fe527d7e3e54ce3a9eb653c5f17bc9ce402dd8054fa414975a4f5eaa177',
});
Support.assertFrozen(INPUT_TEXT, INPUT, HASHES);

const EXPECTED = Object.freeze({
  id: 'normal:T:7x7/[T]7x7-20-10444@r42',
  val: 0,
  facts: [
    { cells: [4, 5, 6], side: 'exact', value: 2 },
    { cells: [5, 6], side: 'exact', value: 1 },
  ],
  common: [5, 6],
  conclusions: [
    { cell: 4, val: 1 },
  ],
  clues: [{ cell: 13, value: 2 }],
  total: 20,
  groups: [[4, 5, 6], [5, 6]],
  colors: [[5, 'blue'], [6, 'blue']],
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'normal:T:7x7/[T]7x7-20-10444@r42',
  board: {
    rows: INPUT.rows.slice(),
    clues: [{ cell: 13, value: 2 }],
    target: { ...INPUT.target },
    evidence: structuredClone(INPUT.evidence),
    total: INPUT.total,
  },
  find,
  uses: ['bool.unique-intersection'],
  maxSteps: 1,
  reject: {
    op: 'bool.unique-intersection',
    change(board) {
      board.total = 19;
    },
  },
};
