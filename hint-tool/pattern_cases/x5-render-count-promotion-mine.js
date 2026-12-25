'use strict';

// Second true promotion: target is a mine, the conclusion is all mines,
// the clue reading is 2, two known-safe cross cells replace fixed flags,
// and the board/reach/group size all differ from the original error.
const Support = require('./x5-render-count-support');

const INPUT = {
  N: 6,
  rows: ['......', '..?...', '..2...', '..?...', '......', '......'],
  target: { cell: 15, value: 1 },
  evidence: [{ kind: 'clue', cell: 14, value: 2, cross: true, reach: 1 }],
  cross: true,
  reach: 1,
};
const ROWS = Object.freeze(INPUT.rows.slice());
const TARGET = Object.freeze({ ...INPUT.target });
const CLUES = Object.freeze([{ cell: 14, value: 2, cross: true, reach: 1 }]);
const EVIDENCE = Object.freeze([structuredClone(INPUT.evidence[0])]);
const EXPECTED = Object.freeze({
  clue: 14, count: 2, reach: 1,
  cells: [13, 15], flags: [], knownSafe: [8, 20], need: 2,
  target: 15, targetValue: 1,
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'x5-render-count-promotion-all-mines-count2',
  board: {
    rows: ROWS.slice(),
    clues: CLUES.map(item => ({ ...item })),
    evidence: EVIDENCE.map(item => ({ ...item })),
    target: { ...TARGET },
    cross: true,
    reach: 1,
  },
  find,
  uses: ['x.count-source', 'count-fill'],
  maxSteps: 2,
  reject: {
    op: 'x.count-source',
    change(board) {
      board.rows[1] = '......';
    },
  },
};
