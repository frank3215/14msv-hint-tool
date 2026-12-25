'use strict';

// True changed-condition promotion:
// 6x6 instead of 5x5, reach 1 instead of 2, clue reading 1, a two-cell
// colour region instead of one letter, one fixed flag, and one known-safe
// cross cell. find() still uses the real default no-options P.proveHint.
const Support = require('./x5-render-count-support');

const INPUT = {
  N: 6,
  rows: ['......', '..F...', '..1...', '..?...', '......', '......'],
  target: { cell: 13, value: 0 },
  evidence: [{ kind: 'clue', cell: 14, value: 1, cross: true, reach: 1 }],
  cross: true,
  reach: 1,
};
const ROWS = Object.freeze(INPUT.rows.slice());
const TARGET = Object.freeze({ ...INPUT.target });
const CLUES = Object.freeze([{ cell: 14, value: 1, cross: true, reach: 1 }]);
const EVIDENCE = Object.freeze([structuredClone(INPUT.evidence[0])]);
const EXPECTED = Object.freeze({
  clue: 14, count: 1, reach: 1,
  cells: [13, 15], flags: [8], knownSafe: [20], need: 0,
  target: 13, targetValue: 0,
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'x5-render-count-promotion-safe-count1',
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
