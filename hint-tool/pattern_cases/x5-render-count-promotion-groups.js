'use strict';

// True changed-condition promotion for three simultaneous multi-cell sets:
// 7x7 instead of 5x5, reach 3 instead of 2, two flags, four known-safe cells,
// and a four-cell blue goal region when the clue requires all four to be mines.
// find() still enters the real default no-options P.proveHint.
const Support = require('./x5-render-count-support');

const INPUT = {
  N: 7,
  rows: [
    '..?....',
    '..?....',
    'F?6?.F.',
    '.......',
    '.......',
    '.......',
    '.......',
  ],
  target: { cell: 18, value: 1 },
  evidence: [{ kind: 'clue', cell: 16, value: 6, cross: true, reach: 3 }],
  cross: true,
  reach: 3,
};
const ROWS = Object.freeze(INPUT.rows.slice());
const TARGET = Object.freeze({ ...INPUT.target });
const CLUES = Object.freeze([{ cell: 16, value: 6, cross: true, reach: 3 }]);
const EVIDENCE = Object.freeze([structuredClone(INPUT.evidence[0])]);
const EXPECTED = Object.freeze({
  clue: 16, count: 6, reach: 3,
  cells: [18, 23, 30, 37],
  flags: [14, 19],
  knownSafe: [2, 9, 15, 17],
  need: 4,
  target: 18, targetValue: 1,
});

function find() {
  return Support.findAndCheck(INPUT, EXPECTED).root;
}

module.exports = {
  id: 'x5-render-count-promotion-three-regions-reach3',
  board: {
    rows: ROWS.slice(),
    clues: CLUES.map(item => ({ ...item })),
    evidence: EVIDENCE.map(item => ({ ...item })),
    target: { ...TARGET },
    cross: true,
    reach: 3,
  },
  find,
  uses: ['x.count-source', 'count-fill'],
  maxSteps: 2,
  reject: {
    op: 'x.count-source',
    change(board) {
      board.rows[0] = '.......';
    },
  },
};
