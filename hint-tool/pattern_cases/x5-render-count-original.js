'use strict';

// The first real X5 render error. find() calls the true default P.proveHint
// with the original frozen input and no optionsProver.
const Support = require('./x5-render-count-support');

const INPUT_TEXT =
  '{"N":5,"rows":[".?111","3F...","F.6..","3FF42","....."],"target":{"cell":20,"value":0},"evidence":[{"kind":"clue","cell":15,"value":3,"cross":true,"reach":2}],"cross":true,"reach":2}';
const INPUT = JSON.parse(INPUT_TEXT);
const ROWS = Object.freeze(INPUT.rows.slice());
const TARGET = Object.freeze({ ...INPUT.target });
const CLUES = Object.freeze([{ cell: 15, value: 3, cross: true, reach: 2 }]);
const EVIDENCE = Object.freeze([{ kind: 'clue', cell: 15, value: 3, cross: true, reach: 2 }]);
const EXPECTED = Object.freeze({
  clue: 15, count: 3, reach: 2,
  cells: [20], flags: [10, 16, 17], knownSafe: [5], need: 0,
  target: 20, targetValue: 0,
});

Support.assertOriginalHashes(
  INPUT_TEXT,
  JSON.stringify(INPUT.evidence)
);

function find() {
  const proof = Support.findAndCheck(INPUT, EXPECTED);
  const replay = require('../proof_certificate').verifyProof(structuredClone(proof));
  Support.checkStrictRejections(proof, replay.trace);
  return proof.root;
}

module.exports = {
  id: 'normal:X:5x5/[X]5x5-10-8955@r8',
  board: {
    rows: ROWS.slice(),
    clues: CLUES.map(item => ({ ...item })),
    evidence: EVIDENCE.map(item => ({ ...item })),
    target: { ...TARGET },
    cross: true,
    reach: 2,
  },
  find,
  uses: ['x.count-source', 'count-fill'],
  maxSteps: 2,
  reject: {
    op: 'x.count-source',
    change(board) {
      board.rows[2] = '..6..';
    },
  },
};
