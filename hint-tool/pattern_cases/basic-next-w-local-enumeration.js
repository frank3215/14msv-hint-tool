'use strict';

// Representative [W] local small-enumeration fixture for the generic
// window-elimination presentation.  The original input is the frozen nb07
// W-5 hint (target cell 2).  The promoted board changes the board size, clue
// positions, safe cuts and window count while keeping the same local pattern:
// a one-segment clue is cut into arcs by known safe cells, its complete
// windows are checked against the other clue, and one window is rejected by a
// local run-length obstruction.  Both certificates are found by the default
// production Prover.proveHint and replayed by the public verifier; no
// certificate is hand-filled and the wall-unit mathematics is unchanged.

const P = require('../prover.js');

const ORIGINAL_INPUT = {
  N: 5,
  rows: ['....1', '..f..', '..2..', 'bbj..', '.....'],
  target: { cell: 2, value: 1 },
  evidence: [
    { kind: 'clue', cell: 7, value: 22 },
    { kind: 'clue', cell: 12, value: 2 },
  ],
  wall: true,
};

const PROMOTED_INPUT = {
  N: 6,
  rows: ['......', '.?....', '..2...', '..f...', '......', '......'],
  target: { cell: 26, value: 1 },
  evidence: [
    { kind: 'clue', cell: 14, value: 2 },
    { kind: 'clue', cell: 20, value: 22 },
  ],
  wall: true,
};

function prove(input) {
  const result = P.proveHint(structuredClone(input));
  if (!result.ok) throw new Error(result.error || '生产入口没有找到证明');
  const proof = result.proof;
  if (proof.root?.steps?.length !== 1 ||
      proof.root.steps[0].rule?.type !== 'wall-unit')
    throw new Error('生产入口没有给出单步 wall-unit 证书');
  return proof;
}

function boardOf(input) {
  return {
    rows: input.rows.slice(),
    wall: true,
    clues: input.evidence
      .filter(item => item.kind === 'clue')
      .map(item => ({ cell: item.cell, value: item.value })),
    target: { ...input.target },
  };
}

module.exports = {
  ORIGINAL_INPUT,
  PROMOTED_INPUT,
  prove,
  // check_pattern.js representative board and production finder.
  board: boardOf(ORIGINAL_INPUT),
  find(ctx, initial, target) {
    const input = {
      N: ctx.N,
      rows: ctx.rows.slice(),
      wall: true,
      target: { cell: target.cell, value: target.value },
      evidence: ctx.clues.map(clue => ({
        kind: 'clue', cell: clue.cell, value: clue.value,
      })),
    };
    return prove(input).root;
  },
  uses: ['wall-unit'],
  maxSteps: 1,
};
