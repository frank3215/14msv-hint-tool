'use strict';

// Minimal authorized global [D] + per-clue local X relay.
// The board has only three unknown cells {1,4,5}. The visible digit at 9 is
// the single authorized local X clue; no other clue value, total or hidden
// solution is part of the input.

const domino = { kind: 'domino' };
const xClue = {
  kind: 'clue',
  cell: 9,
  value: 1,
  rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'z' },
  source: { fixture: 'global-local-d-x', role: 'authorized local X clue' },
};
const input = {
  N: 4,
  rows: ['F.??', '..??', '?1??', '????'],
  evidence: [domino, xClue],
  target: { cell: 1, value: 1 },
};

module.exports = {
  name: 'global-local-d-x',
  input,
  domino,
  xClue,
  reversedEvidence: { ...input, evidence: [xClue, domino] },
  mutations: {
    removeDomino: { ...input, evidence: [xClue] },
    removeX: { ...input, evidence: [domino] },
    oppositeTarget: { ...input, target: { cell: 1, value: 0 } },
    explicitTrueWithoutEvidence: { ...input, evidence: [xClue], domino: true },
    explicitFalseWithEvidence: { ...input, domino: false },
    dominoInClueRule: {
      ...input,
      evidence: [domino, { ...xClue, rule: { ...xClue.rule, domino: true } }],
    },
    dominoInClueItem: {
      ...input,
      evidence: [domino, { ...xClue, domino: true }],
    },
    globalSwitch: { ...input, multi: true },
    totalEvidence: { ...input, evidence: [domino, xClue, { kind: 'total', value: 2 }] },
    hiddenTruth: { ...input, truth: [[0, 1, 0, 0]] },
    hiddenSolution: { ...input, solution: [[0, 1, 0, 0]] },
    hiddenSolutionSummary: { ...input, solutionSummary: [[0, 1, 0, 0]] },
    hiddenClueRows: { ...input, clueRows: [[9, 1]] },
    hiddenProofBoard: { ...input, proofBoard: ['F.??', '..??', '?1??', '????'] },
  },
};
