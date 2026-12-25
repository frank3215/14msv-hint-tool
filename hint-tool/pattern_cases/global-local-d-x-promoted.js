'use strict';

// Genuine promotion of global-local-d-x: 5x5, an interior known mine with two
// blocked orthogonal neighbours, a top-edge shared partner cell, an interior
// local X clue whose cross range contains only {2,7}, and target 7 (one of the
// two viable partners of the known mine). Both rules are indispensable.

const domino = { kind: 'domino' };
const xClue = {
  kind: 'clue',
  cell: 12,
  value: 1,
  rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'z' },
  source: { fixture: 'global-local-d-x-promoted', role: 'authorized interior local X clue' },
};
const input = {
  N: 5,
  rows: ['?..??', '?F.??', '??1??', '?????', '?????'],
  evidence: [domino, xClue],
  target: { cell: 7, value: 1 },
};

module.exports = {
  name: 'global-local-d-x-promoted',
  input,
  domino,
  xClue,
  reversedEvidence: { ...input, evidence: [xClue, domino] },
  mutations: {
    removeDomino: { ...input, evidence: [xClue] },
    removeX: { ...input, evidence: [domino] },
    oppositeTarget: { ...input, target: { cell: 7, value: 0 } },
    explicitTrueWithoutEvidence: { ...input, evidence: [xClue], domino: true },
    explicitFalseWithEvidence: { ...input, domino: false },
    dominoInClueRule: {
      ...input,
      evidence: [domino, { ...xClue, rule: { ...xClue.rule, domino: true } }],
    },
    globalSwitch: { ...input, cross: true },
    totalEvidence: { ...input, evidence: [domino, xClue, { kind: 'total', value: 2 }] },
    hiddenTruth: { ...input, truth: [[0, 0, 0, 0, 0]] },
    hiddenSolutionSummary: { ...input, solutionSummary: [[0, 0, 0, 0, 0]] },
    hiddenClueRows: { ...input, clueRows: [[12, 1]] },
    hiddenProofBoard: { ...input, proofBoard: ['?..??', '?F.??', '??1??', '?????', '?????'] },
  },
};
