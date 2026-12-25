'use strict';

// Known-flag condition case (not a rotation): an initial known mine F at
// (0,3) lies in both clues' read regions. The same visible digits therefore
// leave different residual unknown-group counts: V display 1 minus 1 known
// mine = 0 on {5}; X display 2 minus 1 known mine = 1 on {5,9}. Together the
// two local sources force target (2,1) to be a mine; each alone does not.

const input = {
  N: 4,
  rows: ['?21F', '?.??', '?.??', '????'],
  evidence: [
    {
      kind: 'clue', cell: 1, value: 2,
      rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'z' },
      source: { fixture: 'rainbow-x-v-flag', role: 'X clue with known flag in region', encoding: 'raw glyph z/Z -> cross reach 2' },
    },
    {
      kind: 'clue', cell: 2, value: 1,
      rule: { scope: 'clue', code: 'V', rawGlyph: 'o' },
      source: { fixture: 'rainbow-x-v-flag', role: 'V clue with known flag in region', encoding: 'raw glyph o/O -> ordinary eight neighbours' },
    },
  ],
  target: { cell: 9, value: 1 },
};

module.exports = {
  name: 'rainbow-x-v-flag',
  input,
  board: {
    N: input.N,
    rows: input.rows.slice(),
    clues: input.evidence.map(({ cell, value, rule, source }) => ({ cell, value, rule, source })),
    target: { ...input.target },
  },
  expectedRules: ['X', 'V'],
  expectedOps: ['local.clue-source', 'bool.unique-intersection'],
  expectedSourceFacts: [
    { clue: 1, cells: [5, 9], value: 1, knownMines: [3] },
    { clue: 2, cells: [5], value: 0, knownMines: [3] },
  ],
  mutations: {
    deleteFirst: { ...input, evidence: [input.evidence[1]] },
    deleteSecond: { ...input, evidence: [input.evidence[0]] },
    changeReadingX: {
      ...input,
      rows: ['?11F', '?.??', '?.??', '????'],
      evidence: [
        { ...input.evidence[0], value: 1 },
        input.evidence[1],
      ],
    },
    removeFlag: {
      ...input,
      rows: ['?21?', '?.??', '?.??', '????'],
    },
  },
};
