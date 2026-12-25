'use strict';

// Minimal joint fixture for per-clue V/X local ordinary-count sources.
// The local X clue reads cross arms reach 2 and the local V clue reads its
// eight neighbours. Each alone leaves target (2,1) undecided; together their
// exact unknown-cell counts share {3,5} and force target (2,1) to be a mine.

const input = {
  N: 4,
  rows: ['?21.', '..??', '....', '....'],
  evidence: [
    {
      kind: 'clue', cell: 1, value: 2,
      rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'z' },
      source: { fixture: 'rainbow-x-v', role: 'X clue', encoding: 'raw glyph z/Z -> cross reach 2' },
    },
    {
      kind: 'clue', cell: 2, value: 1,
      rule: { scope: 'clue', code: 'V', rawGlyph: 'o' },
      source: { fixture: 'rainbow-x-v', role: 'V clue', encoding: 'raw glyph o/O -> ordinary eight neighbours' },
    },
  ],
  target: { cell: 9, value: 1 },
};

module.exports = {
  name: 'rainbow-x-v',
  input,
  board: {
    N: input.N,
    rows: input.rows.slice(),
    clues: input.evidence.map(({ cell, value, rule, source }) => ({ cell, value, rule, source })),
    target: { ...input.target },
  },
  expectedRules: ['X', 'V'],
  expectedOps: ['local.clue-source', 'bool.unique-intersection'],
  mutations: {
    deleteFirst: { ...input, evidence: [input.evidence[1]] },
    deleteSecond: { ...input, evidence: [input.evidence[0]] },
    swapRules: {
      ...input,
      evidence: [
        {
          ...input.evidence[0],
          rule: { scope: 'clue', code: 'V', rawGlyph: 'o' },
          source: { fixture: 'rainbow-x-v', role: 'V clue after rule swap' },
        },
        {
          ...input.evidence[1],
          rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'z' },
          source: { fixture: 'rainbow-x-v', role: 'X clue after rule swap' },
        },
      ],
    },
    changeReadingPlus: {
      ...input,
      rows: ['?22.', '..??', '....', '....'],
      evidence: [
        input.evidence[0],
        { ...input.evidence[1], value: 2 },
      ],
    },
    changeReadingMinus: {
      ...input,
      rows: ['?11.', '..??', '....', '....'],
      evidence: [
        { ...input.evidence[0], value: 1 },
        input.evidence[1],
      ],
    },
    nonEvidenceDigit: {
      ...input,
      rows: ['521.', '..??', '....', '....'],
    },
  },
};
