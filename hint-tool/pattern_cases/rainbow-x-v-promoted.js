'use strict';

// Promotion of rainbow-x-v: 5x5, interior X clue (1,1), three shared unknown
// cells and target two cells away. Swapping the two rules changes the target
// to safe; changing either reading also flips the conclusion to safe.

const input = {
  N: 5,
  rows: ['?.2??', '?3..?', '?????', '?.???', '?????'],
  evidence: [
    {
      kind: 'clue', cell: 6, value: 3,
      rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'z' },
      source: { fixture: 'rainbow-x-v-promoted', role: 'X clue at interior cell', encoding: 'raw glyph z/Z -> cross reach 2' },
    },
    {
      kind: 'clue', cell: 2, value: 2,
      rule: { scope: 'clue', code: 'V', rawGlyph: 'O' },
      source: { fixture: 'rainbow-x-v-promoted', role: 'V clue at boundary', encoding: 'raw glyph o/O -> ordinary eight neighbours' },
    },
  ],
  target: { cell: 16, value: 1 },
};

module.exports = {
  name: 'rainbow-x-v-promoted',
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
          source: { fixture: 'rainbow-x-v-promoted', role: 'V clue after rule swap' },
        },
        {
          ...input.evidence[1],
          rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'z' },
          source: { fixture: 'rainbow-x-v-promoted', role: 'X clue after rule swap' },
        },
      ],
    },
    changeReadingX: {
      ...input,
      rows: ['?.2??', '?2..?', '?????', '?.???', '?????'],
      evidence: [
        { ...input.evidence[0], value: 2 },
        input.evidence[1],
      ],
    },
    changeReadingV: {
      ...input,
      rows: ['?.3??', '?3..?', '?????', '?.???', '?????'],
      evidence: [
        input.evidence[0],
        { ...input.evidence[1], value: 3 },
      ],
    },
  },
};
