'use strict';

// Exact original proverInputs from frozen-replay-5fd42c8-cohort/inputs/M-5.jsonl
// for the two current-scan representative ids. No proof or extra evidence is
// embedded here; tests must call the production entry themselves.
module.exports = Object.freeze([
  Object.freeze({
    id: 'normal:M:5x5/[M][@c]5x5-10-11976@r0',
    frozenSource: 'M-5',
    frozenSourceLine: 1,
    frozenSourceLineSha256: '5947fa478adc7acb324ee5435b3c31c6dffc8cc6630b7575665cf4afb827c7d9',
    frozenInputSha256: '1f0a91c5528721f761e20a90503cc8ef1ef9c929d4950d971d2139162e6d4578',
    proverInput: Object.freeze({
      N: 5,
      rows: Object.freeze(['.....', '1....', '.....', '.....', '.....']),
      target: Object.freeze({ cell: 1, value: 0 }),
      evidence: Object.freeze([
        Object.freeze({ kind: 'clue', cell: 5, value: 1 }),
      ]),
      multi: true,
    }),
  }),
  Object.freeze({
    id: 'normal:M:5x5/[M][@c]5x5-10-11976@r5',
    frozenSource: 'M-5',
    frozenSourceLine: 6,
    frozenSourceLineSha256: 'a8cd7de2ce51ba70080b76c61f01ad0894db3fd9d34c4092ba011db4ffd1e81b',
    frozenInputSha256: '3a26d050f8aa2d65d3f9f08a41239ba464bfe363ff3ea1e21976d9fd9162f524',
    proverInput: Object.freeze({
      N: 5,
      rows: Object.freeze(['.4...', '1.F..', '.3...', '3.5..', '.....']),
      target: Object.freeze({ cell: 2, value: 1 }),
      evidence: Object.freeze([
        Object.freeze({ kind: 'clue', cell: 1, value: 4 }),
        Object.freeze({ kind: 'clue', cell: 5, value: 1 }),
      ]),
      multi: true,
    }),
  }),
]);
