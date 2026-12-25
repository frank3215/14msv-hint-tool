'use strict';

// Portable true promotion: clue 1 uses known flag 5 (weight 2) to derive
// {0,2} exact 1; clue 6 has the same known flag and consumes that derived
// count fact as a premise to derive {10} exact 0, then count-fill proves the
// target cell 10 empty. No proof is embedded; tests call Prover.proveHint.
module.exports = Object.freeze({
  id: 'portable:M5-derived-count-known-flag',
  description:
    'Clue 6 consumes clue 1 derived count {0,2}=1 and known flag 5 to empty target 10.',
  proverInput: Object.freeze({
    N: 5,
    rows: Object.freeze([
      '.3...',
      'F3?..',
      '.?...',
      '.....',
      '.....',
    ]),
    target: Object.freeze({ cell: 10, value: 0 }),
    evidence: Object.freeze([
      Object.freeze({ kind: 'clue', cell: 1, value: 3 }),
      Object.freeze({ kind: 'clue', cell: 6, value: 3 }),
    ]),
    multi: true,
  }),
});
