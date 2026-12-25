'use strict';

// True generality case for derived count input:
// - 3x3 instead of 5x5, reading 2 instead of 1, three ring segments with
//   lengths 1, 3, 1, two occupied segments (one flag, one derived count),
//   and a derived min-1 bound over a 2-cell subset of the 3-cell segment.
// - Minimal evidence is the [P] clue 4=2 and total 4. Removing either piece
//   makes the real default Prover.proveHint fail; the raw total source alone
//   spans two segments, so the remainder relation is essential to occupy the
//   target's segment.
module.exports = {
  id: 'p-current-segment-view-derived-promoted-3x3',
  input: {
    N: 3,
    rows: ['F?.', '?2.', '.?.'],
    target: { cell: 2, value: 1 },
    evidence: [
      { kind: 'clue', cell: 4, value: 2, p: true },
      { kind: 'total', value: 4 },
    ],
    p: true,
    total: 4,
  },
  inputSha256: '3aeb140f7326866bcdc20e5bfc6decd8bb8d15973187d76fe7ad6ab3836c3609',
  expectedOps: [
    'source',
    'remainder',
    'p.segment-groups-exact',
    'bool.p-empty-segment-safe',
    'count-fill',
  ],
  expectedTarget: { cell: 2, value: 1 },
};
