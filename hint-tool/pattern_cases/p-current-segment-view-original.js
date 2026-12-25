'use strict';

// Exact default P proverInput for normal:P:5x5/[P]5x5-10-7043@r15 from the
// current parent recheck. The minimal evidence remains the [P] clue 19=1 and
// the original hint total 10; no other number clue is added.
module.exports = {
  id: 'normal:P:5x5/[P]5x5-10-7043@r15',
  input: {
    N: 5,
    rows: ['F1?FF', '22??F', 'F11.2', 'F??.1', '2F.?.'],
    target: { cell: 13, value: 1 },
    evidence: [
      { kind: 'clue', cell: 19, value: 1, p: true },
      { kind: 'total', value: 10 },
    ],
    p: true,
    total: 10,
  },
  inputSha256: '3847fa20098a992eb55d26a69e78848c6055e8f8c3deb21b068a27fccf241b01',
  expectedOps: [
    'source',
    'remainder',
    'p.segment-groups-exact',
    'bool.p-empty-segment-safe',
    'count-fill',
  ],
  expectedTarget: { cell: 13, value: 1 },
};
