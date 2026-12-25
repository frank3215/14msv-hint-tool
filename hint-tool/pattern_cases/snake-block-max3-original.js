'use strict';

// Exact original input. The standalone test establishes count prefixes only.
// Parent integration owns the real no-options r9 goal acceptance.
module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-12508@r9',
  input: {
    N: 5,
    rows: ['??1..', '??1..', '11?3.', '.....', '.....'],
    target: { cell: 9, value: 1 },
    evidence: [{ kind: 'snake' }, { kind: 'total', value: 10 }],
    snake: true,
    total: 10,
  },
  expectedTops: [3, 15, 16, 17, 18],
};
