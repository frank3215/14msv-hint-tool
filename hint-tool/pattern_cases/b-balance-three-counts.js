'use strict';

// Constructed example: all three readings are necessary, even with B.
// It has no downloaded truth identity and is not claimed to be an IHS #1.
module.exports = {
  id: 'balance:three-necessary-counts:8x8',
  necessaryCounts: true,
  board: {
    rows: [
      '........', '........', '........', '.6.2.6..',
      '...?....', '........', '........', '........',
    ],
    balance: true,
    clues: [
      { cell: 25, value: 6 },
      { cell: 27, value: 2 },
      { cell: 29, value: 6 },
    ],
    evidence: [
      { kind: 'clue', cell: 25, value: 6 },
      { kind: 'clue', cell: 27, value: 2 },
      { kind: 'clue', cell: 29, value: 6 },
      { kind: 'balance' },
    ],
    target: { cell: 19, value: 0 },
  },
  // The default queue selects this existing atom instead of the sidecar's
  // seven-step candidate. Acceptance checks all three actual clue reads.
  expectedOps: ['bool.count-combination'],
  uses: ['bool.count-combination'],
  find: (ctx, initial, target) =>
    require('./b-balance-support').find(ctx, initial, target, module.exports, 'b-balance-three-counts'),
};
