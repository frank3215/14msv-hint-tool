'use strict';
// Synthetic promotion: two flags, authorized clue3, and the final blue/A
// difference is one rather than zero. No downloaded-level or IHS-rank claim.
module.exports = {
  id: 'b-parity-two-flags-clue3',
  board: {
    rows: ['F.3?F', '.....', '?....', '.....', '.....'],
    balance: true,
    clues: [{ cell: 2, value: 3 }],
    evidence: [{ kind: 'clue', cell: 2, value: 3 }, { kind: 'balance' }],
    target: { cell: 1, value: 1 },
  },
  expectedOps: require('./b-parity-support').OPS,
  uses: require('./b-parity-support').OPS,
  maxSteps: 8,
  find: (ctx, initial, target) =>
    require('./b-parity-support').find(ctx, initial, target, module.exports),
};
