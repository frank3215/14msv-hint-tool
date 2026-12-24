'use strict';

// Exact r1 input supplied by the parent. Discovery calls the unmodified
// no-options public P.proveHint entry, followed by public replay.
module.exports = {
  id: 'normal:B:5x5/[B]5x5-10-7172@r1',
  board: {
    rows: ['F.22?', '.....', '2....', '.....', '.....'],
    balance: true,
    clues: [{ cell: 2, value: 2 }],
    evidence: [{ kind: 'clue', cell: 2, value: 2 }, { kind: 'balance' }],
    target: { cell: 1, value: 1 },
  },
  source: { label: '[B]5x5-10-7172', line: 70315 },
  fullMines: [0, 1, 7, 9, 11, 13, 15, 18, 22, 24],
  expectedOps: require('./b-parity-support').OPS,
  uses: require('./b-parity-support').OPS,
  maxSteps: 8,
  find: (ctx, initial, target) =>
    require('./b-parity-support').find(ctx, initial, target, module.exports),
};
