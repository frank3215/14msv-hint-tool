'use strict';

// Original frozen row: normal:S:5x5/[S]5x5-10-12508@r6.
// The finder calls the public no-options Prover.proveHint.  The evidence is
// only [S]; the board has no authorized total and no clue evidence.
module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-12508@r6',
  board: {
    rows: ['??1..', '?.1..', '11...', '.....', '.....'],
    snake: true,
    clues: [],
    evidence: [{ kind: 'snake' }],
    target: { cell: 6, value: 0 },
  },
  find: (ctx, initial, target) =>
    require('./s5-12508-r6-support').find(
      ctx, initial, target, module.exports
    ),
  uses: ['bool.domino-no-partner-safe'],
  maxSteps: 1,
  reject: {
    op: 'bool.domino-no-partner-safe',
    // Remove one known-safe orthogonal neighbour (cell 1): the target 6
    // then has an unknown partner and the step must reject.
    change: board => { board.rows[0] = '?.1..'; },
  },
};
