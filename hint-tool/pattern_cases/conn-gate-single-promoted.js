'use strict';

// Three gates around the same target, with three mines per quota computation
// reduced to two by the quota clue.  This is not a rotation: the gate count
// rises from two to three and the threshold cap = gates - 1 is exercised.
module.exports = {
  id: 'c-gate-single:5x5-three-gates',
  board: {
    rows: [
      '?????',
      '??.??',
      '?.4.?',
      '?F?F?',
      '??.??',
    ],
    conn: true,
    clues: [{ cell: 12, value: 4 }],
    evidence: [
      { kind: 'clue', cell: 12, value: 4 },
      { kind: 'conn' },
    ],
    target: { cell: 22, value: 1 },
  },
  expectedShape: {
    quota: { cell: 12, value: 4 },
    core: [22],
    cap: 2,
    gates: 3,
    residualSizes: [1, 1, 1],
    witnessKinds: ['known', 'known', 'known'],
  },
  cardTitles: ['每个窄口都至少有一颗雷', 'A是雷'],
  find: (ctx, initial, target) =>
    require('./conn-gate-single-support').find(
      ctx, initial, target, module.exports, 'c-gate-single-promoted'
    ),
  uses: ['conn-gate-quota'],
  maxSteps: 1,
  reject: {
    op: 'conn-gate-quota',
    change: board => { board.conn = false; },
  },
};
