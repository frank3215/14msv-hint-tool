'use strict';

module.exports = {
  id: 'c-gate-single:4x4-original',
  board: {
    rows: ['1.F?', '.?.?', '?F??', '????'],
    conn: true,
    clues: [{ cell: 0, value: 1 }],
    evidence: [
      { kind: 'clue', cell: 0, value: 1 },
      { kind: 'conn' },
    ],
    target: { cell: 6, value: 1 },
  },
  expectedShape: {
    quota: { cell: 0, value: 1 },
    core: [6],
    cap: 1,
    gates: 2,
    residualSizes: [1, 1],
    witnessKinds: ['known', 'known'],
  },
  cardTitles: ['每个窄口都至少有一颗雷', 'A是雷'],
  find: (ctx, initial, target) =>
    require('./conn-gate-single-support').find(
      ctx, initial, target, module.exports, 'c-gate-single-4x4'
    ),
  uses: ['conn-gate-quota'],
  maxSteps: 1,
  reject: {
    op: 'conn-gate-quota',
    change: board => { board.conn = false; },
  },
};
