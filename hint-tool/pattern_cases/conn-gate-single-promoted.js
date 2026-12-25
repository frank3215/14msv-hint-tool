'use strict';

// The promoted route board changes the key conditions rather than rotating
// the original: the detour has three blue cells instead of two, the quota
// clue already touches two flags, and its remaining mine count is two.
// The public search still returns a single conn-gate-quota certificate.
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
    route: {
      flags: 2,
      blueSize: 3,
      clueFlags: 2,
      cap: 2,
    },
  },
  cardTitles: ['连接雷路经过A，或走遍蓝区', 'A是雷'],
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
