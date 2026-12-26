'use strict';
const Simple = require('../proof_wall2_simple');

module.exports = {
  source: {
    id: 'normal:P:8x8/[P]8x8-26-10066@r20',
    input:
      '/home/cgf/文档/GitHub/14msv-proof-scan-data/' +
      'dsh-dispatch-first-wave-candidates-20261225-164233-2642984-current/inputs/' +
      'fw22-P-s8-noproof-bcd53f0f.proverInput.json',
    inputSha256:
      '970cc3cc19204526132a63d67241dace206c91faba3c312ad4b2e40d81c51e0b',
    evidenceSha256:
      'c50259a406adfd7ac58c71982b5e991ad86567ecee24ef75d5c799f83c4c351a',
    rowsSha256:
      '887ace801618f167f749909d6b426813f58700461250202a468c15bde34c3bb1',
    target: { cell: 7, value: 0 },
    evidence: [
      { kind: 'clue', cell: 6, value: 1, p: true },
      { kind: 'clue', cell: 22, value: 2, p: true },
    ],
  },
  board: {
    rows: [
      '.F2...1.',
      'F?2.....',
      '?3.F2?2F',
      'F?.?2022',
      '...F122F',
      '..2FF?F?',
      '2.22....',
      '....1..?',
    ],
    p: true,
    clues: [{ cell: 6, value: 1 }, { cell: 22, value: 2 }],
    target: { cell: 7, value: 0 },
  },
  op: Simple.SHARED_CHAIN_SAFE,
  expected: [{ cell: 7, val: 0 }, { cell: 15, val: 0 }],
  expectedArgs: {
    a: { cell: 6, value: 1 },
    b: { cell: 22, value: 2 },
    chain: [13, 14, 15],
    flag: 23,
  },
  uses: [Simple.SHARED_CHAIN_SAFE],
  maxSteps: 1,
  // Keep clue 6 at 1 and weaken clue 22 from 2 to 1. The tight b=a+1
  // relation disappears, so the same operator step must be rejected.
  reject: {
    op: Simple.SHARED_CHAIN_SAFE,
    change(board) {
      board.rows[2] = '?3.F2?1F';
      board.clues = board.clues.map(clue =>
        clue.cell === 22 ? { ...clue, value: 1 } : clue);
    },
  },
  find: (ctx, initial, target) =>
    require('./basic-next-p-noproof-support').find(ctx, initial, target),
};
