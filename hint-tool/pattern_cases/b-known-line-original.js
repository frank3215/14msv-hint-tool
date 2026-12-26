'use strict';

// Original IHS normal:B:5x5/[B]5x5-10-7758@r20.
// Only the board known facts and the minimal authorized evidence
// [{kind:'balance'}] are used; no clue digit reading and no total are added.
const Support = require('./b-known-line-support.js');

const board = {
  rows: ['??F3F', 'F3F??', '2?4FF', '?F4F3', 'F...?'],
  balance: true,
  clues: [],
  evidence: [{ kind: 'balance' }],
  target: { cell: 21, value: 1 },
};

const fixture = {
  id: 'normal:B:5x5/[B]5x5-10-7758@r20',
  artifactName: 'original',
  board,
  expectedOps: ['b.line-difference', 'n.difference-lower-bound', 'count-fill'],
  uses: ['b.line-difference', 'n.difference-lower-bound', 'count-fill'],
  cardTitles: ['A是雷'],
  textIncludes: ['A是雷', '最上面的', '从左往右第 2 个', '（绿线）', '（紫线）',
    '两线的共同格', '先一起撇开', '绿线已有 1 面旗', '紫线已有 2 面旗',
    '只剩A未定', '所以A是雷'],
  textExcludes: ['这多出的', '至少有 1 颗雷', '比另一组多几颗雷'],
  relation: {
    targetLine: { kind: 'column', index: 1 },
    otherLine: { kind: 'row', index: 0 },
    targetLineUnknowns: [21],
    otherLineUnknowns: [],
    sharedUnknowns: [],
    sourceClosed: true,
  },
  reject: {
    op: 'b.line-difference',
    change(changed) {
      // Remove one determined safe cell from the fully known source row 0.
      changed.rows[0] = '.?F3F';
    },
  },
  find(ctx, initial, target) {
    return Support.find(fixture, ctx, initial, target);
  },
};

module.exports = fixture;
