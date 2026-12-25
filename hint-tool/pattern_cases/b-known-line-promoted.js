'use strict';

// Changed-condition promotion:
// - the two compared lines both contain unknown cells (other lines on the
//   board may still be fully known, but they are not the compared source);
//   the compared lines share unknown cell 10 that cancels, so the source
//   premise type changes from a closed line's known flags to shared-unknown
//   line cancellation;
// - the target line has two unknown cells {10, 12}, so the shared cell 10
//   must be cancelled before the single target cell 12 remains;
// - only [B] is authorized; no clue digit and no total are read.
const Support = require('./b-known-line-support.js');

const board = {
  rows: ['?F??F', '?..F?', '.?.??', '?.??F', 'F??.?'],
  balance: true,
  clues: [],
  evidence: [{ kind: 'balance' }],
  target: { cell: 12, value: 1 },
};

const fixture = {
  id: 'promotion:B:5x5/shared-unknown-line-cancel',
  artifactName: 'promoted',
  board,
  expectedOps: ['b.line-difference', 'group-parity.combine',
    'group-parity.tight', 'count.fill'],
  uses: ['b.line-difference', 'group-parity.combine',
    'group-parity.tight', 'count.fill'],
  cardTitles: ['A是雷'],
  textIncludes: ['A是雷', '从上往下第 3 个', '最左边的', '（绿线）', '（紫线）',
    '共同的未知格B', '先一起抵消', '绿线没有旗', '紫线已有 1 面旗',
    '只剩A未定', '所以A是雷'],
  relation: {
    targetLine: { kind: 'row', index: 2 },
    otherLine: { kind: 'column', index: 0 },
    targetLineUnknowns: [10, 12],
    otherLineUnknowns: [10],
    sharedUnknowns: [10],
    sourceClosed: false,
  },
  reject: {
    op: 'b.line-difference',
    change(changed) {
      // Remove the determined safe cell 11 from the target line, so the
      // shared-unknown cancellation no longer leaves target 12 alone.
      changed.rows[2] = '...??';
    },
  },
  find(ctx, initial, target) {
    return Support.find(fixture, ctx, initial, target);
  },
};

module.exports = fixture;
