'use strict';

const assert = require('node:assert/strict');
const Prover = require('../prover');

const source = {
  kind: 'stronger-promotion',
  reason: '两条已推导至多一雷来源分别覆盖两个候选，单条来源只封住一侧',
};

function inputOf(ctx, target) {
  const evidence = ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value }));
  if (ctx.snake) evidence.push({ kind: 'snake' });
  const input = {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { cell: target.cell, value: target.value },
    evidence,
  };
  if (ctx.snake) input.snake = true;
  return input;
}

module.exports = {
  source,
  board: {
    rows: ['?????', '?1..?', '?...?', '?..1?', '?????'],
    clues: [
      { cell: 6, value: 1 },
      { cell: 18, value: 1 },
    ],
    snake: true,
    target: { cell: 12, value: 0 },
  },
  find(ctx, _initial, target) {
    const result = Prover.proveHint(inputOf(ctx, target));
    assert(result.ok, '公共无 options 入口未找到推广盘证明：' + result.error);
    const checked = Prover.verifyProof(structuredClone(result.proof));
    assert(checked.ok, '推广盘公共重放失败：' + checked.errors.join('；'));
    return result.proof.root;
  },
  uses: ['source', 'bool.domino-partner-cover-safe'],
  maxSteps: 3,
  reject: {
    op: 'bool.domino-partner-cover-safe',
    change(board) { board.snake = false; },
  },
};
