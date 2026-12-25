'use strict';

const assert = require('node:assert/strict');
const Prover = require('../prover');

const source = {
  frozen: 'supplemental-5439f06/S-5/hints.jsonl',
  line: 6,
  id: 'normal:S:5x5/[S]5x5-10-12508@r5',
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
    rows: ['??1..', '..1..', '11...', '.....', '.....'],
    clues: [{ cell: 10, value: 1 }],
    snake: true,
    target: { cell: 5, value: 0 },
  },
  find(ctx, _initial, target) {
    const result = Prover.proveHint(inputOf(ctx, target));
    assert(result.ok, '公共无 options 入口未找到 r5 证明：' + result.error);
    const checked = Prover.verifyProof(structuredClone(result.proof));
    assert(checked.ok, 'r5 公共重放失败：' + checked.errors.join('；'));
    return result.proof.root;
  },
  uses: ['source', 'bool.domino-partner-cover-safe'],
  maxSteps: 2,
  reject: {
    op: 'bool.domino-partner-cover-safe',
    change(board) { board.snake = false; },
  },
};
