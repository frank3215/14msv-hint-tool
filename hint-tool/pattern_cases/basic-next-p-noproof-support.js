'use strict';

/*
 * Shared helpers for the basic-next P no-proof fixtures.
 *
 * The frozen proverInput is read-only: its path and SHA-256 are recorded here
 * for the dedicated test command. Positive discovery always calls the
 * production Prover.proveHint(input) without options, then replays the
 * certificate through the public verifier.
 */
const assert = require('node:assert/strict');
const Prover = require('../prover.js');
const Core = require('../proof_core.js');

const FROZEN_INPUT_PATH =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/' +
  'dsh-dispatch-first-wave-candidates-20261225-164233-2642984-current/inputs/' +
  'fw22-P-s8-noproof-bcd53f0f.proverInput.json';
const FROZEN_INPUT_SHA =
  '970cc3cc19204526132a63d67241dace206c91faba3c312ad4b2e40d81c51e0b';
const FROZEN_EVIDENCE_SHA =
  'c50259a406adfd7ac58c71982b5e991ad86567ecee24ef75d5c799f83c4c351a';
const FROZEN_ROWS_SHA =
  '887ace801618f167f749909d6b426813f58700461250202a468c15bde34c3bb1';

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows), '盘面 rows 无效');
  assert(Core.validTarget(board.target, N * N), '目标格无效');
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert.equal(facts[board.target.cell], -1, '目标必须仍未翻开');
  return {
    N, n: N * N, rows: board.rows.slice(), p: board.p === true,
    clues: structuredClone(board.clues), facts, adj: Core.buildAdj(N),
    target: { ...board.target }, version: 2,
  };
}

function publicInput(ctx) {
  assert.equal(ctx.p, true, '公开验收输入必须启用 [P]');
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...ctx.target },
    evidence: ctx.clues.map(clue => ({
      kind: 'clue', cell: clue.cell, value: clue.value, p: true,
    })),
    p: true,
  };
}

function find(ctx, initial, target) {
  assert.equal(ctx.p, true, '正例 finder 必须处于 [P] 模式');
  assert.deepEqual(Array.from(initial), Array.from(ctx.facts),
    '正例 finder 必须从盘面初始事实出发');
  const input = publicInput({ ...ctx, target: { ...target } });
  const result = Prover.proveHint(structuredClone(input));
  assert.equal(result.ok, true,
    '默认无 options Prover.proveHint 未找到证明：' + (result.error || ''));
  assert.equal(result.proof?.mode, 'direct', '默认入口应返回直接证明');
  return result.proof.root;
}

module.exports = {
  FROZEN_INPUT_PATH,
  FROZEN_INPUT_SHA,
  FROZEN_EVIDENCE_SHA,
  FROZEN_ROWS_SHA,
  context,
  publicInput,
  find,
};
