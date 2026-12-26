'use strict';
// Shared fixtures for the [T] + [R] non-direct gap representative.
// Both boards enter the real no-options P.proveHint entry and are replayed
// by the public verifier; no fixture supplies a proof recipe or geometry.
const assert = require('node:assert/strict');
const P = require('../prover');
const Core = require('../proof_core');
const Certificate = require('../proof_certificate');
const State = require('../proof_state');
const Operators = require('../proof_operators');

const ORIGINAL_BOARD = {
  rows: [
    '?1?FF?3F',
    'F2245F?F',
    'F21FF34?',
    '?33433FF',
    '3FF2F4?.',
    'FF3??FF?',
    '??3?..?.',
    '......?.',
  ],
  clues: [],
  triple: true,
  total: 26,
  evidence: [{ kind: 'triple' }, { kind: 'total', value: 26 }],
  target: { cell: 39, value: 1 },
};

// Different size, no flags, three all-unknown triple groups, remaining 7 vs
// capacity 6.  It is not a rotation of the original: the lower/upper bounds,
// group sizes and group count all change.
const PROMOTED_BOARD = {
  rows: [
    '...??.',
    '??????',
    '...???',
    '??????',
    '...???',
    '??????',
  ],
  clues: [],
  triple: true,
  total: 7,
  evidence: [{ kind: 'triple' }, { kind: 'total', value: 7 }],
  target: { cell: 5, value: 1 },
};

const clone = value => structuredClone(value);

function inputFrom(ctx, target) {
  const evidence = Array.isArray(ctx.evidence) ? clone(ctx.evidence) : [
    ...(ctx.triple === true ? [{ kind: 'triple' }] : []),
    ...(Number.isInteger(ctx.total) ? [{ kind: 'total', value: ctx.total }] : []),
  ];
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence,
    ...(ctx.triple === true ? { triple: true } : {}),
    ...(Number.isInteger(ctx.total) ? { total: ctx.total } : {}),
  };
}

function defaultProof(ctx, target) {
  const input = inputFrom(ctx, target);
  const before = JSON.stringify(input);
  const result = P.proveHint(clone(input));
  assert.equal(JSON.stringify(input), before, '默认入口不得修改输入');
  assert.equal(result.ok, true, '默认 P.proveHint 未出证：' + (result.error || ''));
  const proof = result.proof;
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert.equal(proof.root.steps.length, 1);
  assert.equal(proof.root.steps[0].kind, 'derive');
  assert.equal(proof.root.steps[0].rule.type, 'total-triple-capacity');
  assert.deepEqual(proof.root.steps[0].conclusions, [{ cell: target.cell, val: 1 }]);
  assert.deepEqual(proof.clues, []);
  assert.equal(proof.triple, true);
  assert.equal(proof.total, ctx.total);
  assert.deepEqual(proof.target, target);
  assert.deepEqual(proof.rows, ctx.rows);
  const checked = P.verifyProof(clone(proof));
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(checked.trace.steps.length, 1);
  assert.equal(checked.trace.steps[0].children?.length || 0, 0);
  assert.deepEqual(Certificate.directGoalSteps(checked.trace, target).map(entry => entry.index), [0]);
  return proof;
}

function contextFrom(board) {
  const N = board.rows.length;
  const facts = Array.from(Core.parseRows(N, board.rows, board.wall === true));
  const evidence = Array.isArray(board.evidence) ? board.evidence : [];
  const total = board.total !== undefined ? board.total
    : (evidence.find(item => item && item.kind === 'total') || {}).value;
  const triple = board.triple !== undefined ? board.triple
    : evidence.some(item => item && item.kind === 'triple');
  return {
    ...clone(board),
    N, n: N * N, rows: board.rows.slice(), facts, clues: board.clues || [],
    adj: Core.buildAdj(N), total, triple, version: 1,
    multi: board.multi === true, liar: board.liar === true, wall: board.wall === true,
    cancellation: false, cross: false, reach: 2,
  };
}

function assertOperatorRejects(board, step, change, label) {
  const changed = clone(board);
  change(changed);
  assert.notDeepEqual(changed, board, '拒例必须改变关键前提');
  const ctx = contextFrom(changed);
  const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 1 });
  assert(state, '拒例上下文无效：' + label);
  assert.equal(Operators.inspectOperator(ctx, state, step), null,
    '移除关键前提后仍接受 ' + label);
  console.log('关键前提移除后拒绝 ' + label);
}

function assertDefaultRejects(input, label) {
  const result = P.proveHint(clone(input));
  assert.equal(result.ok, false, '移除关键前提后默认入口仍出证：' + label);
  console.log('关键前提移除后拒绝 ' + label + '（默认入口）');
}

module.exports = {
  ORIGINAL_BOARD,
  PROMOTED_BOARD,
  clone,
  inputFrom,
  defaultProof,
  contextFrom,
  assertOperatorRejects,
  assertDefaultRejects,
};
