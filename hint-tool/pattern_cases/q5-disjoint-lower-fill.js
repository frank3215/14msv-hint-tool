'use strict';
const assert = require('node:assert/strict');
const P = require('../prover');
const O = require('../proof_operators');
const S = require('../proof_state');

function find(ctx, st, target) {
  // Expected groups only check the returned dependency chain. They never
  // enter the production input or choose a combination for the finder.
  const input = {
    N: ctx.N, rows: ctx.rows, target,
    evidence: [{ kind: 'quad' }, { kind: 'total', value: ctx.total }],
  };
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct', '默认生产入口必须自己选择直证');
  assert.deepEqual(proof.clues, [], '不使用盘面数字的读数');
  assert.deepEqual(proof.facts, Array.from(st));
  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(e => !e.children.length));
  const used = require('../proof_certificate').directGoalSteps(checked.trace, target);
  const quadSources = used.filter(e => e.step.rule?.type === 'source' &&
    e.step.rule.from[0]?.kind === 'quad');
  assert.deepEqual(quadSources.map(e => e.step.bound.cells.join(',')).sort(),
    ctx.expectedGroups.map(cells => cells.join(',')).sort());
  const last = used.at(-1).step;
  assert.equal(last.rule.type, 'remainder');
  assert.deepEqual(last.bound, { cells: [target.cell], side: 'max', value: 0 });
  // The existing remainder reads all previously established counts, with
  // one reference for the whole and one for each disjoint lower group.
  assert.equal(last.rule.from.length, ctx.expectedGroups.length + 1);
  assert(last.rule.from.every(r => r.kind === 'bound' && r.scope === 'root'));
  assert(quadSources.every(e => last.rule.from.some(r => r.id === e.step.id)));

  // Removing Q leaves the preceding total source valid. The first source
  // which needs the square rule must fail at independent inspection.
  const firstQuad = quadSources.reduce((a, b) => a.index < b.index ? a : b);
  const withoutQuad = { ...ctx, quad: false };
  let state = S.createState(withoutQuad, st);
  for (const step of proof.root.steps.slice(0, firstQuad.index)) {
    const effect = O.inspectOperator(withoutQuad, state, step);
    assert(effect, '移除 Q 后，待测方块之前的步骤仍应成立');
    state = S.commitChecked(state, effect);
  }
  assert.equal(O.inspectOperator(withoutQuad, state, firstQuad.step), null,
    '没有 Q 时必须拒绝方块下界');
  assert.equal(P.verifyProof({ ...proof, quad: false }).ok, false);
  const wrongSide = structuredClone(firstQuad.step);
  wrongSide.rule.from[0].side = 'max';
  const validState = checked.trace.steps[firstQuad.index];
  let before = S.createState(ctx, st);
  for (const step of proof.root.steps.slice(0, validState.index)) {
    const effect = O.inspectOperator(ctx, before, step);
    assert(effect);
    before = S.commitChecked(before, effect);
  }
  assert.equal(O.inspectOperator(ctx, before, wrongSide), null,
    'Q 只能提供至少一雷，不能伪装成上界');
  console.log('PASS Q 前提移除后拒绝 source；默认入口与公开重放通过');
  return proof.root;
}

module.exports = {
  board: {
    rows: ['...F2', '??F..', 'F3F42', '??4F3', '1F3FF'],
    quad: true, total: 10, clues: [],
    target: { cell: 2, value: 0 },
    expectedGroups: [[0, 1], [8, 9]],
  },
  find,
  uses: ['source', 'remainder'],
};
