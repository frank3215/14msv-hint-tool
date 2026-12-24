'use strict';
const assert = require('node:assert/strict');
const Count = require('../count_bounds_core');
const P = require('../prover');
const Cert = require('../proof_certificate');

function replay(ctx, st, target, root) {
  const proof = {
    version: 1, mode: 'direct', N: ctx.N, rows: ctx.rows,
    facts: Array.from(st), clues: ctx.clues, triple: true, total: null,
    target, root,
  };
  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(e => !e.children.length));
  const used = Cert.directGoalSteps(checked.trace, target);
  assert(used.some(e => e.step.rule?.type === 'exact-group-cover'));
  return checked;
}

function findCover(ctx, st, target) {
  const root = Count.proveExactGroupCover(ctx, st, target);
  assert(root?.direct, '生产 exact-group-cover finder 未找到证书');
  const checked = replay(ctx, st, target, root);
  const rule = root.steps[0].rule;
  assert.equal(rule.type, 'exact-group-cover');
  assert.equal(root.assume, null);
  assert.equal(rule.premises.length, 1, '直接线索只需发布一次精确计数');
  assert.deepEqual(rule.premises[0].rule.from,
    [{ kind: 'clue', cell: ctx.clues[0].cell, side: 'exact' }]);
  assert(rule.groups.every(g => g.trace.length === 1 &&
    g.trace[0].ref.kind === 'triple' && g.trace[0].val === 0 &&
    g.trace[0].cells.includes(target.cell)), '各组的后续关系应为一次三连排空');
  assert(checked.trace.steps.every(e => !e.children.length));

  // The same finder also consumes a previously published exact count with
  // its complete certificate. No groups or routes are supplied by the fixture.
  const imported = Count.proveExactGroupCover(ctx, st, target, rule.premises);
  assert(imported, '生产 finder 未消费已证精确计数');
  replay(ctx, st, target, imported);
  assert.deepEqual(imported.steps[0].rule.premises, rule.premises);
  assert.equal(Count.proveExactGroupCover(ctx, st, target, [rule.premises[0].bound]), null,
    '只有裸计数、没有来源证书时不得生成证明');

  const tactic = Count.proveTripleGeometry(ctx, st, target);
  assert.equal(tactic?.steps[0].rule?.type, 'exact-group-cover',
    '已接入生产 tripleGeometry tactic');
  replay(ctx, st, target, tactic);

  // Record the current parent-owned selector, without asserting a default
  // choice before the writer/ranking hook has been updated.
  const selected = P.proveHint({
    N: ctx.N, rows: ctx.rows, target,
    evidence: [...ctx.clues.map(c => ({ kind: 'clue', ...c })), { kind: 'triple' }],
  });
  assert(selected.ok, selected.error);
  assert(P.verifyProof(selected.proof).ok);
  console.log('INFO default P · ' +
    selected.proof.root.steps.map(s => s.rule?.type || s.op).join(' → '));
  return root;
}

module.exports = {
  board: {
    rows: ['..21.', '..4.3', '3....', '.....', '.4...'],
    clues: [{ cell: 9, value: 3 }], triple: true,
    target: { cell: 12, value: 0 },
  },
  uses: ['exact-group-cover'],
  find(ctx, st, target) {
    const root = findCover(ctx, st, target);
    const groups = root.steps[0].rule.groups;
    assert.deepEqual(groups.map(g => g.cells), [[4, 8], [13, 14]]);
    assert.deepEqual(groups.map(g => g.trace[0].ref.cells),
      [[4, 8, 12], [12, 13, 14]]);
    return root;
  },
  findCover,
};
