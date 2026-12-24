'use strict';
const assert = require('node:assert/strict');
const P = require('../prover');
const Cert = require('../proof_certificate');

function find(ctx, st, target) {
  // Fixture expectations only inspect the returned proof. The production
  // input contains the board, target and this hint's evidence.
  const input = {
    N: ctx.N, rows: ctx.rows, target,
    evidence: [...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      { kind: 'conn' }],
  };
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct', '默认生产入口应选中无分支直证');
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, ctx.clues, '只使用本提示的数字证据');
  assert.deepEqual(proof.facts, Array.from(st));
  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(e => !e.children.length));
  const used = Cert.directGoalSteps(checked.trace, target);
  const separator = used.find(e => e.step.op === 'count.conn-separator');
  assert(separator, '目标推导必须实际读取连通分隔组');
  const claim = separator.step.claims[0];
  assert.equal(claim.prop.body.side, 'min');
  assert.equal(claim.prop.body.value, 1);
  assert(!claim.prop.body.cells.includes(target.cell));
  const empty = used.find(e => e.step.rule?.type === 'remainder' &&
    e.step.bound.side === 'max' && e.step.bound.value === 0 &&
    e.step.bound.cells.includes(target.cell));
  assert(empty, '已有 remainder 应推出目标所在的剩余格组全空');
  assert(empty.step.rule.from.some(ref => ref.kind === 'prop' &&
    ref.scope === separator.scope && ref.id === claim.id));
  assert(empty.step.conclusions?.some(c => c.cell === target.cell && c.val === 0));

  if (ctx.requiredSourceClue !== undefined) {
    assert(!Array.from(st).includes(1), '推广盘面不能用旗替代未定雷组');
    const source = separator.premises.find(p => p.ref.kind === 'bound' &&
      checked.trace.steps.some(e => e.scope === p.ref.scope &&
        e.step.kind === 'bound' && e.step.id === p.ref.id &&
        e.step.rule.type === 'source' && e.step.rule.from.some(ref =>
          ref.kind === 'clue' && ref.cell === ctx.requiredSourceClue)));
    assert(source, '连通分隔步骤必须引用第二条线索产生的派生计数');
    assert(source.fact.value > 0 && source.fact.value < source.fact.cells.length);
    assert(source.fact.cells.every(c => st[c] === -1), '来源中的雷尚未定位');
  }
  console.log('PASS 默认直证与公共重放', used.map(e => e.step.op || e.step.rule.type).join(' → '));
  return proof.root;
}

module.exports = {
  board: {
    rows: ['..F..', '14...', '.....', '....1', '.....'],
    conn: true,
    clues: [{ cell: 5, value: 1 }],
    target: { cell: 0, value: 0 },
  },
  find,
  uses: ['source', 'count.conn-separator', 'remainder'],
};
