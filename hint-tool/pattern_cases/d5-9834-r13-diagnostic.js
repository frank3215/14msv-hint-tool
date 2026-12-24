'use strict';

/*
 * D5-9834 round-13 的研究边界探针。
 *
 * 这个文件不是可交给 check_pattern.js 的通过样例，只客观汇总当前共享
 * P.proveHint 的默认结果、网页出厂偏好结果，以及不延长预算的 atomicOnly
 * 探针。独立原子、独立 recipe、公共重放与拒绝测试见
 * d5-9834-r13-support.js / d5-9834-r13-rejections.js。默认入口是否已经接通
 * 以这里实测的 assumptions/traceSteps/ops 为准，不预设结论。
 */
const assert = require('node:assert/strict');
const P = require('../prover');

const input = Object.freeze({
  N: 5,
  rows: ['FF3.?', '23.F?', '02.4.', '??F..', '.....'],
  target: { cell: 23, value: 0 },
  evidence: [
    { kind: 'clue', cell: 13, value: 4 },
    { kind: 'domino' },
  ],
});

const factoryPreferences = Object.freeze({
  avoidRefutation: true,
  avoidArithmetic: true,
  avoidCases: true,
  avoidImplications: true,
  avoidAttention: true,
});

function summarize(result) {
  if (!result?.ok) return {
    ok: false, error: result?.error || null, direct: false, verified: false,
  };
  const checked = P.verifyProof(structuredClone(result.proof));
  const assumptions = checked.trace?.assumptions?.length || 0;
  const steps = checked.trace?.steps || [];
  return {
    ok: true,
    version: result.proof.version ?? null,
    mode: result.proof.mode || (assumptions ? 'refutation' : 'direct'),
    verified: checked.ok,
    verifyErrors: checked.errors || [],
    assumptions,
    traceSteps: steps.length,
    ops: steps.map(entry => entry.step.op || entry.step.rule?.type),
    clueCells: (result.proof.clues || []).map(clue => clue.cell),
    total: result.proof.total ?? null,
    direct: checked.ok && assumptions === 0,
  };
}

function run() {
  const normal = summarize(P.proveHint(input));
  assert.equal(normal.ok, true, '默认入口应能返回当前可用的证明');
  assert.equal(normal.verified, true, '默认入口返回的证明必须通过公共重放');
  assert.deepEqual(normal.clueCells, [13], '只能读取最小证据中的线索 13');
  assert.equal(normal.total, null, '不得借入总雷数');
  if (normal.direct)
    assert(normal.ops.includes('count.domino-partner-exclusion'),
      '默认直接证明应使用新的搭档排斥原子');

  const preferred = summarize(P.proveHint(input, {
    alternatives: true,
    preferences: factoryPreferences,
  }));
  assert.equal(preferred.ok, true, '网页出厂偏好应返回当前可用证明');
  assert.equal(preferred.verified, true, '网页出厂偏好结果必须通过公共重放');
  assert.deepEqual(preferred.clueCells, [13], '网页出厂偏好仍只能读取线索 13');
  assert.equal(preferred.total, null, '网页出厂偏好不得借入总雷数');

  // Diagnostic probe only: keep the default atomic budget instead of adding a
  // research extension. This does not change the production default entry.
  const atomic = summarize(P.proveHint(input, {
    atomicOnly: true,
    avoidRefutation: true,
  }));

  return {
    defaultDirect: normal.direct,
    normal,
    preferred,
    atomic,
  };
}

if (require.main === module) {
  console.log(JSON.stringify(run(), null, 2));
}

module.exports = { input, run };
