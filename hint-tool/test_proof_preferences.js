'use strict';
const assert = require('node:assert/strict'), P = require('./prover');
const local = { N: 6, rows: ['2F4F..', '3F...1', 'F4.4..', '......', '......', '2.....'],
  evidence: [{ kind: 'clue', cell: 11, value: 1 }, { kind: 'clue', cell: 15, value: 4 }, { kind: 'triple' }], target: { cell: 4, value: 0 } };
const refutation = { N: 5, rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
  evidence: [{ kind: 'quad' }, ...[[21, 2], [9, 4], [5, 3], [11, 6]].map(([cell, value]) => ({ kind: 'clue', cell, value }))], target: { cell: 1, value: 0 } };
const cases = { N: 8, rows: ['........', '3...3.FF', '....3.42', '....3.?0', '......?1', '......F2', '.....4F?', '........'],
  evidence: [{ kind: 'clue', cell: 12, value: 3 }, { kind: 'clue', cell: 28, value: 3 }, { kind: 'conn' }], target: { cell: 19, value: 0 } };
function check(input, preferences) {
  const r = P.proveHint(input, { alternatives: true, preferences }); assert(r.ok, r.error); assert(P.verifyProof(r.proof).ok);
  assert.deepEqual(r.proof.selection.preferences, preferences);
  for (const alternative of r.alternatives) {
    assert(P.verifyProof(alternative.proof).ok);
    assert(alternative.proof.selection.unmet.length <= r.proof.selection.unmet.length);
  }
  return r.proof;
}
for (let mask = 0; mask < 8; mask++) {
  const p = { avoidRefutation: Boolean(mask & 1), avoidCases: Boolean(mask & 2), avoidAttention: Boolean(mask & 4) };
  const proof = check(local, p); assert.deepEqual(proof.selection.unmet, []);
  if (!p.avoidRefutation) {
    assert(Number.isFinite(proof.stats.argumentCost));
    assert(proof.stats.argumentCost<=2,'枚举折叠卡数不能压过更便宜的正向论证');
  } else {
    assert.equal(proof.mode, 'direct');
    assert(['triple-local-relay','cell-count-cases','triple-deficit-cover'].includes(proof.root.steps.at(-1).rule.type));
    assert(Number.isFinite(proof.stats.argumentCost),'满足偏好的候选必须有真实论证费用');
  }
}
let p = check(refutation, { avoidRefutation: true, avoidCases: false, avoidAttention: false });
assert.equal(p.mode, 'direct'); assert.equal(P.proofComplexity(p).steps, 2);
p = check(refutation, { avoidRefutation: false, avoidCases: false, avoidAttention: false });
assert.equal(P.proofComplexity(p).steps, 2); assert.deepEqual(p.selection.unmet, []);
p = check(cases, { avoidRefutation: true, avoidCases: true, avoidAttention: false });
assert.equal(p.mode, 'direct'); assert.deepEqual(p.selection.unmet, ['avoidCases']);
p = check(cases, { avoidRefutation: true, avoidCases: false, avoidAttention: false });
assert.deepEqual(p.selection.unmet, []); assert.equal(P.proofComplexity(p).branches, 2);
console.log('PASS: 8 toggle combinations, independent refutation/case policies, transparent fallback, valid alternatives');
for (const input of [local, refutation]) {
  const r = P.proveHint(input, { alternatives: true, preferences: {
    forceRefutation: true, avoidRefutation: true, avoidCases: true, avoidAttention: true,
  } });
  assert(r.ok, r.error); assert(P.verifyProof(r.proof).ok);
  assert(!r.proof.root.direct);
  if(r.proof.version===2){assert.equal(r.proof.mode,'refutation');assert.deepEqual(r.proof.root.assumptions,[{kind:'cell',cell:input.target.cell,val:1-input.target.value}]);}
  else assert.deepEqual(r.proof.root.assume, { cell: input.target.cell, val: 1 - input.target.value });
  assert.equal(r.proof.selection.preferences.forceRefutation, true);
  assert.equal(r.proof.selection.preferences.avoidRefutation, false);
  assert(r.alternatives.every(a => !a.proof.root.direct && P.verifyProof(a.proof).ok));
}
console.log('PASS: force refutation is mandatory, overrides avoidance, all offered proofs are checked refutations');
