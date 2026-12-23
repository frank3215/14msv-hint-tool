'use strict';
const assert = require('node:assert/strict'), P = require('./prover');
const input = { N: 7, rows: ['....3..', '.?3..5.', '..F4...', '..4F?..', '..313..', '..223..', '.......'],
  evidence: [{ kind: 'clue', cell: 4, value: 3 }, { kind: 'clue', cell: 12, value: 5 }, { kind: 'triple' }], target: { cell: 5, value: 1 } };
function check(i) {
  const r = P.proveHint(i, { alternatives: true, preferences: { forceRefutation: true, avoidCases: true, avoidAttention: true } });
  assert(r.ok, r.error); assert(P.verifyProof(r.proof).ok);
  assert(!r.proof.root.direct); assert(P.proofComplexity(r.proof).steps <= 3);
  assert.equal(P.proofComplexity(r.proof).branches, 0);
  assert(!r.proof.root.steps.some(s => s.kind === 'lemma'));
  assert(!/未知推导|未知矛盾/.test(P.renderProofText(r.proof))); assert(P.renderProofHtml(r.proof).length);
  for (const a of r.alternatives) assert(P.verifyProof(a.proof).ok);
  return r.proof;
}
const p = check(input);
assert.deepEqual(p.root.steps.flatMap(s => s.conclusions || []), [{ cell: 3, val: 1 }]);
assert.equal(p.root.conflict.type,'count-capacity-conflict');
assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});
const text = P.renderProofText(p);
assert(!/结论 \d+：\(4,2\)|结论 \d+：\(1,3\)/.test(text));
for (const change of [
  p => { p.root.steps[0].conclusions.pop(); },
  p => { p.root.steps[0].conclusions[0].val = 0; },
  p => { p.root.steps[0].conclusions[0].cell = 2; },
  p => { p.root.steps.splice(0, 1); },
]) { const q = JSON.parse(JSON.stringify(p)); change(q); assert(!P.verifyProof(q).ok); }
let rotated = input;
for (let turn = 0; turn < 4; turn++) {
  check(rotated);
  const move = c => c % 7 * 7 + 6 - Math.floor(c / 7), chars = Array(49);
  rotated.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  rotated = { ...rotated, rows: Array.from({ length: 7 }, (_, r) => chars.slice(r * 7, r * 7 + 7).join('')),
    evidence: rotated.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(rotated.target.cell), value: 1 } };
}
console.log('PASS: unused steps and batch facts removed, partial facts checked, rotations and critical-dependency rejection');
