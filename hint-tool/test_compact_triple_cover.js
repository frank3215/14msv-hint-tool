'use strict';
const assert = require('node:assert/strict'), P = require('./prover');
const input = { N: 6, rows: ['......', '?4....', '1.....', '3.....', 'FF5...', '......'],
  evidence: [{ kind: 'clue', cell: 7, value: 4 }, { kind: 'triple' }], target: { cell: 19, value: 0 } };
function check(i) {
  const r = P.proveHint(i, { alternatives: true, preferences: { avoidRefutation: true, avoidCases: true, avoidAttention: true } });
  assert(r.ok, r.error); const p = r.proof; assert(P.verifyProof(p).ok);
  assert.equal(r.method, '三连覆盖'); assert.equal(p.mode, 'direct');
  assert.deepEqual(P.proofComplexity(p), { steps: 2, branches: 0 });
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-group-exclusion');
  assert(p.root.steps.some(s => s.presentation?.hidden));
  const html = P.renderProofHtml(p);
  assert.equal((html.match(/class="pstep pcount-remainder"/g) || []).length, 1);
  assert.equal((html.match(/class="pstep ptriple-cover"/g) || []).length, 1);
  assert(!/class="pstep pformula"|反证假设/.test(html));
  assert.match(html, /结论 1/); assert.match(html, /蓝色无三连/); assert.match(html, /紫色无三连/);
  return p;
}
const proof = check(input);
for (const change of [
  p => { p.root.steps.at(-1).rule.links.pop(); },
  p => { p.root.steps.at(-2).bound.value = 2; },
  p => { p.root.steps[0].bound.value = 1; },
]) { const p = JSON.parse(JSON.stringify(proof)); change(p); assert(!P.verifyProof(p).ok); }
let rotated = input;
for (let k = 0; k < 4; k++) {
  check(rotated);
  const move = c => c % 6 * 6 + 5 - Math.floor(c / 6), chars = Array(36);
  rotated.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  rotated = { ...rotated, rows: Array.from({ length: 6 }, (_, r) => chars.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotated.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(rotated.target.cell), value: 0 } };
}
for (const [N, dr, dc] of [[7, 0, 1], [8, 1, 2]]) {
  const move = c => (Math.floor(c / 6) + dr) * N + c % 6 + dc, chars = Array(N * N).fill('?');
  input.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  check({ N, rows: Array.from({ length: N }, (_, r) => chars.slice(r * N, r * N + N).join('')),
    evidence: input.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(19), value: 0 } });
}
console.log('PASS: compact prerequisite + triple cover, 2 cards, default method, rotations/translations, forged rejection');
