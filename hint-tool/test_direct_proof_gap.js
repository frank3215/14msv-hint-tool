'use strict';
const assert = require('node:assert/strict'), P = require('./prover');

// Minimal evidence fixture: only clue(0)=2, clue(18)=5 and the triple rule.
// The visible digit at cell 5 must never be pulled into the evidence.
const board = {
  N: 8,
  rows: ['2....2..', '........', '..5.....', '........', '........', '........', '........', '........'],
  evidence: [
    { kind: 'clue', cell: 0, value: 2 },
    { kind: 'clue', cell: 18, value: 5 },
    { kind: 'triple' },
  ],
};
const prefs = {
  avoidRefutation: true, avoidArithmetic: true, avoidCases: true,
  avoidImplications: true, avoidAttention: true,
};
const targets = [{ cell: 3, value: 0 }, { cell: 11, value: 1 }, { cell: 25, value: 1 }];
const proofs = new Map();
function collectClues(steps, out = []) {
  for (const s of steps || []) {
    for (const r of [...(s.premises || []), ...(s.rule?.from || [])]) {
      if (r?.kind === 'clue') out.push(r);
      if (r?.kind === 'triple') assert.equal(r.cells.length, 3);
      if (r?.kind === 'bound' && r.id !== undefined) assert(Number.isInteger(r.id) && r.id > 0);
    }
    if (s.children?.length) collectClues(s.children, out);
    if (s.proof) collectClues(s.proof.steps, out);
  }
  return out;
}
for (const target of targets) {
  const r = P.proveHint({ ...board, target }, { alternatives: true, preferences: prefs });
  assert(r.ok, target.cell + ': ' + r.error);
  const p = r.proof, verified = P.verifyProof(p);
  assert(verified.ok, target.cell + ': ' + verified.errors?.join('；'));
  assert.equal(p.mode, 'direct');
  assert.notEqual(r.method, '局部雷位枚举');
  assert.deepEqual(p.selection?.unmet || [], ['avoidArithmetic']);
  // Evidence boundary: only the listed clues, never cell 5.
  assert.deepEqual(p.clues.map(c => [c.cell, c.value]).sort((a, b) => a[0] - b[0]), [[0, 2], [18, 5]]);
  const usedClues = collectClues(p.root?.steps || p.steps);
  assert(usedClues.every(c => c.cell === 0 || c.cell === 18));
  assert(usedClues.some(c => c.cell === 18), 'proof should use clue 18');
  const text = P.renderProofText(p), html = P.renderProofHtml(p);
  assert.doesNotMatch(text, /反设|分类讨论|情况\s*\d|枚举/);
  assert.doesNotMatch(html, /undefined|NaN/);
  assert.match(text, /由 \((?:1|2)\) − \(\d+\) 式：/);
  assert.match(text, /[≥≤]/);
  proofs.set(target.cell, p);
}

// Pointer/canonical rendering must point in the right direction.
assert.match(P.renderProofText(proofs.get(11)), /式：\s*C ≥ A/);
assert.doesNotMatch(P.renderProofText(proofs.get(11)), /式：\s*A ≥ C/);
assert.doesNotMatch(P.renderProofText(proofs.get(11)), /将\s*2\s*×\s*线索/); // combination card uses slot wording

// Rejection tests: tampered certificates must fail verification.
{
  const bad = structuredClone(proofs.get(11));
  const combo = bad.root.steps.at(-1);
  assert.equal(combo.op, 'bool.count-combination');
  combo.premises.pop();
  assert(!P.verifyProof(bad).ok);
}
{
  const bad = structuredClone(proofs.get(11));
  const cap = bad.root.steps.find(s => s.kind === 'bound' && s.bound.cells.includes(17) && s.bound.cells.includes(26));
  assert(cap);
  cap.bound.value = 0;
  assert(!P.verifyProof(bad).ok);
}
{
  const bad = structuredClone(proofs.get(11));
  bad.root.steps.at(-1).claims[0].prop.body.val = 0;
  assert(!P.verifyProof(bad).ok);
}
{
  const bad = structuredClone(proofs.get(11));
  bad.triple = false;
  assert(!P.verifyProof(bad).ok);
}
{
  const bad = structuredClone(proofs.get(11));
  bad.clues.find(c => c.cell === 18).value = 4;
  assert(!P.verifyProof(bad).ok);
}
{
  const bad = structuredClone(proofs.get(3));
  bad.root.steps.at(-1).premises.pop();
  assert(!P.verifyProof(bad).ok);
}

// Coordinate independence: rotated/reflected copies still find direct proofs.
function transform(input, t) {
  const N = input.N, map = c => {
    let r = Math.floor(c / N), k = c % N;
    if (t >= 4) k = N - 1 - k;
    for (let i = 0; i < t % 4; i++) [r, k] = [k, N - 1 - r];
    return r * N + k;
  };
  const cells = Array(N * N);
  [...input.rows.join('')].forEach((v, c) => cells[map(c)] = v);
  return {
    ...input,
    rows: Array.from({ length: N }, (_, r) => cells.slice(r * N, (r + 1) * N).join('')),
    evidence: input.evidence.map(e => e.kind === 'clue' ? { ...e, cell: map(e.cell) } : e),
    target: { ...input.target, cell: map(input.target.cell) },
  };
}
for (const target of [{ cell: 3, value: 0 }, { cell: 11, value: 1 }]) for (let t = 1; t < 4; t++) {
  const input = transform({ ...board, target }, t);
  const r = P.proveHint(input, { atomicOnly: true, ...prefs });
  assert(r.ok, target.cell + '/transform ' + t + ': ' + r.error);
  assert.equal(r.proof.mode, 'direct');
  assert(P.verifyProof(r.proof).ok);
}

console.log('PASS: 最小证据三项直接双计/抵消证明、证据边界、可读文案、伪证拒绝与坐标变换');
