'use strict';
const assert = require('node:assert/strict'), P = require('./prover');
const input = { N: 7, rows: ['....3..', '.?3..5.', '..F4...', '..4F?..', '..313..', '..223..', '.......'],
  evidence: [{ kind: 'clue', cell: 4, value: 3 }, { kind: 'clue', cell: 12, value: 5 }, { kind: 'triple' }], target: { cell: 5, value: 1 } };
function check(i) {
  const r = P.proveHint(i, { alternatives: true, preferences: { avoidRefutation: true, avoidCases: false, avoidAttention: true } });
  assert(r.ok, r.error);
  const choice = [r, ...r.alternatives].find(a => a.method === '交集雷数分类'); assert(choice, 'manual classification should remain available');
  const p = choice.proof; assert(P.verifyProof(p).ok); assert.equal(p.mode, 'direct'); assert.equal(p.root.assume, null);
  assert.deepEqual(P.proofComplexity(p), { steps: 4, branches: 2 });
  assert.deepEqual(p.root.steps[0].rule.cases.map(c => c.count), [1, 2]);
  assert.deepEqual(p.selection.unmet, []);
  const html = P.renderProofHtml(p); assert.equal((html.match(/class="pstep poverlap-case"/g) || []).length, 2);
  assert(!/反证假设|class="pstep plemma/.test(html)); assert.match(P.renderProofText(p), /金区恰有 1 颗雷/);
  assert.match(P.renderProofText(p), /证明（分类讨论，直接证明）/);
  return p;
}
const proof = check(input);
for (const branch of proof.root.steps[0].rule.cases)
  assert(branch.steps.some(s => s.conclusions?.some(c => c.cell === input.target.cell && c.val === input.target.value)));
for (const mutate of [
  p => { p.root.steps[0].rule.cases.pop(); },
  p => { p.root.steps[0].rule.cases[0].count = 0; },
  p => { p.root.steps[0].rule.shared.pop(); },
  p => { p.root.steps[0].rule.cases[0].steps.find(s => s.conclusions)?.conclusions.pop(); },
  p => { p.root.steps[0].rule.cases[0].steps.at(-1).conclusions[0].val = 0; },
  p => { p.root.steps[0].rule.cases[1].steps.pop(); },
]) { const p = JSON.parse(JSON.stringify(proof)); mutate(p); assert(!P.verifyProof(p).ok); }
check({ ...input, evidence: [input.evidence[1], input.evidence[0], input.evidence[2]] });
let rotated = input;
for (let k = 0; k < 4; k++) {
  check(rotated);
  const move = c => c % 7 * 7 + 6 - Math.floor(c / 7), chars = Array(49);
  rotated.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  rotated = { ...rotated, rows: Array.from({ length: 7 }, (_, r) => chars.slice(r * 7, r * 7 + 7).join('')),
    evidence: rotated.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(rotated.target.cell), value: 1 } };
}
const N = 9, move = c => (Math.floor(c / 7) + 1) * N + c % 7 + 1, chars = Array(N * N).fill('?');
input.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
check({ N, rows: Array.from({ length: N }, (_, r) => chars.slice(r * N, r * N + N).join('')),
  evidence: input.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(5), value: 1 } });
const forced = P.proveHint(input, { alternatives: true, preferences: { forceRefutation: true } });
assert(forced.ok); assert(forced.alternatives.every(a => !a.proof.root.direct));
console.log('PASS: exhaustive overlap counts, independent branches, manual offer, rotations/translations, forged rejection and force-refutation compatibility');
