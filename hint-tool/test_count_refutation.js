'use strict';
const assert = require('node:assert/strict'), P = require('./prover');
const input = { N: 6, rows: ['2F4F..', '3F...1', 'F4.4..', '......', '......', '2.....'],
  evidence: [{ kind: 'clue', cell: 11, value: 1 }, { kind: 'clue', cell: 15, value: 4 }, { kind: 'triple' }], target: { cell: 4, value: 0 } };
const copy = p => JSON.parse(JSON.stringify(p));
function check(i) {
  const r = P.proveHint(i, { alternatives: true, preferences: { forceRefutation: true, avoidCases: true, avoidAttention: true } });
  assert(r.ok, r.error); const p = r.proof; assert(P.verifyProof(p).ok);
  assert.deepEqual(p.root.assume, { cell: i.target.cell, val: 1 });
  assert.deepEqual(P.proofComplexity(p), { steps: 3, branches: 0 });
  assert(!p.root.steps.some(s => s.kind === 'lemma'));
  assert.equal(p.root.conflict.type, 'count-capacity-conflict');
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-batch');
  const text = P.renderProofText(p), html = P.renderProofHtml(p);
  assert.match(text, /未定邻格至多有 \d+ 颗雷.*仍需 \d+ 颗雷/);
  assert(!/引理|未知|由结论 1/.test(text));
  assert(html.includes('pcount-remainder')); assert(html.includes('ptriple-batch')); assert(html.includes('pcount-conflict'));
  return p;
}
const proof = check(input);
assert(proof.root.steps.some(s => s.conclusions?.some(c => c.val === 1)));
assert(proof.root.steps.at(-1).conclusions.every(c => c.val === 0));
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.conflict.caps.pop(); },
  p => { p.root.conflict.clue.value = 3; },
  p => { p.root.conflict.caps[0].bound.value = 0; },
  p => { p.root.steps.at(-1).rule.links[0].cells = [4, 9, 15]; },
  p => { p.root.steps.at(-1).conclusions[0].val = 1; },
]) { const p = copy(proof); mutate(p); assert(!P.verifyProof(p).ok); }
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
    evidence: input.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(4), value: 0 } });
}
const compactRows=['..F4F.??','.?F..?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...compactRows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const i={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(3),value:4},{kind:'clue',cell:map(18),value:5},{kind:'clue',cell:map(20),value:3},{kind:'triple'}],target:{cell:map(12),value:0}};
  const r=P.proveHint(i,{preferences:{forceRefutation:true,avoidCases:true,avoidAttention:true}});assert(r.ok,r.error);
  const p=r.proof;assert(P.verifyProof(p).ok);assert.deepEqual(P.proofComplexity(p),{steps:3,branches:0});
  assert(!p.root.steps.some(s=>s.rule.type==='partition-tight'||s.kind==='lemma'));
  const counted=p.root.steps.find(s=>s.conclusions?.some(c=>c.val===1));assert.deepEqual(counted.conclusions,[{cell:map(19),val:1}]);
  assert.equal(p.root.conflict.type,'count-capacity-conflict');
  const text=P.renderProofText(p),html=P.renderProofHtml(p);assert(!/各区域的雷数|共有格所需雷数|未知|undefined|NaN/.test(text+html));assert(text.includes('仍需 3 颗雷'));
  for(const change of [p=>p.root.steps.find(s=>s.conclusions?.some(c=>c.val===1)).conclusions[0].val=0,p=>p.root.steps.at(-1).conclusions.pop(),p=>p.root.conflict.caps.pop()]){const fake=copy(p);change(fake);assert(!P.verifyProof(fake).ok);}
}
console.log('PASS: 3-step regional refutation, compact single-mine debit, rotations/mirrors/translations and forged conflict rejection');
