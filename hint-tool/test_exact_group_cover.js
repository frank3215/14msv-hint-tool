'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['..F4F.??','.?F..?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++)for(const remoteUnknown of [false,true]) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);if(remoteUnknown)grid[map(63)]='?';
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(3),value:4},{kind:'clue',cell:map(18),value:5},{kind:'clue',cell:map(20),value:3},{kind:'triple'}],target:{cell:map(12),value:0}};
  const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);
  const proof=[result.proof,...result.alternatives.map(a=>a.proof)].find(p=>p.root.steps[0].rule?.type==='exact-group-cover');assert(proof,'分组全雷覆盖应继续可选');const rule=proof.root.steps[0].rule;
  assert.equal(rule.type,'exact-group-cover');assert(P.verifyProof(proof).ok);assert.deepEqual(P.proofComplexity(proof),{steps:3,branches:0});
  assert.deepEqual(rule.premises.map(s=>s.bound.value),[1,3]);assert(rule.groups.some(g=>g.cells.length===1));assert(rule.groups.some(g=>g.trace.length===3));
  const text=P.renderProofText(proof),html=P.renderProofHtml(proof);assert(text.includes('至少一组全为雷'));assert(!/局部已知事实|反证假设|undefined|NaN/.test(text+html));
  for(const mutate of [r=>r.premises[0].bound.value++,r=>r.groups.pop(),r=>r.groups.find(g=>g.cells.length===3).cells.pop(),r=>r.groups.find(g=>g.trace.length===3).trace.pop(),r=>r.groups.find(g=>g.trace.length===3).trace[1].val=0,r=>r.groups[1].cells.push(r.groups[0].cells[0])]) {
    const fake=structuredClone(proof);mutate(fake.root.steps[0].rule);assert(!P.verifyProof(fake).ok);
  }
  const missing=structuredClone(proof);missing.clues=missing.clues.filter(e=>e.cell!==map(3));assert(!P.verifyProof(missing).ok);
}
console.log('PASS: 精确子集扣减与多步全雷组覆盖，16种盘面变换，3卡0分支，伪造和缺证据拒绝');
