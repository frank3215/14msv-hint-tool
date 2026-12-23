'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['..F4F.??','.?...?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'];
for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(3),value:4},{kind:'clue',cell:map(18),value:5},{kind:'clue',cell:map(20),value:3}],target:{cell:map(10),value:1}};
  const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true}});assert(result.ok,result.error);
  const proof=result.alternatives.find(a=>a.method==='局部雷位枚举')?.proof;assert(proof);assert(!proof.triple);assert(P.verifyProof(proof).ok);
  assert.deepEqual(P.proofComplexity(proof),{steps:1,branches:0});
  assert(!P.renderProofHtml(proof).includes('playout-case'));assert(!P.renderProofHtml(proof).includes('playout-merge'));
  const rule=proof.root.steps[0].rule;assert.equal(rule.clue,map(3));assert.equal(rule.layouts.length,2);assert.equal(rule.excluded.length,1);
  assert.deepEqual(rule.layouts.map(l=>l.mines.join(',')).sort(),[[10,11],[10,12]].map(l=>l.map(map).sort((a,b)=>a-b).join(',')).sort());
  assert.deepEqual(rule.excluded[0].mines,[11,12].map(map).sort((a,b)=>a-b));assert(rule.excluded[0].trace.every(t=>t.ref.kind==='clue'));
  const bad=structuredClone(proof);bad.root.steps[0].rule.excluded=[];assert(!P.verifyProof(bad).ok);
  const text=P.renderProofText(proof);assert(text.includes('合计至多 4 颗雷'));assert(!text.includes('无三连'));
  assert(!/undefined|NaN/.test(text+P.renderProofHtml(proof)));
}
console.log('PASS: 无[T]的三线索局部枚举，三种选二排除一组，四向旋转、完整校验和明确容量矛盾');
