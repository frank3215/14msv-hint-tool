'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['?FF3F.?0','F434F.3?','3?F44...','FF4FF4..','3...?...','........','........','........'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(14),value:3},{kind:'clue',cell:map(20),value:4},{kind:'triple'}],target:{cell:map(5),value:1}};
  const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true}});assert(result.ok,result.error);
  assert.equal(result.method,'区域容量合并');assert(P.verifyProof(result.proof).ok);assert.deepEqual(P.proofComplexity(result.proof),{steps:2,branches:0});
  assert.deepEqual(result.proof.root.steps[0].bound.cells,[13,21,22,23].map(map).sort((a,b)=>a-b));
  assert.equal(result.proof.root.steps[0].bound.value,2);
  const text=P.renderProofText(result.proof);assert(/≤ [12] \+ [12] \+ [12] \+ 1 = 5/.test(text));assert(text.includes('⌊5/2⌋ = 2'));assert(!/undefined|NaN/.test(text+P.renderProofHtml(result.proof)));
  const fake=structuredClone(result.proof);fake.root.steps[0].bound.value=1;assert(!P.verifyProof(fake).ok);
  const missing=structuredClone(result.proof);missing.root.steps[0].rule.from.shift();assert(!P.verifyProof(missing).ok);
}
console.log('PASS: 三个区域上界加单格上界，补齐二重计数取整，8种旋转镜像，默认2步0分支，伪造拒绝');
