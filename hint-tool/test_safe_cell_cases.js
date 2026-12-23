'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['?FF3FF?0','F434F.3?','3?F44...','FF4FF4..','3...?...','........','........','........'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(14),value:3},{kind:'clue',cell:map(29),value:4},{kind:'triple'}],target:{cell:map(13),value:0}};
  const start=Date.now(),result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);assert(Date.now()-start<3000);
  const cases=result.alternatives.filter(a=>a.proof.root.steps.at(-1).rule.type==='cell-count-cases');assert.equal(cases.length,2);
  for(const {method,proof}of cases) {
    assert(method.includes('（'));assert(P.verifyProof(proof).ok);assert.deepEqual(P.proofComplexity(proof),{steps:3,branches:2});
    const rule=proof.root.steps.at(-1).rule;assert.deepEqual(rule.cases.map(c=>c.count),[0,1]);
    const missing=structuredClone(proof);missing.root.steps.at(-1).rule.cases.pop();assert(!P.verifyProof(missing).ok);
    assert(!/undefined|NaN/.test(P.renderProofHtml(proof)+P.renderProofText(proof)));
  }
  if(!mirror&&!turn)assert.deepEqual(cases.map(a=>a.proof.root.steps.at(-1).rule.shared[0]).sort((a,b)=>a-b),[21,22]);
}
console.log('PASS: 安全目标两种单格分类、原盘(3,6)/(3,7)、8种旋转镜像、3卡2分支、独立校验与缺分支拒绝');
