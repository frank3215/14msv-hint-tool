'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['222F1?','FF4?21','.FF2..','...2..','..123.','......'];
for(let t=0;t<8;t++){
  const map=c=>{let r=Math.floor(c/6),k=c%6;if(t>=4)k=5-k;for(let j=0;j<t%4;j++)[r,k]=[k,5-r];return r*6+k;};
  const grid=Array(36);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  for(const [cell,value] of [[16,0],[17,1]]){
    const r=P.proveHint({N:6,rows:Array.from({length:6},(_,i)=>grid.slice(i*6,i*6+6).join('')),target:{cell:map(cell),value},
      evidence:[{kind:'outside'},...[10,15].map(c=>({kind:'clue',cell:map(c),value:2}))]});
    assert(r.ok,r.error);const p=r.proof;assert.equal(p.mode,'direct');assert(P.verifyProof(p).ok);
    assert.deepEqual(P.proofComplexity(p),{steps:1+value,branches:0});
    const step=p.root.steps[0];assert.equal(step.op,'bool.outside-neighbor-cover');assert.equal(step.premises.length,2);
    assert.match(P.renderProofHtml(p),/四邻出口/);
    if(t===0){const text=P.renderProofText(p);assert.match(text,/上方是线索/);assert.match(text,/左侧是线索/);assert.doesNotMatch(text,/蓝区已知为空/);}
    for(const mutate of [p=>p.outside=false,p=>p.root.steps[0].premises.pop(),p=>p.root.steps[0].claims[0].prop.body.cell=map(17)]){
      const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
    }
  }
}
console.log('PASS: 7692 两个目标、八种方位、1/2 张直接证明卡、缺失出口证据及边界伪证拒绝');
