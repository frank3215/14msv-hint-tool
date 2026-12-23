'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['FF2?2?1?','4F21FF3?','F3?34F3F','3?F3F??3','FF34F?FF','?5F?3F5F','...??F4?','....F3F1'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'triple'},{kind:'total',value:26}],target:{cell:map(48),value:1}};
  const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);assert.equal(result.method,'总雷数容量扣减');
  const proof=result.proof;assert(P.verifyProof(proof).ok);assert.deepEqual(P.proofComplexity(proof),{steps:2,branches:0});assert.equal(proof.clues.length,0);
  const text=P.renderProofText(proof);assert(text.includes('盘面已有 21 颗雷'));assert(text.includes('还需 5 颗雷'));assert(!text.includes('假设'));
  assert(!/undefined|NaN/.test(text+P.renderProofHtml(proof)));
  const fake=structuredClone(proof);fake.total=25;assert(!P.verifyProof(fake).ok);
  const bad=structuredClone(proof);bad.root.steps[0].rule.caps[0].bound.value=0;assert(!P.verifyProof(bad).ok);
}
console.log('PASS: 仅[T]+总雷数，21面旗剩余7格5雷，补集至多4雷，默认2卡0分支，8种旋转镜像与伪造拒绝');
