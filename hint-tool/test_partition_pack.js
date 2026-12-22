'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['......??','.?...?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(18),value:5},{kind:'triple'}],target:{cell:map(3),value:0}};
  const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);
  assert.equal(result.method,'分组全雷覆盖');const proof=result.proof;assert(P.verifyProof(proof).ok);assert.deepEqual(P.proofComplexity(proof),{steps:2,branches:0});
  const rule=proof.root.steps[0].rule;assert.equal(rule.premises[0].bound.value,2);assert.equal(rule.premises.at(-1).bound.value,3);assert.equal(rule.cover.groups.length,2);
  const fake=structuredClone(proof);fake.root.steps[0].rule.premises.at(-1).bound.value=4;assert(!P.verifyProof(fake).ok);
  const wrong=structuredClone(proof);wrong.root.steps[0].rule.cover.groups[0].group=[map(25)];assert(!P.verifyProof(wrong).ok);
  const text=P.renderProofText(proof);assert(text.includes('至少一组全'));assert(!/临时条件|反证假设|局部已知事实/.test(text));assert(!/undefined|NaN/.test(text+P.renderProofHtml(proof)));
}
console.log('PASS: 下方三格至多2雷→上方四格至少3雷→两对至少一对全雷，默认2卡0分支，8种旋转镜像与伪造拒绝');
