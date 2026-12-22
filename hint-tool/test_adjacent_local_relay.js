'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['?FF3FF?0','F434F.3?','3?F44...','FF4FF4..','3...?...','........','........','........'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(14),value:3},{kind:'clue',cell:map(29),value:4},{kind:'triple'}],target:{cell:map(13),value:0}};
  const start=Date.now(),result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);assert(Date.now()-start<3000);
  assert.equal(result.method,'局部格组接力');const p=result.proof;assert(P.verifyProof(p).ok);assert.deepEqual(P.proofComplexity(p),{steps:4,branches:0});
  const root=p.root.steps[0].rule.cover;assert.equal(root.group.bound.cells.length,2);assert(root.routes.some(r=>r.cover));
  assert.equal(root.group.rule.from[0].cell,map(14));assert(!root.group.bound.cells.includes(map(13)));
  const child=root.routes.find(r=>r.cover).cover;assert.deepEqual(child.group.bound.cells,[21,22].map(map).sort((a,b)=>a-b));
  const missing=structuredClone(p);missing.root.steps[0].rule.cover.routes.pop();assert(!P.verifyProof(missing).ok);
  const fake=structuredClone(p);fake.root.steps[0].rule.cover.group.bound.value=2;assert(!P.verifyProof(fake).ok);
  const text=P.renderProofText(p),html=P.renderProofHtml(p);assert(!/undefined|NaN|\u0001|\u0002/.test(text+html));assert(!text.includes('假设 (2,6) 为雷'));
}
console.log('PASS: 起始线索包含目标，两格存在性接力，8种旋转镜像，4卡0分支，缺路线/伪造拒绝与公共图卡');
