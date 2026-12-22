'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['..F?F1','.42222','..?12F','....2.','?.F53?','..FFF?'];
for(const [cell,value] of [[20,1],[21,0]]){
  const r=P.proveHint({N:6,rows,evidence:[{kind:'outside'},{kind:'clue',cell:15,value:1}],target:{cell,value}},
    {alternatives:true,preferences:{avoidCases:true,avoidRefutation:true,avoidAttention:true}});
  assert(r.ok,r.error);assert.equal(r.method,'枚举唯一雷的位置');const p=r.proof;
  assert.equal(p.root.steps.length,1);assert(P.verifyProof(p).ok);
  assert.match(P.renderProofText(p),/随之为空.*四邻.*全为空，无法连到板外/);
  assert.doesNotMatch(P.renderProofText(p),/交错/);assert.match(P.renderProofHtml(p),/保留候选/);
  const bad=structuredClone(p);bad.outside=false;assert(!P.verifyProof(bad).ok);
}
console.log('PASS: 8856 两个目标默认显示唯一雷枚举，保留与排除均有说明');
