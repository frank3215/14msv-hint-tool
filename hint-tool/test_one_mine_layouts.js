'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['..F?F1','.42222','..?12F','....2.','?.F53?','..FFF?'];
for(const [cell,value] of [[20,1],[21,0]]){
  const r=P.proveHint({N:6,rows,evidence:[{kind:'outside'},{kind:'clue',cell:15,value:1}],target:{cell,value}},
    {alternatives:true,preferences:{avoidCases:true,avoidRefutation:true,avoidAttention:true}});
  assert(r.ok,r.error);assert.equal(P.proofComplexity(r.proof).branches,0);assert(!r.proof.selection.unmet.includes('avoidCases'));
  const p={...r.proof,root:require('./proof_operators').oneMineProof({...r.proof,adj:require('./proof_core').buildAdj(6)},r.proof.facts,{cell,value})};
  assert(P.proofComplexity(p).branches>=2);
  assert.equal(p.root.steps.length,1);assert(P.verifyProof(p).ok);
  assert.match(P.renderProofText(p),/随之为空.*四邻.*全为空，无法连到板外/);
  assert.doesNotMatch(P.renderProofText(p),/交错/);assert.match(P.renderProofHtml(p),/保留候选/);
  const bad=structuredClone(p);bad.outside=false;assert(!P.verifyProof(bad).ok);
}
console.log('PASS: 避免分类时两个目标均选无分支证明；逐位置枚举仍可校验并计入分类');
