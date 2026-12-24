'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['.....1','.....2','....2.','......','?.....','......'];
for(const [cell,value,ids,outside] of [[4,1,[11],true],[17,1,[5,11],false],[10,0,[5,11],true],[22,0,[5,11,16],true]]){
  const evidence=ids.map(cell=>({kind:'clue',cell,value:cell===5?1:2}));if(outside)evidence.push({kind:'outside'});
  const r=P.proveHint({N:6,rows,evidence,target:{cell,value}},{alternatives:true,preferences:{avoidCases:true,avoidRefutation:true,avoidAttention:true}});
  assert(r.ok,r.error);assert.equal(r.proof.mode,'direct');assert(P.verifyProof(r.proof).ok);
  const cost=P.proofComplexity(r.proof);assert.equal(cost.branches,0);
  assert.equal((P.renderProofHtml(r.proof).match(/data-proof-number="/g)||[]).length,cost.steps);
  if(cell===4){assert.equal(cost.steps,1);assert.equal(r.proof.root.steps[0].op,'bool.outside-corner-quota');
    for(const change of [p=>p.outside=false,p=>p.root.steps[0].args.val=1,p=>p.root.steps[0].args.pair=[4,10]]){
      const bad=structuredClone(r.proof);change(bad);assert(!P.verifyProof(bad).ok);
    }}
  console.log(cell,cost.steps,'卡，直接证明校验通过');
}
