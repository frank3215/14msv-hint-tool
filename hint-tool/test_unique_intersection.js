'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./proof_composition');
const rows=['.....','.F4?1','?F?22','?22FF','F11?2'],evidence=[{kind:'clue',cell:7,value:4},{kind:'clue',cell:9,value:1},{kind:'total',value:10}];
for(const cell of [0,1,2,3,4,5]){
  const value=Number(cell!==3),r=P.proveHint({N:5,rows,evidence,target:{cell,value}});
  assert(r.ok,r.error);const p=r.proof,s=p.root.steps[0];assert.equal(p.mode,'direct');assert.equal(s.op,'bool.unique-intersection');
  assert.deepEqual(P.proofComplexity(p),{steps:1,branches:0});assert.equal(s.claims.length,6);
  assert.equal((P.renderProofHtml(p,{N:5,rows,evidence,target:{cell,value}}).match(/data-proof-title/g)||[]).length,1);
  for(const mutate of [q=>q.root.steps[0].premises.pop(),q=>q.root.steps[0].args.val^=1,q=>q.root.steps[0].claims[0].prop.body.val^=1]){
    const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}
const f=(cells,side,value)=>({cells,side,value});
for(const v of [0,1]){
  const base=f([0,1,2,3],'exact',v?1:3),part=c=>f(c,v?'min':'max',v?1:c.length-1);
  assert.deepEqual(C.uniqueIntersection([base,part([0,1,2]),part([1,2,3])],v),
    {common:[1,2],items:[{cell:0,val:1-v},{cell:3,val:1-v}]});
  assert.equal(C.uniqueIntersection([base,part([0,4])],v),null);
  assert.equal(C.uniqueIntersection([base,part([0]),part([1])],v),null);
}
console.log('PASS: 9839 六个目标均一张直接证书；雷空对称、非单点交集、越界、空交集和伪证拒绝');
