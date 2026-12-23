'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),K=require('./proof_core'),X=require('./outside_rules');
const rows=['F.F?F1','.42222','..?12F','..F?2F','?.F53?','..FFF?'];
for(const [cell,value] of [[13,0],[1,1]]){
  const r=P.proveHint({N:6,rows,target:{cell,value},evidence:[{kind:'outside'},{kind:'clue',cell:7,value:4},{kind:'clue',cell:8,value:2}]},
    {alternatives:true,preferences:{avoidCases:true,avoidAttention:true,avoidRefutation:true}});
  assert(r.ok,r.error);const selected=r.proof;assert.equal(selected.mode,'direct');assert.deepEqual(selected.root.assumptions,[]);
  const cost=P.proofComplexity(selected);assert.equal(cost.branches,0);assert(cost.steps<=(value?3:2));assert(P.verifyProof(selected).ok);
  // A new anchored path can shorten the mine target to two cards. Keep the
  // original detour recipe's dependency, length and rejection guarantees.
  const ctx={...selected,version:2,adj:K.buildAdj(6),n:36},p={...selected,root:
    require('./proof_operators').proveGoalRecipe('outside-detour',ctx,selected.facts,selected.target)};
  assert.deepEqual(P.proofComplexity(p),{steps:value?3:2,branches:0});const [diff,route]=p.root.steps;
  assert.equal(diff.op,'count.remainder');assert.deepEqual(diff.claims[0].prop.body,{cells:[6,12],side:'exact',value:1});
  assert.equal(route.op,'bool.outside-detour');assert.equal(route.premises[0].id,diff.claims[0].id);
  assert(P.verifyProof(p).ok);assert.match(P.renderProofHtml(p),/绕行的空位不够/);
  for(const mutate of [p=>p.outside=false,p=>p.root.steps[1].premises[0].scope='other',p=>p.root.steps[1].args.ends.fill(0),
    p=>p.root.steps[1].claims[0].prop.body.cell=12,p=>p.root.steps[0].claims[0].prop.body.value=0]){
    const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}
const facts=K.parseRows(6,rows),ctx={N:6,outside:true},f={cells:[6,12],side:'min',value:1};
assert.equal(X.detour(ctx,facts,f,13,[7,24]).need,2);
assert(!X.detour(ctx,facts,{...f,value:0},13,[7,24]));
facts[20]=-1;assert(!X.detour(ctx,facts,f,13,[7,24]),'真实可绕行时不能定格');
console.log('PASS: 绕行下界由计数余量提供，两个目标分别两卡和三卡，校验拒绝伪证与可行旁路');
