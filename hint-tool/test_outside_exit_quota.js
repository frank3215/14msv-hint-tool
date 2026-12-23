'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),X=require('./outside_rules');
const rows=['..F?F1','.42222','..?12F','..F?2F','?.F53?','..FFF?'];
for(let t=0;t<8;t++){
  const map=c=>{let r=Math.floor(c/6),k=c%6;if(t>=4)k=5-k;for(let i=0;i<t%4;i++)[r,k]=[k,5-r];return r*6+k;};
  const grid=Array(36);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const r=P.proveHint({N:6,rows:Array.from({length:6},(_,i)=>grid.slice(i*6,i*6+6).join('')),
    target:{cell:map(0),value:1},evidence:[{kind:'outside'},{kind:'clue',cell:map(7),value:4}]});
  assert(r.ok,r.error);const p=r.proof;assert.equal(p.mode,'direct');assert.deepEqual(p.root.assumptions,[]);
  assert.deepEqual(p.root.steps.map(s=>s.op),['count.outside-safe-cut','bool.outside-exit-quota']);
  assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});assert(P.verifyProof(p).ok);
  assert.match(P.renderProofHtml(p),/空路需要两个空位/);
  if(!t)assert.match(P.renderProofText(p),/恰有 2 个空格。由结论 1，橙区至少有 1 个空格。所以剩下的蓝区至多有 1 个空格/);
  for(const mutate of [p=>p.outside=false,p=>p.root.steps[1].premises.pop(),p=>p.root.steps[1].claims[0].prop.body.val=0]){
    const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}
// Interior target: every possible first step must consume a second slot.
const ctx={N:4,outside:true},st=Array(16).fill(-1);st[15]=0;
const q={cells:[0,1,4,5,6,9,10],side:'exact',value:5},exit={cells:[0,10],side:'max',value:1};
assert(X.exitQuota(ctx,st,q,exit,5));assert(!X.exitQuota(ctx,st,q,{...exit,cells:[0,1]},5));
assert(!X.exitQuota(ctx,st,{...q,value:4},exit,5));st[4]=0;assert(!X.exitQuota(ctx,st,q,exit,5));
console.log('PASS: 八种方位均两卡直接定雷；内格、重叠出口、旁路、容量不足以定格及伪证检查');
