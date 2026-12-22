'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),K=require('./proof_core'),X=require('./outside_rules');
const rows=['...FFF','..455?','...FF1','....?3','....FF','......'];
for(let t=0;t<8;t++){
  const map=c=>{let r=Math.floor(c/6),k=c%6;if(t>=4)k=5-k;for(let j=0;j<t%4;j++)[r,k]=[k,5-r];return r*6+k;};
  const a=Array(36);[...rows.join('')].forEach((v,c)=>a[map(c)]=v);
  const r=P.proveHint({N:6,rows:Array.from({length:6},(_,i)=>a.slice(i*6,i*6+6).join('')),target:{cell:map(7),value:0},
    evidence:[{kind:'outside'},{kind:'clue',cell:map(8),value:4},{kind:'clue',cell:map(9),value:5}]});
  assert(r.ok,r.error);const p=r.proof;assert.equal(p.mode,'direct');assert.deepEqual(p.root.assumptions,[]);
  assert.deepEqual(p.root.steps.map(x=>x.op),['count.remainder','bool.outside-corner-cover']);
  assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});assert(P.verifyProof(p).ok);
  assert.match(P.renderProofHtml(p),/相连的空格必经拐角/);
  for(const mutate of [p=>p.outside=false,p=>p.root.steps[1].premises.reverse(),p=>p.root.steps[1].claims[0].prop.body.val=1]){
    const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}
const ctx={N:6,outside:true},st=K.parseRows(6,rows),floor={cells:[2,14],side:'min',value:1},cap={cells:[1,7,13],side:'max',value:1};
assert(X.cornerCover(ctx,st,floor,cap,7));assert(!X.cornerCover(ctx,st,{...floor,value:0},cap,7));
assert(!X.cornerCover(ctx,st,floor,{...cap,cells:[1,7]},7));assert(!X.cornerCover(ctx,st,floor,{...cap,value:2},7));
st[8]=-1;assert(!X.cornerCover(ctx,st,floor,cap,7),'另一个转角可在容量区外占位，不能判空');
console.log('PASS: 11219 八种方位均两卡直接判空；覆盖不全、区外转角、非唯一容量及伪证拒绝');
