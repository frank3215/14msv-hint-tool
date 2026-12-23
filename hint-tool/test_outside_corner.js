'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['.....','.....','..2..','..F..','...3?'];
for(const target of [11,13])for(const full of [false,true]){
  const evidence=[{kind:'outside'},{kind:'clue',cell:12,value:2}];
  if(full)evidence.push({kind:'clue',cell:23,value:3},{kind:'total',value:10});
  const r=P.proveHint({N:5,rows,evidence,target:{cell:target,value:0}},{alternatives:true});
  // The one-mine enumeration can be ranked first; this regression checks
  // that the original two-card implication/capacity proof is still offered.
  assert(r.ok,r.error);const p=[r.proof,...r.alternatives.map(a=>a.proof)].find(p=>p.root.steps.at(-1)?.op==='bool.implication-cap');
  assert(p,'缺少转角与容量证法');assert.equal(p.mode,'direct');
  assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});
  assert.deepEqual(p.root.steps.map(s=>s.op),['implication.outside-corner','bool.implication-cap']);
  assert.deepEqual(p.root.steps[1].claims.map(c=>c.prop.body),[{cell:11,val:0},{cell:13,val:0}]);
  assert.equal((P.renderProofHtml(p).match(/data-proof-title/g)||[]).length,2);
  for(const mutate of [q=>q.outside=false,q=>q.root.steps[0].args.anchors[0]=12,
    q=>q.root.steps[1].premises.splice(1,1),q=>q.root.steps[1].claims[0].prop.body.val=1]){
    const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}
console.log('PASS: 两个目标、完整及最小证据，均直接两卡同时排空；篡改证书被拒绝');
const later=['.....','.F4?1','?F?22','.22FF','.11?2'];
function unit(rows,cell,value,evidence=[{kind:'outside'}]){
  const r=P.proveHint({N:rows.length,rows,target:{cell,value},evidence},{alternatives:true});
  assert(r.ok,r.error);const p=[r.proof,...r.alternatives.map(a=>a.proof)].find(p=>p.root.steps[0]?.op==='bool.outside-corner');
  assert(p,'缺少单步转角证法');assert(P.verifyProof(p).ok);
  assert.deepEqual(P.proofComplexity(p),{steps:1,branches:0});
  assert.equal(p.root.steps[0].op,'bool.outside-corner');
  assert.equal((P.renderProofHtml(p).match(/data-proof-title/g)||[]).length,1);
  return p;
}
unit(later,15,0,[{kind:'outside'},{kind:'total',value:10},...[...later.join('')].flatMap((v,cell)=>
  /\d/.test(v)?[{kind:'clue',cell,value:+v}]:[])]);
for(let a=0;a<4;a++)for(const v of [0,1]){
  const chars=Array(4).fill(v?'F':'?');chars[a]='.';chars[3-a]=v?'?':'F';
  const p=unit([chars.slice(0,2).join(''),chars.slice(2).join('')],a,v);
  for(const mutate of [q=>q.outside=false,q=>q.root.steps[0].args.anchors[0]=a,
    q=>q.root.steps[0].claims[0].prop.body.val=1-v]){
    const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}
console.log('PASS: 9839 实盘、四种方向、雷空互换均一张卡；禁用 [O] 或伪造证据均被拒绝');
