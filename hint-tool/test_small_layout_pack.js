'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./count_bounds_core'),K=require('./proof_core');
for(let t=0;t<8;t++){
  const N=8,map=c=>{let y=c>>3,x=c%8;if(t>=4)x=7-x;for(let i=0;i<t%4;i++)[y,x]=[x,7-y];return y*8+x;};
  const board=Array(64).fill('.'),clues=[{cell:map(0),value:2},{cell:map(18),value:5}];
  for(const q of clues)board[q.cell]=String(q.value);
  const rows=Array.from({length:N},(_,i)=>board.slice(i*N,i*N+N).join('')),facts=Array.from(K.parseRows(N,rows)),
    target={cell:map(24),value:0},ctx={N,n:64,rows,facts,clues,target,triple:true,adj:K.buildAdj(N)};
  const root=C.proveLayoutCases(ctx,facts,target,true);assert(root);const rule=root.steps[0].rule;
  assert.equal(rule.clue,map(0));assert.equal(rule.layouts.length,3);assert.equal(rule.excluded.length,0);
  const p={...ctx,root,version:1,mode:'direct'};assert(P.verifyProof(p).ok);
  if(!t){
    assert.equal(rule.layouts.filter(l=>l.mirror).length,1);
    assert.deepEqual(P.proofComplexity(p),{steps:4,branches:3});
    assert.match(P.renderProofText(p),/局部推导.*镜像对应/);
    assert.doesNotMatch(P.renderProofHtml(p),/undefined|NaN/);
    for(const change of [p=>p.triple=false,p=>p.root.steps[0].rule.layouts.pop(),
      p=>p.root.steps[0].rule.layouts.find(l=>l.mirror).mirror.axis=2,
      p=>{const f=p.root.steps[0].rule.layouts.flatMap(l=>l.trace).find(t=>t.ref.kind==='layout-pack').ref;f.lines.push(f.lines[0]);}]){
      const bad=structuredClone(p);change(bad);assert(!P.verifyProof(bad).ok);
    }
    const result=P.proveHint({N,rows,target,evidence:[...clues.map(q=>({kind:'clue',...q})),{kind:'triple'}]},
      {alternatives:true,preferences:{avoidCases:true,avoidAttention:true,avoidRefutation:true}});
    assert(result.ok,result.error);assert([result,...result.alternatives].some(a=>a.method==='小线索枚举与无三连占位'));
  }
}
console.log('PASS: 小线索三排法、镜像复验原目标、八种方位、证法选择及伪证拒绝');
