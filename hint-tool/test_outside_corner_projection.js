'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),K=require('./proof_core'),O=require('./proof_operators'),
  S=require('./proof_state'),C=require('./proof_composition');
const rows=['.......','3......','.......','.......','..2..32','......1','......1'];
for(let t=0;t<8;t++){
  const map=i=>{let r=Math.floor(i/7),c=i%7;if(t>=4)c=6-c;for(let k=0;k<t%4;k++)[r,c]=[c,6-r];return r*7+c;};
  const a=[];[...rows.join('')].forEach((v,i)=>a[map(i)]=v);
  const input={N:7,rows:Array.from({length:7},(_,r)=>a.slice(r*7,r*7+7).join('')),target:{cell:map(32),value:0},
    evidence:[{kind:'clue',cell:map(33),value:3},{kind:'clue',cell:map(34),value:2},{kind:'outside'}]};
  const ctx={...input,adj:K.buildAdj(7),outside:true,clues:input.evidence.slice(0,2)},facts=Array.from(K.parseRows(7,input.rows)),
    root=O.proveOutside(ctx,facts,input.target),proof={...ctx,version:2,mode:'direct',facts,root};
  assert.deepEqual(root.assumptions,[]);assert.deepEqual(root.steps.map(s=>s.op),['count.remainder','count.project','bool.outside-corner-cover']);
  assert.deepEqual(root.steps[1].claims[0].prop,C.count({cells:[map(26),map(40)].sort((a,b)=>a-b),side:'min',value:1}));
  assert.deepEqual(P.verifyProof(proof),{ok:true,errors:[]});
  if(t)continue;
  const r=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidAttention:true,avoidCases:true}});
  assert(r.ok,r.error);assert.equal(r.method,'空格转角连通');assert.deepEqual(P.proofComplexity(r.proof),{steps:3,branches:0});
  const text=P.renderProofText(r.proof);assert.match(text,/多出的那一颗/);assert.match(text,/放不下全部的雷/);
  assert.match(text,/两条边都经过拐角/);assert.doesNotMatch(text,/分类|枚举|反设|假设|[+=−]/);
  for(const change of [p=>p.outside=false,p=>p.root.steps[1].claims[0].prop.body.cells.pop(),
    p=>p.root.steps[1].claims[0].prop.body.value=2,p=>p.root.steps[2].premises[0]={kind:'clue',cell:34},
    p=>p.root.steps[2].premises.reverse()]){
    const bad=structuredClone(proof);change(bad);assert(!P.verifyProof(bad).ok);
  }
}
// A scoped count may still contain known cells. Its bound must be explicitly
// reduced before projecting; the verifier must not quietly spend the mine twice.
const facts=Array.from(K.parseRows(7,rows));facts[0]=1;
const ctx={N:7,n:49,outside:true,clues:[],adj:K.buildAdj(7)},ref=(scope,id)=>({kind:'prop',scope,id});
const parent=S.forkState(S.createState(ctx,facts),[
  {cells:[0,26,27,40,41],side:'min',value:3},{cells:[25,32,39],side:'max',value:1}
].map(f=>({kind:'prop',prop:C.count(f)})),{scope:'parent'}),state=S.forkState(parent,[],{scope:'child',imports:[ref('parent',1),ref('parent',2)]});
const h=O.generateOperators(ctx,state,{type:'goal',target:{cell:32,value:0}});let path;
try{for(let i=0;i<1000&&!path;i++){const r=h.advance({workLeft:128,checksLeft:16});if(r.status==='done')break;
  if(r.status==='candidate'&&r.candidate.variant==='outside-corner-cover')path=r.candidate.steps;}}finally{h.close();}
assert(path);assert.deepEqual(path.map(s=>s.op),['count.reduce-known','count.project','bool.outside-corner-cover']);
assert(!O.inspectOperator(ctx,state,{...path[1],claims:[{...path[1].claims[0],id:1}],premises:[ref('parent',1)]}));
let after=state;for(const step of path){const effect=O.inspectOperator(ctx,after,step);assert(effect);after=S.commitChecked(after,effect);}
assert.equal(S.snapshot(after).st[32],0);
console.log('PASS: 10241 首条三步正推、八种方位、空间不足才能投影、转角与作用域独立复验');
