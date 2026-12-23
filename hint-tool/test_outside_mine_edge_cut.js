'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),K=require('./proof_core'),O=require('./proof_operators'),
  S=require('./proof_state'),C=require('./proof_composition'),X=require('./outside_rules'),E=require('./engine');
const rows=['FF.....','3FF....','??F....','F3F3..F','?423232','F3F3..1','??F...1'],op='bool.outside-mine-edge-cut';
for(let t=0;t<8;t++){
  const map=i=>{let r=Math.floor(i/7),c=i%7;if(t>=4)c=6-c;for(let j=0;j<t%4;j++)[r,c]=[c,6-r];return r*7+c;};
  const a=[];[...rows.join('')].forEach((v,i)=>a[map(i)]=v);
  const grid=Array.from({length:7},(_,r)=>a.slice(r*7,r*7+7).join('')),facts=Array.from(K.parseRows(7,grid)),
    clues=[{kind:'clue',cell:map(38),value:3},{kind:'clue',cell:map(41),value:1}],
    ctx={N:7,n:49,rows:grid,adj:K.buildAdj(7),facts,outside:true,clues},safe=[map(39),map(40)].sort((a,b)=>a-b);
  for(const [c,v] of [[39,0],[40,0],[47,1]]){
    const target={cell:map(c),value:v},root=O.proveOutside(ctx,facts,target),p={...ctx,target,version:2,mode:'direct',root};
    assert.deepEqual(root.assumptions,[]);assert.deepEqual(root.steps.map(s=>s.op||s.rule.type),v?[op,'clue-unit']:[op]);
    assert.deepEqual(root.steps[0].claims.map(c=>c.prop.body),safe.map(cell=>({cell,val:0})));
    assert.deepEqual(P.verifyProof(p),{ok:true,errors:[]});
    if(t||c!==39)continue;
    const r=P.proveHint({N:7,rows:grid,target,evidence:[...clues,{kind:'outside'}]},
      {alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});
    assert(r.ok,r.error);assert.equal(r.method,'雷路封边');assert.equal(r.proof.mode,'direct');assert.deepEqual(P.proofComplexity(r.proof),{steps:1,branches:0});
    assert.deepEqual(r.proof.root.steps[0].premises,clues.map(({cell})=>({kind:'clue',cell})));
    const html=P.renderProofHtml(r.proof),text=P.renderProofText(r.proof);assert.equal((html.match(/class="pedge-cut"/g)||[]).length,2);
    for(const [u,v] of [[39,46],[40,47]])assert(html.includes(`class="pedge-cut" data-from="${u}" data-to="${v}"`));
    assert.match(text,/已有 2 颗雷/);assert.doesNotMatch(text,/反设|假设|分类讨论|枚举/);
    for(const mutate of [q=>q.outside=false,q=>q.root.steps[0].premises.shift(),q=>q.root.steps[0].premises.pop(),
      q=>q.root.steps[0].claims.pop(),q=>q.root.steps[0].claims[0].prop.body.cell=47,q=>q.root.steps[0].claims[0].prop.body.val=1]){
      const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
    }
  }
}
// An L-shaped island with three exits, closed by a scoped upper bound and
// an implication (either direction certifies the same undirected edge).
const st=Array(25).fill(0),region=[6,7,11],free=[1,2,3,4,6,7,10,11];free.forEach(c=>st[c]=-1);st[24]=1;
const ctx={N:5,n:25,outside:true,clues:[],adj:K.buildAdj(5)},ref=id=>({kind:'prop',scope:'parent',id}),
  cap={cells:[1,6,10,11,24],side:'max',value:2},upper=C.count(cap),unused=C.count({cells:[3,4],side:'max',value:1});
const endpoints=(a,b)=>C.implies({cell:a,val:1},{cell:b,val:0});
for(const imp of [endpoints(2,7),endpoints(7,2)]){
  const parent=S.forkState(S.createState(ctx,st),[upper,imp,unused].map(prop=>({kind:'prop',prop})),{scope:'parent'}),
    state=S.forkState(parent,[],{scope:'child',imports:[ref(1),ref(2),ref(3)]});
  const h=O.generateOperators(ctx,state,{type:'goal',target:{cell:7,value:0}});let step;
  try{for(let i=0;i<1000&&!step;i++){const r=h.advance({workLeft:128,checksLeft:16});if(r.status==='done')break;
    if(r.status==='candidate'&&r.candidate.variant==='outside-mine-edge-cut')step=r.candidate.steps[0];}}finally{h.close();}
  assert(step);assert.deepEqual(step.premises,[ref(1),ref(2)]);assert.deepEqual(step.claims.map(c=>c.prop.body.cell),region);
  const e=O.inspectOperator(ctx,state,step);assert(e);assert(e.reads.some(r=>r.cell===24&&r.val===1),'扣除区域内已知雷须保留依赖');
  const after=S.snapshot(S.commitChecked(state,e)).st;assert.deepEqual(region.map(c=>after[c]),[0,0,0]);
  for(const ps of [[ref(1)], [ref(2)], [ref(1),ref(2),ref(3)], [ref(1),{...ref(2),scope:'sibling'}]])
    assert(!O.inspectOperator(ctx,state,{...step,premises:ps}));
}
// Check against actual layouts, independently of the proof graph. Opening
// either source admits a concrete [O] layout with a mine in the claimed region.
let valid=0,openCount=false,openImplication=false;
for(let mask=0;mask<2**free.length;mask++){
  const model=st.slice();free.forEach((c,i)=>model[c]=mask>>i&1);
  if(!E.checkConstraint({kind:'outside'},model,5))continue;
  const countOk=cap.cells.filter(c=>model[c]===1).length<=cap.value,impOk=!(model[7]&&model[2]);
  if(countOk&&impOk){valid++;assert(region.every(c=>!model[c]));}
  else if(region.some(c=>model[c])){if(impOk)openCount=true;if(countOk)openImplication=true;}
}
assert(valid&&openCount&&openImplication);
const G=(s,f,link)=>X.mineEdgeGraph(ctx,s,[{fact:f},{prop:link}]),link=endpoints(7,2);
assert(!X.mineEdgeBoundary(G(st,{...cap,side:'min'},link),st,region));
assert(!X.mineEdgeBoundary(G(st,{...cap,value:3},link),st,region));
assert(!X.mineEdgeBoundary(G(st,cap,endpoints(7,1)),st,region),'对角线不是四邻出口');
assert(!X.mineEdgeBoundary(G(st,cap,C.implies({cell:7,val:0},{cell:2,val:1})),st,region),'不能把不能同空当成不能同雷');
const flagged=st.slice();flagged[7]=1;
assert(!X.mineEdgeBoundary(G(flagged,cap,link),flagged,region),'被隔离的已知雷不是可判空区域');
assert(!X.mineEdgeBoundary(G(st,cap,link),st,[1]),'边界格可直接通板外');
// A known mine does not use two slots again at the point an edge is tested.
const mine=st.slice();mine[1]=1;const F=value=>[{fact:{cells:[1,6],side:'exact',value}}];
assert.equal(X.mineEdgeGraph(ctx,mine,F(2)).source(1,6),undefined);
assert.equal(X.mineEdgeGraph(ctx,mine,F(1)).source(1,6),0);
console.log('PASS: 10241 中盘一张图卡封两条边，同时定两空并接力定雷；八种方位、弯折区域、独立布局枚举、封边前提与反例');
