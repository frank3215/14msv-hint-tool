'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),K=require('./proof_core'),O=require('./proof_operators'),
  S=require('./proof_state'),C=require('./proof_composition'),X=require('./outside_rules'),E=require('./engine');
const op='bool.outside-mine-gate',rows=['..?...2.','222F.12.','F32321??','F4F4.23.','?5F.....','1FF.....','?4.5....','F.1?.2..'];
// 9567: the gate is on the rim; the two-cell witness is not. All board symmetries.
for(let t=0;t<8;t++){
  const map=c=>{let r=c>>3,k=c%8;if(t>=4)k=7-k;for(let i=0;i<t%4;i++)[r,k]=[k,7-r];return 8*r+k;};
  const flat=[];[...rows.join('')].forEach((v,c)=>flat[map(c)]=v);
  const grid=Array.from({length:8},(_,r)=>flat.slice(8*r,8*r+8).join('')),target={cell:map(3),value:1},
    clue={kind:'clue',cell:map(13),value:1},facts=Array.from(K.parseRows(8,grid)),ctx={N:8,n:64,adj:K.buildAdj(8),outside:true,clues:[clue]},
    root=O.proveOutside(ctx,facts,target),proof={...ctx,rows:grid,facts,target,version:2,mode:'direct',root};
  assert(root.direct);assert.deepEqual(root.assumptions,[]);assert.deepEqual(root.steps.map(s=>s.op),[op]);
  assert.deepEqual(root.steps[0].args.region,[map(11),map(12)].sort((a,b)=>a-b));
  assert.deepEqual(P.verifyProof(proof),{ok:true,errors:[]});
  if(t)continue;
  const result=P.proveHint({N:8,rows,target,evidence:[clue,{kind:'outside'}]},{alternatives:true});
  assert(result.ok,result.error);assert.equal(result.method,'雷路唯一出口');assert.equal(result.proof.mode,'direct');
  assert.deepEqual(P.proofComplexity(result.proof),{steps:1,branches:0});
  assert.deepEqual(result.proof.root.steps[0].premises,[{kind:'clue',cell:13}]);
  const html=P.renderProofHtml(result.proof),text=P.renderProofText(result.proof);
  assert.match(html,/class="pedge-cut" data-from="4" data-to="12"/);assert.match(text,/唯一出口/);
  assert.doesNotMatch(text,/假设|反设|分类讨论|枚举|undefined/);
  // Adding the adjacent 2 lets an ordinary clue consume the gate and prove a safe cell.
  const nextClue={kind:'clue',cell:10,value:2},tail={kind:'derive',rule:{type:'clue-unit',clue:nextClue},conclusions:[{cell:1,val:0}]};
  assert.deepEqual(P.verifyProof({...proof,target:{cell:1,value:0},clues:[clue,nextClue],root:{...root,steps:[...root.steps,tail]}}),{ok:true,errors:[]});
  for(const change of [p=>p.outside=false,p=>p.root.steps[0].premises.pop(),p=>p.root.steps[0].args.region=[11],
    p=>p.root.steps[0].args.region=[12],p=>p.root.steps[0].args.region.push(11),p=>p.root.steps[0].args.region.push(3),
    p=>p.root.steps[0].args.region=[11,'12'],p=>p.root.steps[0].claims[0].prop.body.cell=4,p=>p.root.steps[0].claims[0].prop.body.val=0]){
    const bad=structuredClone(proof);change(bad);assert(!P.verifyProof(bad).ok);
  }
}
// L-shaped chamber: two possible edges enter the SAME interior gate (12).
// Two other exits are blocked by different, scoped sources. Neither is redundant.
const st=Array(25).fill(0),free=[2,7,10,11,12,13,14],region=[6,7,11],gate=12;
free.forEach(c=>st[c]=-1);st[6]=st[24]=1;
const ctx={N:5,n:25,adj:K.buildAdj(5),outside:true,clues:[]},cap={cells:[2,7,24],side:'max',value:2},
  imp=C.implies({cell:11,val:1},{cell:10,val:0}),parents=[{fact:cap},{prop:imp}],ref=id=>({kind:'prop',scope:'parent',id}),
  parent=S.forkState(S.createState(ctx,st),[C.count(cap),imp,C.count({cells:[2,14],side:'max',value:1})].map(prop=>({kind:'prop',prop})),{scope:'parent'}),
  state=S.forkState(parent,[],{scope:'child',imports:[ref(1),ref(2),ref(3)]}),
  // The unified queue must publish this mine even for a different (safe) goal.
  h=O.generateOperators(ctx,state,{type:'goal',target:{cell:10,value:0}});
let step;
try{for(let i=0;i<1000&&!step;i++){const r=h.advance({workLeft:128,checksLeft:16});if(r.status==='done')break;
  if(r.status==='candidate'&&r.candidate.variant==='outside-mine-gate'&&r.candidate.steps[0].claims[0].prop.body.cell===gate)
    step=r.candidate.steps[0];}}finally{h.close();}
assert(step);assert.deepEqual(step.args.region,region);assert.deepEqual(step.premises,[ref(1),ref(2)]);
const checked=O.inspectOperator(ctx,state,step);assert(checked);
for(const c of [6,24])assert(checked.reads.some(r=>r.cell===c&&r.val===1));
assert(checked.reads.some(r=>r.cell===1&&r.val===0));
assert.equal(S.snapshot(S.commitChecked(state,checked)).st[gate],1);
for(const ps of [[ref(1)],[ref(2)],[ref(1),ref(2),ref(3)],[ref(1),{...ref(2),scope:'sibling'}]])
  assert(!O.inspectOperator(ctx,state,{...step,premises:ps}));
function boundary(s,ps){return X.mineEdgeBoundary(X.mineEdgeGraph(ctx,s,ps),s,region,gate);}
const changed=(c,v)=>st.map((x,i)=>i===c?v:x);
assert(!boundary(changed(6,-1),parents),'没有已知雷');
assert(!boundary(changed(1,-1),parents),'旗上方另有出口');
assert(!boundary(changed(13,0),parents),'出口本身无法到板外');
assert(!boundary(st,[...parents,{fact:{cells:[gate],side:'max',value:0}}]),'最后一个出口也已封死');
assert.deepEqual(boundary(st.map((x,i)=>[2,10].includes(i)?0:x),[]).used,[],'已知空格也可封住边界，无须计数前提');
// Independent complete layouts: both premises force the gate. Dropping either
// premise has a legal layout with that very gate safe.
let models=0,withoutCap=false,withoutImp=false;
for(let mask=0;mask<2**free.length;mask++){
  const b=st.slice();free.forEach((c,i)=>b[c]=mask>>i&1);
  if(!E.checkConstraint({kind:'outside'},b,5))continue;
  const capOK=cap.cells.filter(c=>b[c]).length<=2,impOK=!(b[11]&&b[10]);
  if(capOK&&impOK){models++;assert.equal(b[gate],1);}
  if(!b[gate]){withoutCap||=impOK&&!capOK;withoutImp||=capOK&&!impOK;}
}
assert(models&&withoutCap&&withoutImp);
// Independent discovery oracle: remove each vertex, then flood from every rim
// cell. Disconnected mines already unreachable before removal cannot force a gate.
let seed=9567,gatesChecked=0;
const random=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/2**32);
for(let k=0;k<240;k++){
  const s=Array.from({length:25},()=>{const x=random();return x<.34?0:x<.44?1:-1;});
  const blocked=[],geo=X.geometry(5);
  for(let a=0;a<25;a++)for(const b of geo.adj[a])if(a<b&&random()<.17)
    blocked.push({prop:C.implies({cell:a,val:1},{cell:b,val:0})});
  const g=X.mineEdgeGraph(ctx,s,blocked);
  function reachable(skip){
    const q=s.flatMap((v,c)=>geo.edge(c)&&v!==0&&c!==skip?[c]:[]),seen=new Set(q);
    for(const c of q)for(const u of geo.adj[c])if(u!==skip&&s[u]!==0&&!seen.has(u)&&g.source(c,u)===undefined){seen.add(u);q.push(u);}
    return seen;
  }
  const base=reachable(-1),expected=s.flatMap((v,c)=>{
    if(v!==-1)return [];const seen=reachable(c);return [...base].some(a=>s[a]===1&&!seen.has(a))?[c]:[];
  });
  const found=[...X.mineGateRegions(g,s)];
  for(const w of found)assert(X.mineEdgeBoundary(g,s,w.region,w.gate));
  assert.deepEqual([...new Set(found.map(w=>w.gate))].sort((a,b)=>a-b),expected);gatesChecked+=expected.length;
}
assert(gatesChecked>0);
console.log('PASS: 9567 八种方位、板内多边同一出口、作用域前提与伪证、独立布局反例、240 个图与逐格可达性对照');
