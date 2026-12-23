'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),K=require('./proof_core'),O=require('./proof_operators'),
  S=require('./proof_state'),C=require('./proof_composition'),X=require('./outside_rules'),E=require('./engine'),A=require('./proof_algebra_view');
const op='implication.outside-mine-gate',cover='bool.anchored-cover',rows=['F??F..2.','222F.12.','F32321??','F4F4.23.','?5F.....','1FF.....','?4.5....','F.1?.2..'];
const context=N=>({N,n:N*N,adj:K.buildAdj(N),clues:[],outside:true}),ref=(id,scope='parent')=>({kind:'prop',scope,id}),
  implies=(a,b)=>C.implies({cell:a,val:1},{cell:b,val:1});
function findCandidate(ctx,state,target,accept){
  const h=O.generateOperators(ctx,state,{type:'goal',target});
  try{for(let i=0;i<1500;i++){const r=h.advance({workLeft:128,checksLeft:16});
    if(r.status==='done')break;if(r.status==='candidate'&&accept(r.candidate))return r.candidate.steps;
  }}finally{h.close();}
  assert.fail('缺少指定的已校验候选');
}
// Real default hint: a condition does not color either endpoint. Only the
// ordinary anchored-cover consumer may assign the target on the next card.
for(let t=0;t<8;t++){
  const map=c=>{let r=c>>3,k=c%8;if(t>=4)k=7-k;for(let i=0;i<t%4;i++)[r,k]=[k,7-r];return 8*r+k;};
  const flat=[];[...rows.join('')].forEach((v,c)=>flat[map(c)]=v);
  const grid=Array.from({length:8},(_,r)=>flat.slice(8*r,r*8+8).join('')),facts=Array.from(K.parseRows(8,grid)),
    clue={kind:'clue',cell:map(27),value:4},ctx={...context(8),clues:[clue]},target={cell:map(36),value:1},
    root=O.proveOutside(ctx,facts,target),proof={...ctx,rows:grid,facts,target,version:2,mode:'direct',root};
  assert.deepEqual(root.assumptions,[]);assert.deepEqual(root.steps.map(s=>s.op),[op,cover]);
  assert.deepEqual(root.steps[0].claims[0].prop,implies(map(28),map(36)));assert.deepEqual(root.steps[0].premises,[]);
  assert.deepEqual(P.verifyProof(proof),{ok:true,errors:[]});
  if(t)continue;
  const r=P.proveHint({N:8,rows,target,evidence:[clue,{kind:'outside'}]},{alternatives:true});assert(r.ok,r.error);
  assert.equal(r.method,'雷路必经格');assert.deepEqual(P.proofComplexity(r.proof),{steps:2,branches:0});
  const atomic=P.proveHint({N:8,rows,target,evidence:[clue,{kind:'outside'}]},{atomicOnly:true,ms:8000,work:1500000,checks:50000});
  assert(atomic.ok,atomic.error);assert.deepEqual(atomic.proof.root.steps.map(s=>s.op),[op,cover]);assert(P.verifyProof(atomic.proof).ok);
  const {cards}=A.unifiedProofCards(r.proof);assert.equal(cards.length,2);
  assert.equal(cards[0].after[28],-1);assert.equal(cards[0].after[36],-1);assert.equal(cards[1].after[36],1);
  const text=P.renderProofText(r.proof);assert.match(text,/其余三格都是已知空格/);assert.match(text,/旁边已有 2 颗雷/);
  assert.doesNotMatch(text,/假设|反设|分类讨论|枚举|undefined/);
  for(const mutate of [p=>p.outside=false,p=>p.root.steps.pop(),p=>p.root.steps[0].args.region.push(36),
    p=>p.root.steps[0].args.region=[28,28],p=>p.root.steps[0].claims[0].prop=implies(36,28),
    p=>p.root.steps[0].claims[0].prop=implies(35,36),p=>p.root.steps[0].claims[0].prop.body.when.val=0,
    p=>p.root.steps[0].claims[0].prop.body.then.val=0,p=>p.root.steps[0].claims[0].prop=C.bool(36,1),
    p=>p.root.steps[1].premises[1].scope='sibling']){
    const bad=structuredClone(proof);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}

// The L-shaped chamber has no flag. Its two edges into 12 are one exit;
// the other two possible exits need DIFFERENT, imported blocking premises.
const ctx=context(5),st=Array(25).fill(0),region=[6,7,11],gate=12,free=[2,6,7,10,11,12,13,14];
free.forEach(c=>st[c]=-1);st[24]=1;
const cap={cells:[2,7,24],side:'max',value:2},block=C.implies({cell:11,val:1},{cell:10,val:0}),
  props=[C.count(cap),block,C.count({cells:[2,14],side:'max',value:1})],
  parent=S.forkState(S.createState(ctx,st),props.map(prop=>({kind:'prop',prop})),{scope:'parent'}),
  state=S.forkState(parent,[],{scope:'child',imports:props.map((_,i)=>ref(i+1))}),
  [link]=findCandidate(ctx,state,{cell:10,value:0},c=>c.variant===op&&c.steps[0].claims.some(x=>
    x.prop.body.when.cell===6&&x.prop.body.then.cell===gate));
assert.deepEqual(link.args.region,region);assert.deepEqual(link.premises,[ref(1),ref(2)]);
assert.deepEqual(link.claims.map(c=>c.prop),region.map(c=>implies(c,gate)));
const effect=O.inspectOperator(ctx,state,link);assert(effect);assert.deepEqual(effect.assignments,[]);
assert(effect.reads.some(r=>r.cell===24&&r.val===1));assert(effect.reads.some(r=>r.cell===1&&r.val===0));
assert.deepEqual(S.snapshot(S.commitChecked(state,effect)).st,st);
for(const ps of [[ref(1)],[ref(2)],[ref(1),ref(2),ref(3)],[ref(1),ref(2,'sibling')]])
  assert(!O.inspectOperator(ctx,state,{...link,premises:ps}));
const change=(c,v)=>st.map((x,i)=>i===c?v:x),ps=[{fact:cap},{prop:block}];
function valid(s,rr=region,gg=gate,starts=[6],premises=ps){
  return X.mineEdgeBoundary(X.mineEdgeGraph(ctx,s,premises),s,rr,gg,starts);
}
assert(valid(st));assert(!valid(change(1,-1)),'另一出口');assert(!valid(change(13,0)),'出口自己到不了板外');
assert(!valid(st,region,gate,[2]));assert(!valid(st,region,gate,[]));assert(!valid(st,region,gate,[6,6]));
assert(!valid(st,[2,7],gate,[2]),'触边格可直接到板外');assert(!valid(change(6,1)));
const corridor=Array(25).fill(0);[2,7,12].forEach(c=>corridor[c]=-1);
assert(valid(corridor,[7,12],2,[12],[]),'出口本身可以在板边');assert(!valid(corridor,[2,7],12,[7],[]));
assert.equal(O.proveOutside(ctx,corridor,{cell:2,value:1}),null,'只有条件不能直接给出口插旗');
let vacuous=false,active=false,secondExit=false,missingCap=false,missingBlock=false;
for(let mask=0;mask<2**(free.length+1);mask++){
  const b=st.slice();[...free,1].forEach((c,i)=>b[c]=mask>>i&1);
  if(!E.checkConstraint({kind:'outside'},b,5))continue;
  const capOK=cap.cells.filter(c=>b[c]).length<=2,blockOK=!(b[11]&&b[10]);
  if(b[1]){secondExit||=capOK&&blockOK&&b[6]===1&&b[gate]===0;continue;}
  if(capOK&&blockOK){for(const c of region)assert(!b[c]||b[gate]);active||=!!b[6];vacuous||=!b[gate];}
  if(b[6]&&!b[gate]){missingCap||=!capOK&&blockOK;missingBlock||=capOK&&!blockOK;}
}
assert(active&&vacuous&&missingCap&&missingBlock&&secondExit);

// Two separate arms share the same gate. Mix existing and fresh routes
// without changing the coverage rule, and certify just the two used origins.
const forkCtx=context(7),fork=Array(49).fill(0);[3,10,17,22,23,24,25,26].forEach(c=>fork[c]=-1);
for(const imported of [false,true]){
  const floor=C.count({cells:[22,24,26],side:'min',value:1}),premises=imported?[floor,implies(22,24)]:[floor],
    src=S.forkState(S.createState(forkCtx,fork),premises.map(prop=>({kind:'prop',prop})),{scope:'parent'}),
    base=S.forkState(src,[],{scope:'child',imports:premises.map((_,i)=>ref(i+1))}),target={cell:24,value:1},
    steps=findCandidate(forkCtx,base,target,c=>c.steps.at(-1).op===cover&&c.steps.at(-1).claims[0].prop.body.cell===24);
  assert.deepEqual(steps.map(s=>s.op),[...(imported?[]:[op]),op,cover]);
  assert(steps.slice(0,-1).every(s=>s.claims.length===1));
  if(imported)assert(steps.at(-1).premises.some(p=>p.scope==='parent'&&p.id===2));
  let trial=base;for(const step of steps){const e=O.inspectOperator(forkCtx,trial,step);assert(e);trial=S.commitChecked(trial,e);}
  assert.equal(S.snapshot(trial).st[24],1);
}

// Oracle independent of the low-link algorithm: delete each unknown gate,
// then flood from every rim cell. Compare every ordered (origin, gate) pair.
let seed=224624,pairs=0;
const rand=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/2**32);
for(let k=0;k<240;k++){
  const N=3+k%5,board=context(N),g=X.geometry(N),s=Array.from({length:g.n},()=>{const p=rand();return p<.32?0:p<.41?1:-1;});
  const blocked=[];for(let a=0;a<g.n;a++)for(const b of g.adj[a])if(a<b&&rand()<.16)
    blocked.push({prop:C.implies({cell:a,val:1},{cell:b,val:0})});
  const graph=X.mineEdgeGraph(board,s,blocked),want=[],got=[];
  function reach(skip){
    const q=s.flatMap((v,c)=>v!==0&&c!==skip&&g.edge(c)?[c]:[]),seen=new Set(q);
    for(const c of q)for(const u of g.adj[c])if(s[u]!==0&&u!==skip&&!seen.has(u)&&graph.source(c,u)===undefined){seen.add(u);q.push(u);}
    return seen;
  }
  const base=reach(-1);
  for(const gate of base)if(s[gate]===-1){const after=reach(gate);
    for(const c of base)if(s[c]===-1&&c!==gate&&!after.has(c))want.push(c*g.n+gate);}
  for(const {region,gate} of X.mineGateRegions(graph,s,undefined,true)){
    const origins=region.filter(c=>s[c]===-1);if(!origins.length)continue;
    assert(X.mineEdgeBoundary(graph,s,region,gate,origins));got.push(...origins.map(c=>c*g.n+gate));
  }
  assert.deepEqual(got.sort((a,b)=>a-b),want.sort((a,b)=>a-b));pairs+=want.length;
}
assert(pairs>0);
console.log('PASS: 原图八种方位两步正推；跨区域及跨作用域组合、独立布局反例；240 个图逐格删点对照，命中 '+pairs+' 对雷路条件');
