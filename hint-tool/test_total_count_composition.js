'use strict';
const assert=require('node:assert/strict'),Search=require('./proof_search'),P=require('./prover'),C=require('./proof_composition'),
  S=require('./proof_state'),O=require('./proof_operators'),R=require('./proof_certificate'),Cases=require('./proof_cases'),
  Cost=require('./proof_cost'),Core=require('./proof_core'),E=require('./engine');
const input={N:8,rows:['2FF322?.','F5FF?FF?','?F5?3?4F','3F?F312F','F44FF3?2','F..4F?F1','?...?33?','....2..F'],
  target:{cell:58,value:0},evidence:[{kind:'triple'},{kind:'total',value:26}]};
function transform(x,t){
  const N=x.N,map=c=>{let r=Math.floor(c/N),k=c%N;if(t>=4)k=N-1-k;for(let i=0;i<t%4;i++)[r,k]=[k,N-1-r];return r*N+k;},grid=[];
  [...x.rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  return {...x,rows:Array.from({length:N},(_,r)=>grid.slice(r*N,(r+1)*N).join('')),target:{...x.target,cell:map(x.target.cell)}};
}
let proof;
for(let t=0;t<8;t++){
  const x=transform(input,t),r=Search.proveHint(x,t?{atomicOnly:true,ms:2000,work:300000,checks:12000,maxDepth:0}:{});
  assert(r.ok,t+': '+r.error);assert(R.verifyProof(r.proof).ok);assert.equal(r.proof.version,2);
  const checked=R.verifyProof(r.proof),ctx={...r.proof,adj:Core.buildAdj(8)};
  assert.equal(Cost.fromTrace(ctx,checked.trace).effort,3,'三次必要论证，与旋转或镜像无关');
  assert.equal(r.proof.root.steps.length,2);assert.deepEqual(r.proof.root.steps.map(s=>s.rule.type),['source-cover','sum']);
  assert.equal(r.proof.root.steps[0].bound.value,1);assert.equal(r.proof.root.steps[1].bound.value,5);
  assert.equal(r.proof.root.finish.conflict.low,6);assert.equal(r.proof.root.finish.conflict.high,5);
  assert.match(P.renderProofText(r.proof),/下界 6 超过上界 5/);assert.doesNotMatch(P.renderProofHtml(r.proof),/undefined|NaN/);
  if(!t)proof=r.proof;
}
const preferred=Search.proveHint(input,{preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});
assert(preferred.ok);assert.equal(preferred.proof.stats.argumentCost,3);assert.equal(preferred.proof.mode,'refutation');
assert.deepEqual(preferred.proof.selection.unmet,['avoidRefutation'],'目标格分类不能掩盖同一反证');
// Independently enumerate all 4096 assignments. A lower total permits the target mine.
const facts=Core.parseRows(8,input.rows),unknown=[...facts.keys()].filter(c=>facts[c]===-1),counts={26:[0,0],25:[0,0]};
for(let bits=0;bits<1<<unknown.length;bits++){
  const st=Array.from(facts);unknown.forEach((c,i)=>st[c]=+(!!(bits&1<<i)));
  const total=st.filter(v=>v===1).length;if(!counts[total]||!E.tripleBlocks(8).every(b=>b.filter(c=>st[c]===1).length<=2))continue;
  counts[total][st[58]]++;
}
assert(counts[26][0]>0);assert.equal(counts[26][1],0);assert(counts[25][1]>0);
for(const mutate of [p=>p.total=25,p=>p.triple=false,p=>p.root.steps[0].bound.value=0,
  p=>p.root.steps[1].rule.from[0].scope='sibling',p=>p.root.finish.conflict.low=7,
  p=>p.root.steps[1].rule.from[1]={kind:'capacity',cells:[49]}]){
  const bad=structuredClone(proof);mutate(bad);assert(!R.verifyProof(bad).ok);
}
// Move a known mine into a safe cell: total debit updates without coordinate-specific logic.
const changed=structuredClone(proof),board=[...changed.rows.join('')];board[8]='?';board[6]='F';
changed.rows=Array.from({length:8},(_,r)=>board.slice(r*8,(r+1)*8).join(''));changed.facts=Array.from(Core.parseRows(8,changed.rows));
assert(R.verifyProof(changed).ok);board[6]='?';changed.rows=Array.from({length:8},(_,r)=>board.slice(r*8,(r+1)*8).join(''));
changed.facts=Array.from(Core.parseRows(8,changed.rows));assert(!R.verifyProof(changed).ok);
// Real count Props, physical capacity padding and an ordinary exact whole compose without clues or T.
{
  const ctx={N:4,n:16,clues:[],adj:Core.buildAdj(4)},st=[-1,-1,-1,-1,...Array(12).fill(0)],
    assumptions=[[[0,1],1],[[1,2],1],[[0,2,3],2],[[0,1,2,3],3]].map(([cells,value],i)=>
      ({kind:'prop',prop:C.count({cells,side:i===3?'exact':'max',value})})),
    initial=S.createState(ctx,st),state=S.forkState(initial,assumptions,{scope:'root/test'}),
    handle=O.createPropagationHandle(ctx,state,Cases.createSession({ms:1000,work:20000,checks:1000}));
  let r;do{r=handle.advance({workLeft:256,checksLeft:16});}while(r.status==='paused');
  assert.equal(r.status,'candidate');assert(r.candidate.steps.some(s=>s.rule.type==='source-cover'&&s.bound.value===2));
  let next=state;for(const step of r.candidate.steps){const effect=O.inspectOperator(ctx,next,step);assert(effect);next=S.commitChecked(next,effect);}
  assert.equal(O.getConflict(ctx,next).type,'bound-pair-conflict');
  const padded={kind:'operator',op:'count.source-cover',premises:[1,2,3].map(id=>({scope:'root/test',id}))
    .concat({kind:'capacity',cells:[3]}),args:{replacements:[]},claims:[{id:5,prop:C.count({cells:[0,1,2,3],side:'max',value:2})}],children:[]};
  const effect=O.inspectOperator(ctx,state,padded);assert(effect,'capacity 仍可显式与 Prop 组合');
  assert.equal(O.getConflict(ctx,S.commitChecked(state,effect)).type,'bound-pair-conflict');
}
// Canonical total sources can be placed in a refute, followed by a source and fill.
{
  const ctx={N:2,n:4,rows:['..','..'],facts:[-1,-1,-1,-1],clues:[],adj:Core.buildAdj(2),total:0},
    atom=(op,id,prop,premises)=>({kind:'operator',op,premises,args:{},claims:[{id,prop}],children:[]}),
    src=atom('count.source',1,C.count({cells:[0,1,2,3],side:'exact',value:0}),[{kind:'total'}]),
    fill={...atom('count.fill',2,C.bool(0,0),[{scope:'root',id:1}]),
      claims:[0,1,2,3].map(cell=>({id:cell+2,prop:C.bool(cell,0)}))};
  const initial=S.createState(ctx,ctx.facts),a=O.inspectOperator(ctx,initial,src);assert(a);const state=S.commitChecked(initial,a);
  assert(O.inspectOperator(ctx,state,fill));assert.equal(Cost.advance(Cost.create(ctx,S.snapshot(initial)),src,a).used.size,0);
  const bad=structuredClone(src);bad.premises[0].value=1;assert.equal(O.inspectOperator(ctx,initial,bad),null);
  for(const mode of [{wall:true},{multi:true},{liar:true}]){const special={...ctx,...mode};assert.equal(O.inspectOperator(special,S.createState(special,ctx.facts),src),null);}
  const child=structuredClone(proof.root);child.scope='root/refute:0';child.steps.forEach(s=>s.rule.from.forEach(r=>{if(r.scope)r.scope=child.scope;}));
  child.finish.conflict.upper.scope=child.scope;
  const lemma=C.refute(1,C.bool(58,0),[child]),p={...proof,mode:'direct',root:{scope:'root',imports:[],assumptions:[],steps:[lemma],finish:{type:'goal'}}};
  assert(R.verifyProof(p).ok);assert.match(P.renderProofText(p),/引理得证/);
}
// The total consumes previous deductions and the actual branch assumption, even in v1.
{
  const ctx={N:2,n:4,total:1,clues:[{cell:0,value:1}],adj:[[1],[],[],[]]},st=[0,-1,-1,0],
    first={kind:'derive',rule:{type:'clue-unit',clue:{cell:0}},conclusions:[{cell:1,val:1}]},
    last={kind:'derive',rule:{type:'total-unit'},conclusions:[{cell:2,val:0}]},
    ledger=Cost.advance(Cost.advance(Cost.create(ctx,{st}),first),last);
  assert.equal(ledger.cells.get(2).arguments.size,2);
  const conflict=Cost.terminal(Cost.assume(Cost.advance(Cost.create(ctx,{st}),first),[{kind:'cell',cell:2,val:1}]),{type:'total-conflict'});
  assert.equal(conflict.arguments.size,2);assert.equal(conflict.assumptions.size,1);
}
console.log('PASS: 总雷数短证八种变换、独立枚举、数字/旗变化、伪证拒绝、Prop容量补齐、可组合反证与总数费用依赖');
