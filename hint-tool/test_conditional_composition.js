'use strict';
const assert=require('node:assert/strict'),C=require('./proof_composition'),S=require('./proof_state'),O=require('./proof_operators'),
  R=require('./proof_certificate'),Core=require('./proof_core'),P=require('./prover'),Cost=require('./proof_cost'),Count=require('./count_bounds'),View=require('./proof_view');
const ref=(id,scope='root/unit')=>({kind:'prop',scope,id}),atom=(op,id,prop,premises)=>
  ({kind:'operator',op,args:{},claims:[{id,prop}],premises,children:[]}),imp=(a,av,b,bv)=>C.implies({cell:a,val:av},{cell:b,val:bv});
const ctx={N:3,n:9,clues:[],adj:Core.buildAdj(3)},st=Array(9).fill(-1),counts=[
  {cells:[0,1],side:'max',value:1},{cells:[1,2],side:'min',value:1},
  {cells:[3,4],side:'max',value:1},{cells:[2,3],side:'min',value:1},{cells:[0,4],side:'min',value:1}];
const initial=S.forkState(S.createState(ctx,st),counts.map(b=>({kind:'prop',prop:C.count(b)})),{scope:'root/unit'}),steps=[
  atom('bool.count-implication',6,imp(0,1,1,0),[ref(1)]),atom('bool.count-implication',7,imp(1,0,2,1),[ref(2)]),
  atom('bool.count-implication',8,imp(4,1,3,0),[ref(3)]),atom('bool.count-implication',9,imp(3,0,2,1),[ref(4)]),
  atom('bool.transitive',10,imp(0,1,2,1),[ref(6),ref(7)]),atom('bool.transitive',11,imp(4,1,2,1),[ref(8),ref(9)]),
  atom('bool.cover',12,C.bool(2,1),[ref(5),ref(10),ref(11)])];
let state=initial,ledger=Cost.create(ctx,S.snapshot(initial));const before=[];
for(const step of steps){before.push(state);const effect=O.inspectOperator(ctx,state,step);assert(effect,step.op);
  ledger=Cost.advance(ledger,step,effect);state=S.commitChecked(state,effect);assert(state);}
assert.equal(S.snapshot(state).st[2],1);assert.equal(ledger.cells.get(2).arguments.size,7);
// Independently enumerate every assignment satisfying the arbitrary count Props.
let models=0;for(let bits=0;bits<32;bits++)if(counts.every(f=>{
  const n=f.cells.reduce((sum,c)=>sum+(bits>>c&1),0);return f.side==='min'?n>=f.value:n<=f.value;
})){models++;assert.equal(bits>>2&1,1);}assert(models>0);
const apply=atom('bool.apply',12,C.bool(2,1),[ref(10)]),branch=S.forkState(before[6],[{kind:'cell',cell:0,val:1}],
  {scope:'root/unit/branch',imports:[ref(10)]});
assert.equal(O.inspectOperator(ctx,before[6],apply),null,'前提未成立不能应用');
const effect=O.inspectOperator(ctx,branch,{...apply,claims:[{id:1,prop:C.bool(2,1)}]});assert(effect);assert.deepEqual(effect.reads,[{cell:0,val:1}]);
assert.equal(S.snapshot(S.commitChecked(branch,effect)).st[2],1);
for(const [index,mutate]of [[0,s=>s.claims[0].prop.body.then.val=1],[4,s=>s.premises[1]=ref(8)],
  [6,s=>s.premises.pop()],[0,s=>s.premises[0].scope='sibling']]){
  const bad=structuredClone(steps[index]);mutate(bad);assert.equal(O.inspectOperator(ctx,before[index],bad),null);}
const generated=O.generateOperators(ctx,before[6],{type:'goal',target:{cell:2,value:1}});let found=false;
for(let i=0;i<1000;i++){const r=generated.advance({workLeft:256,checksLeft:16});
  if(r.status==='done')break;if(r.status==='candidate'&&r.candidate.steps.some(s=>s.op==='bool.cover')){found=true;break;}}
generated.close();assert(found,'已有条件事实可以在原搜索队列中自动组合');
function discovers(state,op){
  const handle=O.generateOperators(ctx,state,{type:'goal',target:{cell:2,value:1}});let found=false;
  try{for(let i=0;i<1000;i++){const r=handle.advance({workLeft:256,checksLeft:16});
    if(r.status==='done')break;if(r.status==='candidate'&&r.candidate.steps.some(s=>s.op===op)){found=true;break;}}}
  finally{handle.close();}return found;
}
assert(discovers(before[4],'bool.transitive'),'两段已有条件能自动串联');
assert(discovers(branch,'bool.apply'),'已成立条件能自动应用');
// Check every accepted count implication against all three-cell truth assignments.
const countCheck=C.registry.operators['bool.count-implication'].check,coverCheck=C.registry.operators['bool.cover'].check;
let accepted=0;
for(const side of ['min','max','exact'])for(let value=0;value<=3;value++){
  const f={cells:[0,1,2],side,value};
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(a!==b)for(const av of [0,1])for(const bv of [0,1]){
    const p=imp(a,av,b,bv),step=atom('bool.count-implication',1,p,[]);
    if(!countCheck(ctx,{st}, {step,claims:step.claims,premises:[{prop:C.count(f),fact:f}]}))continue;
    accepted++;for(let bits=0;bits<8;bits++){
      const n=[0,1,2].reduce((sum,c)=>sum+(bits>>c&1),0),satisfies=side==='min'?n>=value:side==='max'?n<=value:n===value;
      if(satisfies&&(bits>>a&1)===av)assert.equal(bits>>b&1,bv,'条件推导必须满足真值表');
    }
  }
}
assert(accepted>0);
// A lower bound k only needs to cover all but fewer than k possible mines.
for(let k=1;k<=3;k++)for(let mask=1;mask<8;mask++){
  const f={cells:[0,1,2],side:'min',value:k},routes=f.cells.filter(c=>mask>>c&1).map(c=>imp(c,1,3,1)),
    step=atom('bool.cover',1,C.bool(3,1),[]),premises=[{prop:C.count(f),fact:f},...routes.map(prop=>({prop}))],
    ok=coverCheck(ctx,{st},{step,claims:step.claims,premises});
  assert.equal(ok,3-routes.length<k);
  if(ok)for(let bits=0;bits<16;bits++)if(f.cells.reduce((sum,c)=>sum+(bits>>c&1),0)>=k&&
    routes.every(p=>(bits>>p.body.when.cell&1)===0||(bits>>3&1)===1))assert.equal(bits>>3&1,1);
}
const partial=S.forkState(S.createState(ctx,st),[
  C.count({cells:[0,1,3],side:'min',value:2}),imp(0,1,2,1),imp(1,1,2,1)
].map(prop=>({kind:'prop',prop})),{scope:'root/unit'}),partialStep=atom('bool.cover',4,C.bool(2,1),[ref(1),ref(2),ref(3)]);
assert(O.inspectOperator(ctx,partial,partialStep));assert(discovers(partial,'bool.cover'));
// Projection accepts ordinary count Props and refuses a fabricated subset or value.
const project={...atom('count.project',6,C.count({cells:[0],side:'max',value:1}),[ref(1)])};
assert(O.inspectOperator(ctx,initial,project));const forged=structuredClone(project);forged.claims[0].prop.body.value=0;
assert.equal(O.inspectOperator(ctx,initial,forged),null);forged.claims[0].prop.body.cells=[8];forged.claims[0].prop.body.value=1;
assert.equal(O.inspectOperator(ctx,initial,forged),null);
// The implication theory also composes with the existing refutation operator.
{
  const rows=['1F','.?'],facts=Array.from(Core.parseRows(2,rows)),p=imp(1,1,2,0),
    child={scope:'root/refute:0',imports:[],assumptions:[{kind:'cell',cell:1,val:1},{kind:'cell',cell:2,val:1}],
      steps:[],finish:{type:'conflict',conflict:{type:'clue-conflict',clue:{cell:0}}}},
    proof={N:2,rows,facts,clues:[{cell:0,value:1}],version:2,mode:'direct',target:{cell:2,value:0},
      root:{scope:'root',imports:[],assumptions:[],steps:[C.refute(1,p,[child]),
        atom('bool.apply',2,C.bool(2,0),[ref(1,'root')])],finish:{type:'goal'}}};
  const checked=R.verifyProof(proof);assert(checked.ok,checked.errors.join(';'));assert.match(P.renderProofText(proof),/条件引理/);
  assert.doesNotMatch(P.renderProofHtml(proof),/undefined|NaN/);
  const bad=structuredClone(proof);bad.root.steps[0].children[0].assumptions.pop();assert(!R.verifyProof(bad).ok);
}
// The first recent short proof is now a composition of four independently checked atoms.
const input={N:8,rows:['........','........','........','.....F..','.....432','.....3F3','....4?FF','.....F4F'],
  evidence:[{kind:'clue',cell:45,value:3},{kind:'clue',cell:52,value:4},{kind:'triple'}],target:{cell:36,value:0}};
function transform(x,t){const N=x.N,map=c=>{let r=Math.floor(c/N),k=c%N;if(t>=4)k=N-1-k;
  for(let i=0;i<t%4;i++)[r,k]=[k,N-1-r];return r*N+k;},board=[];[...x.rows.join('')].forEach((v,c)=>board[map(c)]=v);
  return {...x,rows:Array.from({length:N},(_,r)=>board.slice(r*N,(r+1)*N).join('')),
    evidence:x.evidence.map(e=>e.kind==='clue'?{...e,cell:map(e.cell)}:e),target:{...x.target,cell:map(x.target.cell)}};}
for(let t=0;t<8;t++){
  const x=transform(input,t),context={...x,facts:Array.from(Core.parseRows(8,x.rows)),clues:x.evidence.filter(e=>e.kind==='clue')
    .map(({cell,value})=>({cell,value})),adj:Core.buildAdj(8),triple:true},root=O.proveImplicationCover(context,context.facts,x.target);
  assert(root);assert.deepEqual(root.steps.map(s=>s.op||s.rule.type),['remainder','bool.count-implication','bool.count-implication','bool.cover']);
  const proof={...context,version:2,mode:'direct',root},checked=R.verifyProof(proof);assert(checked.ok,checked.errors.join(';'));
  assert.equal(Cost.fromTrace(context,checked.trace).effort,4);assert.match(P.renderProofText(proof),/至少有 1 颗雷/);
  assert.equal((P.renderProofHtml(proof).match(/data-proof-title=/g)||[]).length,2,'原子步骤与展示页数分离');
  if(!t){
    const original=View.createProofWriter;let rendered=[];
    View.createProofWriter=ctx=>{const writer=original(ctx),card=writer.card;
      writer.card=spec=>{const result=card(spec);rendered.push(result);return result;};return writer;};
    try{P.renderProofHtml(proof);const htmlCards=rendered;rendered=[];P.renderProofText(proof);
      assert.deepEqual(rendered.map(c=>[c.title,c.text]),htmlCards.map(c=>[c.title,c.text]));
      assert.equal(htmlCards.length,2);assert.equal(htmlCards[0].after[x.target.cell],-1);assert.equal(htmlCards[1].after[x.target.cell],0);
    }finally{View.createProofWriter=original;}
    const [floor,a,b,end]=root.steps,plan=R.planCountCards(root.steps,'root');
    assert(plan.get(a).hidden&&plan.get(b).hidden&&!plan.get(end).hidden);
    const protectedPlan=R.planCountCards(root.steps,'root',new Set([JSON.stringify(['prop','root',a.claims[0].id])]));
    assert(!protectedPlan.has(a)&&!protectedPlan.has(b),'跨分支导入的条件必须保留生产卡');
    const reused=R.planCountCards([...root.steps,atom('bool.transitive',20,imp(43,1,36,0),
      [{scope:'root',id:a.claims[0].id},{scope:'root',id:b.claims[0].id}])],'root');
    assert(!reused.has(a)&&!reused.has(b),'后续复用的条件必须保留生产卡');
    const trace=structuredClone(checked.trace),child={...structuredClone(trace),scope:'root/branch',
      imports:[{scope:'root',id:a.claims[0].id}],steps:[],children:[],finish:{type:'goal'}};
    trace.children=[{trace:child}];const cards=R.planProofCards(trace);
    assert(cards.some(card=>card.step?.claims?.[0]?.id===a.claims[0].id),'公共计划必须保护省略kind的导入引用');
  }
}
const result=P.proveHint(input,{preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);
assert(result.proof.root.steps.some(s=>s.op==='bool.cover'));assert.equal(result.proof.stats.argumentCost,4);
const unconstrained=P.proveHint(input);assert(unconstrained.ok);assert(R.verifyProof(unconstrained.proof).ok);
assert.equal(unconstrained.proof.stats.argumentCost,3,'未设置偏好时允许选用更省论证的反证');
const context={...input,clues:input.evidence.filter(e=>e.kind==='clue'),triple:true,adj:Core.buildAdj(8)},
  legacy=Count.proveDeficitCover(context,Core.parseRows(8,input.rows),input.target);
assert(Cost.fromNode(context,Core.parseRows(8,input.rows),legacy).effort>=5,'旧复合覆盖必须计入饱和、应用、另一条路径与收束论证');
console.log('PASS: 任意计数Prop→条件→串联/应用/部分覆盖、自动组合、真值表、投影、伪证/作用域拒绝、条件反证、八种变换、图卡复用与导入保护');
