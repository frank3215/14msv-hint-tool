'use strict';
const assert=require('node:assert/strict'),Search=require('./proof_search'),Operators=require('./proof_operators'),
  Certificate=require('./proof_certificate'),Composition=require('./proof_composition'),State=require('./proof_state'),
  Core=require('./proof_core'),Cost=require('./proof_cost'),Prover=require('./prover'),View=require('./proof_view');
const input={N:8,rows:['........','........','......F.','......5.','....5.3.','.....12?','...4....','........'],
  evidence:[{kind:'clue',cell:36,value:5},{kind:'clue',cell:45,value:1},{kind:'triple'}],target:{cell:15,value:0}};
function transform(x,t){
  const N=x.N,map=c=>{let r=Math.floor(c/N),k=c%N;if(t>=4)k=N-1-k;
    for(let i=0;i<t%4;i++)[r,k]=[k,N-1-r];return r*N+k;},grid=[];
  [...x.rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  return {...x,rows:Array.from({length:N},(_,r)=>grid.slice(r*N,(r+1)*N).join('')),
    evidence:x.evidence.map(e=>e.kind==='clue'?{...e,cell:map(e.cell)}:e),target:{...x.target,cell:map(x.target.cell)}};
}
let proof;
for(let t=0;t<8;t++){
  const result=Search.proveHint(transform(input,t));assert(result.ok,t+': '+result.error);
  const p=result.proof,checked=Certificate.verifyProof(p);
  assert(checked.ok);assert.equal(p.version,2);assert.equal(p.mode,'direct');
  assert.deepEqual(p.root.steps.map(s=>s.op||s.rule.type),['remainder','count.local-layout','triple-unit']);
  assert.equal(p.root.steps[0].bound.value,4);assert.equal(p.root.steps[0].bound.cells.length,5);
  assert.equal(Cost.fromTrace({...p,adj:Core.buildAdj(8)},checked.trace).effort,3);
  assert.match(Prover.renderProofText(p),/这 5 格只有一种排法/);
  assert.doesNotMatch(Prover.renderProofText(p),/假设|分类|情况|没有需要扣除/);
  assert.doesNotMatch(Prover.renderProofHtml(p),/undefined|NaN/);
  if(!t)proof=p;
}
{
  const original=View.createProofWriter;let cards=[];
  View.createProofWriter=ctx=>{const writer=original(ctx),card=writer.card;
    writer.card=spec=>{const result=card(spec);cards.push(result);return result;};return writer;};
  try{Prover.renderProofHtml(proof);const htmlCards=cards;cards=[];Prover.renderProofText(proof);
    assert.deepEqual(cards.map(c=>[c.title,c.text]),htmlCards.map(c=>[c.title,c.text]));
    assert.deepEqual(htmlCards.map(c=>c.after[input.target.cell]),[-1,-1,0]);
  }finally{View.createProofWriter=original;}
}
// Enumerate every physical layout of the five cells independently of the operator.
const cells=[27,28,29,35,43],valid=[];
for(let bits=0;bits<32;bits++){
  const mines=cells.filter((_,i)=>bits>>i&1);
  if(mines.length>=4&&![[27,28,29],[27,35,43]].some(line=>line.every(c=>mines.includes(c))))valid.push(mines);
}
assert.deepEqual(valid,[[28,29,35,43]]);
for(const mutate of [p=>p.root.steps[0].bound.value=5,p=>p.root.steps[0].bound.cells.push(15),
  p=>p.root.steps[1].claims[0].prop.body.val=1,p=>p.root.steps[1].premises.pop(),
  p=>p.root.steps[1].premises[0].scope='sibling',p=>p.triple=false,p=>p.clues[1].value=2]){
  const bad=structuredClone(proof);mutate(bad);assert(!Certificate.verifyProof(bad).ok,'拒绝伪证');
}
// The checker also composes arbitrary count Props, without clues or triple rules.
{
  const ctx={N:2,n:4,adj:Core.buildAdj(2),clues:[]},st=Array(4).fill(-1),
    assumptions=[{cells:[0,1,2],side:'exact',value:1},{cells:[0,1],side:'max',value:0}]
      .map(body=>({kind:'prop',prop:Composition.count(body)})),
    state=State.forkState(State.createState(ctx,st),assumptions,{scope:'root/local'}),
    step={kind:'operator',op:'count.local-layout',premises:[1,2].map(id=>({scope:'root/local',id})),
      args:{cells:[0,1,2]},claims:[{id:3,prop:Composition.bool(2,1)}],children:[]};
  assert(Operators.inspectOperator(ctx,state,step));
  const wrong=structuredClone(step);wrong.claims[0].prop.body.val=0;assert.equal(Operators.inspectOperator(ctx,state,wrong),null);
  wrong.claims[0].prop.body.val=1;wrong.premises[0].scope='root/other';assert.equal(Operators.inspectOperator(ctx,state,wrong),null);
  const impossible=State.forkState(State.createState(ctx,st),[
    {kind:'prop',prop:Composition.count({cells:[0],side:'exact',value:0})},
    {kind:'prop',prop:Composition.count({cells:[0],side:'exact',value:1})}],{scope:'root/local'});
  assert.equal(Operators.inspectOperator(ctx,impossible,{...step,args:{cells:[0]},claims:[{id:3,prop:Composition.bool(0,0)}]}),null);
  assert.equal(Composition.localLayouts(Array.from({length:9},(_,i)=>i),[{cells:[0],side:'exact',value:0}]),null);
}
// Multiple valid layouts may agree on a cell; presentation must say so precisely.
{
  const rows=['0.','..'],facts=Array.from(Core.parseRows(2,rows)),
    proof={N:2,rows,facts,clues:[{cell:0,value:0}],version:2,mode:'direct',target:{cell:1,value:0},
      root:{scope:'root',imports:[],assumptions:[],steps:[
        {kind:'operator',op:'count.project',premises:[{kind:'clue',cell:0}],args:{},
          claims:[{id:1,prop:Composition.count({cells:[1],side:'max',value:0})}],children:[]},
        {kind:'operator',op:'count.local-layout',premises:[{scope:'root',id:1}],args:{cells:[1,2,3]},
          claims:[{id:2,prop:Composition.bool(1,0)}],children:[]}
      ],finish:{type:'goal'}}};
  assert(Certificate.verifyProof(proof).ok);
  assert.match(Prover.renderProofText(proof),/共有 4 种合法排法；每种排法中/);
  assert.doesNotMatch(Prover.renderProofHtml(proof),/只有一种排法|undefined|NaN/);
}
// A compound capacity conflict must include the arithmetic hidden inside it.
const refuted=Search.proveHint(input,{preferences:{forceRefutation:true}});assert(refuted.ok);
assert(refuted.proof.stats.argumentCost>=3);
console.log('PASS: 八种变换默认三步短证、独立穷举、伪证与作用域拒绝、通用计数组合、复合矛盾费用');
