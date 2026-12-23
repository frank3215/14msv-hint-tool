'use strict';
const assert=require('node:assert/strict'),S=require('./proof_state'),O=require('./proof_operators'),K=require('./proof_core'),C=require('./proof_composition');
const rows=['F.F?F1','.42222','..?12F','..F?2F','?.F53?','..FFF?'],facts=Array.from(K.parseRows(6,rows));
const ctx={N:6,n:36,rows,facts,adj:K.buildAdj(6),clues:[{cell:7,value:4},{cell:8,value:2}],outside:true};
const initial=S.createState(ctx,facts),old={cells:[0,6,12,24],side:'exact',value:2},pair={cells:[6,12],side:'exact',value:1};
const ref=(scope,id)=>({kind:'prop',scope,id}),assume=b=>({kind:'prop',prop:C.count(b)});
const parent=S.forkState(initial,[assume(old)],{scope:'parent'});
function apply(state,step){const effect=O.inspectOperator(ctx,state,step);assert(effect,JSON.stringify(step));return S.commitChecked(state,effect);}
const reduced=apply(parent,{kind:'operator',op:'count.reduce-known',premises:[ref('parent',1)],args:{},
  claims:[{id:2,prop:C.count(pair)}],children:[]});
function fork(source){return S.forkState(reduced,[assume({cells:[6],side:'max',value:1}),assume({cells:[12],side:'max',value:1})],
  {scope:'child',imports:[source]});}
function first(state,target,budget){
  const session={workLeft:100000},h=O.generateOperators(ctx,state,{type:'goal',target},session),order=[];
  try{for(let i=0;i<100000;i++){const r=h.advance({workLeft:budget,checksLeft:16});
    if(r.status==='candidate'){order.push(r.candidate.variant);if(r.candidate.variant==='outside-detour')return {p:r.candidate,order};}
    if(r.status==='done')break;
  }}finally{h.close();}
  assert.fail('未生成绕行候选');
}
for(const target of [{cell:13,value:0},{cell:1,value:1}]){
  const cold=first(initial,target,256).p;assert.equal(cold.discoveryEffort,target.value?3:2);
  for(const source of [ref('parent',1),ref('parent',2)]){
    const state=fork(source),{p,order}=first(state,target,1);
    assert.deepEqual(first(state,target,256),{p,order},'极小切片不得改变候选顺序');
    assert.equal(p.discoveryEffort,target.value?2:1);
    const step=p.steps[0];assert.equal(step.op,'bool.outside-detour');assert.deepEqual(step.premises,[source]);
    assert.equal(step.claims[0].id,3);const bad=structuredClone(step);bad.premises[0].scope='child';
    assert(!O.inspectOperator(ctx,state,bad),'父子同号不能互换引用');
    const final=p.steps.reduce(apply,state);assert.equal(S.snapshot(final).st[target.cell],target.value);
  }
}
console.log('PASS: 已有事实/扣已知格/现场差集三条来源、作用域同号隔离、单单位预算与候选次序、1/2/3 步收束');
