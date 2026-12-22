'use strict';
const assert=require('node:assert/strict');
const Cases=require('./proof_cases'),Cost=require('./proof_cost'),State=require('./proof_state');
const Operators=require('./proof_operators'),Certificate=require('./proof_certificate'),Core=require('./proof_core');
const services={replayNode:Certificate.replayNode,createReplayHandle:Certificate.createReplayHandle};
const rows=['2....2..','........','..5.....',...Array(5).fill('........')];
function input(t){
  const map=c=>{let r=c>>3,k=c%8;if(t>=4)k=7-k;for(let i=0;i<t%4;i++)[r,k]=[k,7-r];return r*8+k;};
  const cells=Array(64);[...rows.join('')].forEach((v,c)=>cells[map(c)]=v);
  const transformed=Array.from({length:8},(_,r)=>cells.slice(r*8,r*8+8).join(''));
  return {N:8,n:64,rows:transformed,facts:Core.parseRows(8,transformed),adj:Core.buildAdj(8),triple:true,
    clues:[{cell:0,value:2},{cell:5,value:2},{cell:18,value:5}].map(q=>({...q,cell:map(q.cell)})),target:{cell:map(3),value:0}};
}
// The same ordinary producers and classifier must work in every orientation.
const results=[];
for(let t=0;t<8;t++){
  const ctx=input(t),session=Cases.createSession({ms:1600,work:200000,checks:12000,maxDepth:1,upper:13,structureSlots:2});
  const result=Cases.generateProof(ctx,ctx.facts,ctx.target,{session},services);
  assert.equal(result.status,'refuted','orientation '+t);assert(result.effort<=13);
  assert(['conflict','cases-refuted'].includes(result.node.finish.type));if(result.node.finish.cases)assert.equal(result.node.finish.cases.length,2);
  const replay=Certificate.replayNode(ctx,result.node,State.createState(ctx,ctx.facts,{scope:'root',version:2}),
    {type:'refute'},[{kind:'cell',cell:ctx.target.cell,val:1}]);
  assert.equal(replay.status,'refuted');assert.equal(Cost.fromTrace(ctx,replay.trace).effort,result.effort);
  assert(Object.values(result.stats.maxActiveByDepth).every(n=>n<=2));assert.equal(result.stats.activeStructures,0);
  assert(result.stats.tasks.filter(x=>x.parentId!==null).some(x=>x.work>=256),'children receive actual service');
  assert(result.stats.maxDispatchWork<=256);assert.equal(result.stats.optimal,false);
  results.push({orientation:t,effort:result.effort,work:200000-result.stats.workLeft,split:result.node.finish.split?.cell});
}
// A terminal can use one argument after a three-argument prefix. The effort
// bound must not prevent reaching that terminal, even through initialSteps.
{
  const ctx={N:3,n:9,adj:[[1],[0],[],[],[],[],[],[],[]],clues:[{cell:0,value:0}],triple:false,target:{cell:1,value:0}};
  // Use independently valid, unrelated clue-unit inferences for the prefix.
  ctx.clues=[{cell:0,value:0},{cell:2,value:0},{cell:4,value:0},{cell:6,value:0}];ctx.adj[2]=[3];ctx.adj[4]=[5];ctx.adj[6]=[7];
  const entry=State.createState(ctx,[0,-1,0,-1,0,-1,0,-1,-1],{scope:'root',version:2});
  const prefix=[2,4,6].map(c=>({kind:'derive',rule:{type:'clue-unit',clue:{cell:c,value:0}},conclusions:[{cell:c+1,val:0}]}));
  const session=Cases.createSession({ms:500,work:5000,checks:1000,maxDepth:0,upper:1});
  const r=Cases.searchBranch(ctx,entry,{type:'goal',target:ctx.target},session,services,{initialSteps:prefix});
  assert.equal(r.status,'proved');assert.equal(r.effort,1);
  assert(r.node.steps.length>=4);assert.equal(Certificate.replayNode(ctx,r.node,entry,{type:'goal',target:ctx.target},[]).status,'proved');
}
// The bounded macro resumes from the exact checked revision; a zero slice
// and cancellation do not consume work or invent a proof.
{
  const ctx=input(0),entry=State.createState(ctx,ctx.facts,{scope:'entry',version:2});
  const state=State.forkState(entry,[{kind:'cell',cell:3,val:1}],{scope:'root',imports:[]});
  const session=Cases.createSession({ms:1000,work:20000,checks:1000,propagationWork:5000});
  const handle=Operators.createPropagationHandle(ctx,state,session),before=session.workLeft;
  assert.equal(handle.advance({workLeft:0,checksLeft:0}).status,'paused');assert.equal(session.workLeft,before);
  let r;for(let i=0;i<6000;i++){r=handle.advance({workLeft:1,checksLeft:1});if(r.status!=='paused')break;}
  assert.equal(r.status,'candidate');let next=state;
  for(const step of r.candidate.steps){const checked=Operators.inspectOperator(ctx,next,step);assert(checked);next=State.commitChecked(next,checked);assert(next);}
  assert(State.snapshot(next).facts.some(f=>f.content.side==='exact'&&f.content.cells.join(',')==='10,17'));
  const cancelled=Cases.createSession({ms:1000,work:1000,checks:1000});const h=Operators.createPropagationHandle(ctx,state,cancelled);cancelled.cancelled=true;
  assert.equal(h.advance().status,'done');assert.equal(cancelled.workLeft,1000);
}
console.log(JSON.stringify(results));console.log('PASS: 8 orientations, leased service, necessary terminal costs, macro pause/resume and cancellation');
