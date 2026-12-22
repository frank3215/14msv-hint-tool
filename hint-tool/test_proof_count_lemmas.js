'use strict';
const assert=require('node:assert/strict'),Cases=require('./proof_cases'),Certificate=require('./proof_certificate'),Core=require('./proof_core'),
  Cost=require('./proof_cost'),P=require('./prover'),State=require('./proof_state');
const services={replayNode:Certificate.replayNode,createReplayHandle:Certificate.createReplayHandle},base=['2....2..','........','..5.....',...Array(5).fill('........')],results=[];
for(let t=0;t<8;t++){
  const map=c=>{let r=c>>3,k=c%8;if(t>=4)k=7-k;for(let i=0;i<t%4;i++)[r,k]=[k,7-r];return r*8+k;},grid=Array(64);
  [...base.join('')].forEach((v,c)=>grid[map(c)]=v);
  const rows=Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),cells=[map(11),map(25)].sort((a,b)=>a-b),
    ctx={N:8,n:64,rows,facts:Core.parseRows(8,rows),adj:Core.buildAdj(8),triple:true,
      clues:[{cell:0,value:2},{cell:5,value:2},{cell:18,value:5}].map(q=>({...q,cell:map(q.cell)})),target:{cell:map(3),value:0}},
    bound={cells,side:'exact',value:2};
  const count=Cases.generateBoundProof(ctx,ctx.facts,bound,{ms:1000,work:100000,checks:6000},services);
  assert.equal(count.status,'proved',t+': '+count.error);assert.equal(count.effort,8);
  assert.equal(State.snapshot(count.state).st[cells[0]],-1,'计数引理不会提前写入雷空赋值');
  const checked=Certificate.replayNode(ctx,count.node,State.createState(ctx,ctx.facts,{scope:'root',version:2}),{type:'goal',target:{bound}},[]);
  assert.equal(checked.status,'proved');assert.equal(Cost.fromTrace(ctx,checked.trace).effort,8);
  const node=structuredClone(count.node);node.steps.push({kind:'derive',rule:{type:'count-fill',from:{kind:'prop',scope:'root',id:1}},conclusions:cells.map(cell=>({cell,val:1}))});
  const proof={version:2,N:8,rows,facts:Array.from(ctx.facts),clues:ctx.clues,triple:true,mode:'direct',target:{cell:cells[0],value:1},root:node};
  const verified=P.verifyProof(proof);assert(verified.ok,JSON.stringify(verified.errors));assert.equal(Cost.fromTrace({...ctx,target:proof.target},verified.trace).effort,9);
  assert.match(P.renderProofText(proof),/计数引理/);assert.doesNotMatch(P.renderProofHtml(proof),/undefined|NaN/);
  assert.equal(P.queryProperty({N:8,rows,target:ctx.target,evidence:[...ctx.clues.map(q=>({kind:'clue',...q})),{kind:'triple'}]},cells).min,2);
  for(const mutate of [p=>p.root.steps[0].children[0].assumptions[0].value=2,
    p=>p.root.steps[0].children[0].steps.pop(),p=>p.root.steps[0].claims[0].prop.body.value=1,
    p=>p.root.assumptions.push({kind:'count',cells,value:2})]){
    const fake=structuredClone(proof);mutate(fake);assert(!P.verifyProof(fake).ok,'伪造计数引理必须拒绝');
  }
  const normal=Cases.generateProof(ctx,ctx.facts,ctx.target,{ms:1500,work:200000,checks:12000,maxDepth:1},services);
  assert.notEqual(normal.status,'open');assert(normal.effort<=13);
  const found=normal.stats.countLemmas.find(l=>l.scope==='root'&&l.bound.cells.join(',')===cells.join(',')&&l.bound.value===2);
  assert(found,'普通提示必须自动提出并独立合并该计数引理: '+t);assert.equal(found.effort,8);
  assert.deepEqual(normal.stats.countLemmaFailures,[]);assert(normal.stats.maxDispatchWork<=256);
  results.push({transform:t,countCost:count.effort,normalCost:normal.effort,found:true});
}
// General upper-bound refutation and both alternatives of an interior exact target.
{
  const rows=['0.','..'],ctx={N:2,n:4,rows,facts:Core.parseRows(2,rows),adj:Core.buildAdj(2),clues:[{cell:0,value:0}],target:{cell:1,value:0}};
  const r=Cases.generateBoundProof(ctx,ctx.facts,{cells:[1,2,3],side:'max',value:0},{ms:500,work:10000,checks:1000},services);
  assert.equal(r.status,'proved');assert(r.effort<=2);
  assert.equal(Cases.generateBoundProof(ctx,ctx.facts,{cells:[1,2,3],side:'exact',value:1},{},services).status,'open');
  const one={...ctx,rows:['1.','..'],clues:[{cell:0,value:1}]};one.facts=Core.parseRows(2,one.rows);
  const exact=Cases.generateBoundProof(one,one.facts,{cells:[1,2,3],side:'exact',value:1},{ms:1000,work:20000,checks:2000},services);
  assert.equal(exact.status,'proved');assert.equal(exact.node.steps[0].children.length,2);
  const incomplete=structuredClone(exact.node);incomplete.steps[0].children.pop();
  assert.equal(Certificate.replayNode(one,incomplete,State.createState(one,one.facts),{type:'segment',target:{bound:exact.bound}},[]).status,'open');
}
console.log(JSON.stringify(results));console.log('PASS: 自动计数目标、普通提示引理发现、8种变换、费用、SAT、公共图卡与伪造拒绝');
