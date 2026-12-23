'use strict';
const assert=require('node:assert/strict'),Core=require('./proof_core'),P=require('./prover'),Linear=require('./linear_bounds'),
  C=require('./proof_composition'),O=require('./proof_operators'),S=require('./proof_state'),Cost=require('./proof_cost');
const fixtures=[
  {name:'4+4−1−1',rows:['..4..','.....','1...1','.....','..4..'],mines:[1,3,7,17,21,23],empty:[5,9,11,13,15,19],models:64},
  {name:'5+6−2−3',rows:['.....','.2.5.','.....','.6.3.','.....'],mines:[3,4,9,15,20,21],empty:[0,1,5,19,23,24],models:20},
  {name:'八个2',rows:['.....','.222.','.2.2.','.222.','.....'],mines:[],empty:[0,2,4,10,14,20,22,24],models:3},
];
function input(f,t=0,N=5,offset=0){
  const map=c=>{let r=Math.floor(c/5),k=c%5;if(t>=4)k=4-k;for(let i=0;i<t%4;i++)[r,k]=[k,4-r];return (r+offset)*N+k+offset;},
    cells=Array(N*N).fill('?');[...f.rows.join('')].forEach((v,c)=>cells[map(c)]=v);
  const rows=Array.from({length:N},(_,r)=>cells.slice(r*N,(r+1)*N).join('')),
    evidence=cells.flatMap((v,cell)=>/\d/.test(v)?[{kind:'clue',cell,value:+v}]:[]);
  return {N,rows,evidence,mines:f.mines.map(map),empty:f.empty.map(map),map};
}
const context=x=>({...x,n:x.N*x.N,facts:Core.parseRows(x.N,x.rows),adj:Core.buildAdj(x.N),clues:x.evidence.filter(e=>e.kind==='clue')});
function enumerate(f){
  const x=input(f),ctx=context(x),cells=Array.from(ctx.facts).flatMap((v,c)=>v===-1?[c]:[]),index=new Map(cells.map((c,i)=>[c,i])),
    constraints=ctx.clues.map(q=>({cells:ctx.adj[q.cell].filter(c=>index.has(c)),value:q.value}));
  let models=0,all=2**cells.length-1,any=0;
  for(let bits=0;bits<2**cells.length;bits++)if(constraints.every(q=>q.cells.reduce((n,c)=>n+(bits>>index.get(c)&1),0)===q.value)){
    models++;all&=bits;any|=bits;
  }
  assert.equal(models,f.models);assert.deepEqual(cells.filter(c=>all>>index.get(c)&1),f.mines);
  assert.deepEqual(cells.filter(c=>!(any>>index.get(c)&1)),f.empty);
}
function verifyShort(x,cell,value){
  const r=P.proveHint({...x,target:{cell,value}});assert(r.ok,r.error);assert(r.proof.verified);
  assert.deepEqual(P.proofComplexity(r.proof),{steps:1,branches:0});assert.equal(r.proof.stats.argumentCost,1);
  assert.equal(r.proof.root.steps[0].op,'bool.count-combination');
  const assignments=C.claimAssignments(r.proof.root.steps[0].claims);
  assert(assignments.some(a=>a.cell===cell&&a.val===value));
  assert(assignments.every(a=>(a.val?x.mines:x.empty).includes(a.cell)));
  const text=P.renderProofText(r.proof),html=P.renderProofHtml(r.proof);
  assert.match(text,/按出现次数抵消/);assert.doesNotMatch(text+' '+html,/undefined|NaN|分支假设|分类讨论/);
  assert.equal((html.match(/data-proof-title/g)||[]).length,1);return r.proof;
}
function main(){
  fixtures.forEach(enumerate);let targets=0;
  for(const f of fixtures)for(let t=0;t<8;t++){
    const x=input(f,t);for(const [value,cells]of [[1,x.mines],[0,x.empty]])for(const c of cells){verifyShort(x,c,value);targets++;}
  }
  // Translation with a safe border changes coordinates, not the arithmetic.
  for(const f of fixtures){const x=input(f,3,7,1);verifyShort(x,[...x.mines,...x.empty][0],x.mines.length?1:0);}
  // Numeric changes and known mines must be read from the current revision.
  const f={...fixtures[0],rows:fixtures[0].rows.map(r=>r.replace(/4/g,'3').replace(/1/g,'0'))},x=input(f),ctx=context(x),target={cell:1,value:1},
    step=O.proveClueCombination(ctx,ctx.facts,target);assert(step);assert(P.verifyProof({...ctx,facts:Array.from(ctx.facts),version:2,mode:'direct',target,root:step}).ok);
  const original=input(fixtures[0]),proof=verifyShort(original,3,1),flagged={...original,rows:original.rows.slice()},row=[...flagged.rows[0]];row[1]='F';flagged.rows[0]=row.join('');
  const known=context(flagged),node=O.proveClueCombination(known,known.facts,{cell:3,value:1});assert(node);
  assert(!C.claimAssignments(node.steps[0].claims).some(a=>a.cell===1));
  assert(P.verifyProof({...known,facts:Array.from(known.facts),version:2,mode:'direct',target:{cell:3,value:1},root:node}).ok);
  for(const mutate of [p=>p.root.steps[0].claims[0].prop.body.val^=1,p=>p.root.steps[0].args.signs[0]*=-1,
    p=>p.root.steps[0].premises.pop(),p=>p.root.steps[0].premises[0].cell=0,
    p=>{p.rows[0]='..3..';p.clues.find(q=>q.cell===2).value=3;},p=>p.multi=true,p=>p.liar=true,p=>p.wall=true]){
    const bad=structuredClone(proof);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
  // Count Props can feed the operator and its Boolean conclusions can feed
  // later atoms. Known cell reads retain their branch assumptions.
  const arbitrary={N:2,n:4,clues:[],adj:Core.buildAdj(2)},counts=[{cells:[0,1,2],side:'exact',value:2},{cells:[1,2,3],side:'exact',value:1}],
    initial=S.forkState(S.createState(arbitrary,Array(4).fill(-1)),counts.map(b=>({kind:'prop',prop:C.count(b)})),{scope:'root/test'}),
    atom={kind:'operator',op:'bool.count-combination',args:{signs:[1,-1]},premises:[1,2].map(id=>({kind:'prop',scope:'root/test',id})),
      claims:[{id:3,prop:C.bool(0,1)},{id:4,prop:C.bool(3,0)}],children:[]},effect=O.inspectOperator(arbitrary,initial,atom);
  assert(effect);assert.deepEqual(S.snapshot(S.commitChecked(initial,effect)).st,[1,-1,-1,0]);
  assert.equal(Cost.advance(Cost.create(arbitrary,S.snapshot(initial)),atom,effect).cells.get(0).arguments.size,1);
  const badScope=structuredClone(atom);badScope.premises[0].scope='sibling';assert.equal(O.inspectOperator(arbitrary,initial,badScope),null);
  const branch=S.forkState(initial,[{kind:'cell',cell:0,val:1}],{scope:'root/test/branch',imports:atom.premises}),
    tail={...atom,claims:[{id:1,prop:C.bool(3,0)}]},checked=O.inspectOperator(arbitrary,branch,tail);assert(checked);
  assert.deepEqual(checked.reads,[{cell:0,val:1}]);
  const branchLedger=Cost.assume(Cost.create(arbitrary,S.snapshot(initial)),[{kind:'cell',cell:0,val:1}],S.snapshot(branch).scope);
  assert(Cost.advance(branchLedger,tail,checked).cells.get(3).assumptions.size>0);
  // Independent signed-form checker agrees with the new atomic checker.
  const sum=C.combineCounts(counts,[1,-1],{st:Array(4).fill(-1)});assert.deepEqual(Linear.fill(sum.form),sum.items);
  assert.equal(C.combineCounts([{...counts[0],side:'max'},counts[1]],[1,-1],{st:Array(4).fill(-1)}),null);
  // Pause/resume uses the shared work lease, and cancellation consumes none.
  const ring=context(input(fixtures[2])),state=S.createState(ring,ring.facts),session={workLeft:100000,checksLeft:1000},
    handle=O.generateOperators(ring,state,{type:'goal',target:{cell:0,value:0}},session),before=session.workLeft;
  assert.equal(handle.advance({workLeft:0,checksLeft:0}).status,'paused');assert.equal(session.workLeft,before);
  let found=false;for(let i=0;i<2000;i++){const r=handle.advance({workLeft:256,checksLeft:16});
    if(r.status==='done')break;if(r.status==='candidate'&&r.candidate.steps.some(s=>s.op==='bool.count-combination')){found=true;break;}}
  handle.close();assert(found,'八线索组合必须能从统一算子队列自动发现');
  const cancelled={workLeft:1000,checksLeft:100,cancelled:true},h=O.generateOperators(ring,state,{type:'goal',target:{cell:0,value:0}},cancelled);
  assert.equal(h.advance().status,'done');assert.equal(cancelled.workLeft,1000);
  assert.deepEqual([...Linear.clueCombinationCandidates(ring,ring.facts,{cell:0,value:0},{work:0})].filter(Boolean),[]);
  console.log('PASS: '+targets+' 个旋转/镜像目标均默认 1 卡 0 分支；独立全布局、平移、数值变化、已知雷扣减、伪证、Prop组合、队列暂停与取消');
}
if(require.main===module)main();
module.exports={fixtures,input};
