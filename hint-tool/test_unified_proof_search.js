'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const Search=require('./proof_search'),Certificate=require('./proof_certificate'),State=require('./proof_state'),Cases=require('./proof_cases');

// A displayed number is only a safe cell when it is not selected as evidence.
{
  const input = {N:2, rows:['0F','..'], target:{cell:2,value:0}};
  for (const atomicOnly of [false, true]) {
    for (const value of [0, 1]) {
      const result = Search.proveHint({...input, evidence:[{kind:'clue',cell:0,value:0}], target:{...input.target,value}}, {atomicOnly});
      assert.equal(result.ok, false);
      assert.match(result.error, /盘面事实与提示证据互相矛盾/);
    }
    const result = Search.proveHint({...input, evidence:[{kind:'total',value:1}]}, {atomicOnly});
    assert(result.ok, result.error);
    assert(Certificate.verifyProof(result.proof).ok);
  }
}

const fixtures=require('./unified_proof_fixtures.json').filter(f=>!process.env.UNIFIED_PROOF_FIXTURE||f.name===process.env.UNIFIED_PROOF_FIXTURE);
const turns=process.argv.includes('--transforms')?8:1;
const out=process.env.UNIFIED_PROOF_OUTPUT||'/tmp/14msv-unified-proof-search';fs.mkdirSync(out,{recursive:true});
function transform(f,index){
  const N=f.N,map=c=>{let r=Math.floor(c/N),k=c%N;if(index>=4)k=N-1-k;for(let t=0;t<index%4;t++)[r,k]=[k,N-1-r];return r*N+k;};
  const cells=Array(N*N);[...f.rows.join('')].forEach((v,c)=>cells[map(c)]=v);
  return {...f,rows:Array.from({length:N},(_,r)=>cells.slice(r*N,(r+1)*N).join('')),
    evidence:f.evidence.map(e=>e.kind==='clue'?{...e,cell:map(e.cell)}:e),target:{...f.target,cell:map(f.target.cell)}};
}
function nodes(node,out=[]){out.push(node);for(const s of node.steps){if(s.kind==='lemma')nodes(s.proof,out);if(s.kind==='operator')s.children.forEach(c=>nodes(c,out));if(s.rule?.type==='cases')s.rule.cases.forEach(c=>nodes(c.node,out));}
  if(node.finish.type==='cases-refuted')node.finish.cases.forEach(c=>nodes(c.node,out));return out;}
const results=[];
for(const f of fixtures)for(let t=0;t<turns;t++){
  const input=transform(f,t),start=Date.now(),searchOptions={atomicOnly:true,ms:8000,
    work:Number(process.env.UNIFIED_PROOF_WORK||1500000),checks:50000,maxDepth:1,maxStates:3000};
  const r=Search.proveHint(input,searchOptions);
  fs.writeFileSync(path.join(out,f.name+'-'+t+'.json'),JSON.stringify(r,null,2));
  assert(r.ok,f.name+'/'+t+': '+r.error);const p=r.proof;assert.equal(p.version,2);
  const checked=Certificate.verifyProof(p);assert(checked.ok,checked.errors.join('；'));
  assert.equal(p.stats.unifiedSearch.optimal,false);assert.equal(p.stats.unifiedSearch.complete,false);
  assert(p.stats.unifiedSearch.maxDispatchWork<=256);assert(nodes(p.root).every(n=>n.steps.every(s=>['lemma','derive','bound','operator'].includes(s.kind))));
  if(f.name==='saturation_nested_cases'){
    // The default production entry may return a shorter closed direct proof.
    // Check that it reaches the requested goal through replayed facts.
    assert.equal(p.mode,'direct');assert.equal(p.root.finish.type,'goal');
    const used=Certificate.directGoalSteps(checked.trace,p.target);assert(used.length>0,'直接证明必须实际推出目标');
    const final=used.at(-1);assert.equal(final.after[p.target.cell],p.target.value);
    assert.notEqual(final.before[p.target.cell],final.after[p.target.cell],'目标依赖链必须实际改变目标格');
    const forgedClaim=structuredClone(p);let changed=false;
    for(const step of forgedClaim.root.steps)for(const claim of step.claims||[])
      if(claim.prop?.body?.cell===p.target.cell){claim.prop.body.val=1-p.target.value;changed=true;}
    assert(changed,'默认直接证明应发布目标 claim');
    assert(!Certificate.verifyProof(forgedClaim).ok,'伪造目标 claim 必须被公共校验拒绝');

    // Force the same production entry, with the same budgets, to retain the
    // nested partition/import/refutation regression coverage.
    const nestedResult=Search.proveHint(structuredClone(input),{...searchOptions,forceRefutation:true});
    fs.writeFileSync(path.join(out,f.name+'-'+t+'-force-refutation.json'),JSON.stringify(nestedResult,null,2));
    assert(nestedResult.ok,f.name+'/'+t+' forceRefutation: '+nestedResult.error);
    const nested=nestedResult.proof,nestedChecked=Certificate.verifyProof(nested);
    assert(nestedChecked.ok,nestedChecked.errors.join('；'));assert.equal(nested.mode,'refutation');
    assert.equal(nested.root.finish.type,'cases-refuted');
    const partitionIds=new Set(nested.root.steps.filter(s=>s.rule?.type==='partition-tight').map(s=>s.id));
    assert(partitionIds.size>=2,'强制反证应保留多个精确分区');
    assert(nodes(nested.root).some(n=>n.steps.some(s=>[].concat(s.rule?.from||s.premises||[])
      .some(r=>r.kind==='bound'&&r.scope==='root'&&partitionIds.has(r.id)))),
      '强制反证必须实际消费根作用域的精确分区');
    assert(nested.root.finish.cases.every(c=>c.node.imports.some(r=>r.kind==='bound'&&r.scope==='root'&&partitionIds.has(r.id))),
      '嵌套分支必须显式导入根作用域分区事实');
    const missingCase=structuredClone(nested);missingCase.root.finish.cases.pop();
    assert(!Certificate.verifyProof(missingCase).ok,'删除嵌套分支必须被拒绝');
    const missingImport=structuredClone(nested);missingImport.root.finish.cases[0].node.imports=[];
    assert(!Certificate.verifyProof(missingImport).ok,'删除嵌套导入必须被拒绝');
    const extraAssumption=structuredClone(nested);
    extraAssumption.root.finish.cases[0].node.assumptions.push({kind:'cell',cell:input.target.cell,val:input.target.value});
    assert(!Certificate.verifyProof(extraAssumption).ok,'伪造嵌套假设必须被拒绝');
    const forgedFinish=structuredClone(nested);
    forgedFinish.root.finish={type:'conflict',conflict:{type:'assume-conflict',cell:input.target.cell,val:input.target.value}};
    assert(!Certificate.verifyProof(forgedFinish).ok,'伪造反证终点必须被拒绝');
  }
  results.push({name:f.name,transform:t,ms:Date.now()-start,mode:p.mode,steps:p.root.steps.length,finish:p.root.finish.type});
}
// Quantum exhaustion is resumable and never becomes a proof or a conflict.
const ctx={N:2,n:4,clues:[],adj:[[1,2,3],[0,2,3],[0,1,3],[0,1,2]],triple:false},initial=State.createState(ctx,[-1,-1,-1,-1],{scope:'root',version:2});
const session=Cases.createSession({ms:1000,work:1000,checks:100,maxDepth:0}),h=Cases.createSearchHandle(ctx,initial,{type:'goal',target:{cell:0,value:0}},session,
  {replayNode:Certificate.replayNode,createReplayHandle:Certificate.createReplayHandle});
const first=h.advance({workLeft:0,checksLeft:0});assert.equal(first.status,'paused');assert.equal(session.records[0].exhausted,false);
let last;for(let i=0;i<50;i++){last=h.advance();if(last.status==='done')break;}assert.equal(last.status,'done');assert(!h.incumbent);
// Assumptions and case wrappers are free; a real contradiction is one argument.
const zero={N:2,rows:['0.','..'],evidence:[{kind:'clue',cell:0,value:0}],target:{cell:1,value:0}};
for(const upper of [0,1]){
  const r=Search.proveHint(zero,{atomicOnly:true,forceRefutation:true,upper,ms:1000,work:10000,checks:1000});
  assert.equal(r.ok,upper===1);
  if(r.ok){assert.equal(r.proof.stats.discoveryEffort,1);assert(Certificate.verifyProof(r.proof).ok);}
  else assert(r.stats.termination.includes('effort-bound'));
}
const structureCtx={...ctx,adj:[[],[],[],[]]};
const counted=State.forkState(State.createState(structureCtx,[-1,-1,-1,-1],{scope:'entry',version:2}),
  [[0,1],[1,2],[0,2]].map(cells=>({kind:'count',cells,value:1})),{scope:'facts',imports:[]});
for(const upper of [6,7]){
  const session=Cases.createSession({upper,ms:1000,work:200000,checks:10000,maxDepth:1});
  const r=Cases.searchBranch(structureCtx,counted,{type:'refute'},session,
    {replayNode:Certificate.replayNode,createReplayHandle:Certificate.createReplayHandle});
  assert.equal(r.status,'refuted');
  if(r.node){assert(['cases-refuted','conflict'].includes(r.node.finish.type));assert(r.effort<=upper);
    assert.equal(Certificate.replayNode(structureCtx,r.node,counted,{type:'refute'},[]).status,'refuted');}
}
fs.writeFileSync(path.join(out,'results.json'),JSON.stringify(results,null,2));console.log(JSON.stringify(results));console.log('PASS: atomic-only生成、独立回放、事实继承、完整分类、伪造拒绝和暂停恢复');
