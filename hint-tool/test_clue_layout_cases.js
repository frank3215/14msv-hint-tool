'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),E=require('./engine'),Core=require('./proof_core');
const rows=['FF2?2.1?','4F21F.3?','F3?34F3F','3?F3F.?3','FF34F?FF','?5F?3.5.','...?.F..','........'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(46),value:5},{kind:'clue',cell:map(44),value:3},{kind:'triple'}],target:{cell:map(61),value:0}};
  const start=Date.now(),result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true}});assert(result.ok,result.error);assert(Date.now()-start<3000);
  const proof=result.alternatives.find(a=>a.method==='局部雷位枚举')?.proof;assert(proof,'未找到局部雷位枚举');assert(P.verifyProof(proof).ok);assert.deepEqual(P.proofComplexity(proof),{steps:4,branches:2});
  const rule=proof.root.steps[0].rule;assert.equal(rule.clue,map(46));assert.equal(rule.need,2);assert.equal(rule.excluded.length,4);
  const normalized=list=>list.map(l=>l.map(map).sort((a,b)=>a-b).join(',')).sort();
  assert.deepEqual(rule.layouts.map(l=>l.mines.join(',')).sort(),normalized([[45,47],[45,55]]));
  const missing=structuredClone(proof);missing.root.steps[0].rule.excluded.pop();assert(!P.verifyProof(missing).ok);
  const branch=structuredClone(proof);branch.root.steps[0].rule.layouts.pop();assert(!P.verifyProof(branch).ok);
  const dup=structuredClone(proof);dup.root.steps[0].rule.layouts.push(structuredClone(dup.root.steps[0].rule.layouts[0]));assert(!P.verifyProof(dup).ok);
  const fake=structuredClone(proof);fake.root.steps[0].rule.layouts[0].trace=[];assert(!P.verifyProof(fake).ok);
  const conflict=structuredClone(proof);conflict.root.steps[0].rule.excluded[0].conflict={kind:'clue',cell:map(46)};assert(!P.verifyProof(conflict).ok);
  assert(!/undefined|NaN|\u0001\u0002/.test(P.renderProofHtml(proof)+P.renderProofText(proof)));
  if(!mirror&&!turn) {
    const facts=Core.parseRows(8,input.rows),scope=rule.cells,valid=[];
    for(let mask=0;mask<1<<scope.length;mask++) {
      const mines=scope.filter((_,i)=>mask&1<<i);if(mines.length!==2)continue;
      const st=facts.slice();scope.forEach(c=>st[c]=mines.includes(c)?1:0);
      const solved=E.solveMax(8,st,input.evidence);if(solved.results.some(r=>r.satisfied.length===input.evidence.length))valid.push(mines.join(','));
    }
    assert.deepEqual(valid.sort(),rule.layouts.map(l=>l.mines.join(',')).sort());
  }
}
const decidedRows=['..F4F.??','.?F..?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...decidedRows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(18),value:5},{kind:'clue',cell:map(20),value:3},{kind:'triple'}],target:{cell:map(12),value:0}};
  const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);
  const proof=[result.proof,...result.alternatives.map(a=>a.proof)].find(p=>p.root.steps[0].rule.type==='clue-layout-cases');assert(proof);assert(P.verifyProof(proof).ok);
  const rule=proof.root.steps[0].rule;assert.equal(rule.layouts.length,3);assert(rule.layouts.every(l=>l.trace.length===0&&!l.mines.includes(map(12))));
  assert.deepEqual(P.proofComplexity(proof),{steps:1,branches:0});
  assert.deepEqual(rule.excluded.map(l=>l.trace.length).sort(),[0,1,1]);assert.deepEqual(rule.excluded.flatMap(l=>l.trace.map(t=>t.cells.length)).sort(),[1,2]);
  const html=P.renderProofHtml(proof),text=P.renderProofText(proof);assert(!/playout-case|playout-merge/.test(html));assert(!/结论 [2-9]|分类讨论/.test(text));
  assert(text.includes('剩余 3 种组合中'));assert(!/undefined|NaN/.test(html+text));
  for(const change of [r=>r.excluded.pop(),r=>r.layouts.pop(),r=>r.excluded.find(l=>l.trace.length).trace=[],r=>r.layouts[0].mines[0]=map(12)]) {
    const bad=structuredClone(proof);change(bad.root.steps[0].rule);assert(!P.verifyProof(bad).ok);
  }
}
console.log('PASS: 目标在枚举内直接收束1卡0分支、排除证据最小化；目标在枚举外仍需分支；旋转镜像、SAT交叉验证与伪造拒绝');
