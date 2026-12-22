'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['?FF3F.?0','F434F.3?','3?F44...','FF4FF4..','3...?...','........','........','........'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(14),value:3},{kind:'clue',cell:map(20),value:4},{kind:'triple'}],target:{cell:map(5),value:1}};
  const start=Date.now(),result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:false}});assert(result.ok,result.error);
  const proof=result.alternatives.find(a=>a.method==='单格雷空分类')?.proof;assert(proof,'漏掉单格分类');assert(P.verifyProof(proof).ok);
  // Complete argument-union comparison continues past the first folded card.
  assert(Date.now()-start<6500,'各枚举与统一搜索仍须受有限预算约束');
  const rule=proof.root.steps.at(-1).rule;assert.equal(rule.type,'cell-count-cases');assert.equal(rule.shared.length,1);
  assert.equal(input.rows.join('')[rule.shared[0]],'.','枚举应选择未知格');
  assert.deepEqual(P.proofComplexity(proof),{steps:3,branches:2});assert.deepEqual(rule.cases.map(c=>c.count),[0,1]);
  const missing=structuredClone(proof);missing.root.steps.at(-1).rule.cases.pop();assert(!P.verifyProof(missing).ok);
  const wrong=structuredClone(proof);wrong.root.steps.at(-1).rule.cases[1].count=0;assert(!P.verifyProof(wrong).ok);
  const bad=structuredClone(proof);bad.root.steps.at(-1).rule.cases[0].steps.at(-1).conclusions[0].val=0;assert(!P.verifyProof(bad).ok);
  const text=P.renderProofText(proof);assert(text.includes('分类讨论'));assert(!text.includes('结合已确定的格子'));
  if(!mirror&&!turn){assert(text.includes('A为空时'));assert(text.includes('因此绿框'));}
  assert(!/undefined|NaN/.test(text+P.renderProofHtml(proof)));
}
console.log('PASS: 按真实论证费用选择单格分类，8种旋转镜像，3卡2分支，缺失/重复分支与伪造拒绝');
