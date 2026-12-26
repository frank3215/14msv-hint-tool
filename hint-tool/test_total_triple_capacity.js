'use strict';
const assert=require('node:assert/strict'),P=require('./prover');
const rows=['FF2?2?1?','4F21FF3?','F3?34F3F','3?F3F??3','FF34F?FF','?5F?3F5F','...??F4?','....F3F1'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;if(mirror)k=7-k;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'triple'},{kind:'total',value:26}],target:{cell:map(48),value:1}};
  const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);assert.equal(result.method,'总雷数与无三连');
  const proof=result.proof;assert(P.verifyProof(proof).ok);assert.deepEqual(P.proofComplexity(proof),{steps:2,branches:0});assert.equal(proof.clues.length,0);
  const text=P.renderProofText(proof);assert(text.includes('盘面已有 21 颗雷'));assert(text.includes('还需 5 颗雷'));assert(!text.includes('假设'));
  assert(text.includes('只有 2 个空格'));assert(text.includes('两组三连各至少有一格空'));assert(text.includes('不确定是哪一格'));assert(text.includes('组外未知格全是雷'));assert(text.includes('绿框必为雷'));
  const body=text.split('\n').filter(line=>!/^定理/.test(line.trim())).join('\n');
  assert(!/[+≤=]/.test(body),'正文不应有算式符号：'+body);assert(!/容量|名额|份雷/.test(body),'正文不应有抽象容量术语：'+body);
  const html=P.renderProofHtml(proof);assert(!/undefined|NaN/.test(text+html));
  assert.equal((html.match(/class="ptriple-line"/g)||[]).length,2,'两张三连线都应画在第一张图');
  const fake=structuredClone(proof);fake.total=25;assert(!P.verifyProof(fake).ok);
  const bad=structuredClone(proof);bad.root.steps[0].rule.caps[0].bound.value=0;assert(!P.verifyProof(bad).ok);
}
console.log('PASS: 仅[T]+总雷数，21面旗7个未知格剩5雷2空，两组三连各至少一空，默认2卡0分支，8种旋转镜像与伪造拒绝');
