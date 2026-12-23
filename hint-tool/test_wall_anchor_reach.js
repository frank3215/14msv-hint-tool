'use strict';
// Random middle-game fixture: three empty cells have the same reason.
// An independent ring (different start and direction) checks the grouping.
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./proof_core'),Plan=require('./wall_card_plan');
const q=(rows,target,pairs)=>({N:rows.length,rows,wall:true,target,evidence:pairs.map(([cell,value])=>({kind:'clue',cell,value}))});
const field=['......','..???.','..11..','..2.k.','...FgF','...FfF'];
for(let sym=0;sym<8;sym++){
  const map=i=>{let r=i/6|0,c=i%6;if(sym&4)c=5-c;for(let j=0;j<(sym&3);j++)[r,c]=[c,5-r];return r*6+c;};
  const chars=[];[...field.join('')].forEach((v,i)=>chars[map(i)]=v);
  for(const t of [13,19,25]){
    const input=q(chars.join('').match(/.{6}/g),{cell:map(t),value:0},[[map(20),2]]),r=P.proveHint(input,{alternatives:true});
    assert.equal(r.method,'雷段排布');assert.deepEqual(P.proofComplexity(r.proof),{steps:1,branches:0});assert.ok(P.verifyProof(r.proof).ok);
    assert.match(P.renderProofText(r.proof),/另一颗必须紧挨它/);
    const step=r.proof.root.steps[0],facts=r.proof.facts;
    const cards=Plan.plan(r.proof,facts,step);assert.deepEqual(new Set(cards[0].reason.near),new Set([map(21),map(26)]));
    assert.deepEqual(new Set(step.conclusions.map(g=>g.cell)),new Set([13,19,25].map(map)));assert.ok(step.conclusions.every(g=>!g.val));
    const alt=r.alternatives.find(a=>a.method==='雷段分类');assert.ok(alt&&P.verifyProof(alt.proof).ok);
  }
}
const ring=[5,2,1,0,3,6,7,8], valid=(b,code)=>{
  const s=b.join(''),cut=s.indexOf('0'),r=cut<0?s:s.slice(cut)+s.slice(0,cut);
  return Number((r.match(/1+/g)||[]).map(v=>v.length).sort().join(''))===code;
};
const all=Array.from({length:256},(_,m)=>ring.map((_,i)=>(m>>i)&1)),lens=new Set(),kinds=new Set();
let count=0,seed=135790;
for(const len of [2,3,4,5,6,7,11,12,13,22,112,113,122]){
  const dom=all.filter(b=>valid(b,len));
  for(let j=0;j<250;j++){
    const take=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
    const truth=dom[take(dom.length)],s=Array(9).fill(-1);s[4]=0;
    ring.forEach((cell,k)=>{if(take(5)<2)s[cell]=truth[k]});
    const layouts=dom.filter(b=>ring.every((cell,k)=>s[cell]===-1||s[cell]===b[k]));
    const concl=ring.flatMap((cell,k)=>s[cell]===-1 && layouts.every(b=>b[k]===layouts[0][k])?[{cell,val:layouts[0][k]}]:[]);
    if(!concl.length)continue;
    const ctx={N:3,wall:true,clues:[{cell:4,value:len}]},step={kind:'derive',rule:{type:'wall-unit',cells:[4]},conclusions:concl};
    const cards=Plan.plan(ctx,s,step);
    assert.deepEqual(new Set(cards.flatMap(f=>f.fact.cells)),new Set(concl.map(g=>g.cell)));
    for(const [idx,c] of cards.entries()){
      kinds.add(c.reason.kind);assert.ok(c.from.every(v=>Number.isInteger(v)&&v<idx&&v>=0));
      for(const b of layouts){const sum=c.fact.cells.reduce((n,i)=>n+b[ring.indexOf(i)],0);assert(sum>=c.fact.lo&&sum<=c.fact.hi);}
    }
    for(const {fact,reason} of cards)if(reason.kind==='outside-run'){
      assert.ok(len<10);assert.equal(s[reason.anchor],1);
      for(const cell of fact.cells){assert.equal(s[cell],-1);assert.ok(layouts.every(b=>!b[ring.indexOf(cell)]));}
      // No actual partner lies outside the indicated region. Membership in
      // the region is only a necessary condition, never a mine assignment.
      for(const b of layouts)assert.ok(ring.every((cell,k)=>!b[k]||cell===reason.anchor||reason.near.includes(cell)));
      lens.add(len);count++;
    }
  }
}
assert.ok(lens.has(2)&&lens.has(3)&&lens.has(4));
for(const kind of ['single-center','extend-block','stop-block','fill-remainder'])assert.ok(kinds.has(kind),kind);
const three=q(['.a?....','.bFl...','FcaFF..','Ff?cFFF','jFFkcF3','F?F?Fja','?a1?...'],{cell:4,value:0},[[10,113]]);
const reading=P.renderProofText(P.proveHint(three).proof);
assert.match(reading,/已经占了连续 2 格，只能属于长 3 段/);assert.match(reading,/已凑满长 3 段/);
assert.doesNotMatch(reading,/余下的雷只能放在/);
const center=q(['.F3?.','FFF?.','bcb..','..1..','.112.'],{cell:19,value:1},[[23,2]]);
assert.match(P.renderProofText(P.proveHint(center).proof),/每种放法都经过/);
const multiple=q(['........','........','...?c?..','?j..1...','3Fkbb...','FFgFFj..','...FiFk.','...?FF?.'],{cell:11,value:1},[[20,13]]);
const required=P.proveHint(multiple,{alternatives:true});assert.deepEqual(P.proofComplexity(required.proof),{steps:1,branches:0});
assert.match(P.renderProofText(required.proof),/只有 .*连续弧容得下。整条弧都要填满/);
assert.ok(P.verifyProof(required.proof).ok);assert.deepEqual(required.proof.root.steps[0].conclusions.map(c=>c.cell),[11,12,13]);
const edge=q(['........','....a?c.','.....1..','1???bcba','1?FjFFF3','1FkFiFFF','?bmFFlFF','?FFbbFcF'],{cell:7,value:1},[[14,13],[30,12]]);
const edgeProof=P.proveHint(edge,{alternatives:true});assert.equal(edgeProof.method,'共有区计数');
const words=P.renderProofText(edgeProof.proof);assert.match(words,/长 3 段只能占/);assert.doesNotMatch(words,/至少占 0 格/);
console.log('PASS: 单段锚雷不能跨空／盘边；八向实盘、不同段长、重复段负例，'+count+' 个区域逐格对照独立环真值；唯一三连窗显示实际位置。');
