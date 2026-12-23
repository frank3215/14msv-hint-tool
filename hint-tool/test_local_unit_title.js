'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),View=require('./proof_view');
const input={N:8,rows:['..F4F.??','.?F..?FF','F.5.3FF4','4...??5F','F.?.....','........','........','.?......'],evidence:[{kind:'clue',cell:18,value:5},{kind:'clue',cell:20,value:3},{kind:'triple'}],target:{cell:12,value:0}};
const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true}});assert(result.ok,result.error);assert(P.verifyProof(result.proof).ok);
const original=View.createProofWriter,cards=[];
View.createProofWriter=ctx=>{const w=original(ctx),card=w.card;w.card=spec=>{const c=card(spec);cards.push(c);return c;};return w;};
const html=P.renderProofHtml(result.proof),text=P.renderProofText(result.proof);View.createProofWriter=original;
const units=cards.filter(c=>c.css==='plocal-unit');assert(units.length>0);
for(const c of units){assert(!c.title.includes('局部已知事实'));assert(/有雷时，.*为空/.test(c.title));assert(c.title.includes(c.opts.letters.get(1)));assert(c.opts.letters.has(10));}
assert(!text.includes('局部已知事实'));assert(!/undefined|NaN/.test(html+text));
console.log('PASS: 接力中间卡用公共conclusionTitle，明确B有雷时具体格为空，已知旗标字母，HTML和文本一致');
