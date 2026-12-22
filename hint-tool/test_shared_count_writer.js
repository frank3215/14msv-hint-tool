'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),View=require('./proof_view');
const rows=['..3.....','........','..3..?..','F.?4....','4...3...','F.5.....','...4....','.?......'];
const original=View.createProofWriter;let cards=[];
View.createProofWriter=ctx=>{const writer=original(ctx),card=writer.card;writer.card=spec=>{const result=card(spec);cards.push(result);return result;};return writer;};
for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=Math.floor(c/8),k=c%8;for(let i=0;i<turn;i++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((ch,c)=>grid[map(c)]=ch);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(42),value:5},{kind:'clue',cell:map(51),value:4},{kind:'triple'}],target:{cell:map(43),value:1}};
  const result=P.proveHint(input);assert(result.ok,result.error);const proof=result.proof;
  assert(proof.root.steps.some(s=>s.presentation?.type==='shared-demand-conclusion'));assert(P.verifyProof(proof).ok);
  cards=[];const html=P.renderProofHtml(proof);assert.equal(cards.length,3,'每张图卡必须调用公共 writer.card');
  const htmlCards=cards;
  assert.equal(htmlCards[0].after[input.target.cell],-1);assert.equal(htmlCards[1].after[input.target.cell],-1);assert.equal(htmlCards[2].after[input.target.cell],1);
  assert.deepEqual([...htmlCards[0].opts.clueBadges.values()],['①']);assert.equal(htmlCards[1].opts.clueBadges.size,0);assert.deepEqual([...htmlCards[2].opts.clueBadges.values()],['②']);
  const labels=new Map();for(const c of htmlCards)for(const [cell,label]of c.opts.letters){if(labels.has(cell))assert.equal(label,labels.get(cell));labels.set(cell,label);}
  cards=[];const text=P.renderProofText(proof);assert.equal(cards.length,3,'文本也须由公共图卡生成');
  assert.deepEqual(cards.map(c=>[c.title,c.text]),htmlCards.map(c=>[c.title,c.text]));
  assert(!/undefined|NaN|\u0001|\u0002/.test(html+text));assert(text.includes(' = 1'));
}
View.createProofWriter=original;
console.log('PASS: 共有区域补雷四向旋转、三卡均调用createProofWriter、HTML文本同源、字母稳定、逐卡线索编号、无未来事实');
