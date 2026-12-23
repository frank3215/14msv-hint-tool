'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),View=require('./proof_view'),Count=require('./count_bounds'),Core=require('./proof_core');
const input={N:8,rows:['?FF3FF?0','F434F43?','3?F44F?F','FF4FF45F','3..4?FF?','.4..F5?.','...4....','........'],evidence:[{kind:'clue',cell:26,value:4},{kind:'clue',cell:35,value:4},{kind:'triple'}],target:{cell:42,value:0}};
const result=P.proveHint(input);assert(result.ok,result.error);assert(P.verifyProof(result.proof).ok);
const proof={...result.proof,version:1,mode:'direct',root:Count.proveTripleGeometry(
  {...result.proof,adj:Core.buildAdj(input.N)},Core.parseRows(input.N,input.rows),input.target)};
// This fixture's source gives an exact count, so retain that stronger premise
// to exercise the detailed source wording independently of the compact path.
proof.root.steps[0].bound.side='exact';proof.root.steps[0].rule={type:'remainder',from:[{kind:'clue',cell:26,side:'exact'}]};
assert(P.verifyProof(proof).ok);
const original=View.createProofWriter;const captured=[];
View.createProofWriter=ctx=>{const w=original(ctx),card=w.card;w.card=spec=>{const c=card(spec);captured.push(c);return c;};return w;};
const html=P.renderProofHtml(proof),text=P.renderProofText(proof);View.createProofWriter=original;
const card=captured.find(c=>c.css==='ptriple-forward');assert(card);assert.equal(card.opts.clueBadges.get(35),'②');assert(!card.opts.clueBadges.has(26));
assert.match(card.text.split('<br>')[0],/恰有 1 颗雷/);
for(const cell of [24,27,28,44,34])assert(card.opts.letters.has(cell),'实际使用的已知雷和条件雷必须标字母');
assert(card.text.includes('数值 4'));assert(card.text.includes('盘面已知雷'));assert(card.text.includes('本分支条件'));assert(card.text.includes('合计占 4 颗雷'));
assert(!text.includes('前面推出的雷'));assert(!text.includes('此前推出的雷'));assert(!/[\u0001\u0002]|undefined|NaN/.test(html+text));
for(const cell of [27,28,44])assert(card.text.includes(card.opts.letters.get(cell)));
console.log('PASS: 三连接力真实调用writer，线索②、三颗已知旗及B有雷条件明确，未虚构此前推出的雷，图文同源');
