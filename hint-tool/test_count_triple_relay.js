'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),I=require('./ihs'),V=require('./proof_view'),Cert=require('./proof_certificate');
const base=['.F.2....','3?4?....','.F...3..','F4FF3F32','2???423.','1F?F..4.','24F.5...','F?F?F...'];
const hints=I.computeHintsJs(8,base,{conn:false,triple:true,total:26,propagator:true});assert.equal(hints.hints[0].cell,0);
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=c>>3,k=c%8;if(mirror)k=7-k;for(let t=0;t<turn;t++)[r,k]=[k,7-r];return r*8+k;};
  const chars=Array(64);[...base.join('')].forEach((v,c)=>chars[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>chars.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(10),value:4},{kind:'triple'}],target:{cell:map(0),value:0}};
  const result=P.proveHint(input);assert(result.ok,result.error);const p=result.proof;
  assert(p.root.direct);assert(P.verifyProof(p).ok);assert.equal(P.proofComplexity(p).steps,1);
  assert.equal(P.queryProperty(input,[map(0)]).max,0);
  const text=P.renderProofText(p),html=P.renderProofHtml(p);assert(!/反证|枚举|undefined|NaN/.test(text+html));assert(html.includes('pcount-triple-relay'));
  const cards=[],make=V.createProofWriter;V.createProofWriter=ctx=>{const w=make(ctx),card=w.card;w.card=spec=>{const c=card(spec);cards.push({...c,before:spec.before.slice()});return c;};return w;};
  try{P.renderProofHtml(p);}finally{V.createProofWriter=make;}
  assert.equal(cards.length,1);assert.equal(cards[0].before[map(2)],-1);assert.equal(cards[0].before[map(0)],-1);assert.equal(cards[0].after[map(0)],0);
  const changed=structuredClone(p);changed.root.steps[1].bound.value=0;assert(!P.verifyProof(changed).ok);
  const reuse=structuredClone(p.root.steps);reuse.push(structuredClone(reuse.at(-1)));
  assert(![...Cert.planCountCards(reuse).values()].some(v=>v.type==='count-triple-relay'));
}
console.log('PASS: actual first hint, 8 symmetries/SAT, single forward card, no future facts, forged/reused counts rejected');
