'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./count_bounds'),Core=require('./proof_core'),V=require('./proof_view');
const base=['F22F..2?','?4F4..4.','F5F3....','FF3?....','4F?2....','F???....','........','.F4F....'];
let improved=0;
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=c>>3,k=c%8;if(mirror)k=7-k;for(let t=0;t<turn;t++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...base.join('')].forEach((v,c)=>grid[map(c)]=v);
  const rows=Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),st=Core.parseRows(8,rows),target={cell:map(31),value:0},
    ctx={N:8,adj:Core.buildAdj(8),clues:[{cell:map(11),value:4},{cell:map(14),value:4}],triple:true};
  const node=C.proveOverlapCases(ctx,st,target,'single');assert(node);assert.deepEqual(node.steps[0].rule.shared,[target.cell]);
  const c=node.steps[0].rule.cases.find(c=>c.count===1);assert(c.conflict);
  const joint=c.steps.find(s=>s.kind==='bound'&&s.conclusions?.length===2&&s.conclusions.every(x=>x.val===1)&&s.conclusions.some(x=>x.cell===map(5))&&s.conclusions.some(x=>x.cell===map(21)));
  assert(joint,`应以一次扣减同时推出两角有雷 mirror=${mirror} turn=${turn}`);assert.equal(joint.rule.type,'remainder');
  assert.equal(c.search.algorithm,'uniform-cost');assert(c.search.expanded>1);assert(c.search.cost<=c.search.initialCost);improved+=Number(c.search.improved);
  const p={version:1,mode:'direct',N:8,rows,facts:[...st],clues:ctx.clues,triple:true,target,root:node};assert(P.verifyProof(p).ok);
  assert.deepEqual(P.proofComplexity(p),{steps:1,branches:0});
  const input={N:8,rows,evidence:[...ctx.clues.map(c=>({kind:'clue',...c})),{kind:'triple'}],target};assert.equal(P.queryProperty(input,[target.cell]).max,0);
  for(const mutate of [p=>p.root.steps[0].rule.cases.find(c=>c.conflict).steps.find(s=>s.conclusions?.length===2&&s.conclusions.every(x=>x.val===1)).bound.value--,
    p=>p.root.steps[0].rule.cases.find(c=>c.conflict).steps.find(s=>s.conclusions?.length===2&&s.conclusions.every(x=>x.val===1)).conclusions[0].val=0,p=>p.triple=false]) {
    const fake=structuredClone(p);mutate(fake);assert(!P.verifyProof(fake).ok);
  }
  const text=P.renderProofText(p),html=P.renderProofHtml(p);assert(!/undefined|NaN/.test(text+html));assert(text.includes('全为雷'));
  const cards=[],make=V.createProofWriter;V.createProofWriter=ctx=>{const w=make(ctx),card=w.card;w.card=spec=>{const c=card(spec);cards.push({...c,before:spec.before.slice()});return c;};return w;};
  try{P.renderProofHtml(p);}finally{V.createProofWriter=make;}
  assert.equal(cards.length,1);assert.equal(cards[0].before[map(5)],-1);assert.equal(cards[0].before[map(21)],-1);assert.equal(cards[0].before[target.cell],-1);
  if(!mirror&&!turn) {const r=P.proveHint(input);assert(r.ok,r.error);assert(P.verifyProof(r.proof).ok);assert(r.proof.root.steps[0].rule.cases.some(c=>c.steps.some(s=>s.conclusions?.length===2&&s.conclusions.every(x=>x.val===1))));}
}
console.log(`PASS: 8 symmetries/SAT, joint forcing, full branch search (${improved} improved paths), forged rejection and writer timing`);
