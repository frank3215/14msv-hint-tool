'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./count_bounds'),Core=require('./proof_core');
const rows=['.F.2....','3?4.....','.F......','F4FF3F3.','2???423.','1F?F..4.','24F.5...','F?F?F...'];
let tested=0;
for(const variant of ['base','smaller_clues','flag_in_cap','multiple_targets'])for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const chars=[...rows.join('')];let values=[3,4];
  if(variant==='smaller_clues'){chars[38]='2';chars[46]='3';values=[2,3];}
  if(variant==='flag_in_cap')chars[53]='F';
  if(variant==='multiple_targets')chars[30]='.';
  const map=c=>{let r=c>>3,k=c%8;if(mirror)k=7-k;for(let t=0;t<turn;t++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);chars.forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),
    evidence:[{kind:'clue',cell:map(38),value:values[0]},{kind:'clue',cell:map(46),value:values[1]},{kind:'triple'}],target:{cell:map(31),value:0}};
  const st=Core.parseRows(8,input.rows),ctx={N:8,adj:Core.buildAdj(8),clues:input.evidence.slice(0,2),triple:true};
  const plan=C.proveDifferenceCapacity(ctx,st,input.target);assert(plan,variant);
  const proof={version:1,mode:'direct',N:8,rows:input.rows,facts:Array.from(st),clues:ctx.clues,triple:true,target:input.target,root:plan};
  assert(P.verifyProof(proof).ok);assert.equal(P.proofComplexity(proof).steps,1);
  assert.equal(P.queryProperty(input,[map(31)]).max,0);
  const text=P.renderProofText(proof),html=P.renderProofHtml(proof);assert(text.includes('线索作差'));assert(!/枚举|反证|undefined|NaN/.test(text+html));
  if(variant==='multiple_targets')assert.equal(plan.steps[0].conclusions.length,2);
  for(const mutate of [p=>p.triple=false,p=>p.clues.pop(),p=>p.root.steps[0].rule.clues.reverse(),p=>p.root.steps[0].rule.cap.cells.pop(),p=>p.root.steps[0].conclusions[0].val=1]) {
    const fake=structuredClone(proof);mutate(fake);assert(!P.verifyProof(fake).ok);
  }
  if(variant==='base') {
    const result=P.proveHint(input);assert(result.ok,result.error);
    assert.equal(result.proof.root.steps[0].rule.type,'clue-difference-capacity');
    assert.equal(P.proofComplexity(result.proof).steps,1);
  }
  tested++;
}
console.log(`PASS: ${tested} difference-capacity proofs, symmetries, changed numbers/flags, multiple targets, SAT and forged certificates; default beats folded enumeration`);
