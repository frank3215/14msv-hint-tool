'use strict';
const assert=require('node:assert/strict');
const Prover=require('./prover'),Core=require('./proof_core');
const State=require('./proof_state'),Composition=require('./proof_composition');
const Runtime=require('./proof_certificate').createRuntime(Composition.registry);
const Audit=require('./scan_proof_audit');
const inputOf=board=>({...board,N:board.rows.length,
  evidence:[...board.clues.map(clue=>({kind:'clue',...clue})),
    ...['p','e','snake'].filter(key=>board[key]).map(kind=>({kind}))]});
const verify=fixture=>{
  const input=inputOf(fixture.board),result=Prover.proveHint(input);
  assert(result.ok,result.error);
  assert.equal(result.proof.mode,'direct');
  const replay=Prover.verifyProof(result.proof);
  assert(replay.ok,replay.errors.join(';'));
  assert.notEqual(Audit.auditProof(input,result).classification,'invalid-proof');
  assert(replay.trace.steps.some(entry=>entry.step.op===fixture.op));
  return {input,result,replay};
};
for(const name of ['e-extreme-min-original','e-extreme-min-promoted',
   'e-extreme-max-original','e-extreme-max-promoted','e5-11045-r0','e-prefix-promoted',
  'p-simple-zero-original','p-simple-zero-promoted',
  'p-simple-odd-arc-original','p-simple-odd-arc-promoted',
  's-local-degree-original','s-local-degree-promoted',
  's-local-partner-original','s-local-partner-promoted']){
   const fixture={...require('./pattern_cases/'+name)};
   if(fixture.op==='bool.eye-visible-fill-safe')fixture.op='bool.eye-visible-prefix-safe';
   const checked=verify(fixture);
  // Removing the semantic rule must reject the same certificate.
  const changed=structuredClone(checked.result.proof);
  for(const key of ['p','e','snake'])delete changed[key];
  assert(!Prover.verifyProof(changed).ok,'certificate requires its actual game rule');
  if(fixture.board.snake){
    const narrowed={...checked.input,evidence:checked.input.evidence.filter(item=>item.kind!=='snake')};
    assert.equal(Audit.auditProof(narrowed,checked.result).classification,'invalid-proof',
      'input options cannot silently supply the global snake rule');
  }
  {
    const text=Prover.renderProofText(checked.result.proof);
    assert.doesNotMatch(text,/名额|容量|份雷计数|联立|反证/);
    assert(Prover.renderProofHtml(checked.result.proof).includes('proof-number'));
  }
  console.log('PASS default proof / public replay:',name);
}
for(const [N,value]of [[5,9],[7,13]]){
  const rows=Array.from({length:N},()=>'.'.repeat(N));
  rows[0]=value.toString(36).toUpperCase()+rows[0].slice(1);
  const fixture={board:{rows,e:true,clues:[{cell:0,value}],target:{cell:N-1,value:0}},
     op:'bool.eye-visible-prefix-safe'};
  const {result}=verify(fixture);
  assert(Prover.renderProofText(result.proof).includes(String(value)));
}
// Eye auxiliaries for distinct clues must share board variables only.
{
  const rows=['9....','.....','..9..','.....','.....'];
  verify({board:{rows,e:true,clues:[{cell:0,value:9},{cell:12,value:9}],
     target:{cell:4,value:0}},op:'bool.eye-visible-prefix-safe'});
}
for(const key of ['p','e']){
  const ctx={N:3,n:9,rows:['.1.','...','...'],facts:Array.from(Core.parseRows(3,['.1.','...','...'])),
    clues:[{cell:1,value:1}],adj:Core.buildAdj(3),[key]:true};
  const state=State.createState(ctx,ctx.facts,{version:2,scope:'root'});
  const step={kind:'operator',op:'count.source',args:{},premises:[{kind:'clue',cell:1}],
    claims:[{id:1,prop:Composition.count({cells:[0,2,3,4,5],side:'exact',value:1})}],children:[]};
  assert(!Runtime.inspectOperator(ctx,state,step),'special digits are not adjacent mine counts');
  const ordinary={...ctx,[key]:false};
  assert(Runtime.inspectOperator(ordinary,State.createState(ordinary,ctx.facts,{version:2,scope:'root'}),step),
    'same raw source is accepted under ordinary counting');
}
assert(!Prover.proveHint({N:3,rows:['.1.','...','...'],p:true,e:true,
  evidence:[{kind:'clue',cell:1,value:1}],target:{cell:0,value:0}}).ok);
console.log('PASS P/E/S default integration, reading bounds, independent auxiliaries and raw-clue guards');
