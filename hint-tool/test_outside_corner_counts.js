'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),K=require('./proof_core'),
  O=require('./proof_operators'),C=require('./proof_composition');
const rows=['......2.','........','........','.4.4....','........','1.......','.4......','..1..2..'];
const clue={kind:'clue',cell:49,value:4},target={cell:42,value:1};
const result=P.proveHint({N:8,rows,target,evidence:[clue,{kind:'outside'}]},{alternatives:true});
assert(result.ok,result.error);
const p=result.proof;
assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});
assert.deepEqual(p.root.steps.map(s=>s.op),['count.outside-corner','bool.count-combination']);
assert.deepEqual(p.root.steps[1].claims.map(c=>c.prop.body.cell),[42,56]);
for(const mutate of [q=>q.outside=false,q=>q.root.steps[0].claims[0].prop.body.side='exact',
  q=>q.root.steps[0].claims[0].prop.body.cells=[41,42],
  q=>q.root.steps[1].premises[1].scope='sibling']){
  const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
}
// Replace one geometric bound with an ordinary clue covering that pair.
const mix=rows.slice();mix[6]='.4.?....';mix[7]='..1?.2..';
const facts=Array.from(K.parseRows(8,mix)),ctx={N:8,n:64,rows:mix,facts,target,
  outside:true,adj:K.buildAdj(8),clues:[clue,{cell:58,value:1}]};
const root=O.proveOutside(ctx,facts,target);
assert.deepEqual(root.steps[1].premises.map(r=>r.kind),['clue','clue','prop']);
assert(P.verifyProof({...ctx,root,version:2,mode:'direct'}).ok);
// Two overlapping pairs can share their one empty cell.
const bound=(cells,side,value)=>({cells,side,value});
const overlap=C.combineCounts([bound([0,1,2,3,4,5],'exact',4),bound([0,1],'max',1),
  bound([1,2],'max',1)],[1,-1,-1],{st:Array(6).fill(-1)});
assert(!overlap?.items.some(x=>x.cell===3&&x.val===1));
console.log('PASS: two-step quota proof, mixed sources, overlap and invalid certificates');
