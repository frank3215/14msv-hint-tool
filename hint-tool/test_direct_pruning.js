'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./proof_certificate'),K=require('./proof_core');
const {board:b}=require('./pattern_cases/derived-safe-gate-fill');
const r=P.proveHint({N:8,rows:b.rows,target:b.target,evidence:[...b.clues.map(q=>({...q,kind:'clue'})),{kind:'outside'}]},
  {alternatives:true,preferences:{avoidRefutation:true,avoidArithmetic:true,avoidCases:true,avoidImplications:true,avoidAttention:true}});
assert(r.ok,r.error);
assert.deepEqual(r.proof.root.steps.slice(-2).map(s=>s.op||s.rule.type),['bool.outside-detour','count-fill']);
const routeText=P.renderProofText(r.proof);
assert.match(routeText,/([A-Z]+)和([A-Z]+)都是空格[^。]*。.*所以\1到\2的空路必经[A-Z]+/);
const quota=[r.proof,...r.alternatives.map(a=>a.proof)].find(p=>p.root.steps.at(-1)?.op==='bool.outside-path-quota');
assert(quota);assert.deepEqual(quota.root.steps.map(s=>s.op),['count.outside-safe-cut','count.remainder','count.remainder','bool.outside-path-quota']);
assert(P.verifyProof(quota).ok);

// The last clue reads a previously established safe cell without a fact ref.
const rows=['0.1.','????','????','0.??'],ctx={version:2,N:4,rows,facts:Array.from(K.parseRows(4,rows)),
  clues:[{cell:0,value:0},{cell:2,value:1},{cell:12,value:0}],target:{cell:3,value:1},mode:'direct'};
const unit=(clue,cell,val)=>({kind:'derive',rule:{type:'clue-unit',clue:{kind:'clue',cell:clue}},conclusions:[{cell,val}]});
const steps=[unit(12,13,0),unit(0,1,0),unit(2,3,1)],root={direct:true,scope:'root',imports:[],assumptions:[],steps,finish:{type:'goal'}};
assert(C.verifyProof({...ctx,root}).ok);
const sliced=C.pruneDirect(ctx,root);
assert.deepEqual(sliced.steps,steps.slice(1));assert(C.verifyProof({...ctx,root:sliced}).ok);
assert(!C.verifyProof({...ctx,root:{...root,steps:steps.slice(-1)}}).ok);
console.log('PASS 原盘四步；隐式格值依赖保留');
