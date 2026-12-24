'use strict';
const assert=require('node:assert/strict');
const E=require('./engine'),IHS=require('./ihs');
const P=require('./wall2_core'),Eye=require('./eye_core');
const board=(N,mines)=>Array.from({length:N*N},(_,cell)=>Number(mines.includes(cell)));
function satisfiable(N,truth,constraints){
  const encoded=E.encodeConstraints(N,constraints),solver=new E.SatSolver();
  for(let i=0;i<encoded.varCount;i++)solver.newVar();
  for(const clauses of encoded.enc)for(const clause of clauses)solver.addClause(clause);
  truth.forEach((mine,cell)=>solver.addClause([mine?cell+1:-(cell+1)]));
  return solver.ok&&solver.solve();
}
for(const [flag,core,truth,cell] of [
  ['p',P,board(3,[0,1,2,3,5,6,7,8]),4],
  ['e',Eye,board(3,[1]),4],
]){
  const value=core.clue(truth,3,cell),constraint={kind:'clue',cell,value,[flag]:true};
  assert(E.checkConstraint(constraint,truth,3));
  assert(satisfiable(3,truth,[constraint]));
  assert(!satisfiable(3,truth,[{...constraint,value:value+1}]));
  assert.throws(()=>E.encodeConstraints(3,[{...constraint,wall:true}]),/不能同时/);
}
function connected(N,truth,four){
  let next=N*N;const clauses=[];
  (four?E.addConnected4:E.addConnected8)(clauses,N,()=>++next);
  const solver=new E.SatSolver();
  for(let i=0;i<next;i++)solver.newVar();
  clauses.forEach(clause=>solver.addClause(clause));
  truth.forEach((mine,cell)=>solver.addClause([mine?cell+1:-(cell+1)]));
  return solver.ok&&solver.solve();
}
const diagonal=board(3,[0,4]);
assert(connected(3,diagonal,false),'C keeps diagonal connections');
assert(!connected(3,diagonal,true),'S needs orthogonal connections');
assert(connected(3,board(3,[0,1,4]),true));
const snake={kind:'snake'},short=board(3,[0,1,4]);
assert(E.checkConstraint(snake,short,3));
assert(satisfiable(3,short,[snake]));
const pathAndRing=board(5,[0,1,18,19,23,24]);
assert(!E.checkConstraint(snake,pathAndRing,5));
assert(!satisfiable(5,pathAndRing,[snake]),'local degrees and two ends do not connect an independent ring');
for(const [rows,opts,expected] of [
  [['0..','...','...'],{p:true},[1,3,4]],
  [['5..','...','...'],{e:true},[1,2,3,6]],
]){
  const ctx=IHS.buildCtx(3,rows,{...opts,conn:false});
  const result=IHS.computeBackbone(3,ctx.facts,ctx.cands);
  assert(!result.err,result.err);
  assert.deepEqual(result.backbone.map(x=>[x.cell,x.value]),expected.map(cell=>[cell,0]));
  assert(ctx.cands.every(clue=>clue.kind==='clue'&&Object.keys(opts).every(key=>clue[key])));
}
assert(IHS.buildCtx(3,['...','...','...'],{conn:false,snake:true}).cands.some(c=>c.kind==='snake'));
assert(IHS.checkCandidate(snake,short,3));
assert(!IHS.checkCandidate(snake,pathAndRing,5));
const Prover=require('./prover');
for(const key of ['p','e','snake']){
  const result=Prover.proveHint({N:3,rows:['...','...','...'],target:{cell:0,value:0},[key]:true});
  assert(!result.ok&&result.unsupportedRules.includes(key),'pending proof rules must not be read as ordinary clues');
}
console.log('PASS P/E/S engine, IHS, and four/eight-neighbor connectivity boundaries');
