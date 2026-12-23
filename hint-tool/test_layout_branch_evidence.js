'use strict';
const assert=require('node:assert/strict'),K=require('./proof_core'),C=require('./count_bounds_core'),P=require('./prover');
const board=require('./pattern_cases/mixed-corner').board;
function find(board,budget){
  const N=board.rows.length,ctx={...board,N,adj:K.buildAdj(N)},st=K.parseRows(N,board.rows);
  const root=C.proveLayoutCases(ctx,st,ctx.target,false,budget);assert(root);
  const rule=root.steps[0].rule,check=(r,c=ctx)=>!!C.inspectLayoutCases(r,c,st);
  assert(check(rule));return {rule,check,ctx};
}
const input={N:8,rows:board.rows,target:board.target,evidence:[...board.clues.map(c=>({kind:'clue',...c})),{kind:'outside'}]};
const r=P.proveHint(input,{alternatives:true});
const proof=[r.proof,...r.alternatives.map(a=>a.proof)].find(p=>p.root.steps[0].rule?.type==='clue-layout-cases');
assert(proof&&P.verifyProof(proof).ok);assert(P.renderProofHtml(proof).includes('2×2 不能雷空交错'));
const {rule,ctx,check}=find(board);
assert.equal(rule.clue,3);assert.equal(rule.layouts.length,2);assert.equal(rule.excluded.length,0);
assert(rule.layouts.some(l=>l.trace.some(t=>t.ref.kind==='layout-face'&&t.ref.from?.cell===12)));
assert(rule.layouts.some(l=>l.trace.some(t=>t.ref.kind==='layout-face'&&!t.ref.from)&&l.trace.some(t=>t.ref.kind==='clue')));
assert(!check(rule,{...ctx,outside:false}));assert(!check(rule,{...ctx,clues:[board.clues[0]]}));
const one=structuredClone(board);one.rows[2]='...?FFF.';
const single=find(one);assert.equal(single.rule.layouts.length,1);assert.equal(single.rule.excluded.length,1);
assert(!single.rule.cells.includes(one.target.cell));
assert(!single.check({...single.rule,excluded:[]}));assert(!single.check({...single.rule,layouts:[]}));
const total=find({rows:['...?', '.1.?','????','???.'],clues:[{cell:5,value:1}],total:1,target:{cell:15,value:0}},5);
assert.equal(total.rule.layouts.length,5);assert(total.rule.layouts.every(l=>l.trace.some(t=>t.ref.kind==='total')));
assert(!total.check(total.rule,{...total.ctx,total:null}));assert(!total.check({...total.rule,layouts:total.rule.layouts.slice(1)}));
console.log('PASS: 原盘两支推出区外目标；一支存活；五支用总雷数回放；缺支或缺证据拒绝');

// Run the shared branch path itself (the compact layout fast path also
// solves this board). No test supplies placements, operators or steps.
const Cases=require('./proof_cases'),Cert=require('./proof_certificate');
const sharedCtx={...ctx,version:2,n:ctx.N**2,facts:Array.from(K.parseRows(ctx.N,ctx.rows))};
const root=Cases.proveRegisteredLayouts(sharedCtx,sharedCtx.facts,board.target,{
  replayNode:Cert.replayNode,createReplayHandle:Cert.createReplayHandle});
const verify=root=>Cert.verifyProof({...sharedCtx,mode:'direct',root}).ok;
assert(root&&verify(root));
const branches=root.steps.at(-1).rule.cases;
assert.equal(branches.length,2);
assert(branches.some(c=>c.node.steps.some(s=>s.op==='bool.implication-cap')));
assert(branches.every(c=>c.node.finish.type==='goal'&&!c.node.steps.some(s=>s.rule?.type==='cases')));
const crossed=structuredClone(root),children=crossed.steps.at(-1).rule.cases;
children[0].node.assumptions=children[1].node.assumptions;
assert(!verify(crossed));
console.log('PASS: 雷位分支调用主盘算子，两个独立子证明可回放，交换分支假设被拒绝');
