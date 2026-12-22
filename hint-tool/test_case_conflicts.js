'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./count_bounds'),Core=require('./proof_core'),V=require('./proof_view');
const base=['?FF2F33F','3?4??FF?','FF?F43?F','F4FF3F32','2???423F','1F?F..4.','24F.5...','F?F?F...'];
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=c>>3,k=c%8;if(mirror)k=7-k;for(let t=0;t<turn;t++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...base.join('')].forEach((v,c)=>grid[map(c)]=v);
  const rows=Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),st=Core.parseRows(8,rows),target={cell:map(45),value:1};
  const ctx={N:8,adj:Core.buildAdj(8),clues:[{cell:map(46),value:4},{cell:map(52),value:5}],triple:true};
  const node=C.proveOverlapCases(ctx,st,target,'single',Array.from({length:64},(_,i)=>i).filter(i=>i!==map(44)));assert(node);
  const p={version:1,mode:'direct',N:8,rows,facts:[...st],clues:ctx.clues,triple:true,target,root:node},rule=node.steps[0].rule;
  assert(P.verifyProof(p).ok);assert.equal(rule.cases.filter(c=>c.conflict).length,1);assert(rule.cases[1].conflict);
  assert.equal(P.queryProperty({N:8,rows,evidence:[...ctx.clues.map(c=>({kind:'clue',...c})),{kind:'triple'}],target},[target.cell]).min,1);
  const text=P.renderProofText(p),html=P.renderProofHtml(p);assert(text.includes('产生矛盾'));assert(text.includes('排除 1 种矛盾情况'));assert(!/undefined|NaN/.test(text+html));
  for(const mutate of [p=>delete p.root.steps[0].rule.cases[1].conflict,p=>p.root.steps[0].rule.cases.pop(),
    p=>p.root.steps[0].rule.cases[1].conflict={kind:'triple',cells:[map(0),map(1),map(2)].sort((a,b)=>a-b)},
    p=>p.root.steps[0].rule.cases[1].steps.pop(),p=>p.root.steps[0].rule.cases[1].count=0,
    p=>p.root.steps[0].rule.cases[0].steps=[],p=>p.triple=false]) {
    const fake=structuredClone(p);mutate(fake);assert(!P.verifyProof(fake).ok,mutate.toString());
  }
  const cards=[],make=V.createProofWriter;V.createProofWriter=ctx=>{const w=make(ctx),card=w.card;w.card=spec=>{const c=card(spec);cards.push({...c,before:spec.before.slice()});return c;};return w;};
  try{P.renderProofHtml(p);}finally{V.createProofWriter=make;}
  assert.equal(cards.length,3);assert(cards.every(c=>c.before[map(45)]===-1));assert.equal(cards.at(-1).after[map(45)],1);
}
// A zero clue provides a native clue conflict and a separately checked bound
// conflict. Neither requires the impossible branch to conclude the target.
for(const boundConflict of [false,true]) {
  const rows=['...','?0?','???'],st=Core.parseRows(3,rows),ctx={N:3,adj:Core.buildAdj(3),clues:[{cell:4,value:0}],triple:true},target={cell:1,value:0};
  const unit=(val)=>({kind:'derive',rule:{type:'case-count-unit',from:{kind:'bound',id:1}},conclusions:[{cell:0,val}]}),
    source={kind:'bound',id:2,bound:{cells:[0,1,2],side:'exact',value:0},rule:{type:'sum',from:[{kind:'clue',cell:4,side:'exact'}]}};
  const rule={type:'cell-count-cases',shared:[0],target,cases:[{count:0,steps:[unit(0),{kind:'derive',rule:{type:'case-count-unit',from:{kind:'clue',cell:4,side:'exact'}},conclusions:[{cell:1,val:0},{cell:2,val:0}]}]},
    {count:1,steps:boundConflict?[source,unit(1)]:[unit(1)],conflict:boundConflict?{kind:'bound',id:2}:{kind:'clue',cell:4}}]};
  assert(C.inspectOverlapCases(rule,ctx,st));const p={version:1,mode:'direct',N:3,rows,facts:[...st],clues:ctx.clues,triple:true,target,root:{direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:[{cell:1,val:0}]}]}};
  assert(P.verifyProof(p).ok);assert(!/undefined|NaN/.test(P.renderProofText(p)+P.renderProofHtml(p)));
  const fake=structuredClone(p);fake.root.steps[0].rule.cases[1].conflict={kind:'bound',id:99};assert(!P.verifyProof(fake).ok);
}
const result=P.proveHint({N:8,rows:base,evidence:[{kind:'clue',cell:46,value:4},{kind:'clue',cell:52,value:5},{kind:'triple'}],target:{cell:45,value:1}},{alternatives:true});assert(result.ok,result.error);
assert(P.verifyProof(result.proof).ok);
assert(result.alternatives.every(a=>P.verifyProof(a.proof).ok),'更便宜的枚举格可以改变备选列表，证书仍须独立成立');
{
  const rows=['F..','?0?','???'],st=Core.parseRows(3,rows),ctx={N:3,adj:Core.buildAdj(3),clues:[{cell:4,value:0}],triple:true};
  const rule={type:'cell-count-cases',shared:[1],target:{cell:2,value:0},cases:[0,1].map(count=>({count,
    steps:[{kind:'derive',rule:{type:'case-count-unit',from:{kind:'bound',id:1}},conclusions:[{cell:1,val:count}]}],conflict:{kind:'clue',cell:4}}))};
  assert(rule.cases.every(c=>C.verifyOverlapBranch(ctx,st,[1],c.count,c.steps,rule.target,c.conflict)));
  assert.equal(C.inspectOverlapCases(rule,ctx,st),null,'不能以全部分支矛盾冒充保留分支证明');
}
console.log('PASS: native triple/clue/bound conflicts, original left pivot, 8 symmetries/SAT, alternatives, forged proofs, branch isolation and HTML/text');
