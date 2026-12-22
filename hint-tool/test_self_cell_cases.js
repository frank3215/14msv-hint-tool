'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./count_bounds'),Core=require('./proof_core'),V=require('./proof_view'),Cost=require('./proof_cost');
const base=['?FF2F33F','3?4??FF?','FF?F43?F','F4FF3F32','2???423F','1F?F..4.','24F.5...','F?F?F...'];
for(const [targetCell,targetValue] of [[44,0],[45,1]])for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=c>>3,k=c%8;if(mirror)k=7-k;for(let t=0;t<turn;t++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...base.join('')].forEach((v,c)=>grid[map(c)]=v);
  const rows=Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),st=Core.parseRows(8,rows),target={cell:map(targetCell),value:targetValue},
    ctx={N:8,adj:Core.buildAdj(8),clues:[{cell:map(46),value:4},{cell:map(52),value:5}],triple:true};
  const node=C.proveOverlapCases(ctx,st,target,'single');assert(node);const rule=node.steps[0].rule;
  assert.deepEqual(rule.shared,[target.cell]);assert.equal(rule.cases.filter(c=>c.conflict).length,1);
  assert(rule.cases.find(c=>c.count===1-targetValue).conflict);
  const p={version:1,mode:'direct',N:8,rows,facts:[...st],clues:ctx.clues,triple:true,target,root:node};
  assert(P.verifyProof(p).ok);assert.deepEqual(P.proofComplexity(p),{steps:1,branches:0});
  const html=P.renderProofHtml(p),text=P.renderProofText(p);assert(!html.includes('poverlap-merge'));assert(text.includes('产生矛盾'));assert(!/undefined|NaN/.test(html+text));
  const cards=[],make=V.createProofWriter;V.createProofWriter=ctx=>{const w=make(ctx),card=w.card;w.card=spec=>{const c=card(spec);cards.push({...c,before:spec.before.slice()});return c;};return w;};
  try{P.renderProofHtml(p);}finally{V.createProofWriter=make;}
  assert.equal(cards.length,1);assert.equal(cards[0].before[target.cell],-1);assert.equal(cards[0].after[target.cell],targetValue);
  for(const mutate of [p=>delete p.root.steps[0].rule.cases[1-targetValue].conflict,
    p=>p.root.steps[0].rule.cases.pop(),p=>p.root.steps[0].rule.cases[1-targetValue].steps=[],p=>p.triple=false]) {
    const fake=structuredClone(p);mutate(fake);assert(!P.verifyProof(fake).ok);
  }
  if(!mirror&&!turn) {
    const input={N:8,rows,evidence:[...ctx.clues.map(c=>({kind:'clue',...c})),{kind:'triple'}],target};
    const result=P.proveHint(input,{alternatives:true});assert(result.ok,result.error);assert(P.verifyProof(result.proof).ok);
    assert(result.proof.stats.argumentCost<=Cost.fromNode({...ctx,target},st,node).effort,'默认按必要论证费用比较，不固定旧枚举模板');
    assert(result.method==='目标格雷空枚举'||result.alternatives.some(a=>a.method==='目标格雷空枚举'),'自枚举仍应可供选择');
    assert.equal(P.queryProperty(input,[target.cell]).min,targetValue);
    const avoid=P.proveHint(input,{preferences:{avoidRefutation:true}});assert(avoid.ok,avoid.error);assert.deepEqual(avoid.proof.selection.unmet,[]);
    assert(!avoid.proof.root.steps.some(s=>s.rule.type==='cell-count-cases'&&s.rule.shared[0]===target.cell));
  }
}
console.log('PASS: self-target SAFE/MINE enumeration, 16 symmetries, single card, forged cases, cost-based defaults and refutation preference');
