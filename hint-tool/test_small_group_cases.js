'use strict';
const assert=require('node:assert/strict'), P=require('./prover'), C=require('./count_bounds'), Core=require('./proof_core');
const rows=['..3.....','........','..3..?..','F.?4....','4...3...','F.5.....','...4....','.?......'];
const View=require('./proof_view');
const regions=View.coloredCellGroups([[1,2,3],[1,2,3,4,5],[4,5],[6]],{reserved:[{cells:[4,5],color:'gold'}],cellName:String});
assert.equal(regions.regionColors.get(1),'blue');assert.equal(regions.regionColors.get(3),'blue');assert.equal(regions.regionColors.get(4),'gold');
assert(!regions.regionColors.has(6));assert(regions.name([1,2,3,4,5]).includes('蓝区'));assert(regions.name([1,2,3,4,5]).includes('金区'));
let worst=0;
for(const mirror of [false,true])for(let turn=0;turn<4;turn++) {
  const map=c=>{let r=c>>3,k=c%8;if(mirror)k=7-k;for(let t=0;t<turn;t++)[r,k]=[k,7-r];return r*8+k;};
  const grid=Array(64);[...rows.join('')].forEach((v,c)=>grid[map(c)]=v);
  const input={N:8,rows:Array.from({length:8},(_,r)=>grid.slice(r*8,r*8+8).join('')),evidence:[{kind:'clue',cell:map(42),value:5},{kind:'clue',cell:map(51),value:4},{kind:'triple'}],target:{cell:map(43),value:1}};
  const initial=Core.parseRows(8,input.rows),ctx={N:8,n:64,adj:Core.buildAdj(8),clues:input.evidence.filter(e=>e.kind==='clue').map(({cell,value})=>({cell,value})),triple:true,target:input.target,facts:initial};
  const start=Date.now(),node=C.proveOverlapCases(ctx,initial,input.target,true);worst=Math.max(worst,Date.now()-start);
  assert(node,`小集合搜索遗漏 mirror=${mirror} turn=${turn}`);const rule=node.steps[0].rule;
  assert.equal(rule.shared.length,2);assert(rule.shared.every(c=>initial[c]===-1));assert.deepEqual(rule.cases.map(c=>c.count),[1,2]);assert(C.inspectOverlapCases(rule,ctx,initial));
  const missing=structuredClone(rule);missing.cases.pop();assert(!C.inspectOverlapCases(missing,ctx,initial));
  const fake=structuredClone(rule);fake.premises.at(-1).bound.value=2;assert(!C.inspectOverlapCases(fake,ctx,initial));
  const wrong=structuredClone(rule);wrong.cases.find(c=>!c.conflict).steps.at(-1).conclusions[0].val=0;assert(!C.inspectOverlapCases(wrong,ctx,initial));
  if(!mirror&&!turn) {
    const result=P.proveHint(input,{alternatives:true,preferences:{avoidRefutation:true,avoidCases:false}});
    const proof=result.alternatives.find(a=>a.method==='小集合雷数分类')?.proof;assert(proof);assert(P.verifyProof(proof).ok);
    assert.deepEqual(P.proofComplexity(proof),{steps:4,branches:2});
    assert(!/undefined|NaN/.test(P.renderProofHtml(proof)+P.renderProofText(proof)));assert(/所有可能雷数|所有情况/.test(P.renderProofText(proof)));
  }
}
assert(worst<1500,`搜索耗时 ${worst}ms`);console.log(`PASS: 8种旋转镜像、两格1/2雷分类、独立校验、缺分支/伪造拒绝、HTML和文本；最长 ${worst}ms`);
