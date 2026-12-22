'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),A=require('./proof_algebra_view'),C=require('./proof_composition'),K=require('./proof_core'),X=require('./outside_rules');
const rows=['..F?F1','.42222','..?12F','..F?2F','?.F53?','..FFF?'],facts=Array.from(K.parseRows(6,rows));
const branch=facts.slice();branch[0]=0;branch[12]=branch[13]=1;
const big=X.components(X.geometry(6),c=>branch[c]!==1).find(cs=>cs.includes(0));
const proof={N:6,rows,facts,outside:true,clues:[{cell:7,value:4}],target:{cell:0,value:1},version:2,mode:'refutation',
  root:{direct:false,scope:'root',imports:[],assumptions:[{kind:'cell',cell:0,val:0}],steps:[
    {kind:'operator',op:'bool.outside-corner-quota',args:{pair:[1,6],val:0},premises:[{kind:'clue',cell:7}],children:[],
      claims:[12,13].map((cell,i)=>({id:i+1,prop:C.bool(cell,1)}))}],
    finish:{type:'conflict',conflict:{type:'outside-conflict',kind:'safe',region:big}}}};
assert(P.verifyProof(proof).ok);const {cards,writer}=A.unifiedProofCards(proof),card=cards.at(-1);
assert.deepEqual(card.references.groups,[[18,19,24,25,30,31],[12,13,20,26,32]]);
assert.deepEqual(card.references.singles,[24,0]);assert.equal(card.opts.regionColors.size,11);
assert.match(writer.text([card]),/5 格全是雷/);assert.deepEqual(proof.root.finish.conflict.region,big);
if(require.main===module)console.log('PASS: 已验大区域证书渲染为六格口袋、五雷边界、两个原始锚点');
module.exports={proof,card,writer};
