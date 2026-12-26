'use strict';
const assert=require('node:assert/strict');
const P=require('../prover'),View=require('../proof_view'),Algebra=require('../proof_algebra_view'),
  Audit=require('../scan_proof_audit'),Core=require('../proof_core'),Rules=require('../proof_rules');

const preferences={avoidRefutation:true,avoidArithmetic:true,avoidCases:true,avoidImplications:true,avoidAttention:true};
const board={rows:['.....','1....','.....','.....','.....'],multi:true,
  clues:[{cell:5,value:1}],target:{cell:1,value:0}};
const flagged={...board,rows:['F....','2....','.....','.....','.....'],clues:[{cell:5,value:2}]};
const mine={...board,rows:['.....','4?...','?....','.....','.....'],clues:[{cell:5,value:4}],
  target:{cell:1,value:1}};

function request(b){
  return {N:b.rows.length,rows:b.rows.slice(),multi:true,target:{...b.target},
    evidence:b.clues.map(c=>({kind:'clue',...c}))};
}
function findProduction(b){
  const input=request(b),result=P.proveHint(input,{alternatives:true,preferences});
  assert(result.ok,result.error);
  assert(P.verifyProof(result.proof).ok);
  assert.equal(result.proof.mode,'direct');
  assert.equal(result.proof.total,null,'不能注入总雷数');
  assert.deepEqual(result.proof.clues,b.clues);
  return {input,result,proof:result.proof};
}

function renderBoth(proof){
  const original=View.createProofWriter,cards=[];
  View.createProofWriter=ctx=>{
    const writer=original(ctx),make=writer.card;
    writer.card=spec=>{const card=make(spec);cards.push(card);return card;};
    return writer;
  };
  let html,text;
  try{html=P.renderProofHtml(proof);text=P.renderProofText(proof);}
  finally{View.createProofWriter=original;}
  assert.equal(cards.length,2,'HTML 和文本必须都使用公共 writer');
  assert.equal(cards[0].title,cards[1].title);
  assert.equal(cards[0].text,cards[1].text);
  assert.deepEqual(cards[0].after,cards[1].after);
  assert.deepEqual(cards[0].references,cards[1].references);
  assert.deepEqual(cards[0].references.clues,proof.clues.map(c=>c.cell));
  assert.match(html,/pweighted-capacity/);
  assert(!/逐格算式|加权(?:计数|组合)|由奇偶性|反设|假设|若|[×÷]|undefined|NaN|\u0001|\u0002/.test(html+text));
  assert(!/[+=×÷]/.test((cards[0].title+cards[0].text).replace(/<[^>]*>/g,'')));
  assert.match(cards[0].title,/A/,'标题须指明具体结论格');
  const expected=original(proof).text([cards[0]]);
  assert(text.includes(expected),'文本须直接采用同一图卡数据');
  return {html,text,card:cards[0]};
}

const PREFERENCE_ORDER=['avoidRefutation','avoidCases','avoidArithmetic','avoidImplications','avoidAttention'];
const STYLE_FIELDS=['enumeration','cases','refutation','implication','arithmetic','attention'];
function unmetFromTraits(traits,preferences){
  const used=new Set();
  if(traits.refutation)used.add('avoidRefutation');
  if(traits.cases)used.add('avoidCases');
  if(traits.arithmetic)used.add('avoidArithmetic');
  if(traits.implication)used.add('avoidImplications');
  if(traits.attention)used.add('avoidAttention');
  return PREFERENCE_ORDER.filter(key=>used.has(key)&&(!preferences||preferences[key]===true));
}
function assertTruthfulCandidates(input,result,label){
  const entries=[{method:result.method,proof:result.proof,traits:result.traits},
    ...(result.alternatives||[]).map(entry=>({method:entry.method,proof:entry.proof,traits:entry.traits}))];
  const preferences=result.proof.selection.preferences;
  for(const [index,entry] of entries.entries()){
    const tag=label+' candidate '+index+' '+(entry.method||'');
    assert(entry.traits, tag+': public traits required');
    assert.equal(P.verifyProof(structuredClone(entry.proof)).ok,true,tag+': public replay');
    assert.deepEqual(entry.proof.selection.preferences,preferences,tag+': requested preferences');
    assert(Array.isArray(entry.proof.selection.unmet),tag+': selection.unmet array');
    const audit=Audit.auditProof(structuredClone(input),{ok:true,proof:structuredClone(entry.proof)});
    assert.equal(audit.verified,true,tag+': audit replay');
    assert(!audit.flags.includes('selection-unmet-mismatch'),tag+': no selection-unmet-mismatch');
    assert.deepEqual([...audit.unmet].sort(),unmetFromTraits(entry.traits,null).sort(),
      tag+': audit unmet mirrors public traits');
    for(const field of STYLE_FIELDS){
      assert.equal(audit.flags.includes('human-presentation-'+field),entry.traits[field]===true,
        tag+': human style flag '+field);
    }
    const nonDirect=Boolean(entry.traits.enumeration||entry.traits.cases||entry.traits.refutation);
    assert.equal(audit.flags.includes('human-presentation-not-direct'),nonDirect,tag+': human not-direct');
    assert.equal(audit.flags.includes('human-presentation-direct'),!nonDirect,tag+': human direct');
    if(audit.flags.includes('certificate-mode-direct'))
      assert.equal(audit.flags.includes('mode-direct'),!nonDirect,tag+': mode-direct follows human directness');
    assert.deepEqual([...entry.proof.selection.unmet].sort(),unmetFromTraits(entry.traits,preferences).sort(),
      tag+': selection.unmet is request-filtered actual trait truth');
    const text=P.renderProofText(structuredClone(entry.proof),structuredClone(input));
    const html=P.renderProofHtml(structuredClone(entry.proof),structuredClone(input));
    assert(text.length>0&&html.length>0,tag+': public text/html render');
  }
  const chosen=result.proof.selection.unmet;
  for(const alternative of result.alternatives||[]){
    const other=alternative.proof.selection.unmet;
    assert(chosen.length<other.length||(chosen.length===other.length&&
      (!chosen.includes('avoidCases')||other.includes('avoidCases'))),
      label+': chosen proof must not have worse requested preference ordering than offered alternatives');
  }
  return entries;
}

function readable(b){
  const found=findProduction(b),{proof,input,result}=found;
  assert.equal(proof.root.steps.length,1);
  assert.deepEqual(proof.root.steps.map(s=>s.rule.type),['weighted-balance']);
  const analysis=Algebra.inspectWeightedCapacity(proof,proof.facts,proof.root.steps[0]);
  assert(analysis,'每一条结论都应从同一个 before 重算成立');
  assert.deepEqual(analysis.conclusions.map(x=>({cell:x.cell,val:x.val})),proof.root.steps[0].conclusions);
  const shown=renderBoth(proof),audit=Audit.auditProof(input,result);
  assert.equal(audit.classification,'verified-simple-candidate',audit.reason);
  assert.equal(audit.needsHumanReview,true,'仍须人工审核');
  assert.equal(audit.verified,true);
  for(const flag of ['formal-verified','evidence-boundary-verified','weighted-capacity-direct','human-review-required'])
    assert(audit.flags.includes(flag),flag);
  assert(!audit.flags.some(f=>/arithmetic|selection-unmet-mismatch|definite-reject/.test(f)));
  assert.deepEqual(audit.unmet,[]);
  return {...found,...shown,analysis};
}

function assertArithmetic(b,expectedRule){
  const {input,result}=findProduction(b);
  const entries=assertTruthfulCandidates(input,result,'general weighted arithmetic');
  const found=expectedRule
    ? entries.find(entry=>entry.proof.root.steps.some(s=>expectedRule(s)))
    : entries.find(entry=>entry.traits.arithmetic===true);
  assert(found,'生产 offered 候选应含所需的一般加权算术证明');
  const proof=found.proof;
  assert.equal(proof.mode,'direct');
  assert.equal(proof.selection.preferences.avoidArithmetic,true);
  assert(proof.selection.unmet.includes('avoidArithmetic'),'一般加权候选应如实记录 avoidArithmetic');
  assert.equal(found.traits.arithmetic,true);
  const before=proof.facts.slice();
  for(const step of proof.root.steps){
    assert.equal(Algebra.inspectWeightedCapacity(proof,before,step),null,'一般加权关系不能混入容量适配');
    for(const x of step.conclusions||[])before[x.cell]=x.val;
  }
  assert(!P.renderProofHtml(proof).includes('pweighted-capacity'));
  const audit=Audit.auditProof(input,{ok:true,proof:structuredClone(proof)});
  assert.equal(audit.classification,'arithmetic',audit.reason);
  assert(audit.flags.some(f=>f.startsWith('arithmetic-operator:')));
  assert(audit.flags.includes('definite-reject'));
  assert(audit.flags.includes('human-presentation-arithmetic'));
  assert(!audit.flags.includes('selection-unmet-mismatch'),'truthful public/audit/selection must agree without mismatch');
  assert(!audit.flags.includes('weighted-capacity-direct'));
  return P.renderProofText(structuredClone(proof),structuredClone(input));
}

function find(){
  const original=readable(board);
  assert.match(original.text,/有雷就计 2，线索只剩 1，所以这些格都是空格/);
  assert.deepEqual(original.proof.root.steps[0].count,{cells:[1,11],value:0});

  const flag=readable(flagged);
  assert.equal(flag.analysis.knownPoints,1);
  assert.equal(flag.analysis.need,1);
  assert.deepEqual(flag.analysis.known,[0]);
  assert.match(flag.text,/已占 1 点，未知邻格还需 1 点/);
  assert.equal(P.proveHint(request({...flagged,rows:board.rows}),{preferences}).ok,false,
    '去掉旗后目标必须不再可证，确保旗参与了条件');

  const reverse=readable(mine);
  assert.equal(reverse.analysis.need,4);
  assert(reverse.analysis.conclusions.every(x=>x.val===1&&x.otherCapacity===3));
  assert.match(reverse.text,/即使全是雷，也至多计 3 点，仍不够线索所需的 4 点/);
  assert.deepEqual(reverse.proof.root.steps[0].count,{cells:[1,11],value:4});

  // 现成单格规则也共用容量卡，不能再退回反设文案。
  const ctx={...original.proof,n:25,adj:Core.buildAdj(5),target:board.target},
    step=Rules.createLocalRules(ctx).next(original.proof.facts.slice(),false,true);
  assert.equal(step.rule.type,'weighted-clue-unit');
  const local={...original.proof,root:{assume:null,direct:true,steps:[step]}};
  assert(P.verifyProof(local).ok);
  renderBoth(local);
  assert.equal(Audit.auditProof(original.input,{proof:local}).classification,'verified-simple-candidate');

  const plainPair={rows:['........','........','4.......','......53','........','........','........','........'],
    clues:[{cell:30,value:5},{cell:31,value:3}],target:{cell:29,value:0}};
  assert.match(assertArithmetic(plainPair,s=>s.rule.minus===31),/5 − 3 = 2/);
  assertArithmetic({...plainPair,rows:['........','........','4.......','.....453','........','........','........','........'],
    clues:[{cell:29,value:4},{cell:30,value:5},{cell:31,value:3}],target:{cell:28,value:0}},
    s=>s.rule.subtract?.length>0);
  // 同样单线索、空 subtract，但结论依赖奇偶性，容量比较本身不能定格。
  assert.match(assertArithmetic({rows:['..?','?1?','???'],clues:[{cell:4,value:1}],target:{cell:0,value:1}}),/由奇偶性/);
  return original.proof.root;
}

module.exports={source:{rank:1,fallback:false},board,find,uses:['weighted-balance'],maxSteps:1};
