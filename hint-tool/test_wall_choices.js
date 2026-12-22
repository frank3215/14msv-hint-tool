'use strict';
// Selection is separate from validity: a short, exhaustive W split can lead,
// and its independently numbered straight proof must remain selectable.
const assert=require('node:assert/strict'),P=require('./prover');
const cases='wall-layout-cases', isCase=p=>p.root.steps.some(s=>s.rule?.type===cases);
const q=(rows,cell,value,cs)=>({N:rows.length,rows,wall:true,target:{cell,value},evidence:cs.map(([cell,value])=>({kind:'clue',cell,value}))});
const two=q(['?1.bF','?b.bF','FFbj?','.....','.....'],7,1,[[12,12],[13,111]]);
for(const input of [two,{...two,evidence:two.evidence.slice().reverse()}]){
  const result=P.proveHint(input,{alternatives:true});assert.ok(result.ok,result.error);
  const normal=P.proveHint(input);assert.ok(normal.ok,normal.error);
  assert.equal(isCase(normal.proof),isCase(result.proof),'opening the picker may not change the default');
  assert.equal(result.method,'雷段分类');assert.ok(isCase(result.proof));
  assert.ok(P.verifyProof(JSON.parse(JSON.stringify(result.proof))).ok);
  const score=P.proofComplexity(result.proof);assert.ok(score.branches>=2 && score.branches<=3);
  const straight=result.alternatives.find(a=>!isCase(a.proof)&&a.proof.root.direct);
  assert.ok(straight,'preserve independently numbered direct proof');assert.ok(P.verifyProof(straight.proof).ok);
  assert.ok(P.proofComplexity(straight.proof).steps>score.steps);
  assert.equal(P.hasOneStepProof(input),true); // existing two-clue autoplay permission, not a new permission
}
const straightforward=q(['?0?','?.?','???'],4,0,[[1,0]]),unit=P.proveHint(straightforward,{alternatives:true});
assert.ok(unit.ok,unit.error);assert.ok(!isCase(unit.proof));assert.equal(P.proofComplexity(unit.proof).steps,1);
const ordinary=P.proveHint({...straightforward,wall:false},{alternatives:true});
assert.ok(ordinary.ok,ordinary.error);assert.ok([ordinary,...ordinary.alternatives].every(m=>!isCase(m.proof)));
// The question is which run contains the lower clue's right-hand flag.
// Every branch reaches the target; incidental conditional cells are not moves.
const flag=q(['......','...b..','...bFF','...jk?','.jkF5F','?F?FFF'],4,0,[[9,12],[15,12]]);
for(const evidence of [flag.evidence,flag.evidence.slice().reverse()]){
  const input={...flag,evidence};
  for(const alternatives of [false,true]){
    const result=P.proveHint(input,{alternatives});assert.ok(result.ok,result.error);
    const step=result.proof.root.steps[0],r=step.rule;
    assert.equal(r.source,15);assert.equal(r.other,9);assert.deepEqual(r.axis,{kind:'flag-length',flag:16});
    assert.deepEqual(step.conclusions,[{cell:4,val:0}]);
    assert.deepEqual(r.cases.map(c=>[c.key,c.outcome]),[[2,'goal'],[1,'goal']]);
    assert.ok(P.verifyProof(result.proof).ok);
    if(alternatives)assert.ok(result.alternatives.some(m=>!isCase(m.proof)));
  }
}
console.log('PASS: W 少量自然分类可首选，拆卡直证仍可选，简单扣数与其他规则维持原选择');
