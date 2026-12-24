'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const Core=require('./proof_core');
const Composition=require('./proof_composition');
const Certificate=require('./proof_certificate');
const State=require('./proof_state');
const Prover=require('./prover');

const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const producingEntry=(trace,ref)=>trace.steps.find(entry=>entry.facts.some(f=>
  f.kind===ref.kind&&f.scope===ref.scope&&f.id===ref.id));

function checkDefaultCase(name,expected){
  const board=require('./pattern_cases/'+name).board;
  const input={N:board.rows.length,rows:board.rows.slice(),liar:true,
    evidence:board.clues.map(clue=>({kind:'clue',cell:clue.cell,value:clue.value})),
    target:{...board.target}};
  const found=Prover.proveHint(input);
  assert(found.ok,found.error||name+' 默认搜索未通过');
  assert.equal(found.proof.mode,'direct',name+' 必须得到直接证明');
  const checked=Prover.verifyProof(found.proof);
  assert(checked.ok,checked.errors.join('; '));
  assert(!checked.trace.assumptions.length,name+' 不应使用假设');
  assert(checked.trace.steps.every(entry=>!entry.children.length),name+' 不应分支');
  assert.equal(checked.trace.after[board.target.cell],board.target.value);

  const needed=Certificate.directGoalSteps(checked.trace,found.proof.target);
  const ops=needed.map(entry=>entry.step.op);
  for(const op of ['l.count-source','group-parity.combine','group-parity.tight',
    'count.project','count.source','count.sum','count.compare',
    'bool.difference-implication','bool.transitive','count.remainder','bool.cover'])
    assert(ops.includes(op),name+' 实际目标依赖缺少 '+op);

  const authorized=new Set(board.clues.map(clue=>clue.cell)),usedClues=new Set();
  for(const entry of needed){
    const step=entry.step;
    if(step.op==='l.count-source')usedClues.add(step.args.clue.cell);
    if(step.op==='group-parity.combine')
      for(const clue of step.args.clues)usedClues.add(clue.cell);
    if(step.op==='count.source')
      assert(!step.premises.some(premise=>premise.kind==='clue'),
        name+' 普通 count.source 不得读取 [L] 线索');
  }
  assert.deepEqual([...usedClues].sort((a,b)=>a-b),[...authorized].sort((a,b)=>a-b),
    name+' 读取链必须实际使用全部三条授权线索');

  const parity=needed.find(entry=>entry.step.op==='group-parity.combine'&&
    entry.step.claims.some(claim=>claim.prop.theory==='group-parity'&&
      claim.prop.body.value===1&&same(claim.prop.body.cells,board.expect.cells)));
  assert(parity,name+' 的实际目标依赖缺少多格奇偶结论');

  const compare=needed.find(entry=>entry.step.op==='count.compare');
  assert(compare,name+' 的实际目标依赖缺少 count.compare');
  assert.deepEqual(compare.step.claims[0].prop.body,board.difference);
  assert.equal(compare.step.claims[0].prop.body.positive.length,expected.positive,
    name+' 的推广必须改变多格一侧的长度');
  assert(compare.premises.some(premise=>producingEntry(checked.trace,premise.ref)?.step.op===
    'group-parity.tight'),name+' 的 compare 必须消费真正推导的 exact count');
  const implication=needed.find(entry=>entry.step.op==='bool.difference-implication');
  assert(implication,name+' 的实际目标依赖缺少差值为零的携雷蕴含');
  assert.equal(implication.step.claims.length,board.difference.positive.length);
  assert.equal(producingEntry(checked.trace,implication.premises[0].ref)?.step.op,
    'count.compare');

  console.log('PASS default L '+name+' · '+found.proof.root.steps.length+
    '步无分支直接证书 · 公共 verifyProof 通过 · 三条线索 / parity / compare 实际参与');
  return found;
}

function checkRegistryAndGuard(){
  assert(Composition.registry.theories['group-parity']);
  for(const op of ['l.count-source','group-parity.combine','group-parity.tight',
    'count.compare','bool.difference-implication'])
    assert.equal(typeof Composition.registry.operators[op]?.check,'function','默认注册缺失 '+op);

  const rows=['.1.','...','...'],N=3,n=9;
  const facts=Array.from(Core.parseRows(N,rows)),adj=Core.buildAdj(N);
  const cells=adj[1].filter(cell=>facts[cell]===-1);
  const source={kind:'operator',op:'count.source',args:{},
    premises:[{kind:'clue',cell:1}],
    claims:[{id:1,prop:Composition.count({cells,side:'exact',value:1})}],children:[]};
  const runtime=Certificate.createRuntime();
  const base={N,n,rows:rows.slice(),clues:[{cell:1,value:1}],facts,adj,multi:false,total:null};
  const ordinary={...base,liar:false},liar={...base,liar:true};
  assert(runtime.inspectOperator(ordinary,
    State.createState(ordinary,facts,{scope:'root',version:2}),source),
  '对照的普通数字来源应通过');
  assert.equal(runtime.inspectOperator(liar,
    State.createState(liar,facts,{scope:'root',version:2}),source),null,
  '[L] 下普通 count.source 仍须拒绝原始数字');

  for(const file of ['proof_composition.js','proof_operators.js','proof_search.js','proof_group_parity.js']){
    const text=fs.readFileSync(path.join(__dirname,file),'utf8');
    assert(!text.includes('l-group-parity-support')&&!text.includes('pattern_cases/'),
      file+' 不得依赖 pattern support');
  }
}

checkRegistryAndGuard();
checkDefaultCase('l-group-parity-original',{positive:2});
checkDefaultCase('l-count-difference-promoted',{positive:3});
console.log('PASS L default registry, public replay, three-clue reads, parity/compare dependency, variable groups and ordinary guard');
