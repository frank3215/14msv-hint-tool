'use strict';
const assert=require('node:assert/strict'),C=require('./proof_composition'),S=require('./proof_state'),O=require('./proof_operators'),
  R=require('./proof_certificate'),Cases=require('./proof_cases'),Cost=require('./proof_cost'),Core=require('./proof_core'),P=require('./prover');
const context=value=>{const rows=[value+'.','..'];return {N:2,n:4,rows,facts:Core.parseRows(2,rows),adj:Core.buildAdj(2),clues:[{cell:0,value:+value}]};};
const atom=(op,claims,premises=[],args={})=>({kind:'operator',op,premises,args,claims:claims.map(([id,prop])=>({id,prop})),children:[]});
const node=(scope,assumptions,steps,finish={type:'goal'},imports=[])=>({scope,assumptions,steps,finish,imports});
const ref=(id,scope='root')=>({scope,id});
const source=(id,cells,value)=>atom('count.source',[[id,C.count({cells,side:'exact',value})]],[{kind:'clue',cell:0}]);
function apply(ctx,state,step,inspector=O.inspectOperator){const effect=inspector(ctx,state,step);assert(effect,JSON.stringify(step));return {state:S.commitChecked(state,effect),effect};}
// Shared Prop IDs, ordinary count mathematics and both directions of the old adapter.
{
  const ctx=context('0'),initial=S.createState(ctx,ctx.facts),a=source(1,[1,2,3],0),first=apply(ctx,initial,a);
  assert.equal(S.nextId(first.state,'prop'),2);assert.equal(S.nextId(first.state,'bound'),1);
  assert.equal(S.readFact(first.state,ref(1)).content.theory,'count');
  const b=atom('count.fill',[ [2,C.bool(1,0)],[3,C.bool(2,0)],[4,C.bool(3,0)] ],[ref(1)]);
  const last=apply(ctx,first.state,b);assert.deepEqual(S.snapshot(last.state).st,[0,0,0,0]);
  const legacy={kind:'derive',rule:{type:'count-fill',from:{kind:'prop',...ref(1)}},conclusions:[1,2,3].map(cell=>({cell,val:0}))};
  assert(O.inspectOperator(ctx,first.state,legacy));
  let ledger=Cost.advance(Cost.create(ctx,S.snapshot(initial)),a,first.effect);ledger=Cost.advance(ledger,b,last.effect);
  assert.equal(ledger.used.size,1,'原子来源零费，填充一次计费');
  const fake=structuredClone(b);fake.claims[0].prop.body.val=1;assert.equal(O.inspectOperator(ctx,first.state,fake),null);
  assert.equal(O.inspectOperator(ctx,initial,atom('unregistered',[[1,C.bool(1,0)]])),null);
  assert.equal(O.inspectOperator(ctx,first.state,atom('count.fill',b.claims.map(c=>[c.id,c.prop]),[ref(1,'sibling')])),null);
  // Same-scope splicing retains existing facts and uses the next Prop ID.
  const splice=node('root',[],[b]);
  const r=R.replayNode(ctx,splice,first.state,{type:'segment',target:{prop:C.bool(1,0)}},[]);assert.equal(r.status,'proved');
  const one=context('1'),parent=apply(one,S.createState(one,one.facts),source(1,[1,2,3],1)).state,
    child=S.forkState(parent,[{kind:'cell',cell:1,val:0}],{scope:'root/child',imports:[{kind:'prop',...ref(1)}]});
  assert(apply(one,child,source(1,[2,3],1)).state,'有导入事实的子作用域也能使用通用原子算子');
}
// A Boolean refutation composed with a count source; the wrapper adds no cost.
{
  const ctx=context('0'),child=node('root/refute:0',[{kind:'cell',cell:1,val:1}],[],{type:'conflict',conflict:{type:'clue-conflict',clue:{cell:0}}}),
    lemma=C.refute(1,C.bool(1,0),[child]),after=source(2,[2,3],0),sequence={kind:'operator',op:'sequence',premises:[],args:{},claims:[],children:[lemma,after]},
    root=node('root',[],[sequence]),proof={version:2,...ctx,facts:Array.from(ctx.facts),mode:'direct',target:{cell:1,value:0},root};
  const checked=P.verifyProof(proof);assert(checked.ok,checked.errors.join(';'));
  assert.equal(Cost.fromTrace(ctx,checked.trace).effort,1);
  assert.equal(Cost.fromNode({...ctx,target:proof.target},ctx.facts,root).effort,1,'未回放排序与受检费用共用论证模型');
  assert.match(P.renderProofText(proof),/引理/);assert.doesNotMatch(P.renderProofHtml(proof),/undefined|NaN/);
  const searched=Cases.searchBranch(ctx,S.createState(ctx,ctx.facts),{type:'goal',target:{cell:1,value:0}},
    Cases.createSession({ms:1000,work:20000,checks:2000,maxDepth:0}),R,{scope:'root',initialSteps:[sequence]});
  assert.equal(searched.status,'proved');assert.equal(searched.effort,1,'搜索按同一接口消费顺序组合');
  const mutated=structuredClone(proof);mutated.root.steps[0].children[0].children[0].assumptions[0].val=0;
  assert(!P.verifyProof(mutated).ok);
}
// A new parity theory uses the same frontier, source inspection and refutation.
{
  const registry=C.createRegistry({theories:{parity:{normalize:(b,s)=>Array.isArray(b.cells)&&b.cells.length&&
    b.cells.every(c=>Number.isInteger(c)&&c>=0&&c<s.st.length)&&[0,1].includes(b.val)?{cells:b.cells.slice().sort((a,b)=>a-b),val:b.val}:null,
    negate:b=>[[{theory:'parity',body:{...b,val:1-b.val}}]],split:b=>[0,1].map(val=>[{theory:'parity',body:{...b,val}}])}},
    operators:{'parity.from-count':{check:(ctx,s,{claims,premises})=>claims.length===1&&premises.length===1&&premises[0].fact?.side==='exact'&&
      C.stable(claims[0].prop.body.cells)===C.stable(premises[0].fact.cells)&&claims[0].prop.body.val===premises[0].fact.value%2,
      *generate(ctx,s){const cells=ctx.adj[0].filter(c=>s.st[c]===-1),value=ctx.clues[0].value-ctx.adj[0].filter(c=>s.st[c]===1).length;
        if(cells.length)yield atom('parity.from-count',[[Math.max(0,...s.facts.filter(f=>f.kind==='prop'&&f.scope===s.scope).map(f=>f.id))+1,
          {theory:'parity',body:{cells,val:value%2}}]],[{kind:'clue',cell:0}]);}}}});
  const runtime=R.createRuntime(registry),ctx=context('1'),prop={theory:'parity',body:{cells:[1,2,3],val:1}},
    result=Cases.generatePropProof(ctx,ctx.facts,prop,{ms:1000,work:20000,checks:2000},runtime);
  assert.equal(result.status,'proved');assert.equal(result.effort,2);
  assert.equal(Cost.fromNode({...ctx,target:{prop}},ctx.facts,result.node).effort,2);
  assert.equal(S.snapshot(result.state).st[1],-1,'自定义引理不泄漏分支赋值');
  assert.equal(S.readFact(result.state,ref(1)).content.theory,'parity');
  const fake=structuredClone(result.node);fake.steps[0].children[0].finish.conflict.against.id=999;
  assert.equal(runtime.replayNode(ctx,fake,S.createState(ctx,ctx.facts),{type:'segment',target:{prop}},[]).status,'open');
  assert.equal(R.replayNode(ctx,result.node,S.createState(ctx,ctx.facts),{type:'segment',target:{prop}},[]).status,'open','证书不能自行注册理论');
  // The same cases operator can return a count proposition from custom cases.
  const count=C.count({cells:[1,2,3],side:'exact',value:1}),children=[0,1].map(val=>
    node('root/step:0/case:'+val,[{kind:'prop',prop:{theory:'parity',body:{cells:[1,2,3],val}}}],[source(2,[1,2,3],1)])),
    cases={kind:'operator',op:'cases',premises:[],args:{split:prop},claims:[{id:1,prop:count}],children},
    merged=runtime.replayNode(ctx,node('root',[],[cases]),S.createState(ctx,ctx.facts),{type:'segment',target:{prop:count}},[]);
  assert.equal(merged.status,'proved');assert.equal(Cost.fromTrace(ctx,merged.trace).effort,0);
  const incomplete=structuredClone(cases);incomplete.children.pop();
  assert.equal(runtime.replayNode(ctx,node('root',[],[incomplete]),S.createState(ctx,ctx.facts),{type:'segment',target:{prop:count}},[]).status,'open');
}
console.log('PASS: Prop统一引用、原子组合、顺序拼接、通用反证与分类、新理论自动搜索、费用与假设隔离');
