'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),C=require('./proof_composition'),
  S=require('./proof_state'),O=require('./proof_operators'),K=require('./proof_core'),A=require('./proof_algebra_view');
const op='bool.anchored-cover',rows=['?..FF??','.445420','...FF3?','.......','...4...','.......','...2...'];
const opts={alternatives:true,preferences:{avoidCases:true,avoidRefutation:true,avoidAttention:true}};
for(let t=0;t<8;t++){
  const map=c=>{let r=Math.floor(c/7),k=c%7;if(t>=4)k=6-k;for(let i=0;i<t%4;i++)[r,k]=[k,6-r];return r*7+k;};
  const a=[];[...rows.join('')].forEach((v,c)=>a[map(c)]=v);
  const input={N:7,rows:Array.from({length:7},(_,r)=>a.slice(7*r,7*r+7).join('')),target:{cell:map(25),value:1},
    evidence:[{kind:'clue',cell:map(19),value:3},{kind:'outside'}]};
  const check=x=>{
    assert(x.ok,x.error);const p=x.proof;assert.equal(p.mode,'direct');assert.deepEqual(p.root.assumptions,[]);
    assert.deepEqual(p.root.steps.map(s=>s.op),['implication.outside-corner',op]);
    assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});assert(P.verifyProof(p).ok);
    assert.deepEqual(p.root.steps[0].claims[0].prop.body,{when:{cell:map(26),val:1},then:{cell:map(25),val:1}});
    return p;
  };
  const p=check(P.proveHint(input));
  if(t)continue;
  const choice=P.proveHint({...input,evidence:[{kind:'outside'},{kind:'total',value:20},...a.flatMap((v,cell)=>
    /\d/.test(v)?[{kind:'clue',cell,value:+v}]:[])]},opts);
  check(choice);assert.equal(choice.method,'候选格连带定格');
  const {cards}=A.unifiedProofCards(p);assert.equal(cards[0].after[25],-1);assert.equal(cards[1].after[25],1);
  for(const text of [P.renderProofText(p),P.renderProofHtml(p)]){
    assert.match(text,/转角/);assert.match(text,/恰有 2 颗雷.*中至少有 1 颗雷/s);assert.doesNotMatch(text,/反设|分类讨论|枚举|undefined|NaN/);
  }
  for(const mutate of [q=>q.outside=false,q=>q.root.steps[0].args.anchors[0]=17,
    q=>q.clues[0].value=2,q=>q.root.steps[1].premises.pop(),q=>q.root.steps[1].premises[1].scope='sibling',
    q=>q.root.steps[1].claims[0].prop.body.cell=26,q=>q.root.steps[1].claims[0].prop.body.val=0]){
    const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);
  }
}
// A non-geometric region: two distinct implications are needed. One known
// mine and one known safe in the original source must be debited only once.
const ctx={N:3,n:9,clues:[],adj:K.buildAdj(3)},st=[-1,-1,-1,-1,1,0,0,0,0],cells=[0,1,2,3,4,5];
const ref=(id,scope='parent')=>({kind:'prop',scope,id});
for(const val of [1,0]){
  const f={cells,value:3,side:val?'min':'max'},target={cell:0,val},
    from=a=>C.implies({cell:a,val},target),props=[C.count(f),from(1),from(2)],
    parent=S.forkState(S.createState(ctx,st),props.map(prop=>({kind:'prop',prop})),{scope:'parent'}),
    state=S.forkState(parent,[],{scope:'child',imports:[ref(1),ref(2),ref(3)]}),
    gen=O.generateOperators(ctx,state,{type:'goal',target:{cell:0,value:val}});
  let step;
  try{for(let i=0;i<1000&&!step;i++){const r=gen.advance({workLeft:128,checksLeft:16});if(r.status==='done')break;
    if(r.status==='candidate')step=r.candidate.steps.find(s=>s.op===op);}}finally{gen.close();}
  assert(step,'无需 [O] 即可用已有蕴含');assert.deepEqual(step.premises,[ref(1),ref(2),ref(3)]);
  const effect=O.inspectOperator(ctx,state,step);assert(effect);assert.deepEqual(effect.reads,[{cell:4,val:1},{cell:5,val:0}]);
  assert.equal(S.snapshot(S.commitChecked(state,effect)).st[0],val);
  for(const premises of [[ref(1),ref(2)],[ref(1),ref(2),ref(2)],[ref(1),ref(2),ref(3,'child')]])
    assert(!O.inspectOperator(ctx,state,{...step,premises}));
  // Independently compare the checker to the models of each four-cell
  // problem for every nonempty set of incoming implications and both colours.
  const checker=C.registry.operators[op].check;
  for(const side of [f.side,'exact'])for(let k=1;k<=5;k++)for(let mask=1;mask<8;mask++){
    const fact={...f,side,value:k},links=[1,2,3].filter(c=>mask>>(c-1)&1).map(from);
    const models=Array.from({length:16},(_,bits)=>bits).filter(b=>{
      const n=1+[0,1,2,3].filter(c=>b>>c&1).length;
      return (side==='exact'?n===k:side==='min'?n>=k:n<=k)&&links.every(({body:{when,then}})=>
        (b>>when.cell&1)!==when.val||(b>>then.cell&1)===then.val);
    });
    const ok=!!checker(ctx,{st},{step,claims:step.claims,premises:[{fact,prop:C.count(fact),ref:ref(1)},...links.map(prop=>({prop}))]});
    assert(models.length);assert.equal(ok,models.every(b=>(b&1)===val));
  }
}
console.log('PASS: 10057 八种方位、最小与完整证据两步正推；雷空对偶、多候选、真值表、已知格、引用隔离及伪证拒绝');
