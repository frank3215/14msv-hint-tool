'use strict';
const assert=require('node:assert/strict'),P=require('./prover'),Core=require('./proof_core'),S=require('./proof_state'),O=require('./proof_operators'),Cases=require('./proof_cases'),Cost=require('./proof_cost');
const N=8,original=['2....2..','........','..5.....',...Array(5).fill('........')],reports=[];
for(let t=0;t<8;t++){
  const map=c=>{let r=Math.floor(c/N),k=c%N;if(t>=4)k=N-1-k;for(let i=0;i<t%4;i++)[r,k]=[k,N-1-r];return r*N+k;};
  const cells=cs=>cs.map(map).sort((a,b)=>a-b),board=Array(64);[...original.join('')].forEach((v,c)=>board[map(c)]=v);
  const rows=Array.from({length:8},(_,r)=>board.slice(8*r,8*r+8).join(''));
  const clues=[{cell:map(0),value:2},{cell:map(5),value:2},{cell:map(18),value:5}],target={cell:map(3),value:0};
  const facts=Core.parseRows(N,rows),ctx={N,n:64,rows,facts,clues,target,triple:true,adj:Core.buildAdj(N)};
  for(const version of [1,2]){
    let state=S.createState(ctx,facts,{scope:'root',version});
    const session=Cases.createSession({ms:2000,work:800000,checks:12000});
    const h=O.generateOperators(ctx,state,{type:'goal',target},session),expected=new Set([[10,19],[17,26]].map(cs=>cells(cs).join(',')));
    while(!session.stopped()&&expected.size){
      const r=h.advance();if(r.status==='done')break;if(r.status!=='candidate')continue;
      for(const step of r.candidate.steps)if(step.bound?.side==='max'&&step.bound.value===1&&expected.has(step.bound.cells.join(','))){
        let replay=state;for(const s of r.candidate.steps){const e=O.inspectOperator(ctx,replay,s);assert(e);replay=S.commitChecked(replay,e);assert(replay);}
        expected.delete(step.bound.cells.join(','));
      }
    }
    h.close('tested');assert.equal(expected.size,0,'跨线索三连换位候选缺失: '+t+'/'+version);
  }
  const ref=id=>({kind:'bound',scope:'root',id}),triple=cs=>({kind:'triple',cells:cells(cs)}),steps=[];
  const bound=(id,cs,side,value,rule,conclusions)=>steps.push({kind:'bound',id,bound:{cells:cells(cs),side,value},rule,
    ...(conclusions?{conclusions:conclusions.map(a=>({...a,cell:map(a.cell)}))}:{})});
  const source=(id,cs,side,value,from)=>bound(id,cs,side,value,{type:'source',from:[from]});
  source(1,[1,8,9],'exact',2,{kind:'clue',cell:map(0),value:2});
  source(2,[8,9,10],'max',2,triple([8,9,10]));
  bound(3,[10,19],'max',1,{type:'source-cover',from:[triple([1,10,19])],replacements:[{index:0,low:map(10),high:map(1),comparison:{lower:[ref(1)],upper:[ref(2)]}}]});
  source(4,[1,9,17],'max',2,triple([1,9,17]));
  bound(5,[17,26],'max',1,{type:'source-cover',from:[triple([8,17,26])],replacements:[{index:0,low:map(17),high:map(8),comparison:{lower:[ref(1)],upper:[ref(4)]}}]});
  source(6,[9,10,11,17,19,25,26,27],'exact',5,{kind:'clue',cell:map(18),value:5});
  source(7,[10,17],'max',1,triple([3,10,17]));source(8,[11,19],'max',1,triple([3,11,19]));
  source(9,[25,26,27],'max',2,triple([25,26,27]));source(10,[9],'max',1,{kind:'capacity',cells:cells([9])});
  for(const [id,cs,value] of [[11,[9],1],[12,[10,17],1],[13,[11,19],1],[14,[25,26,27],2]])
    bound(id,cs,'exact',value,{type:'partition-tight',from:[6,7,8,9,10].map(ref)},id===11?[{cell:9,val:1}]:null);
  source(15,[10,11],'max',1,triple([9,10,11]));
  bound(16,[10],'max',0,{type:'intersection',via:'exclusive',from:[ref(15),ref(3),ref(13)]},[{cell:10,val:0}]);
  steps.push({kind:'derive',rule:{type:'count-fill',from:ref(12)},conclusions:[{cell:map(17),val:1}]},
    {kind:'derive',rule:{type:'triple-unit',cells:cells([9,17,25])},conclusions:[{cell:map(25),val:0}]},
    {kind:'derive',rule:{type:'count-fill',from:ref(5)},conclusions:[{cell:map(26),val:0}]});
  let state=S.forkState(S.createState(ctx,facts,{scope:'root',version:2}),[{kind:'cell',cell:target.cell,val:1}],{scope:'root',imports:[]});
  for(const step of steps){const e=O.inspectOperator(ctx,state,step);assert(e);state=S.commitChecked(state,e);}
  const conflict=O.getConflict(ctx,state);assert(conflict);
  const proof={version:2,N,rows,facts:Array.from(facts),clues,target,triple:true,mode:'refutation',
    root:{scope:'root',imports:[],assumptions:[{kind:'cell',cell:target.cell,val:1}],steps,finish:{type:'conflict',conflict}}};
  const checked=P.verifyProof(proof);assert(checked.ok,JSON.stringify(checked));
  const cost=Cost.fromTrace(ctx,checked.trace).effort;assert(cost>1&&cost<steps.length);
  const input={N,rows,target,evidence:[...clues.map(q=>({kind:'clue',...q})),{kind:'triple'}]},sat=P.queryProperty(input,[target.cell]);
  assert(sat.ok);assert.equal(sat.min,0);assert.equal(sat.max,0);
  reports.push({transform:t,versions:2,shortProofEffort:cost,steps:steps.length});
}
console.log(JSON.stringify(reports));console.log('PASS: 16组跨线索三连候选、8组局部算式证书与独立SAT');
