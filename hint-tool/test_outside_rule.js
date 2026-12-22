'use strict';
const assert=require('node:assert/strict'),E=require('./engine'),X=require('./outside_rules'),P=require('./prover'),
  I=require('./ihs'),Core=require('./proof_core'),S=require('./proof_state'),O=require('./proof_operators'),C=require('./proof_composition');
// Steam PCK res://puzzle/all_puzzles_dedup.txt, [O]5x5-10-7637.
// f = hidden mine, o/q = hidden safe, O/Q = initially revealed safe.
const original='oqfqffooooqoOoqfffqffffOQ',solution=[...original].map(c=>c==='f'?1:0),
  initial=['.....','.....','..2..','.....','...3?'];
const input=rows=>({N:5,rows,evidence:[...[...rows.join('')].flatMap((v,cell)=>/\d/.test(v)?[{kind:'clue',cell,value:+v}]:[]),
  {kind:'outside'},{kind:'total',value:10}]});
function independent(board,N){
  const seen=new Set();let safe=0;
  for(let c=0;c<board.length;c++)if(!seen.has(c)){
    const q=[c];seen.add(c);let edge=false;
    for(let i=0;i<q.length;i++){
      const v=q[i],r=Math.floor(v/N),k=v%N;edge||=!r||!k||r===N-1||k===N-1;
      for(const [dr,dc]of [[-1,0],[1,0],[0,-1],[0,1]]){
        const rr=r+dr,cc=k+dc,u=rr*N+cc;
        if(rr>=0&&rr<N&&cc>=0&&cc<N&&board[u]===board[c]&&!seen.has(u)){seen.add(u);q.push(u);}
      }
    }
    if(board[c]&&!edge||!board[c]&&++safe>1)return false;
  }
  return true;
}
const pop=n=>{n-=n>>>1&0x55555555;n=(n&0x33333333)+(n>>>2&0x33333333);return ((n+(n>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
function enumerate(){
  const ctx=input(initial),st=Core.parseRows(5,initial),cells=Array.from(st).flatMap((v,c)=>v===-1?[c]:[]),
    index=new Map(cells.map((c,i)=>[c,i])),adj=Core.buildAdj(5),qs=ctx.evidence.filter(e=>e.kind==='clue').map(q=>
      ({mask:adj[q.cell].reduce((m,c)=>m|(index.has(c)?1<<index.get(c):0),0),value:q.value}));
  let plain=0,models=0,all=2**cells.length-1,any=0,withoutO=null;
  for(let bits=(1<<10)-1;bits<2**cells.length;){
    if(qs.every(q=>pop(bits&q.mask)===q.value)){
      plain++;const b=Array.from(st,(v,c)=>v===-1?(bits>>index.get(c)&1):v);
      if(independent(b,5)){models++;all&=bits;any|=bits;}
      else if(!b[17])withoutO=b;
    }
    const lo=bits&-bits,next=bits+lo;bits=next|((bits^next)>>>2)/lo;
  }
  const forced=cells.flatMap(c=>all>>index.get(c)&1?[{cell:c,value:1}]:!(any>>index.get(c)&1)?[{cell:c,value:0}]:[]);
  assert(models>0);assert(withoutO);assert.deepEqual(forced,[{cell:11,value:0},{cell:13,value:0},{cell:17,value:1}]);
  console.log('完整初始布局：普通约束 '+plain+' 个，[O] '+models+' 个；确定 (3,2)、(3,4) 为空，(4,3) 为雷；移除 [O] 有反例');
  return {plain,models,forced};
}
function verify(proof){assert(proof.verified);assert(P.verifyProof(proof).ok);assert.doesNotMatch(P.renderProofText(proof)+P.renderProofHtml(proof),/undefined|NaN/);}
function geometryTests(){
  const valid=[];
  for(let bits=0;bits<512;bits++){
    const board=Array.from({length:9},(_,c)=>bits>>c&1),expected=independent(board,3);
    assert.equal(E.checkConstraint({kind:'outside'},board,3),expected);
    const enc=E.encodeConstraints(3,[{kind:'outside'}]),s=new E.SatSolver();s.nVars=enc.varCount;
    enc.enc[0].forEach(c=>s.addClause(c));board.forEach((v,c)=>s.addClause([v?c+1:-c-1]));assert.equal(s.solve(),expected);
    const t=new E.SatSolver();t.nVars=9;t.theory=X.makeOutsideTheory(3);
    board.forEach((v,c)=>t.addClause([v?c+1:-c-1]));assert.equal(t.solve(),expected);
    if(expected)valid.push(board);
  }
  for(let seed=1;seed<=200;seed++){
    let n=seed;const st=Array.from({length:9},()=>{n=(n*1664525+1013904223)>>>0;return n%3-1;}),
      models=valid.filter(b=>st.every((v,c)=>v===-1||v===b[c])),val=Int8Array.from([0,...st.map(v=>v===-1?0:v?1:-1)]),r=X.makeOutsideTheory(3).propagate({val});
    if(r?.conflict)assert.equal(models.length,0);
    if(r?.props)for(const p of r.props)assert(models.every(b=>b[Math.abs(p.lit)-1]===Number(p.lit>0)));
    for(const w of X.cuts({N:3,outside:true},st)){
      if(w.conflict)assert.equal(models.length,0);
      else assert(models.every(b=>w.kind==='safe'?w.bound.cells.reduce((n,c)=>n+b[c],0)<=w.bound.value:
        w.bound.cells.reduce((n,c)=>n+b[c],0)>=w.bound.value));
    }
  }
  assert(independent([1,0,0,0,0,0,0,0,1],3),'分开的边界雷区可通过板外连通');
  assert(!independent([0,1,1,1,0,1,1,1,0],3),'空区仅对角接触不算四连通');
  assert(!independent([0,0,0,0,1,0,0,0,0],3),'内部孤雷不能接到板外');
}
function shortTests(){
  let proof;
  for(let transform=0;transform<8;transform++){
    const map=c=>{let r=Math.floor(c/5),k=c%5;if(transform>=4)k=4-k;for(let i=0;i<transform%4;i++)[r,k]=[k,4-r];return r*5+k;},a=Array(25);
    [...initial.join('')].forEach((v,c)=>a[map(c)]=v);const rows=Array.from({length:5},(_,r)=>a.slice(r*5,r*5+5).join('')),
      r=P.proveHint({...input(rows),target:{cell:map(17),value:1}});assert(r.ok,r.error);verify(r.proof);
    assert.deepEqual(P.proofComplexity(r.proof),{steps:2,branches:0});assert(r.proof.root.steps.some(s=>s.op==='count.outside-safe-cut'));
    if(!transform)proof=r.proof;
  }
  for(const change of [p=>p.outside=false,p=>p.root.steps[0].args.region=[24],p=>p.root.steps[0].claims[0].prop.body.value=1,
    p=>p.root.steps[1].premises[1].scope='sibling',p=>p.root.steps[1].claims[0].prop.body.val=0]){
    const bad=structuredClone(proof);change(bad);assert(!P.verifyProof(bad).ok);
  }
  const ctx={N:3,outside:true},st=[0,-1,0,0,1,0,0,-1,0],state=S.createState(ctx,st),w=X.cut(ctx,st,'mine',[4]);
  assert(w);const atom={kind:'operator',op:'count.outside-mine-cut',args:{region:[4]},premises:[],
    claims:[{id:1,prop:C.count(w.bound)}],children:[]};assert(O.inspectOperator(ctx,state,atom));
  const disconnected=S.createState(ctx,[0,0,0,0,1,0,0,0,0]),cf={type:'outside-conflict',kind:'mine',region:[4]};
  assert(O.checkConflict(ctx,disconnected,cf));assert.equal(O.checkConflict({...ctx,outside:false},S.createState({...ctx,outside:false},S.snapshot(disconnected).st),cf),null);
  return proof;
}
function replayLevel(){
  const adj=Core.buildAdj(5),chars=[...initial.join('')],records=[];let round=0;
  while(chars.includes('.')){
    const rows=Array.from({length:5},(_,r)=>chars.slice(r*5,r*5+5).join('')),x=input(rows),
      hints=I.computeHintsJs(5,rows,{conn:false,outside:true,total:10,propagator:true}),plain=I.computeHintsJs(5,rows,{conn:false,total:10,propagator:true});
    assert(!hints.err,hints.err);assert(hints.backbone.length,'关卡推进不能卡住');
    const ordinary=new Map((plain.backbone||[]).map(a=>[a.cell,a.value]));
    for(const a of hints.backbone){
      assert.equal(a.value,solution[a.cell]);const r=P.proveHint({...x,target:a});assert(r.ok,'第 '+round+' 轮 '+a.cell+': '+r.error);verify(r.proof);
      const usesO=JSON.stringify(r.proof.root).includes('outside-');
      if(!ordinary.has(a.cell))assert(usesO,'必要的 [O] 步骤必须保留规则证据');
      records.push({round,cell:a.cell,value:a.value,requiresO:!ordinary.has(a.cell),usesO,...P.proofComplexity(r.proof)});
    }
    for(const a of hints.backbone)chars[a.cell]=a.value?'F':String(adj[a.cell].reduce((n,c)=>n+solution[c],0));
    console.log('关卡第 '+(++round)+' 轮：'+hints.backbone.length+' 格证书全部通过');assert(round<=25);
  }
  assert.equal(records.length,22);console.log('完整关卡：'+records.length+' 格，必须用 [O] 的 '+records.filter(r=>r.requiresO).length+' 格，全部独立校验通过');
  return records;
}
function main(){geometryTests();enumerate();shortTests();replayLevel();console.log('PASS: [O] 两类出口、512 全布局、200 部分状态、八种变换、伪证和原始关卡全流程');}
if(require.main===module)main();module.exports={input,initial,solution,independent,replayLevel};
