'use strict';
const assert=require('node:assert/strict'),path=require('node:path');
const baseline=process.env.FILL_BASELINE||'/tmp/14msv-family-general.THWLDeyv/before/prover.js';
const alphabet='012345678abcdefghijklmn', codes=[0,1,2,3,4,5,6,7,8,11,12,13,14,15,22,23,24,33,111,112,113,122,1111];
const ring=(n,c)=>[[0,-1],[1,-1],[1,0],[1,1],[0,1],[-1,1],[-1,0],[-1,-1]].map(([dy,dx])=>{
  const x=c%n+dx,y=Math.floor(c/n)+dy;return x>=0&&y>=0&&x<n&&y<n?y*n+x:-1;
});
const words=Array.from({length:256},(_,i)=>{
  const bits=i.toString(2).padStart(8,'0'), z=bits.indexOf('0'), flat=bits.slice(z)+bits.slice(0,z);
  return {bits,code:z<0?8:Number((flat.match(/1+/g)||[]).map(a=>a.length).sort().join(''))};
});
function domain(rows,id) {
  const board=rows.join(''), r=ring(rows.length,id), vals=words.filter(({bits})=>r.every((c,j)=>
    board[c]==='.'||(bits[j]==='1')===(board[c]==='F')));
  const layouts=word=>new Set(r.filter((_,j)=>word.bits[j]==='1'));
  return {r,vals,maps:vals.filter(w=>w.code===codes[alphabet.indexOf(board[id])]).map(layouts)};
}
const count=(m,cs)=>cs.reduce((s,c)=>s+Number(m.has(c)),0);
function truth(input) {
  const {rows,evidence}=input,board=rows.join(''),[a,b]=evidence.map(e=>domain(rows,e.cell));
  const s=a.r.filter(c=>board[c]==='.'&&b.r.includes(c)).sort((x,y)=>x-y);
  const out=b.r.filter(c=>board[c]==='.'&&!s.includes(c)).sort((x,y)=>x-y);
  const key=m=>s.map(c=>Number(m.has(c))).join(''),keys=new Set(a.maps.map(key));
  return {a,b,s,out,joint:b.maps.filter(m=>keys.has(key(m)))};
}
function generate(ntrials,visit,includeConflicts=false){
  let s=419267311;
  const rand=n=>Math.floor(((s=(Math.imul(s,1664525)+1013904223)>>>0)/2**32)*n);
  for(let j=0;j<ntrials;j++){
    const N=3+rand(3),src=rand(N*N),dst=rand(N*N);
    if(src===dst)continue;
    const board=Array(N*N).fill('.'),rows=()=>Array.from({length:N},(_,i)=>board.slice(i*N,i*N+N).join(''));
    board[src]=board[dst]='?';
    for(const c of new Set([...ring(N,src),...ring(N,dst)]))if(board[c]==='.'){
      const d=rand(10);if(d<3)board[c]=d===0?'F':'?';
    }
    const evidence=[src,dst].map(cell=>{
      const options=[...new Set(domain(rows(),cell).vals.map(w=>w.code))].filter(Boolean);
      return {cell,value:options[rand(options.length)],kind:'clue'};
    });
    if(evidence.some(e=>!e.value))continue;
    for(const e of evidence)board[e.cell]=alphabet[codes.indexOf(e.value)];
    const input={N,wall:true,rows:rows(),evidence}, t=truth(input);
    if(!t.s.length||!t.out.length||(!includeConflicts&&!t.joint.length))continue;
    visit(input,t,j);
  }
}
function discover(){
  const P=require(baseline),C=require(path.join(path.dirname(baseline),'proof_core'));
  let seen=0, seenFull=0,seenSub=0;
  generate(65000,(input,{a,b,s,out,joint},j)=>{
    if(seen>=14||s.length<2||out.length<2)return;
    if(!out.some(c=>new Set(joint.map(m=>m.has(c))).size===2))return;
    const sc=a.maps.map(m=>count(m,s)),lo=Math.min(...sc),hi=Math.max(...sc);
    const {N,rows,evidence:clues}=input,q={N,rows,clues,wall:true}, st=C.parseRows(N,rows,true);
    for(const cell of out){
      const value=Number(joint[0].has(cell)),wrong=b.maps.filter(m=>Number(m.has(cell))!==value);
      if(!wrong.length||!joint.every(m=>Number(m.has(cell))===value))continue;
      const dc=wrong.map(m=>count(m,s)),whole=hi<Math.min(...dc)||lo>Math.max(...dc),target={cell,value};
      if(whole?seenFull>=8:seenSub>=6)continue;
      if(C.wallRunQuotaStep(q,st,target)||C.wallOverlapFillStep(q,st,target))continue;
      const subsets=[];
      for(let k=1;k+1<2**s.length;k++){
        const sub=s.filter((_,i)=>k>>i&1),l=a.maps.map(m=>count(m,sub)),r=wrong.map(m=>count(m,sub));
        if(Math.max(...l)<Math.min(...r)||Math.min(...l)>Math.max(...r))subsets.push(sub);
      }
      if(!whole&&!subsets.length)continue;
      const p=P.proveHint({...input,target},{alternatives:true});if(!p.ok)continue;
      console.log(JSON.stringify({j,input:{...input,target},s,out,lo,hi,wrong:[...new Set(dc)],subsets,method:[p,...p.alternatives].map(x=>x.method)}));
      seen++;if(whole)seenFull++;else seenSub++;break;
    }
  });
}
const C=require('./proof_core'),P=require('./prover');
const samples=[
  ['区外三选一，中格不能独立成二连',['.b...','.f...','.....','.....','.....'],[1,6],11,0,
    '共有 [0,2,5,7] 恰有三雷。区外 [10,11,12] 仅放一雷；11 若有雷，两侧没有第二颗雷可接成二连。10、12 各有两种真值。'],
  ['全共有计数不足，取二连共有子段封端',['?2.','.b.','...'],[1,4],8,0,
    '只传整个 [2,3,5] 恰有两雷时，受方仍可让 8 有雷。源方的长二段只能占 [2,5]，两雷已连成受方的最长段，端外 8 必空。'],
  ['一段二连不能同时填满两对',['.?...','..m..','..k..','.?.?.','.....'],[12,7],3,1,
    '共有四格 [6,8,11,13] 分作相邻对 [6,11]、[8,13]。源 1 1 2 至多允许一对双占，共至多 2+1=3 雷。受 1 2 2 需五雷，只剩 2、3，全填。任删一格，余下三格均有同时为雷的源方实解，三格上界 3 不再提供信息。'],
  ['两面孤旗把唯一补位限在共有区',['.?..','.FbF','..b.','.?..'],[10,6],3,0,
    '源 1 2 的两面旗都孤立，只剩一雷，补二连只能在 9 或 11。受方扣去两旗后只余一雷，区外 2、3 全空。'],
  ['区外五格封两端再填三格',['....','...?','..m.','3...'],[12,10],15,1,
    '共有 9、13 两格必满，在受方已成最长二连。区外五格 [5,6,11,14,15] 先封段端 5、14，再算 5−2=3，只能填 6、11、15。正式单目标证书只发布 15；不是五个共享变量。']
];
function make(rows,ids,cell,value) {
  return {N:rows.length,wall:true,rows,evidence:ids.map(cell=>({kind:'clue',cell,value:codes[alphabet.indexOf(rows.join('')[cell])]})),
    target:{cell,value}};
}
const examples=samples.map(([name,rows,ids,cell,value,note])=>({name,input:make(rows,ids,cell,value),note}));
const opts={alternatives:true}, choices=r=>[r,...r.alternatives], vals=ms=>[...new Set(ms)].sort();
const valuesAt=(ms,c)=>vals(ms.map(m=>+m.has(c)));
function geometry(reason,cs,maps){
  for(const m of maps){
    assert(reason.lower?count(m,cs)>=reason.bound:count(m,cs)<=reason.bound);
    if(reason.kind==='short-arcs')assert(reason.lost.every(x=>!m.has(x)));
    if(reason.kind==='mine-footprint'){
      assert(m.has(reason.mine)&&reason.paths.some(p=>p.every(x=>m.has(x))));
      assert((reason.lower?count(m,cs):m.size-count(m,cs))>=reason.required);
    }
    if(reason.kind==='pair-budget'){
      assert.equal(new Set(reason.pairs.flat()).size,2*reason.pairs.length);
      assert(reason.pairs.filter(p=>p.every(c=>m.has(c))).length<=reason.allowance);
    }
    if(reason.kind==='last-run-tip')assert.equal(count(m,reason.tips),1);
  }
}
function replay(input,step){
  const q={...input,clues:input.evidence}, st=C.parseRows(q.N,q.rows,true);
  const fill=step.rule.type==='wall-overlap-fill';
  const w=fill?C.inspectWallOverlapFill(q,st,step.rule):C.inspectWallRunQuota(q,st,step.rule);
  assert(w);
  const source=fill?step.rule.source:step.rule.ops[0].clues[0];
  const t=truth({...input,evidence:source===input.evidence[0].cell?input.evidence:input.evidence.slice().reverse()});
  assert(t.joint.length && w.fact.cells.every(c=>t.s.includes(c)));
  const allowed=m=>{const x=count(m,w.fact.cells);return x>=w.fact.lo && x<=w.fact.hi;};
  assert(t.a.maps.length && t.a.maps.every(allowed));
  geometry(w.source,w.fact.cells,t.a.maps);
  const local=t.b.maps.filter(allowed);assert(local.length);
  for(const {cell,val} of step.conclusions){
    assert.deepEqual(valuesAt(t.joint,cell),[val]);
    // Drop source geometry now. The transmitted number alone must suffice.
    assert.deepEqual(valuesAt(local,cell),[val]);
  }
  if(fill){
    assert.deepEqual(w.outside,t.out);
    const budget=w.total-w.flags.length;
    assert.equal(budget-w.bound,(step.rule.limit==='upper'?t.out.length:0));
  }else{
    const bad=t.b.maps.filter(m=>Number(m.has(input.target.cell))!==input.target.value);
    assert(bad.length && bad.every(m=>!allowed(m)));
    if(w.focus)geometry(w.focus,w.fact.cells,bad);
    if(w.remainder){
      assert.deepEqual(w.remainder.outside.slice().sort((a,b)=>a-b),t.out);
      for(const c of w.focus.ends)assert.deepEqual(valuesAt(local,c),[0]);
      for(const c of w.remainder.rest)assert.deepEqual(valuesAt(local,c),[1]);
    }
  }
  return w;
}
function publicCases(){
  const fs=require('node:fs'), vm=require('node:vm'), worker={HintProver:P};
  vm.runInNewContext(fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8'),worker);
  for(const [i,{input,name}] of examples.entries()){
    const {cell,value}=input.target;
    for(const evidence of [input.evidence,input.evidence.slice().reverse()]){
      const q={...input,evidence},r=P.proveHint(q,opts);assert(r.ok,r.error);
      const ix=choices(r).findIndex(z=>z.method==='共有区计数');assert(ix>=0,name);
      const p=choices(r)[ix].proof,step=p.root.steps[0];
      assert.equal(p.root.steps.length,1);assert.equal(P.proofComplexity(p).steps,2);
      assert(P.verifyProof(structuredClone(p)).ok);const w=replay(q,step);
      if(i===2||i===3){assert.equal(step.rule.type,'wall-overlap-fill');assert.equal(step.conclusions.length,2);}
      if(i===1)assert.deepEqual(w.fact.cells,[2,5]);
      const {pages}=JSON.parse(worker.makeSidebarProof(JSON.stringify({...q,cell}))).methods[ix];
      assert.equal(pages.length,3);
      const bodies=pages.slice(0,2).map(p=>p.text.map(r=>r.text).join(''));
      for(const [j,rx] of [/线索①/,/线索②/].entries())assert.match(bodies[j],rx);
      assert.match(bodies[1],/结论 1/);assert.doesNotMatch(bodies.join(''),/种排法|枚举|undefined|NaN/);
      assert.match(bodies[1],[/4 − 3 = 1.*沿环相邻/,/全为雷.*连成 3 雷/,/5 − 3 = 2.*全部填满/,
        /3 − 2 = 1.*只能为空/,/区外 5 个未定格去掉这 2 格/][i]);
      assert.match(bodies[0],[/3 雷全在共有区/,/只取.*长 2 段只能占/,/不重叠的相邻对.*2 \+ 1 = 3/,
        /只余一雷.*可补的位置/,/3 − 1 = 2/][i]);
      const marked=(page,m)=>page.figure.cells.flatMap((tile,k)=>tile.marks.includes(m)?[k]:[]);
      assert.deepEqual(marked(pages[0],'new'),[]);assert.deepEqual(marked(pages[1],'new'),step.conclusions.map(g=>g.cell));
      for(const [j,page] of pages.slice(0,2).entries())assert.deepEqual(marked(page,'use'),[input.evidence[j].cell]);
      const bad=structuredClone(p);bad.root.steps[0].conclusions[0].val^=1;assert(!P.verifyProof(bad).ok);
    }
    for(const e of input.evidence)for(const v of [0,1])
      assert.match(P.proveHint({...input,evidence:[e],target:{cell,value:v}},opts).error,/存在反例/);
    assert.match(P.proveHint({...input,target:{cell,value:1-value}},opts).error,/存在反例/);
  }
}
function boundaries(){
  const t=truth(examples[0].input),bad=t.b.maps.filter(m=>m.has(11));
  assert.deepEqual(t.s,[0,2,5,7]);assert.deepEqual(vals(t.a.maps.map(m=>count(m,t.s))),[3]);
  for(let mask=1;mask<2**t.s.length-1;mask++){
    const sub=t.s.filter((_,j)=>mask>>j&1),sc=t.a.maps.map(m=>count(m,sub));
    assert(bad.some(m=>sc.includes(count(m,sub))),'精确投影在每个真子集都重叠');
  }
  for(const c of [10,12])assert.deepEqual(valuesAt(t.joint,c),[0,1]);
  const four=truth(examples[2].input);
  for(const c of four.s)assert(four.a.maps.some(m=>four.s.every(k=>k===c||m.has(k))));
  const subgroup=truth(examples[1].input),wrong=subgroup.b.maps.filter(m=>m.has(8));
  assert.deepEqual(vals(subgroup.a.maps.map(m=>count(m,subgroup.s))),[2]);
  assert(wrong.some(m=>count(m,subgroup.s)===2));assert(wrong.every(m=>count(m,[2,5])<2));
  for(const [rows,ids,cell,expected] of [
    [['.b...','.k...','.....','.....','.....'],[1,6],11,[0,1]], // same total, singleton now allowed
    [['.2.','.b.','...'],[1,4],8,[0,1]], // carve out no subarc
    [['.?...','..m..','..f..','.?.?.','.....'],[12,7],3,[0]], // a second double run reverses the goal
    [['a..','..c','...'],[0,5],8,[]], // count-compatible, physically inconsistent
  ]){
    const q=make(rows,ids,cell,0);assert.deepEqual(valuesAt(truth(q).joint,cell),expected);
    for(const value of [0,1]){
      const r=P.proveHint({...q,target:{cell,value}},opts);
      if(!expected.length)assert.match(r.error,/矛盾/);
      else if(expected.length===2||value!==expected[0])assert.match(r.error,/存在反例/);
      else assert(r.ok&&P.verifyProof(r.proof).ok);
    }
  }
}
function generated(){
  let checked=0,groups=0,parts=0,conflicts=0;
  generate(6000,(input,t)=>{
    const q={...input,clues:input.evidence},st=C.parseRows(q.N,q.rows,true);
    if(!t.joint.length)conflicts++;
    for(const cell of t.out)for(const value of [0,1]){
      const target={cell,value};
      for(const step of [C.wallOverlapFillStep(q,st,target),C.wallRunQuotaStep(q,st,target)])if(step){
        const w=replay({...input,target},step);checked++;if(step.rule.type==='wall-overlap-fill')groups++;if(w.subset)parts++;
      }
    }
  },true);
  assert(groups && parts && conflicts);console.log('独立 6000 次造盘，逐卡核对 '+checked+' 条，整块 '+groups+'，真子集 '+parts+'，拒绝不相容环 '+conflicts+' 组。');
}
function compare(){
  const before=require(baseline);
  const summary=(p,input)=>{const r=p.proveHint(input,opts);assert(r.ok,r.error);
    const d=p.proveHint(input);assert(d.ok,d.error);assert.deepEqual(d.proof.root,r.proof.root);
    for(const z of choices(r))assert(P.verifyProof(structuredClone(z.proof)).ok);
    return {default:r.method,cards:p.proofComplexity(d.proof).steps,text:p.renderProofText(d.proof),
      alternatives:r.alternatives.map(z=>({method:z.method,...p.proofComplexity(z.proof),rule:z.proof.root.steps[0]?.rule?.type}))};};
  const beforeAfter=examples.map(({name,input})=>({name,before:summary(before,input),after:summary(P,input)}));
  const originals=[
    ...[27,33].map(c=>make(['......','......','......','...j..','.jk...','......'],[25,26],c,1)),
    make(['.3.b.','.F...','.....','.....','.....'],[3,1],0,0)
  ].map(input=>{
    const old=before.proveHint(input,opts),now=P.proveHint(input,opts);
    assert(P.verifyProof(old.proof).ok);assert.deepEqual(now.proof.root,old.proof.root);
    assert.equal(P.renderProofText(now.proof),before.renderProofText(old.proof));
    return {cell:input.target.cell,method:now.method,alternatives:now.alternatives.map(x=>x.method),cards:P.proofComplexity(now.proof).steps};
  });
  return {examples,findings:{baseline,beforeAfter,
    originalCompatibility:originals,
    fourCells:'四格残额盘的 14 个非空真子集，其源方可取的精确雷数集合都与受方目标为雷时重叠。四格缺一就不能仅传这一组计数来证空。',
    limits:'八邻环不同中心的未定交集至多四格；五格例是受方区外五格，非五个共有变量。只搜索全交集及任一环上的非平凡极大公共弧；非任意子集、非所有联合排布。没有局部几何证据不发布。'}};
}
if(require.main===module){
  if(process.argv.includes('--discover'))discover();
  else if(process.argv.includes('--compare'))console.log(JSON.stringify(compare(),null,2));
  else {publicCases();boundaries();generated();console.log('通过正式两卡、独立真值、异形反例、删证与逐格验签。');}
}
