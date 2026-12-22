'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const Core=require('./proof_core'), P=require('./prover');
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const boards=[
  {rows:['.3.b.','.F...','.....','.....','.....'],source:12,length:3,goal:0,value:0,lower:true},
  {rows:['.2.a?','.....','.....','.....','.....'],source:11,length:2,goal:0,value:0,lower:true},
  {rows:['.3.1.','.....','.....','.....','.....'],source:1,length:3,goal:5,value:1,lower:false},
];
function ring(n,c) {
  return [[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1],[0,-1],[-1,-1]].map(([dr,dc])=>{
    const r=(c/n|0)+dr,k=c%n+dc; return r>=0 && k>=0 && r<n && k<n?r*n+k:-1;
  });
}
function runs(r,mines) {
  const bits=r.map(c=>Number(mines.has(c))).join(''), i=bits.indexOf('0');
  return i<0?8:Number(((bits.slice(i)+bits.slice(0,i)).match(/1+/g)||[]).map(s=>s.length).sort().join(''));
}
function audit(q,src,dst,step) {
  const t=q.target, st=q.facts, rr=id=>ring(q.N,id), from=rr(src.cell), to=rr(dst.cell);
  const shared=from.filter(c=>st[c]===-1 && to.includes(c)).sort((a,b)=>a-b);
  const [a,b]=step.rule.ops;
  assert.deepEqual(a.clues,[src.cell]); assert.deepEqual(a.from,[]); assert.deepEqual(a.fact.cells,shared);
  assert.deepEqual(b,{clues:[dst.cell],from:[0],fact:{kind:'count',cells:[t.cell],lo:t.value,hi:t.value}});
  assert.deepEqual(step.conclusions,[{cell:t.cell,val:t.value}]);
  const unknown=[...new Set([...from,...to].filter(c=>st[c]===-1))], fixed=st.flatMap((v,c)=>v===1?[c]:[]);
  const solv=[new Set(),new Set(),new Set()], covering=new Set();
  const key=cs=>cs.slice().sort((a,b)=>a-b).join(',');
  for(let mask=0;mask<2**unknown.length;mask++){
    const m=new Set([...fixed,...unknown.filter((_,j)=>mask>>j&1)]);
    const quota=shared.reduce((n,c)=>n+Number(m.has(c)),0), good=a.fact.lo<=quota && quota<=a.fact.hi;
    const sourceOK=runs(from,m)===src.value, focusOK=runs(to,m)===dst.value, v=Number(m.has(t.cell));
    if(sourceOK){assert(good);solv[0].add(v);}
    if(focusOK){solv[1].add(v); if(good)assert.equal(v,t.value);
      if(v!==t.value)covering.add(key(to.filter(c=>m.has(c))));}
    if(sourceOK && focusOK)solv[2].add(v);
  }
  assert.deepEqual(solv,[new Set([0,1]),new Set([0,1]),new Set([t.value])]);
  const w=Core.inspectWallRunQuota(q,st,step.rule);
  assert.deepEqual(new Set(w.windows.map(key)),covering);
  for(const window of w.windows){
    const start=to.indexOf(window[0]);assert(window.every((c,j)=>to[(start+j)&7]===c));
    assert.equal(window.length,dst.value);
  }
  return w;
}
function display(q) {
  const worker={HintProver:{proveHint:()=>({ok:true,proof:q,alternatives:[]}),renderProofHtml:P.renderProofHtml}};
  vm.runInNewContext(bridge,worker);
  return JSON.parse(worker.makeSidebarProof(JSON.stringify({cell:q.target.cell}))).methods[0].pages;
}
for(const sample of boards) for(let sym=0;sym<8;sym++) for(const reversed of [false,true]){
  const {source,length,value}=sample, n=sample.rows.length;
  const map=c=>{let r=c/n|0,k=c%n;if(sym&4)k=n-1-k;for(let j=0;j<(sym&3);j++)[r,k]=[k,n-1-r];return n*r+k;};
  const flat=[];[...sample.rows.join('')].forEach((ch,i)=>{flat[map(i)]=ch;});
  const rows=flat.join('').match(new RegExp('.{'+n+'}','g'));
  const src={cell:map(3),value:source},dst={cell:map(1),value:length},cell=map(sample.goal);
  const q={N:n,rows,wall:true,version:1,mode:'direct',clues:reversed?[src,dst]:[dst,src],facts:[...Core.parseRows(n,rows,true)],target:{cell,value}};
  const step=Core.wallRunQuotaStep(q,q.facts,q.target);assert(step);
  q.root={direct:true,assume:null,steps:[step]}; assert(P.verifyProof(JSON.parse(JSON.stringify(q))).ok);
  assert.deepEqual(P.proofComplexity(q),{steps:2,branches:0});
  const w=audit(q,src,dst,step);assert.equal(w.below,sample.lower);
  const ps=display(q), body=ps.map(p=>p.text.map(r=>r.text).join(''));
  assert.equal(ps.length,3);assert(body[0].startsWith('结论 1：'));assert(body[1].startsWith('结论 2：'));
  assert.match(body[1],/结论 1 要求/);assert.doesNotMatch(body.slice(0,2).join(''),/种排法|结合结论/);
  for(const [j,id] of [src.cell,dst.cell].entries()) {
    const tiles=ps[j].figure.cells;
    assert.deepEqual(tiles.flatMap((c,i)=>c.marks.includes('use')?[i]:[]),[id]);
    assert.deepEqual(tiles.flatMap((c,i)=>c.marks.includes('new')?[i]:[]),j?[cell]:[]);
    for(const [i,t] of tiles.entries()) {
      if(t.badge)assert(ring(n,id).includes(i));
      if(q.facts[i]===-1 && i!==cell)assert.equal(t.text,'');
    }
  }
  if(sample===boards[0]) {
    const x={N:n,rows,wall:true,target:q.target,evidence:q.clues.map(c=>({...c,kind:'clue'}))};
    const selected=P.proveHint(x,{alternatives:true});assert(selected.ok,selected.error);
    assert.deepEqual(selected.proof.root.steps,[step]);assert.equal(P.hasOneStepProof(x),true);
    if(process.argv[2] && !sym && !reversed) {
      const json=require('node:child_process').execFileSync(process.argv[2],[],{input:JSON.stringify({...x,cell}),encoding:'utf8'});
      const native=JSON.parse(json);assert(!native.error,native.error);
      assert.equal(native.methods[0].name,selected.method);assert.deepEqual(native.methods[0].pages,ps);
      console.log('PASS: Swift 默认两张结论卡及结语的正文、格子和引用与网页一致');
    }
    assert.equal(w.windows.length,1);
    assert.match(body[0],/必须全为雷.*沿环相连.*最长的 2 格/);
    assert.match(body[1],/要覆盖绿框.*只可能占 .*完全碰不到共有区/);
    const old={kind:'derive',rule:{type:'wall-unit',cells:[dst.cell,src.cell]},conclusions:step.conclusions};
    assert(!P.verifyProof({...q,root:{direct:true,steps:[old]}}).ok); // old unit may not silently omit cell 7
    for(const change of [s=>s.conclusions.push({cell:map(7),val:1}),s=>s.rule.ops[1].from=[],
      s=>s.rule.ops[0].fact.lo++,s=>s.rule.ops[0].clues=[dst.cell],s=>s.rule.ops[1].clues=[src.cell]]){
      const bad=structuredClone(q);change(bad.root.steps[0]);assert(!P.verifyProof(bad).ok);
    }
    const text=P.renderProofText(q);assert.match(text,/2\. 结论 2：/);assert.doesNotMatch(text,/3\. 结论/);
  }
  for(const clue of [src,dst]) {
    assert.equal(Core.wallRunQuotaStep({...q,clues:[clue]},q.facts,q.target),null);
    assert(!P.verifyProof({...q,clues:[clue]}).ok);
    for(const value of [0,1])assert.match(P.proveHint({...q,evidence:[{...clue,kind:'clue'}],target:{cell,value}}).error,/存在反例/);
  }
}
// Replacing 1+2 by a single run of the same total permits the excluded three
// adjacent sites. An empty shared region must not be rejected by total alone.
const twin={N:5,rows:['.3.3.','.F...','.....','.....','.....'],wall:true,clues:[{cell:1,value:3},{cell:3,value:3}]};
twin.facts=[...Core.parseRows(5,twin.rows,true)];
assert.equal(Core.wallRunQuotaStep(twin,twin.facts,{cell:0,value:0}),null);
for(const value of [0,1])assert.match(P.proveHint({...twin,target:{cell:0,value},evidence:twin.clues.map(c=>({...c,kind:'clue'}))}).error,/存在反例/);
console.log('PASS: 目标专用的两卡数墙接力；独立验两卡、八向/线索换序、上下界和不同段长、删证双向反例、拒绝夹带额外落子');
