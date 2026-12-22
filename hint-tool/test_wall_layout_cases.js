'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const C=require('./proof_core'),V=require('./proof_certificate'),P=require('./prover');
const clone=x=>JSON.parse(JSON.stringify(x));
const rows1=['?1.bF','?b.bF','..bj?','.....','.....'],rows2=[...rows1];rows2[2]='FFbj?';
const clues=[{cell:12,value:12},{cell:13,value:111}],target={cell:7,value:1};
function generate(rows,clues,target,opts={}){
  const ctx={wall:true,N:rows.length,clues},st=C.parseRows(ctx.N,rows,true),saved=[...st];
  const step=C.wallCaseStep(ctx,st,target,opts);
  assert.deepEqual([...st],saved);if(!step)return null;
  const proof=clone({...ctx,version:1,rows,facts:saved,target,mode:'direct',root:{direct:true,steps:[step]}});
  assert.deepEqual(V.verifyProof(proof),{ok:true,errors:[]});return proof;
}
const at=p=>p.root.steps[0], rule=p=>at(p).rule;
const full=generate(rows2,clues,target,{source:12,other:13,axisKind:'layout'});
assert.deepEqual(rule(full).cases.map(c=>c.outcome),['conflict','goal','conflict']);
assert.deepEqual(at(full).conclusions,[[7,1],[16,1],[17,0],[18,0],[19,1]].map(([cell,val])=>({cell,val})));
const short=generate(rows2,clues,target), start=generate(rows1,clues,target,{allConclusions:true});
const arc=generate(['..F','?a.','...'],[{cell:4,value:11}],{cell:1,value:0},{axisKind:'arc'});
const solo=generate(['?.F','?2.','...'],[{cell:4,value:2}],{cell:6,value:0},{axisKind:'layout'});
const arcPair=generate(['....','.alF','?.?.','F.??'],[{cell:5,value:11},{cell:6,value:113}],
  {cell:0,value:0},{source:5,other:6,axisKind:'arc'});
assert.equal(rule(start).axis.kind,'start');assert.equal(rule(short).axis.kind,'start');
assert.deepEqual(rule(arc).cases.map(c=>c.key),[0,1]);assert.equal(rule(solo).other,null);
assert.ok(rule(start).cases.some(c=>c.trail.length>1),'必须覆盖条件内的小结论另占一卡');
assert.deepEqual(at(generate(rows2,clues,target,{allConclusions:true})).conclusions,at(full).conclusions);

// Oracle deliberately has no dependency on E.wallDomain/wallPair. Rebuild the
// cyclic signature from physical cells, and match same-cell values across rings.
const offsets=[[-1,-1],[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1],[0,-1]];
function domain(p,id){
  const {N}=p,r=id/N|0,col=id%N, ring=offsets.map(([dr,dc])=>{
    const i=r+dr,j=col+dc;return i<0||j<0||i>=N||j>=N?-1:N*i+j;
  }), layouts=[];
  for(let mask=0;mask<256;mask++){
    const bits=ring.map((_,k)=>mask>>k&1);
    if(!bits.every((v,k)=>ring[k]<0?!v:p.facts[ring[k]]===-1||v===p.facts[ring[k]]))continue;
    const word=bits.join(''),zero=word.indexOf('0'),cut=word.slice(zero)+word.slice(0,zero);
    const lengths=(cut.match(/1+/g)||[]).map(s=>s.length).sort((a,b)=>a-b);
    if(Number(lengths.join(''))===p.clues.find(c=>c.cell===id).value)layouts.push({bits,mask});
  }
  return {ring,layouts};
}
function oracle(p){
  const {source,other,axis,cases}=rule(p),a=domain(p,source),b=other==null?null:domain(p,other);
  const groups=new Map();
  for(const {bits,mask} of a.layouts){
    let k=mask;
    if(axis.kind==='arc')k=Array.from({length:axis.size},(_,j)=>bits[(axis.start+j)%8]).reduce((x,y)=>x+y);
    if(axis.kind==='start'){
      const starts=bits.flatMap((v,i)=>{
        if(!v||bits[(i+7)%8])return [];let n=1;while(bits[(i+n)%8])n++;return n===axis.length?[i]:[];
      });assert.equal(starts.length,1);k=starts[0];
    }
    if(!groups.has(k))groups.set(k,[]);
    const mapped=new Map(a.ring.flatMap((c,i)=>c<0?[]:[[c,bits[i]]]));
    if(!b)groups.get(k).push(mapped);
    else for(const l of b.layouts){
      if(!b.ring.every((c,i)=>!mapped.has(c)||mapped.get(c)===l.bits[i]))continue;
      groups.get(k).push(new Map([...mapped,...b.ring.flatMap((c,i)=>c<0?[]:[[c,l.bits[i]]])]));
    }
  }
  assert.deepEqual(cases.map(c=>c.key),[...groups.keys()].sort((x,y)=>x-y));
  for(const c of cases){
    const joint=groups.get(c.key);assert.equal(c.outcome,joint.length?'goal':'conflict');
    for(const m of joint)for(const {cell,val} of at(p).conclusions)assert.equal(m.get(cell),val);
  }
  for(const {cell,val} of at(p).conclusions)assert.equal(p.facts[cell],-1);
}
assert.equal(domain(arcPair,5).layouts.length,7);
assert.deepEqual(rule(arcPair).cases.map(c=>[c.key,c.outcome,c.trail.length]),[[0,'conflict',1],[1,'goal',2]]);
for(const [p,n,k] of [[full,5,3],[short,4,2],[start,6,3],[arc,4,2],[solo,4,2],[arcPair,5,2]]){
  oracle(p);
  const metrics={steps:n,branches:k};
  assert.deepEqual(V.proofComplexity(p),metrics);assert.equal(V.cardCount(at(p)),n);
  assert.deepEqual(V.nodeComplexity(p,Int8Array.from(p.facts),p.root,true),metrics);
  assert.deepEqual(V.nodeComplexity(null,null,p.root),metrics);
}
for(let sym=0;sym<8;sym++){
  const map=i=>{let r=i/5|0,c=i%5;if(sym&4)c=4-c;for(let j=0;j<(sym&3);j++)[r,c]=[c,4-r];return r*5+c;};
  const grid=[];[...rows2.join('')].forEach((s,i)=>{grid[map(i)]=s;});
  const p=generate(grid.join('').match(/.{5}/g),clues.map(c=>({...c,cell:map(c.cell)})).reverse(),
    {cell:map(7),value:1},{source:map(12),other:map(13),axisKind:'layout'});
  oracle(p);assert.deepEqual(V.proofComplexity(p),{steps:5,branches:3});
}
function reject(p,change){
  const bad=clone(p);change(rule(bad),at(bad),bad);assert.equal(V.verifyProof(bad).ok,false);
}
for(const change of [r=>r.cases.splice(0,1),r=>r.cases.splice(2,1),r=>r.cases.push(r.cases[0]),
  r=>r.cases.reverse(),r=>r.cases[0]=r.cases[1],r=>r.cases[0].outcome='goal',
  r=>r.cases[0].trail=[],r=>r.cases[0].trail[0].clue=12,r=>r.cases[1].trail[0].val=0,
  r=>r.cases[0].trail[0].via='trusted',r=>r.cases[1].trail=[{via:'condition'}],
  r=>r.other=null,r=>r.other=r.source,r=>r.source=11,(_r,_s,p)=>p.clues.pop(),
  (_r,_s,p)=>p.clues.shift(),(_r,s)=>s.conclusions.pop(),(_r,s)=>s.conclusions[0].val=0,
  (_r,s)=>s.conclusions.push({cell:15,val:0}),(_r,_s,p)=>p.wall=false])reject(full,change);
reject(arc,r=>r.axis.size=1);reject(arc,r=>r.axis.start=0);reject(start,r=>r.axis.length=3);
// No invented cell hypotheses or singleton classification; a four-layout
// source may have two counts, but may NOT masquerade as two full layouts.
assert.equal(generate(arc.rows,arc.clues,arc.target,{axisKind:'layout'}),null);
assert.equal(generate(['a..','...','...'],[{cell:0,value:11}],{cell:1,value:1}),null);
assert.equal(generate(rows2,[clues[0]],target),null);
assert.equal(generate(rows2,[clues[1]],target),null);
assert.equal(generate(rows2,clues,{cell:7,value:0}),null);
const branch=V.createBranch(Int8Array.from(short.facts));branch.apply(at(short),1);
for(const x of [18,19])assert.equal(branch.st[x],-1,'未正式合并的格绝不能落子');

// Check numbering between neighboring derive steps, without depending on
// search priority or on the other implementer's wall-unit card planner.
const large=Array.from({length:7},(_,i)=>((rows2[i]||'?????')+'??').split(''));
large[6][6]='0';large[6][5]='.';
const shift=c=>(c/5|0)*7+c%5,extra=generate(large.map(r=>r.join('')),
  [...clues.map(c=>({...c,cell:shift(c.cell)})),{cell:48,value:0}],{cell:shift(7),value:1},{axisKind:'layout'});
const chain={kind:'derive',rule:{type:'wall-chain',ops:[{clues:[48],from:[],fact:{cells:[47],kind:'count',lo:0,hi:0}}]},conclusions:[{cell:47,val:0}]};
const sandwich=clone(extra);sandwich.root.steps.unshift(chain);
assert.ok(V.verifyProof(sandwich).ok);
assert.match(P.renderProofText(sandwich),/第 2 步：分尽情况/);
assert.match(P.renderProofHtml(sandwich),/第 6 步：合并各情况/);
const tail=clone(extra);tail.target={cell:47,value:0};tail.root.steps.push(chain);
assert.ok(V.verifyProof(tail).ok);
assert.match(P.renderProofHtml(tail),/结论 6：/);assert.match(P.renderProofText(tail),/6\. 结论 6：/);

const pageSource=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
function checkPages(p,pages){
  const n=V.proofComplexity(p).steps,html=P.renderProofHtml(p),txt=P.renderProofText(p);
  assert.equal(pages.length,n+1);assert.equal(pages.at(-1).title,'结论');
  assert.equal((html.match(/class="pstep-title/g)||[]).length,n);
  assert.equal((html.match(/class="pstep-title pcase-title"/g)||[]).length,rule(p).cases.length);
  if(rule(p).axis.kind==='arc'){
    const parts=pages.filter(g=>g.title.includes('（假设）'));
    assert.deepEqual(parts.map(g=>g.figure.cells.find(c=>c.caseMark)?.caseMark),rule(p).cases.map(c=>'合'+c.key));
  }
  const headings=[...txt.matchAll(/^第 (\d+) 步：/gm)].map(m=>Number(m[1]));
  assert.deepEqual(headings,Array.from({length:n},(_,i)=>i+1));
  for(let i=0;i<n;i++){
    const g=pages[i];assert.match(g.title+g.text.map(x=>x.text).join(''),new RegExp('第 '+(i+1)+' 步：'));
    assert.equal(g.figure.cells.length,p.N*p.N);
    const marks=g.figure.cells.flatMap((c,i)=>c.marks.includes('new')?[i]:[]);
    assert.deepEqual(marks,i===n-1?at(p).conclusions.map(c=>c.cell):[]);
  }
  assert.ok(pages.slice(1,-2).some(g=>g.figure.cells.some(c=>c.marks.includes('assumed'))) || rule(p).axis.kind==='arc');
  assert.match(txt,/假设，不是落子/);assert.match(txt,/合并各情况/);
}
const pins=[full,short,start,arc,solo,arcPair];
// Inject ONLY candidate selection, so the same test pins a specific alternate
// regardless of which method the owner's search currently prefers.
const pinSource=`const realProver=HintProver;
HintProver={...realProver,proveHint(input){
  const proof=pin;
  if(input.target.value!==proof.target.value)return {ok:false,error:'存在反例盘面'};
  if(!realProver.verifyProof(proof).ok)throw Error('pin did not replay');
  return {ok:true,method:'雷段分类',proof,alternatives:[]};
}};`;
for(const p of pins){
  const g=vm.createContext({HintProver:P,pin:p});vm.runInContext(pinSource+'\n'+pageSource,g);
  const out=JSON.parse(g.makeSidebarProof(JSON.stringify({cell:p.target.cell})));assert.ok(!out.error,out.error);
  checkPages(p,out.methods[0].pages);
}
if(process.argv.includes('--swift')){
  const cp=require('node:child_process'),tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'wall-cases-'));
  try{
    const mod=path.join(__dirname,'../better-hints'),bin=path.join(tmp,'ProofWorker');
    cp.execFileSync('xcrun',['swiftc','-O',path.join(mod,'proof/ProofWorker.swift'),'-o',bin]);
    const prod=cp.execFileSync('python3',['-B','-c',"import runpy,sys; sys.stdout.write(runpy.run_path(sys.argv[1])['make_proof_script']())",
      path.join(mod,'build.py')],{encoding:'utf8',maxBuffer:8*1024*1024});
    for(const p of pins){
      fs.writeFileSync(path.join(tmp,'proof.js'),prod+'\n;var pin='+JSON.stringify(p)+';\n'+pinSource);
      const out=JSON.parse(cp.execFileSync(bin,[],{input:JSON.stringify({cell:p.target.cell}),encoding:'utf8'}));
      assert.ok(!out.error,out.error);checkPages(p,out.methods[0].pages);
    }
  }finally{fs.rmSync(tmp,{recursive:true,force:true});}
}
console.log('PASS: [W] 三种自然分类轴、单/双环独立真值、八种对称、拒绝删支/伪证、条件不落子、卡数序号和侧栏'+(process.argv.includes('--swift')?'（含 Swift）':''));
