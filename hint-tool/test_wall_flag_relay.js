'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const C=require('./proof_core'),P=require('./prover'),V=require('./proof_certificate');
const shot={rows:['....1.','...b..','...bFF','...jk?','.jkF5F','?F?FFF'],source:15,receiver:9,cap:4,flag:16,target:3};
const codes='012345678abcdefghijklmn',values=[0,1,2,3,4,5,6,7,8,11,12,13,14,15,22,23,24,33,111,112,113,122,1111];
const coords=[[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1],[1,0],[1,1]];
const clone=structuredClone;
const shape=a=>a.slice().sort((x,y)=>x-y);
const pathEq=(a,b)=>a.length===b.length&&(a.every((v,i)=>v===b[i])||a.every((v,i)=>v===b[b.length-1-i]));
function input(x){
  const N=x.rows.length,clues=[x.cap,x.receiver,x.source].map(cell=>({cell,value:values[codes.indexOf(x.rows[cell/N|0][cell%N])]}));
  return {N,wall:true,rows:x.rows,clues,target:{cell:x.target,value:0}};
}
function produce(x,opts,reverse){
  const ctx=input(x);if(reverse)ctx.clues.reverse();
  const st=C.parseRows(ctx.N,ctx.rows,true),facts=[...st],s=C.wallFlagRelayStep(ctx,st,ctx.target,opts);
  assert.deepEqual([...st],facts);if(!s)return null;
  const p=JSON.parse(JSON.stringify({...ctx,version:1,mode:'direct',facts,root:{direct:true,steps:[s]}}));
  const ok=V.verifyProof(p);assert.ok(ok.ok,ok.errors.join(';'));
  assert.deepEqual(s.conclusions,[{cell:x.target,val:0}]);return p;
}
// Independent rings, east first and counterclockwise. Enumerate just eight
// slots per clue; no production ring/domain/window or remaining-run helpers.
function domain(x,clue){
  const board=x.rows.join(''),n=x.rows.length,r=clue/n|0,c=clue%n;
  const ring=coords.map(([y,z])=>r+y<0||r+y>=n||c+z<0||c+z>=n?-1:(r+y)*n+c+z);
  const models=[];
  for(let m=0;m<256;m++){
    const bits=ring.map((_,k)=>(m>>k)&1);
    if(ring.some((c,k)=>board[c]!=='.' && bits[k]!==Number(board[c]==='F')))continue;
    const runs=[];
    if(m===255)runs.push(ring.slice());
    else for(let k=0;k<8;k++)if(bits[k]&&!bits[(k+7)%8]){
      const span=[];for(let j=k;bits[j%8];j++)span.push(ring[j%8]);runs.push(span);
    }
    if(Number(runs.map(a=>a.length).sort().join(''))!==values[codes.indexOf(board[clue])])continue;
    models.push({runs,mines:runs.flat()});
  }
  return {ring,models};
}
function oracle(x){
  const ls=[x.source,x.receiver,x.cap].map(id=>domain(x,id)),joint=[];
  for(const a of ls[0].models)for(const b of ls[1].models)for(const c of ls[2].models){
    const ms=[a,b,c],assign=new Map();let agree=true;
    ls.forEach((l,i)=>l.ring.filter(c=>c>=0).forEach(c=>{
      const v=Number(ms[i].mines.includes(c));if(assign.has(c)&&assign.get(c)!==v)agree=false;assign.set(c,v);
    }));
    if(agree)joint.push({assign,ms,key:a.runs.find(s=>s.includes(x.flag)).length});
  }
  return {ls,joint};
}
function audit(x,p){
  const {ls,joint}=oracle(x),[a,b,q]=ls,r=p.root.steps[0].rule;
  assert.deepEqual([r.source,r.receiver,r.cap,r.axis.flag],[x.source,x.receiver,x.cap,x.flag]);
  assert.deepEqual(r.cases.map(v=>v.key),[...new Set(a.models.map(m=>m.runs.find(g=>g.includes(x.flag)).length))].sort((a,b)=>b-a));
  for(const c of r.cases){
    const source=a.models.filter(m=>m.runs.some(s=>s.includes(x.flag)&&s.length===c.key));
    const spans=source.map(m=>m.runs.find(s=>s.includes(x.flag)));
    assert.ok(joint.some(j=>j.key===c.key));
    const facts=new Map();
    for(const cell of a.ring.filter(i=>x.rows.join('')[i]==='.')){
      if(spans.every(s=>s.includes(cell)))facts.set(cell,1);
      const k=a.ring.indexOf(cell);
      if(spans.every(s=>!s.includes(cell)&&[a.ring[(k+1)%8],a.ring[(k+7)%8]].some(n=>s.includes(n))))facts.set(cell,0);
    }
    function kept(l,ms){return ms.filter(m=>[...facts].every(([c,v])=>!l.ring.includes(c)||Number(m.mines.includes(c))===v));}
    for(const w of c.trail){
      const l=w.clue===x.source?a:w.clue===x.receiver?b:q;
      const local=kept(l,l===a?source:l.models);assert.ok(local.length);
      if(w.via==='closed-run'){
        assert.ok(local.every(m=>m.runs.some(s=>pathEq(shape(s),w.cells))));
      }else if(w.via==='shared-run'){
        const paths=local.map(m=>m.runs.find(s=>pathEq(shape(s),w.cells)));
        assert.ok(paths.every(s=>s&&pathEq(s,paths[0])));
        w.cells.forEach(c=>facts.set(c,1));const lower=kept(a,source);
        assert.ok(lower.length&&lower.every(m=>m.runs.some(s=>pathEq(s,paths[0]))));
      }else{
        assert.ok(local.every(m=>Number(m.mines.includes(w.cell))===w.val));
        facts.set(w.cell,w.val);
      }
    }
    assert.equal(facts.get(x.target),0);
  }
  assert.ok(joint.every(j=>j.assign.get(x.target)===0));
  const branch=V.createBranch(p.facts);branch.apply(p.root.steps[0],1);
  assert.deepEqual(branch.st,p.facts.map((v,i)=>i===x.target?0:v));
}
const pagesScript=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
function pagesOf(p){
  const ctx={HintProver:{...P,proveHint:()=>({ok:true,method:'雷段分类',proof:p,alternatives:[]})}};
  vm.runInNewContext(pagesScript,ctx);
  return JSON.parse(ctx.makeSidebarProof(JSON.stringify({cell:p.target.cell}))).methods[0].pages;
}
const shotProof=produce(shot);assert.ok(shotProof);
function checkPages(x,ps,map){
  const titles=ps.map(p=>p.title+p.text.map(r=>r.text).join(''));
  assert.deepEqual(titles.slice(0,-1).map(s=>Number(s.match(/第 (\d+) 步/)[1])),[1,2,3,4,5,6,7,8]);
  assert.match(ps[1].title,/旗 D 属于长 2/);assert.match(ps[3].title,/旗 D 属于长 1/);
  assert.match(titles[3],/B 为空.*E–C–F.*经过 C/);assert.match(titles[4],/D.*两侧.*本支为空/);
  assert.match(titles[5],/两环共用整段 C–F.*必须盖住 C.*C–F.*连续/s);assert.match(titles[6],/雷数已满/);
  const mark=(p,cell,k)=>p.figure.cells[cell].marks.includes(k);
  for(const [j,ls] of [[1,[[10,'B'],[16,'D']]],[3,[[8,'F'],[14,'C'],[20,'E'],[10,'B']]]])
    for(const [c,label] of ls)assert.equal(ps[j].figure.cells[map(c)].badge,label);
  assert.deepEqual([ps[1],ps[3]].map(g=>g.figure.cells[map(16)].caseMark),['长2','长1']);
  for(const [j,c,v] of [[1,10,'雷'],[2,3,'空'],[3,10,'空'],[3,14,'雷'],[5,8,'雷'],[6,3,'空']]){
    assert.equal(ps[j].figure.cells[map(c)].text,v);assert.ok(mark(ps[j],map(c),'assumed'));
  }
  assert.equal(ps[3].figure.cells[map(3)].text,'!');assert.equal(ps[3].figure.cells[map(8)].text,'');
  assert.equal(ps[7].figure.cells[map(10)].text,'');assert.equal(ps[7].figure.cells[map(14)].text,'');
  ps.slice(0,-1).forEach((g,j)=>assert.deepEqual(g.figure.cells.flatMap((c,i)=>c.marks.includes('new')?[i]:[]),j===7?[x.target]:[]));
}
for(let sym=0;sym<8;sym++){
  const map=i=>{let r=i/6|0,c=i%6;if(sym&4)c=5-c;for(let j=0;j<(sym&3);j++)[r,c]=[c,5-r];return r*6+c;};
  const flat=[];[...shot.rows.join('')].forEach((ch,i)=>flat[map(i)]=ch);
  const x={rows:flat.join('').match(/.{6}/g)};for(const k of ['source','receiver','cap','flag','target'])x[k]=map(shot[k]);
  for(const rev of [false,true]){
    const p=produce(x,{},rev);assert.ok(p);audit(x,p);
    assert.deepEqual(V.proofComplexity(p),{steps:8,branches:2});checkPages(x,pagesOf(p),map);
  }
}
// Not a corner 1: a pre-flagged multi-segment cap also exhausts its quota.
const larger={rows:['????FFF?','?....c.?','?...b..?','?...bFF?','?...jk??','?.jkF5F?','??F?FFF?','????????'],
  source:28,receiver:20,cap:13,flag:29,target:12};
audit(larger,produce(larger));
assert.equal(shotProof.root.steps[0].rule.cases[0].trail[1].via,'quota');

const windowCap={rows:['??..???','....2.?','...b..?','...bFF?','...jk??','.jkF5F?','?F?FFF?'],
  source:24,receiver:17,cap:11,flag:25,target:10};
const emptyCap={rows:['???????','.?.?.??','.3.2.??','...b???','??.F???','???????','???????'],
  source:24,receiver:17,cap:15,flag:31,target:9};
for(const x of [windowCap,emptyCap]){
  const p=produce(x,x);assert.ok(p);audit(x,p);
  const rule=p.root.steps[0].rule,[prior,op]=rule.cases[0].trail;
  assert.equal(op.via,'cap-window');assert.deepEqual([op.clue,op.from,op.cell,op.val],[x.cap,prior.cell,x.target,0]);
  const cap=domain(x,x.cap), models=cap.models.filter(m=>Number(m.mines.includes(prior.cell))===prior.val);
  assert.equal(new Set(cap.models.map(m=>m.mines.includes(x.target))).size,2);
  assert.ok(models.length && models.every(m=>!m.mines.includes(x.target)));
  const {eligible,run}=C.inspectWallFlagRelay(p,p.facts,rule).log[0].steps[1];
  const sets=ws=>ws.map(w=>shape(w).join(',')).sort();
  assert.deepEqual(sets(eligible),sets(models.map(m=>m.runs[0])));
  const page=pagesOf(p)[2],text=page.text.map(t=>t.text).join(''),tiles=page.figure.cells;
  assert.deepEqual(tiles.flatMap((tile,i)=>tile.marks.includes('use')?[i]:[]),[x.cap]);
  assert.ok(!tiles.some(tile=>tile.marks.includes('new')));
  if(x===windowCap){
    assert.deepEqual(sets(run.windows),sets([[18,19],[3,10],[12,19]]));
    assert.deepEqual(sets(eligible),['18,19']);
    assert.match(text,/经过该格.*这一段不经过目标格/);
    assert.ok(tiles[19].marks.includes('wr-blue') && !tiles[19].marks.includes('assumed'));
    for(const i of [3,12,19])assert.equal(tiles[i].text,'');
  }else{
    assert.deepEqual([prior.cell,prior.val],[23,0]);assert.equal(run.windows.length,5);
    assert.deepEqual(sets(eligible),sets([[22,21,14],[21,14,7]]));
    assert.match(text,/避开该格.*这些位置全都避开目标格/);
    for(const i of [7,14,21,22]){assert.equal(tiles[i].text,'');assert.ok(!tiles[i].marks.includes('wr-blue'));}
  }
  for(const mutate of [w=>w.starts.pop(),w=>w.starts.push(w.starts[0]),w=>w.starts[0]=x.target,
    w=>w.from=x.target,w=>w.length++,w=>w.val=1,w=>w.clue=x.receiver,w=>w.via='quota']){
    const bad=clone(p);mutate(bad.root.steps[0].rule.cases[0].trail[1]);assert.ok(!V.verifyProof(bad).ok);
  }
}
// Removing the target's only window makes it safe unconditionally; replacing
// the support clue with separated singletons makes the conditioned target vary.
for(const [cell,ch] of [[3,'?'],[11,'a']]){
  const flat=windowCap.rows.join('').split('');flat[cell]=ch;
  const x={...windowCap,rows:flat.join('').match(/.{7}/g)},ms=domain(x,x.cap).models;
  if(cell===3)assert.ok(ms.length && ms.every(m=>!m.mines.includes(x.target)));
  else assert.equal(new Set(ms.filter(m=>m.mines.includes(18)).map(m=>m.mines.includes(x.target))).size,2);
  assert.equal(produce(x,x),null);
}
const repeated={...shot,rows:shot.rows.map((r,i)=>i===2?'...kFF':i===3?'..?Fk?':r)};
audit(repeated,produce(repeated)); // lower 1+1+2, with an additional already completed singleton
const lone={rows:['?.2.??','?1..??','?.b???','?F????','??????','??????'],source:14,receiver:2,cap:7,flag:19,target:1};
const unrelated={rows:['???F????','??.b.???','??1..???','??.b????','??F?????','????????','????????','????????'],
  source:27,receiver:11,cap:18,flag:34,target:10};
for(const x of [lone,unrelated]){
  const p=produce(x,x);audit(x,p);
  assert.ok(!domain(x,x.receiver).ring.includes(x.flag),'来源旗根本不在接收环');
  const closed=p.root.steps[0].rule.cases.flatMap(c=>c.trail.filter(w=>w.via==='closed-run'));
  assert.deepEqual(closed.map(w=>w.cells),x===lone?[]:[[3]]);
  const txt=P.renderProofText(p);
  assert.doesNotMatch(txt,/这里也是单雷|扣掉完整雷段  后/);
  assert.match(txt,/两环共用整段/);
}
// Both branches have concrete witnesses and the target really is safe; in the
// singleton branch the other two-cell runs overlap in JUST ONE cell (17).
// Finding a different proof is allowed. Claiming a common segment is not.
const partial={rows:['???????','?.?.???','F.b..??','.bFb???','??.????','???????','???????'],
  source:24,receiver:16,cap:22,flag:23,target:15};
const {joint}=oracle(partial);
assert.deepEqual(new Set(joint.map(j=>j.key)),new Set([1,2]));assert.ok(joint.every(j=>j.assign.get(15)===0));
const single=joint.find(j=>j.key===1);
assert.deepEqual(single.ms.slice(0,2).map(m=>shape(m.runs.find(s=>s.length===2))),[[17,18],[10,17]]);
assert.equal(produce(partial,partial),null);
function reject(edit){
  const p=clone(shotProof),s=p.root.steps[0];edit(s.rule,s,p);
  assert.equal(V.verifyProof(p).ok,false);
}
for(const edit of [r=>r.cases.pop(),r=>r.cases.reverse(),r=>r.cases[0]=r.cases[1],
  r=>r.axis.flag=17,r=>r.axis.kind='start',r=>r.cases[0].key=3,r=>r.receiver=r.cap,
  r=>delete r.cases[1].support,r=>r.cases[0].support=r.cases[1].support,r=>r.cases[0].support[2]=128,
  r=>r.cases[0].trail[0].cell=14,r=>r.cases[1].trail[0].cell=20,r=>r.cases[1].trail[1].cells=[10,16],
  r=>r.cases[1].trail[2].cells=[14,20],r=>r.cases[1].trail[2].cells=[14],r=>r.cases[1].trail[2].source=r.cap,
  r=>r.cases[1].trail.splice(1,1),r=>r.cases[1].trail.splice(2,1),r=>r.cases[0].trail[1].clue=9,
  r=>r.cases[1].trail[3].val=1,(_r,s)=>s.conclusions.push({cell:10,val:1})])reject(edit);
for(let i=0;i<3;i++)reject((_r,_s,p)=>p.clues.splice(i,1));
const weak=clone(shot);weak.rows[3]='...j.?'; // source anchor may grow on either side
const amb=domain(weak,weak.source).models.filter(m=>m.runs.some(s=>s.includes(16)&&s.length===2));
assert.equal(new Set(amb.map(m=>m.mines.includes(10))).size,2);assert.equal(produce(weak,weak),null);
const opt=process.argv[2];
if(opt==='--swift'){
  const cp=require('node:child_process'),tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'wall-flag-relay-'));
  try{
    const mod=path.resolve(__dirname,'../better-hints'),worker=path.join(tmp,'ProofWorker');
    cp.execFileSync('xcrun',['swiftc','-O',path.join(mod,'proof/ProofWorker.swift'),'-o',worker]);
    const bundle=cp.execFileSync('python3',['-B','-c',"import runpy,sys; sys.stdout.write(runpy.run_path(sys.argv[1])['make_proof_script']())",
      path.join(mod,'build.py')],{encoding:'utf8',maxBuffer:8*1024*1024});
    fs.writeFileSync(path.join(tmp,'proof.js'),bundle);
    const q=input(shot),out=JSON.parse(cp.execFileSync(worker,{input:JSON.stringify({wall:true,N:q.N,rows:q.rows,cell:shot.target,
      evidence:q.clues.map(c=>({kind:'clue',...c}))}),encoding:'utf8'}));assert.ok(!out.error,out.error);
    const method=out.methods.find(m=>m.pages.some(p=>p.text.some(t=>t.text.includes('两环共用整段'))));
    assert.ok(method);checkPages(shot,method.pages,i=>i);
    console.log('PASS: 未替换选优的正式 Swift/JavaScriptCore 侧栏，8 张步骤页 + 1 张整证结语');
  }finally{fs.rmSync(tmp,{recursive:true,force:true});}
}
if(opt==='--text')console.log(P.renderProofText(shotProof));
else if(opt==='--html')console.log('<!doctype html><meta charset="utf-8">'+
  fs.readFileSync(path.join(__dirname,'index.html'),'utf8').match(/<style[^>]*>[\s\S]*?<\/style>/gi).join('\n')+P.renderProofHtml(shotProof));
else console.log('PASS: [W] 三环旗段接力，两支八卡、目标单独发布、可见几何/兼容见证独立校验、对称/证据换序、多段收尾、两环部分相交拒绝、篡改重放');
