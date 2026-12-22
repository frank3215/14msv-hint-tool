'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const C=require('./proof_core'),P=require('./prover'),V=require('./proof_certificate'),E=require('./engine');
const rows=['......','...b..','...bFF','...jk?','.jkF5F','?F?FFF'];
const clues=[{cell:9,value:12},{cell:15,value:12}],target={cell:4,value:0};
assert.deepEqual(['b','j','k'].map(c=>E.clueValue(c,true)),[12,111,112]);
const copy=x=>JSON.parse(JSON.stringify(x));
function make(rows,clues,target,options){
  const ctx={N:rows.length,wall:true,clues},st=C.parseRows(ctx.N,rows,true),facts=[...st];
  const step=C.wallCaseStep(ctx,st,target,options);
  assert.deepEqual([...st],facts);if(!step)return null;
  const p=copy({...ctx,version:1,mode:'direct',rows,facts,target,root:{direct:true,steps:[step]}});
  assert.deepEqual(V.verifyProof(p),{ok:true,errors:[]});
  assert.deepEqual(step.conclusions,[{cell:target.cell,val:target.value}]);return p;
}
const step=p=>p.root.steps[0], rule=p=>step(p).rule;

// Independent oracle: partition the original single-ring solutions, then check
// EACH inference with only its named ring and earlier facts from that branch.
const offsets=[[-1,-1],[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1],[0,-1]];
function ringModels(p,id){
  const {N}=p,ring=offsets.map(([x,y])=>{const r=(id/N|0)+x,c=id%N+y;return r<0||r>=N||c<0||c>=N?-1:r*N+c;});
  const models=[],value=p.clues.find(c=>c.cell===id).value;
  for(let mask=0;mask<256;mask++){
    const bits=ring.map((_,i)=>mask>>i&1),word=bits.join(''),z=word.indexOf('0');
    if(!ring.every((c,i)=>c<0?!bits[i]:p.facts[c]===-1||p.facts[c]===bits[i]))continue;
    const runs=(word.slice(z)+word.slice(0,z)).match(/1+/g)||[];
    if(Number(runs.map(s=>s.length).sort().join(''))!==value)continue;
    const get=(c)=>bits[ring.indexOf(c)];
    const lengthAt=c=>{
      assert.equal(get(c),1);
      const k=ring.indexOf(c),centered=word.slice(k)+word.slice(0,k);
      return z===-1?8:centered.match(/^1+/)[0].length+(centered.match(/1+$/)?.[0].length||0);
    };
    models.push({get,lengthAt});
  }return {ring,models};
}
function oracle(p){
  const {source,other,axis,cases}=rule(p),a=ringModels(p,source),b=other==null?null:ringModels(p,other);
  const lengths=[...new Set(a.models.map(m=>m.lengthAt(axis.flag)))].sort((x,y)=>y-x);
  assert.deepEqual(cases.map(c=>c.key),lengths);
  for(const c of cases){
    const left=a.models.filter(m=>m.lengthAt(axis.flag)===c.key);
    assert.ok(left.length);
    const compatible=b?left.flatMap(m=>b.models.flatMap(n=>
      a.ring.every(i=>i<0||!b.ring.includes(i)||m.get(i)===n.get(i))?[{get:x=>a.ring.includes(x)?m.get(x):n.get(x)}]:[])):left;
    assert.equal(c.outcome,compatible.length?'goal':'conflict');
    const local=new Map();
    for(const w of c.trail){
      const ring=w.clue===source?a:b,domain=w.clue===source?left:b.models;
      const allowed=domain.filter(m=>[...local].every(([i,v])=>!ring.ring.includes(i)||m.get(i)===v));
      if(w.conflict)assert.equal(allowed.length,0);else{
        assert.ok(allowed.length && allowed.every(m=>m.get(w.cell)===w.val));
        assert.ok(!local.has(w.cell));local.set(w.cell,w.val);
      }
    }
    if(compatible.length){
      assert.ok(compatible.every(m=>m.get(p.target.cell)===p.target.value));
      assert.equal(local.get(p.target.cell),p.target.value);
    }
  }
}
const original=make(rows,clues,target);
const named=make(rows,clues,target,{axisKind:'flag-length',source:15,other:9,flag:16});
assert.deepEqual(rule(named),rule(original));
assert.equal(ringModels(original,15).models.length,5); // three length-2 layouts, two length-1 layouts
assert.deepEqual(rule(original).cases.map(c=>ringModels(original,15).models.filter(m=>m.lengthAt(16)===c.key).length),[3,2]);
const pageSource=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
function pagesOf(p){
  const ctx=vm.createContext({HintProver:{renderProofHtml:P.renderProofHtml,proveHint:()=>({ok:true,method:'雷段分类',proof:p,alternatives:[]})}});
  vm.runInContext(pageSource,ctx);
  return JSON.parse(ctx.makeSidebarProof(JSON.stringify({cell:p.target.cell}))).methods[0].pages;
}
function pictures(p,pages,map){
  assert.deepEqual(V.proofComplexity(p),{steps:6,branches:2});assert.equal(V.cardCount(step(p)),6);
  const [intro,long,longEnd,short,shortEnd,merge]=pages;
  const texts=pages.map(g=>g.title+g.text.map(r=>r.text).join(''));
  assert.deepEqual(texts.slice(0,-1).map(t=>Number(t.match(/第 (\d+) 步/)[1])),[1,2,3,4,5,6]);
  assert.equal(pages.length,7);assert.equal(pages.at(-1).title,'结论');
  assert.match(texts[0],/已知雷 C 所属的段长/);assert.match(long.title,/假设.*C 属于长 2/);
  assert.match(short.title,/假设.*C 属于长 1/);assert.equal(texts.filter(t=>t.includes('（假设）')).length,2);
  assert.match(texts[2],/连续的 3 格/);assert.match(texts[3],/B 须空/);
  assert.match(texts[3],/从任一端放都经过 D/);assert.match(texts[4],/最后一颗必须紧邻已有雷/);
  assert.match(texts[5],/合并各情况：A 必为空/);
  assert.ok(!texts.some(t=>/种排法|枚举|合法排布|真值|承接本支/.test(t)));
  const cell=(g,i)=>g.figure.cells[map(i)],has=(g,i,k)=>cell(g,i).marks.includes(k);
  assert.equal(cell(intro,16).badge,'C');assert.ok(has(intro,16,'flag')&&!has(intro,16,'assumed'));
  for(const [g,id,badge] of [[long,10,'B'],[short,14,'D'],[merge,4,'A']])assert.equal(cell(g,id).badge,badge);
  assert.equal(cell(long,10).text,'雷');assert.equal(cell(short,10).text,'空');assert.equal(cell(short,14).text,'雷');
  assert.ok([16,10].every(i=>has(long,i,'wr-blue')));
  assert.ok([16,20,14,8].every(i=>has(short,i,'wr-blue')));assert.ok(!has(long,14,'wr-blue'));
  for(const [g,i] of [[long,10],[longEnd,4],[short,10],[short,14],[shortEnd,4]])assert.ok(has(g,i,'assumed'));
  assert.ok(!has(short,4,'assumed'));assert.ok(!has(merge,14,'assumed')&&!has(merge,10,'assumed'));
  for(const g of pages.slice(0,-2))assert.ok(!g.figure.cells.some(c=>c.marks.includes('new')));
  assert.deepEqual(merge.figure.cells.flatMap((c,i)=>c.marks.includes('new')?[i]:[]),[map(4)]);
}
for(let sym=0;sym<8;sym++){
  const map=i=>{let r=i/6|0,c=i%6;if(sym&4)c=5-c;for(let j=0;j<(sym&3);j++)[r,c]=[c,5-r];return r*6+c;};
  const grid=[];[...rows.join('')].forEach((x,i)=>{grid[map(i)]=x;});
  const ev=clues.map(c=>({...c,cell:map(c.cell)}));
  for(const order of [ev,ev.slice().reverse()]){
    const p=make(grid.join('').match(/.{6}/g),order,{cell:map(4),value:0});
    assert.deepEqual(rule(p).axis,{kind:'flag-length',flag:map(16)});assert.equal(rule(p).source,map(15));
    assert.deepEqual(rule(p).cases.map(c=>c.trail.map(w=>[w.cell,w.val])),[[[map(10),1],[map(4),0]],[[map(14),1],[map(4),0]]]);
    oracle(p);pictures(p,pagesOf(p),map);
    const applied=V.createBranch(p.facts);applied.apply(step(p),1);
    assert.deepEqual(applied.st,p.facts.map((v,i)=>i===map(4)?0:v));
  }
}
for(const mutate of [r=>r.axis.flag=10,r=>r.axis.flag=17,r=>r.cases.pop(),r=>r.cases.reverse(),
  r=>r.cases[0]=r.cases[1],r=>r.cases[1].key=3,r=>r.cases[0].trail[0].val=0,
  r=>r.cases[1].trail[0].via='other-core:3',r=>r.cases[1].trail[0].cell=8,
  r=>r.cases[1].trail.pop(),r=>r.cases[1].trail.shift(),r=>r.cases[0].trail[1].clue=15,
  (r,p)=>step(p).conclusions.push({cell:14,val:1}),(_r,p)=>p.clues.shift(),(_r,p)=>p.clues.pop()]){
  const bad=copy(original);mutate(rule(bad),bad);assert.equal(V.verifyProof(bad).ok,false);
}
for(const options of [{flag:17},{axisKind:'flag-length',source:9,other:null},{flag:10}])
  assert.equal(make(rows,clues,target,options),null);
const unflagged=[...rows];unflagged[2]='...b.F';
assert.equal(make(unflagged,clues,target,{flag:16}),null);
for(const c of clues)assert.equal(make(rows,[c],target,{flag:16}),null);
assert.equal(make(rows,clues,{cell:4,value:1}),null);
// Known mine but only one possible length: do not manufacture a case split.
const fixed=[...rows];fixed[1]='...bF.';assert.equal(make(fixed,clues,target,{source:15,flag:16}),null);
// No special-casing 1+2, distinct lengths need not have distinct multiplicities.
for(const [grid,ev,t,options,keys] of [
  [['....','.gg.','..F.','..F.'],[[5,23]],[9,1],{source:5,other:null,flag:10},[3,2]],
  [['F.F.','.jd.','?F.F','.F.?'],[[5,111],[6,14]],[3,1],{source:6,flag:9},[4,1]],
  [['FF.F','Fdk.','F.F?','.?..'],[[5,14],[6,112]],[7,1],{source:6,flag:10},[2,1]],
]){
  const p=make(grid,ev.map(([cell,value])=>({cell,value})),{cell:t[0],value:t[1]},options);
  assert.deepEqual(rule(p).cases.map(c=>c.key),keys);oracle(p);
  if(keys[0]===4){assert.equal(rule(p).cases[0].outcome,'conflict');assert.ok(rule(p).cases[1].trail.some(w=>w.via==='other-core:4'));}
}
if(process.argv.includes('--swift')){
  const cp=require('node:child_process'),tmp=fs.mkdtempSync(path.join(require('node:os').tmpdir(),'wall-flag-review-'));
  try{
    const mod=path.resolve(__dirname,'../better-hints'),bin=path.join(tmp,'ProofWorker');
    cp.execFileSync('xcrun',['swiftc','-O',path.join(mod,'proof/ProofWorker.swift'),'-o',bin]);
    const bundle=cp.execFileSync('python3',['-B','-c',"import runpy,sys; sys.stdout.write(runpy.run_path(sys.argv[1])['make_proof_script']())",
      path.join(mod,'build.py')],{encoding:'utf8',maxBuffer:8*1024*1024});
    const pin=';const flagFixture='+JSON.stringify(original)+';if(!HintProver.verifyProof(flagFixture).ok)throw Error("invalid fixture");'+
      'HintProver={...HintProver,proveHint(){return {ok:true,method:"雷段分类",alternatives:[],proof:flagFixture}}};';
    fs.writeFileSync(path.join(tmp,'proof.js'),bundle+pin);
    const result=JSON.parse(cp.execFileSync(bin,[],{input:JSON.stringify({cell:4}),encoding:'utf8'}));
    assert.ok(!result.error,result.error);pictures(original,result.methods[0].pages,i=>i);
  }finally{fs.rmSync(tmp,{recursive:true,force:true});}
}
if(process.argv.includes('--html')){
  const css=fs.readFileSync(path.join(__dirname,'index.html'),'utf8').match(/<style[^>]*>[\s\S]*?<\/style>/gi);
  console.log('<!doctype html><meta charset="utf-8"><title>数墙：按旗 C 所属段长分类</title>'+css.join('\n')+P.renderProofHtml(original));
}else if(process.argv.includes('--text'))console.log(P.renderProofText(original));
else console.log('PASS: [W] 按已知雷段长分类；六卡、角色字母及独立分支图，八种对称/证据换序，局部复核/伪证/不同段长'+
  (process.argv.includes('--swift')?'，Swift 侧栏六步加结论页':''));
