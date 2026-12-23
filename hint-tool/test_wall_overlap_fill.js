'use strict';
// Default: independent logic + public JS sidebar. --web: Chrome review page;
// --figures DIR: also capture web cards; --worker PATH: compare native pages.
// The two short witnesses discovered during the audit are mandatory regressions.
const assert = require('node:assert/strict'), fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const Core = require('./proof_core'), P = require('./prover');
const type = 'wall-overlap-fill';
const codes='012345678abcdefghijklmn', values=[0,1,2,3,4,5,6,7,8,11,12,13,14,15,22,23,24,33,111,112,113,122,1111];
const sorted=cs=>[...cs].sort((a,b)=>a-b);
const fixtures=[
  {id:'原图',rows:['......','......','......','...j..','.jk...','......'],source:25,receiver:26,
    shared:[19,20,31,32],out:[27,33],flags:[],value:1,bound:2},
  {id:'下界清空',rows:['......','......','......','......','1.....','.aF...'],source:31,receiver:24,
    shared:[25,30],out:[18,19],flags:[],value:0,bound:1},
  {id:'三格填满',rows:['..1.','..c.','....','....'],source:2,receiver:6,
    shared:[1,3,5,7],out:[9,10,11],flags:[],value:1,bound:1},
  {id:'长二上界',rows:['.....','.F...','?g?..','.....','.2?..'],source:21,receiver:11,
    shared:[15,16,17],out:[5,7],flags:[6],value:1,bound:2},
  {id:'共有旗',rows:['....','F...','.c..','.1F.'],source:13,receiver:9,
    shared:[8,10,12],out:[5,6],flags:[4,14],value:1,bound:0},
  {id:'三连不能全雷',rows:['.....','.F...','?g?..','.....','.b?..'],source:21,receiver:11,
    shared:[15,16,17],out:[5,7],flags:[6],value:1,bound:2},
  {id:'旗子封住两侧',rows:['.....','.....','.....','Fa1?.','.?...'],source:16,receiver:17,target:13,
    shared:[11,12,22],out:[13,23],flags:[],value:0,bound:1},
  {id:'三连占满会封死余雷',rows:['.....','.....','..??.','c.g..','...F.'],source:15,receiver:17,target:22,
    shared:[11,16,21],out:[18,22],flags:[23],value:1,bound:2},
];
const digits=v=>[...String(v)].map(Number), total=v=>digits(v).reduce((a,b)=>a+b,0);
function ring(n,c) {
  return [[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1],[1,0],[1,1]].map(([dy,dx])=>{
    const y=(c/n|0)+dy,x=c%n+dx;
    return x>=0&&x<n&&y>=0&&y<n?y*n+x:-1;
  });
}
// Independent rotated bit-words, east first, anticlockwise. A board edge is
// an empty slot, never a shortcut that makes the remaining positions adjacent.
const words=Array.from({length:256},(_,m)=>{
  const bits=m.toString(2).padStart(8,'0'),z=bits.indexOf('0');
  const runs=z<0?[8]:((bits.slice(z)+bits.slice(0,z)).match(/1+/g)||[]).map(s=>s.length);
  return {bits,value:Number(runs.sort().join(''))};
});
function locals(r,board) {
  return words.filter(w=>r.every((c,i)=>board[c]==='.' || (w.bits[i]==='1')===(board[c]==='F')));
}
function state(x,rev=false) {
  const {rows}=x,N=rows.length,board=rows.join('');
  const clues=[x.source,x.receiver].map(cell=>({cell,value:values[codes.indexOf(board[cell])]}));
  return {N,rows,clues:rev?clues.reverse():clues,wall:true,facts:[...board].map(c=>c==='.'?-1:c==='F'?1:0)};
}
function oracle(q,s,r) {
  const board=q.rows.join(''),src=ring(q.N,s),dst=ring(q.N,r);
  const a=q.clues.find(c=>c.cell===s),b=q.clues.find(c=>c.cell===r);
  const S=sorted(src.filter(c=>board[c]==='.'&&dst.includes(c))), O=sorted(dst.filter(c=>board[c]==='.'&&!S.includes(c)));
  const F=sorted(dst.filter(c=>board[c]==='F')), need=total(b.value)-F.length;
  const maps=(rr,value)=>locals(rr,board).filter(w=>w.value===value).map(w=>new Set(rr.filter((_,j)=>w.bits[j]==='1')));
  const left=maps(src,a.value),right=maps(dst,b.value),shared=src.filter(c=>c>=0&&dst.includes(c));
  const count=m=>S.filter(c=>m.has(c)).length, key=m=>shared.map(c=>+m.has(c)).join('');
  const mineCounts=left.map(count),lo=Math.min(...mineCounts),hi=Math.max(...mineCounts);
  const agree=new Set(left.map(key)),joint=right.filter(m=>agree.has(key(m)));
  return {S,O,F,need,lo,hi,left,right,joint,count};
}
const tv=(ms,c)=>new Set(ms.map(m=>Number(m.has(c))));
function sound(q,step,o) {
  const {source,receiver,limit,bound}=step.rule, val=Number(limit==='upper');
  assert.deepEqual(step.rule,{type,source,receiver,limit,bound});assert(['upper','lower'].includes(limit));
  assert(o.S.length && o.O.length && o.left.length && o.right.length && o.joint.length);
  assert.equal(bound,val?o.hi:o.lo);assert.equal(o.need-bound,val*o.O.length);
  const wanted=o.O.map(cell=>({cell,val}));assert.deepEqual(step.conclusions,wanted);
  for(const c of o.O)assert.deepEqual(tv(o.joint,c),new Set([val]));
  // Card 2 must follow even with the receiving clue weakened to a numeric
  // total. Neither ring's shape, nor a complete joint layout, is needed.
  let feasible=0;
  for(let m=0;m<1<<(o.S.length+o.O.length);m++){
    const selected=(arr,off)=>arr.reduce((sum,_,j)=>sum+((m>>(off+j))&1),0);
    const s=selected(o.S,0),out=selected(o.O,o.S.length);
    if(s+out!==o.need || (val?s>bound:s<bound))continue;
    assert.equal(out,o.O.length*val);feasible++;
  }
  assert(feasible);
  const w=Core.inspectWallOverlapFill(q,q.facts,step.rule);assert(w);
  assert.deepEqual(w.fact,{kind:'count',cells:o.S,lo:val?0:bound,hi:val?bound:o.S.length});
  assert.deepEqual(w.outside,o.O);assert.deepEqual(sorted(w.flags),o.F);
  assert.equal(w.need,o.need);assert.deepEqual(w.conclusions,wanted);
}
const input=(q,target)=>({N:q.N,rows:q.rows,wall:true,evidence:q.clues.map(c=>({...c,kind:'clue'})),target});
const certificate=(q,target,step)=>({...q,version:1,mode:'direct',target,root:{direct:true,assume:null,steps:[step]}});
function transformed(x,sym) {
  const n=x.rows.length,map=c=>{let y=c/n|0,z=c%n;if(sym&4)z=n-1-z;
    for(let i=0;i<(sym&3);i++)[y,z]=[z,n-1-y];return y*n+z;};
  const cells=[];[...x.rows.join('')].forEach((ch,c)=>cells[map(c)]=ch);
  return {...x,rows:cells.join('').match(new RegExp('.{'+n+'}','g')),source:map(x.source),receiver:map(x.receiver),
    shared:sorted(x.shared.map(map)),out:sorted(x.out.map(map)),flags:sorted(x.flags.map(map))};
}
function positives() {
  let checked=0;
  for(const sample of fixtures)for(let sym=0;sym<8;sym++)for(const rev of [false,true]){
    const x=transformed(sample,sym),q=state(x,rev),o=oracle(q,x.source,x.receiver);
    assert.deepEqual([o.S,o.O,o.F],[x.shared,x.out,x.flags]);
    const rule={type,source:x.source,receiver:x.receiver,limit:x.value?'upper':'lower',bound:x.bound};
    const saved=JSON.stringify(q);
    for(const cell of o.O){
      const target={cell,value:x.value},step=Core.wallOverlapFillStep(q,q.facts,target);
      // A receiver can sometimes settle an individual cell by itself. Such
      // a goal need not offer a redundant two-clue explanation.
      if(!step && tv(o.right,cell).size===1)continue;
      assert(step,JSON.stringify({sample:x.id,sym,cell}));assert.deepEqual(step.rule,rule);
      sound(q,step,o);const p=certificate(q,target,step);
      assert(P.verifyProof(structuredClone(p)).ok);assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});
      assert.equal(Core.wallOverlapFillStep(q,q.facts,{cell,value:1-x.value}),null);checked++;
    }
    const c=x.out.find(c=>tv(o.right,c).size===2);assert.notEqual(c,undefined);
    assert.equal(JSON.stringify(q),saved);
    if(sym||rev)continue;
    const t={cell:c,value:x.value},step=Core.wallOverlapFillStep(q,q.facts,t),p=certificate(q,t,step);
    for(const mutate of [s=>s.conclusions.pop(),s=>s.conclusions.push({cell:o.S[0],val:x.value}),
      s=>s.conclusions[1]=s.conclusions[0],s=>s.conclusions[0].val^=1,s=>s.rule.bound++,
      s=>s.rule.bound--,s=>s.rule.limit=x.value?'lower':'upper',s=>s.rule.source=s.rule.receiver,
      s=>[s.rule.source,s.rule.receiver]=[s.rule.receiver,s.rule.source],s=>s.rule.limit='both']){
      const bad=structuredClone(p);mutate(bad.root.steps[0]);assert(!P.verifyProof(bad).ok,x.id);
    }
    if(sample===fixtures[0]){
      assert.deepEqual(tv(o.joint,31),new Set([1]));
      const bad=structuredClone(p);bad.root.steps[0].conclusions[1]={cell:31,val:1};
      assert(!P.verifyProof(bad).ok,'即使格31确实为雷，也不可作为区外落子发布');
    }
    for(const cs of [[],[q.clues[0]],[q.clues[1]]]){
      assert.equal(Core.wallOverlapFillStep({...q,clues:cs},q.facts,t),null);
      assert(!P.verifyProof({...p,clues:cs}).ok);
      for(const value of [0,1])assert.match(P.proveHint(input({...q,clues:cs},{cell:c,value})).error,/存在反例/);
    }
    assert.equal(Core.wallOverlapFillStep({...q,wall:false},q.facts,t),null);
    assert.equal(Core.inspectWallOverlapFill({...q,wall:false},q.facts,rule),null);
    for(const cell of [x.source,x.receiver,...o.S,...o.F])assert(!Core.wallOverlapFillStep(q,q.facts,{cell,value:x.value}));
  }
  console.log('PASS: '+fixtures.length+' 盘、八向、证据换序、两界与逐格验签，共 '+checked+' 个方向/目标组合。');
}
function negatives() {
  const change=(x,id,v)=>({...x,rows:(x.rows.join('').slice(0,id)+v+x.rows.join('').slice(id+1)).match(new RegExp('.{'+x.rows.length+'}','g'))});
  for(const [cell,ch] of [[26,'j'],[21,'.'],[21,'F']]){
    const x=change(fixtures[0],cell,ch),q=state(x),o=oracle(q,x.source,x.receiver);
    assert.equal(o.need-o.hi,o.O.length-1);assert(o.joint.length);
    for(const c of o.O){
      assert.deepEqual(tv(o.joint,c),new Set([0,1]));
      for(const value of [0,1]){
        const t={cell:c,value};assert.equal(Core.wallOverlapFillStep(q,q.facts,t),null);
        assert.match(P.proveHint(input(q,t)).error,/存在反例/);
      }
    }
  }
  // The receiving shape here really does force both cells, but its numeric
  // total minus the source bound only requires ONE. Reject this explanation.
  const lucky=change(fixtures[0],26,'3'),q=state(lucky),o=oracle(q,25,26);
  assert.equal(o.need-o.hi,1);for(const cell of o.O){
    assert.deepEqual(tv(o.joint,cell),new Set([1]));assert.equal(Core.wallOverlapFillStep(q,q.facts,{cell,value:1}),null);
  }
  // Keep total=3, but replace the separated 1+2 by a single 3-run.
  // All three shared sites can now be mines; neither outside site is forced.
  const twin=change(fixtures.find(x=>x.id==='三连不能全雷'),21,'3'),st=state(twin),ot=oracle(st,21,11);
  assert.equal(ot.hi,3);assert(ot.joint.length);
  for(const cell of ot.O)for(const value of [0,1]){
    assert.deepEqual(tv(ot.joint,cell),new Set([0,1]));
    assert.equal(Core.wallOverlapFillStep(st,st.facts,{cell,value}),null);
    assert.match(P.proveHint(input(st,{cell,value})).error,/存在反例/);
  }
  for(const x of [
    {rows:['a..','..c','...'],source:0,receiver:5,bound:1,value:1},
    {rows:['.a.','.2.','...'],source:1,receiver:4,bound:2,value:0},
  ]){
    const q=state(x),o=oracle(q,x.source,x.receiver),{value,bound}=x;
    assert.equal(value?o.hi:o.lo,bound);assert.equal(o.need-bound,value*o.O.length);
    assert(o.left.some(m=>o.count(m)===bound) && o.right.some(m=>o.count(m)===bound));
    assert.equal(o.joint.length,0);
    const rule={type,source:x.source,receiver:x.receiver,limit:value?'upper':'lower',bound};
    assert.equal(Core.inspectWallOverlapFill(q,q.facts,rule),null);
    for(const cell of o.O){
      const t={cell,value},step={kind:'derive',rule,conclusions:o.O.map(cell=>({cell,val:value}))};
      assert.equal(Core.wallOverlapFillStep(q,q.facts,t),null);
      assert(!P.verifyProof(certificate(q,t,step)).ok);
    }
  }
  console.log('PASS: 留一格余量时双向反例、形状虽定但不能用余量证明、上下两种逐格不相容反例。');
}
function synthetic() {
  let seed=16863;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor((seed/4294967296)*n);};
  const counts={upper:0,lower:0,miss:0,impossible:0};
  for(let i=0;i<3200;i++){
    const n=3+rand(6),a=rand(n*n),b=rand(n*n);if(a===b)continue;
    const rs=ring(n,a),rd=ring(n,b);if(!rs.some(c=>c>=0&&rd.includes(c)))continue;
    const board=Array(n*n).fill('.');board[a]=board[b]='?';
    for(const c of new Set([...rs,...rd].filter(c=>board[c]==='.'))){
      const j=rand(10);if(j<4)board[c]=j<2?'F':'?';
    }
    const pick=rr=>{const vs=[...new Set(locals(rr,board).map(w=>w.value))].filter(v=>v>0);return vs[rand(vs.length)];};
    const av=pick(rs),bv=pick(rd);if(!av||!bv)continue;
    board[a]=codes[values.indexOf(av)];board[b]=codes[values.indexOf(bv)];
    const x={rows:board.join('').match(new RegExp('.{'+n+'}','g')),source:a,receiver:b},q=state(x);
    for(const [src,dst] of [[a,b],[b,a]]){
      const o=oracle(q,src,dst);if(!o.S.length||!o.O.length)continue;
      if(!o.joint.length)counts.impossible++;
      for(const value of [0,1]){
        const eligible=o.joint.length && (value?o.hi<o.S.length&&o.need-o.hi===o.O.length:o.lo>0&&o.need===o.lo);
        for(const cell of o.O){
          const t={cell,value},step=Core.wallOverlapFillStep(q,q.facts,t);
          if(!step){if(eligible && tv(o.right,cell).size===2)counts.miss++;continue;}
          assert(eligible);assert.deepEqual([step.rule.source,step.rule.receiver],[src,dst]);
          assert.equal(step.rule.limit,value?'upper':'lower');sound(q,step,o);
          assert(P.verifyProof(certificate(q,t,step)).ok);counts[step.rule.limit]++;
        }
      }
    }
  }
  assert(counts.upper>0 && counts.lower>0 && counts.impossible>0);console.log('开发抽样（上下界记目标次数，不是实盘覆盖率）：',counts);
}
function shortBounds(){
  for(const x of fixtures.filter(x=>x.target!=null)){
    const q=state(x),o=oracle(q,x.source,x.receiver);
    assert.equal(x.value?o.hi:o.lo,x.bound);assert.equal(o.need-x.bound,x.value*o.O.length);
    assert.deepEqual(o.O,x.out);assert(o.joint.length);assert.equal(tv(o.right,x.target).size,2);
    if(x.value){
      // The two endpoints are each adjacent to the shared triple. Either
      // choice of a fourth mine would create a forbidden run of four.
      assert.deepEqual(o.S,[11,16,21]);assert.deepEqual(sorted(ring(5,15).filter(c=>q.facts[c]===-1)),[10,11,16,20,21]);
      for(const endpoint of [10,20])assert(!o.left.some(m=>[...o.S,endpoint].every(c=>m.has(c))));
    }else{
      // The known singleton flag at 15 forbids both nonshared alternatives.
      assert.deepEqual(o.S,[11,12,22]);assert(o.left.every(m=>m.has(15)&&!m.has(10)&&!m.has(20)));
    }
    for(const cell of x.out)assert.deepEqual(tv(o.joint,cell),new Set([x.value]));
    const t={cell:x.target,value:x.value},step=Core.wallOverlapFillStep(q,q.facts,t);
    assert(step,x.id);sound(q,step,o);
  }
  console.log('PASS: 两条独立发现的短界均能生成。');
}
const worker={HintProver:P},bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
vm.runInNewContext(bridge,worker);
function display(x,cell,workerBin) {
  const q=state(x),t={cell,value:x.value},inp=input(q,t),res=P.proveHint(inp,{alternatives:true});
  assert(res.ok,res.error);const choices=[res,...res.alternatives];
  const ix=choices.findIndex(({proof})=>proof.root.steps.length===1 && proof.root.steps[0].rule?.type===type);
  assert(ix>=0,'正式证法列表未提供整块落子：'+x.id);if(x===fixtures[0])assert.equal(ix,0);
  const {proof,method}=choices[ix];assert.deepEqual(proof.root.steps[0],Core.wallOverlapFillStep(q,q.facts,t));
  assert(proof.total==null);assert.deepEqual(P.proofComplexity(proof),{steps:2,branches:0});
  const json=JSON.stringify({...inp,cell}),side=JSON.parse(worker.makeSidebarProof(json));
  assert(!side.error,side.error);assert.equal(side.methods[ix].name,method);
  const {pages}=side.methods[ix], labels=new Map();assert.equal(pages.length,3);
  const prose=p=>p.text.map(r=>r.text).join('');
  const bodies=pages.slice(0,2).map(prose),dir=x.value?'至多':'至少';
  assert.match(bodies[0],new RegExp('结论 1：.*'+dir+'有 '+x.bound+' 颗雷'));
  assert.match(bodies[0],/线索①/);assert.doesNotMatch(bodies[0],/线索②|结论 2|区外剩下的/);
  assert.match(bodies[1],/结论 2：/);assert.match(bodies[1],/线索②/);assert.match(bodies[1],/结论 1/);
  assert.doesNotMatch(bodies.join(''),/全盘|反设|全局|枚举|种排法/);assert.equal(pages[2].title,'结论');
  for(let j=0;j<2;j++){
    const id=j?x.receiver:x.source,cs=pages[j].figure.cells;
    const withMark=m=>cs.flatMap((t,i)=>t.marks.includes(m)?[i]:[]);
    assert.deepEqual(withMark('use'),[id]);assert.equal(cs[id].clue,j?'②':'①');
    assert.deepEqual(withMark('wr-shared'),x.shared);assert.deepEqual(withMark('wr-blue'),j?x.out:[]);
    assert.deepEqual(withMark('new'),j?x.out:[]);assert.deepEqual(withMark('assumed'),[]);
    assert.deepEqual(withMark('target'),[cell]);
    for(const [i,tile] of cs.entries()){
      if(tile.badge){assert(ring(q.N,id).includes(i));
        if(labels.has(i))assert.equal(tile.badge,labels.get(i));labels.set(i,tile.badge);}
      if(q.facts[i]!==-1)continue;
      if(j&&x.out.includes(i))assert.equal(tile.text,x.value?'雷':'空');
      else {assert(!tile.marks.some(m=>m==='mine'||m==='safe'));assert(i===cell?['','!'].includes(tile.text):tile.text==='');}
    }
    for(const m of bodies[j].matchAll(/[A-Z]\d*/g))assert.equal(cs.filter(c=>c.badge===m[0]).length,1,'图中字母 '+m[0]);
  }
  if(x===fixtures[0]){
    assert.equal(labels.get(27),'A');assert.equal(labels.get(33),'E');
    assert.match(bodies[0],/相邻/);assert.match(bodies[0],/至多放\s*1/);
    const ids=new Map([...labels].map(([id,k])=>[k,id]));
    const pairs=[...bodies[0].matchAll(/〔([A-Z])、([A-Z])〕/g)].map(m=>sorted([ids.get(m[1]),ids.get(m[2])]).join(','));
    assert.deepEqual(new Set(pairs),new Set(['19,20','31,32']));assert.match(bodies[1],/4 − 2 = 2/);
    assert.match(bodies[1],/A、E/);
  }
  if(x.id==='三连不能全雷'){
    assert.equal(total(q.clues[0].value),3);assert.match(bodies[0],/连续|相连|相邻/);
    assert.match(bodies[0],/最长.*2|超过.*2|不能三连/);
  }
  if(x.flags.length)assert(bodies[1].includes(total(q.clues[1].value)+' − '+x.flags.length+' = '+
    (total(q.clues[1].value)-x.flags.length)));
  if(workerBin){
    const native=JSON.parse(require('node:child_process').execFileSync(workerBin,[],{input:json,encoding:'utf8'}));
    assert(!native.error,native.error);assert.equal(native.methods[ix].name,method);assert.deepEqual(native.methods[ix].pages,pages);
  }
  return {ix,pages,method,inp};
}
async function web(dir) {
  // Only mock the review list, never the producer, selector or renderer.
  const {chromium}=require('playwright'),origin='http://127.0.0.1:8769';
  const browser=await chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1000,height:900},deviceScaleFactor:1.4});
    const samples=fixtures.map(x=>({source:'proof',variant:'W',level:x.id,grid:x.rows,clues:[x.source,x.receiver],target:x.target??x.out[0]}));
    await page.route(origin+'/**',r=>{const f=new URL(r.request().url()).pathname;
      return r.fulfill({path:path.join(__dirname,f==='/'?'index.html':f)});});
    await page.route('http://127.0.0.1:8765/**',r=>r.fulfill({headers:{'Access-Control-Allow-Origin':origin},
      ...(r.request().url().endsWith('/replay/review-problems')?{json:samples}:{status:404})}));
    await page.goto(origin+'/#review');
    const box=page.locator('#reviewProofBox');
    for(const [i,x] of fixtures.entries()){
      const {ix,pages}=display(x,x.target??x.out[0]);await page.getByRole('button',{name:x.id}).click({timeout:5000});
      await page.locator('#reviewProofButton').click();
      await box.getByRole('combobox',{name:'证法'}).selectOption(String(ix),{timeout:5000});
      const cards=box.locator('.proof-content .pstep').filter({has:page.locator('.pstep-title')});
      assert.equal(await cards.count(),2);
      for(let j=0;j<2;j++){
        const card=cards.nth(j),tiles=await card.locator('.pfig .pc').evaluateAll(cs=>cs.map(c=>({
          text:[...c.childNodes].filter(v=>v.nodeType===3).map(v=>v.textContent).join(''),
          badge:c.querySelector('.pbadge:not(.c)')?.textContent??'',
          marks:[...c.classList].filter(m=>['use','new','wr-shared','wr-blue','assumed'].includes(m)).sort(),
        })));
        assert.deepEqual(tiles,pages[j].figure.cells.map(c=>({text:c.text,badge:c.badge,
          marks:c.marks.filter(m=>['use','new','wr-shared','wr-blue','assumed'].includes(m)).sort()})));
        if(dir)await card.screenshot({path:path.join(dir,'overlap-'+i+'-'+(j+1)+'.png')});
      }
    }
    console.log('PASS: Chrome 正式复习页的 '+samples.length+' 份两卡证明，棋盘与侧栏逐格一致。');
  }finally{await browser.close();}
}
async function main(){
  positives();negatives();synthetic();
  shortBounds();
  const args=process.argv.slice(2),idx=args.indexOf('--worker'),bin=idx<0?null:fs.realpathSync(args[idx+1]);
  for(const x of fixtures)for(const c of x===fixtures[0]?x.out:[x.target??x.out[0]])display(x,c,bin);
  console.log('PASS: 正式证书及侧栏两卡/结语、A/E、条纹与落子、无全盘雷数'+(bin?'，实 worker 逐页一致':'')+'。');
  const p=args.indexOf('--figures');if(p>=0||args.includes('--web'))await web(p<0?null:fs.realpathSync(args[p+1]));
}
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
module.exports={fixtures,oracle,state,input,locals,ring,values,codes,sound,display};
