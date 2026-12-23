'use strict';
// Run with node; --web exercises the actual review UI, --figures DIR also
// captures its cards, and --worker PATH compares a real native worker's pages.
const assert=require('node:assert/strict');
// This independent oracle reads cyclic runs from 256 bit words (east first,
// anticlockwise). Neither direction finding nor the two-ring join uses Core.
const {ring,domain,values,codes}=require('./test_wall_flag_case_generality');
const sorted=cs=>[...cs].sort((a,b)=>a-b), key=cs=>sorted(cs).join(',');
const shot={id:'截图',rows:['..21?.','.F.2..','...3..','ac.f..','?F.F..','2F....'],source:19,receiver:15,target:8};
const single={...shot,id:'截图单格',rows:[...shot.rows.slice(0,4),'?F?F..',shot.rows[5]]};
const multi={id:'两窗均可行',rows:['......','......','..F...','.l.?..','...3..','......'],source:19,receiver:27,target:32};
const quota={id:'长五段与旗',rows:['....','F...','.5.?','...2'],source:15,receiver:9,target:5};
const closed={id:'封闭段扣除',rows:['.....','...F.','?Fe..','.b.?.','.....'],source:12,receiver:16,target:22};
const proper={id:'非饱和下界二',rows:['.....','....F','..53.','.....','.....'],source:12,receiver:13,target:7};
const edge={id:'边界长二',rows:['?..','.2.','1..'],source:6,receiver:4,target:8};
const four={id:'边界长四',rows:['1..','?4.','..F'],source:0,receiver:4,target:2};
const repeated={id:'两段等长',rows:['.....','.FF??','.?f.1','....?','.....'],source:14,receiver:12,target:18};
const twoClosed={id:'扣两段单雷',rows:['.....','.F?F.','.?k?.','....?','...?1'],source:24,receiver:12,target:18};
const opened={...shot,id:'放开9后G不定',rows:[shot.rows[0],'.F....',...shot.rows.slice(2)]};
const higher={id:'三格中至少两雷',rows:['....F','F7.5.','.....','.....','.....'],source:6,receiver:8,target:2};
const fixtures=[shot,single,edge,quota,multi,closed,proper,four,repeated,twoClosed,opened,higher],type='wall-run-transfer';
const Core=require('./proof_core'), P=require('./prover');
function ctx(x,reverse=false){
  const {rows,source,receiver,target}=x,N=rows.length,board=rows.join('');
  const clues=[source,receiver].map(cell=>({cell,value:values[codes.indexOf(board[cell])]}));
  return {N,rows,wall:true,facts:[...board].map(c=>c==='F'?1:c==='.'?-1:0),clues:reverse?clues.reverse():clues,target:{cell:target,value:1}};
}
function oracle(q,src,dst){
  const board=q.rows.join(''),rs=ring(q.N,src),rd=ring(q.N,dst);
  const at=c=>board[c]==='.'?-1:board[c]==='F'?1:0;
  const local=id=>domain(q.rows,id).filter(m=>m.value===q.clues.find(c=>c.cell===id).value);
  const left=local(src),right=local(dst);
  const shared=sorted(rs.filter(c=>c>=0&&rd.includes(c))),free=shared.filter(c=>at(c)===-1);
  // Closed segments are visible maximal flag runs bounded by two safe slots.
  // Subtract occurrences, not unique lengths: 1+1+2 can lose one or both 1s.
  const closed=[];
  for(let k=0;k<8;k++)if(at(rd[k])===1 && at(rd[(k+7)%8])===0){
    const span=[];let j=k;
    while(span.length<8 && at(rd[j%8])===1)span.push(rd[j++%8]);
    if(at(rd[j%8])===0)closed.push(span);
  }
  const project=m=>shared.map(c=>+m.mines.has(c)).join('');
  const lk=new Set(left.map(project)), joint=right.filter(m=>lk.has(project(m)));
  const multi=String(q.clues.find(c=>c.cell===dst).value).length>1;
  const remaining=m=>multi?m.segments.filter(s=>!closed.some(g=>key(s)===key(g))):m.segments;
  const shape=right.length>0 && right.every(m=>remaining(m).length===1);
  const windows=shape?right.map(m=>remaining(m)[0]):[];
  const common=ws=>ws.length?sorted(ws[0].filter(c=>at(c)===-1 && ws.every(w=>w.includes(c)))):[];
  return {rs,rd,free,shared,closed,shape,left,right,joint,windows,common,remaining,at};
}
const hits=(cs,w)=>cs.filter(c=>w.includes(c)).length;
function bounds(o){
  const out=[];
  if(!o.joint.length||!o.shape)return out;
  for(let mask=1;mask<2**o.free.length;mask++){
    const cells=o.free.filter((_,i)=>mask&(1<<i));
    const lo=Math.min(...o.left.map(m=>cells.filter(c=>m.mines.has(c)).length));
    for(let bound=1;bound<=lo;bound++){
      const kept=o.windows.filter(w=>hits(cells,w)>=bound), forced=o.common(kept);
      if(!kept.length || kept.length===o.windows.length)continue;
      out.push({cells,bound,kept,forced,added:forced.filter(c=>!o.common(o.windows).includes(c))});
    }
  }
  return out;
}
function screenshotTruth(){
  const o=oracle(ctx(shot),19,15);
  assert.deepEqual(new Set(o.windows.map(key)),new Set(['8,14,20','10,16,22']));
  assert(o.left.some(m=>key(m.mines)==='12,20,25,26' && m.segments.some(s=>key(s)==='12')));
  assert(o.left.some(m=>!m.mines.has(14)) && o.left.some(m=>!m.mines.has(20)));
  assert(o.left.every(m=>m.mines.has(14)||m.mines.has(20)));
  assert(o.joint.length && o.joint.every(m=>m.mines.has(8)));
  const s=oracle(ctx(single),19,15);
  assert(s.left.length && s.left.every(m=>m.mines.has(14)));
  console.log('PASS: 截图单环反例 {12,20,25,26}、E/G 至少一雷、两条三连窗口及改 26 后 E 真强制。');
}
const deductions=cs=>sorted(cs).map(cell=>({cell,val:1}));
const certificate=(q,step)=>({...q,version:1,mode:'direct',root:{direct:true,steps:[step]}});
const input=q=>({N:q.N,rows:q.rows,wall:true,target:q.target,evidence:q.clues.map(c=>({...c,kind:'clue'}))});
function checked(q,step,o=oracle(q,step.rule.source,step.rule.receiver)){
  const {source,receiver,cells,bound}=step.rule;
  assert.deepEqual(step.rule,{type,source,receiver,cells,bound});assert.notEqual(source,receiver);
  assert.deepEqual(cells,sorted(new Set(cells)));assert(cells.length&&cells.every(c=>o.free.includes(c)));
  assert(Number.isInteger(bound)&&bound>=1&&bound<=cells.length);
  assert(o.left.length&&o.joint.length&&o.shape);
  for(const m of o.left)assert(cells.filter(c=>m.mines.has(c)).length>=bound);
  const expected=o.windows.filter(s=>hits(cells,s)>=bound),end=o.common(expected);
  assert(expected.length>0 && expected.length<o.windows.length);assert(end.length);
  assert(end.some(c=>!o.common(o.windows).includes(c)));
  assert.deepEqual(step.conclusions,deductions(end));assert(end.includes(q.target.cell));
  const w=Core.inspectWallRunTransfer(q,q.facts,step.rule);assert(w);
  assert.deepEqual(w.fact,{kind:'count',cells,lo:bound,hi:cells.length});assert.deepEqual(w.conclusions,step.conclusions);
  // Keep multiplicity when comparing; do not compress two repeated-length
  // segments to one. Ordering of slots/starts in the two oracles is different.
  const spanKeys=ws=>ws.map(key).sort();
  assert.deepEqual(spanKeys(w.completed),spanKeys(o.closed));
  assert.deepEqual(spanKeys(w.windows),spanKeys(o.windows));
  assert.deepEqual(spanKeys(w.eligible),spanKeys(expected));assert.equal(w.length,expected[0].length);
  for(const span of [...w.windows,...w.completed]){
    const i=o.rd.indexOf(span[0]);
    assert(i>=0&&span.every(c=>c>=0));
    assert([1,-1].some(d=>span.every((c,j)=>c===o.rd[(i+8+d*j)%8])),'不连续的雷段');
  }
  for(const m of o.joint)assert(end.every(c=>m.mines.has(c)));
  const p=certificate(q,step);assert(P.verifyProof(structuredClone(p)).ok);assert.deepEqual(P.proofComplexity(p),{steps:2,branches:0});
  return w;
}
function transform(x,s){
  const n=x.rows.length,grid=[];
  const at=c=>{let r=c/n|0,k=c%n;if(s&4)k=n-1-k;for(let i=0;i<(s&3);i++)[r,k]=[k,n-1-r];return n*r+k;};
  [...x.rows.join('')].forEach((v,c)=>grid[at(c)]=v);
  return {x:{...x,rows:grid.join('').match(new RegExp('.{'+n+'}','g')),source:at(x.source),receiver:at(x.receiver),target:at(x.target)},at};
}
function positive(){
  let tested=0;
  for(const x of fixtures)for(let s=0;s<8;s++)for(const reverse of [false,true]){
    const {x:y,at}=transform(x,s),q=ctx(y,reverse),save=JSON.stringify(q);
    const step=Core.wallRunTransferStep(q,q.facts,q.target);assert(step,JSON.stringify(y));
    const w=checked(q,step);
    assert.deepEqual([step.rule.source,step.rule.receiver],[y.source,y.receiver]);
    if(x===shot||x===single){
      assert.deepEqual(step.rule.cells,sorted((x===shot?[14,20]:[14]).map(at)));
      assert.equal(step.rule.bound,1);assert.deepEqual(step.conclusions,deductions([8,14,20].map(at)));
    }else if(x===multi){
      assert.equal(w.eligible.length,2);assert.deepEqual(step.conclusions,deductions([26,32].map(at)));
    }else if(x===quota){
      assert.equal(w.fact.lo,2);assert.equal(w.length,5);assert.deepEqual(step.conclusions,deductions([5,6,10,14].map(at)));
    }else if(x===closed){
      assert.deepEqual(w.completed,[[at(11)]]);assert.deepEqual(step.conclusions,deductions([17,22].map(at)));
    }else if(x===repeated || x===twoClosed){
      assert.equal(w.length,2);assert.equal(w.completed.length,x===repeated?1:2);
      assert.deepEqual(step.conclusions,deductions((x===repeated?[18]:[17,18]).map(at)));
    }else if(x===opened || x===higher){
      assert.equal(w.eligible.length,2);assert.deepEqual(step.conclusions,deductions((x===opened?[8,14]:[2,3,7]).map(at)));
      if(x===higher){assert.equal(w.fact.lo,2);assert.equal(w.fact.cells.length,3);}
    }
    assert.equal(JSON.stringify(q),save);tested++;
    assert.equal(Core.wallRunTransferStep(q,q.facts,{cell:y.target,value:0}),null);
  }
  // Directly check valid alternatives. Search need not choose the maximal
  // group or the largest bound; neither is part of the certificate contract.
  const named=(x,cells,bound,end)=>{
    const q=ctx(x),o=oracle(q,x.source,x.receiver),step={kind:'derive',rule:{type,source:x.source,receiver:x.receiver,cells,bound},conclusions:deductions(end)};
    return [checked(q,step,o),q,step,o];
  };
  const [w,,,o]=named(proper,[7,8,17,18],2,[7,8]);
  assert(o.free.every(c=>o.left.some(m=>!m.mines.has(c))));
  assert(!o.common(o.windows.filter(s=>hits(o.free,s)>=1)).includes(7));assert.equal(w.eligible.length,1);
  named(proper,[7,17],1,[7,8]); // the other two physical shared cells are not premises
  const [, , ,h]=named(higher,[2,7,12],2,[2,3,7]);
  assert(h.free.every(c=>h.left.some(m=>!m.mines.has(c))));
  assert(!h.common(h.windows.filter(s=>hits([2,7,12],s)>=1)).includes(2));
  const open=oracle(ctx(opened),19,15);assert.deepEqual(new Set(open.joint.map(m=>+m.mines.has(20))),new Set([0,1]));
  const [,q,st,weak]=named(quota,[10],1,[5,6,10]);
  assert(weak.joint.every(m=>m.mines.has(14)));st.conclusions.push({cell:14,val:1});
  assert(!P.verifyProof(certificate(q,st)).ok,'更强双环真值不得当作较弱前提下的窗口交集');
  const qr=ctx(repeated),or=oracle(qr,14,12),r=Core.wallRunTransferStep(qr,qr.facts,qr.target);
  assert(or.joint.every(m=>m.mines.has(17)) && !r.conclusions.some(g=>g.cell===17));
  r.conclusions.push({cell:17,val:1});assert(!P.verifyProof(certificate(qr,r)).ok);
  console.log('PASS: '+tested+' 个盘面变换/证据次序；非饱和 2/4、真子集、合格窗交集、已封闭段。');
}
const changed=(x,c,ch)=>({...x,rows:(x.rows.join('').slice(0,c)+ch+x.rows.join('').slice(c+1)).match(new RegExp('.{'+x.rows.length+'}','g'))});
function negative(){
  for(const x of fixtures){
    const q=ctx(x),s=Core.wallRunTransferStep(q,q.facts,q.target),p=certificate(q,s);
    assert.equal(Core.wallRunTransferStep({...q,wall:false},q.facts,q.target),null);
    for(const cs of [[],[q.clues[0]],[q.clues[1]]]){
      const dup={...q,clues:cs};assert.equal(Core.wallRunTransferStep(dup,q.facts,q.target),null);
      assert.equal(Core.inspectWallRunTransfer(dup,q.facts,s.rule),null);assert(!P.verifyProof({...p,clues:cs}).ok);
    }
  }
  // Neither screenshot clue alone settles A, even though their digits remain
  // on the board. The source-only counterexample is part of screenshotTruth.
  for(const x of [shot,single,multi,closed,proper]){
    const q=ctx(x);for(const cs of [[],[q.clues[0]],[q.clues[1]]])for(const value of [0,1])
      assert.match(P.proveHint({...input({...q,clues:cs}),target:{cell:x.target,value}}).error,/存在反例/);
  }
  const q=ctx(shot),step=Core.wallRunTransferStep(q,q.facts,q.target),base=certificate(q,step);
  for(const edit of [r=>r.bound=0,r=>r.bound=2,r=>r.bound=1.5,r=>r.cells=[],r=>r.cells=[14,14],r=>r.cells=[14],
    r=>r.cells=[12,14],r=>r.cells=[14,25],r=>r.cells=[14,26],r=>r.source=r.receiver,r=>r.source=13,r=>[r.source,r.receiver]=[r.receiver,r.source]]){
    const bad=structuredClone(base);edit(bad.root.steps[0].rule);assert.equal(Core.inspectWallRunTransfer(q,q.facts,bad.root.steps[0].rule),null);
    assert(!P.verifyProof(bad).ok);
  }
  // 13 really is a mine and 10 really is safe after joining the rings.
  // Neither conclusion belongs to the common unplaced segment.
  for(const edit of [cs=>cs.splice(1,1),cs=>cs.push({cell:13,val:1}),cs=>cs.push({cell:10,val:0}),
    cs=>cs[0].val=0,cs=>cs[1]=cs[2],cs=>cs[1]={cell:13,val:1}]){
    const bad=structuredClone(base);edit(bad.root.steps[0].conclusions);assert(!P.verifyProof(bad).ok);
  }
  for(const [x,what] of [[changed(shot,21,'.'),'slack'],[changed(shot,19,'b'),'no-bound'],[changed(shot,19,'3'),'disagree'],[changed(closed,10,'.'),'unsealed']]){
    const q=ctx(x),o=oracle(q,x.source,x.receiver),t=q.target;
    assert.equal(Core.wallRunTransferStep(q,q.facts,t),null);
    if(what==='disagree'){
      assert(o.left.length && o.right.length && !o.joint.length);
      assert(o.left.every(m=>m.mines.has(14)||m.mines.has(20)));
      assert(o.windows.some(w=>hits([14,20],w)>0));assert.equal(Core.inspectWallRunTransfer(q,q.facts,step.rule),null);
      assert(!P.verifyProof({...base,rows:q.rows,facts:q.facts,clues:q.clues}).ok);
    }else{
      assert.deepEqual(new Set(o.joint.map(m=>+m.mines.has(t.cell))),new Set([0,1]));
      if(what==='slack')assert(o.left.every(m=>m.mines.has(14)||m.mines.has(20)));
      if(what==='no-bound')assert(o.left.some(m=>!m.mines.has(14)&&!m.mines.has(20)));
      if(what==='unsealed')assert(!o.shape && !o.closed.length);
      for(const value of [0,1])assert.match(P.proveHint({...input(q),target:{cell:t.cell,value}}).error,/存在反例/);
    }
  }
  const clash={rows:['a.2','...','...'],source:0,receiver:2,target:1},cq=ctx(clash),co=oracle(cq,0,2);
  assert(co.left.every(m=>m.mines.has(1)) && co.right.some(m=>m.mines.has(1)));
  assert(co.left.some(a=>co.right.some(b=>hits(co.free,[...a.mines])===hits(co.free,[...b.mines]))));
  assert.equal(co.joint.length,0);
  assert.equal(Core.inspectWallRunTransfer(cq,cq.facts,{type,source:0,receiver:2,cells:[1],bound:1}),null);
  assert.equal(Core.wallRunTransferStep(cq,cq.facts,cq.target),null);
  console.log('PASS: 余量、同数不同位置、不密封、单环不够、伪造下界及夹带真实额外落子。');
}
function sample(){
  let seed=715327,legacy=0,extended=0,unforced=0,disagree=0;
  const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(n*seed/4294967296)};
  for(let i=0;i<5500;i++){
    const n=3+rand(5),src=rand(n*n),dst=rand(n*n),rs=ring(n,src),rd=ring(n,dst);
    if(src===dst||!rs.some(c=>c>=0&&rd.includes(c)))continue;
    const board=Array(n*n).fill('.');board[src]=board[dst]='?';
    for(const c of new Set([...rs,...rd].filter(c=>board[c]==='.'))){const j=rand(12);if(j<4)board[c]=j<2?'F':'?';}
    const rows=()=>board.join('').match(new RegExp('.{'+n+'}','g'));
    const pick=id=>{const vs=[...new Set(domain(rows(),id).map(m=>m.value))].filter(v=>v>0);return vs[rand(vs.length)]};
    const a=pick(src),b=pick(dst);if(!a||!b)continue;board[src]=codes[values.indexOf(a)];board[dst]=codes[values.indexOf(b)];
    const q=ctx({rows:rows(),source:src,receiver:dst}),o=oracle(q,src,dst);
    if(!o.joint.length)disagree++;
    for(const cell of rd.filter(c=>board[c]==='.')){
      q.target={cell,value:1};const step=Core.wallRunTransferStep(q,q.facts,q.target);
      if(!o.joint.length || o.joint.some(m=>!m.mines.has(cell))) {assert(!step);unforced++;}
      if(!step)continue;
      const local=step.rule.source===src?o:oracle(q,dst,src);
      if(Object.hasOwn(step.rule,'bound')){checked(q,step,local);legacy++;continue;}
      // The old generator returned only grouped mine intersections. For a
      // new certificate grant the receiver the signed interval, not the join.
      const {cells,lo,hi,goal}=step.rule,count=m=>cells.filter(c=>m.mines.has(c)).length;
      assert(local.left.every(m=>lo<=count(m)&&count(m)<=hi));
      const allowed=local.right.filter(m=>lo<=count(m)&&count(m)<=hi);
      assert(allowed.length && allowed.every(m=>m.mines.has(cell)));
      assert.deepEqual(goal,q.target);assert.deepEqual(step.conclusions,deductions([cell]));
      assert(P.verifyProof(certificate(q,step)).ok);extended++;
    }
  }
  assert(legacy&&extended&&disagree&&unforced);
  console.log('PASS: 固定种子自构盘，验旧式 '+legacy+'、广义 '+extended+' 个证书；'+unforced+' 个非必雷或不相容目标无推断，含 '+disagree+' 组不相容环。');
}
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm'),sidebar={HintProver:P};
vm.runInNewContext(fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8'),sidebar);
function comparePages(x,workerBin) {
  const q=ctx(x),req=input(q),r=P.proveHint(req,{alternatives:true});assert(r.ok,r.error);
  const choices=[r,...r.alternatives],ix=choices.findIndex(({proof})=>proof.root.steps.length===1 && proof.root.steps[0].rule?.type===type);
  assert(ix>=0,'公开证法没有生成 '+x.id);if(x===shot||x===single)assert.equal(ix,0);
  const {proof,method}=choices[ix],step=proof.root.steps[0],w=checked(q,step);
  const json=JSON.stringify({...req,cell:x.target}),result=JSON.parse(sidebar.makeSidebarProof(json));
  assert(!result.error,result.error);assert.equal(result.methods[ix].name,method);
  const {pages}=result.methods[ix];assert.equal(pages.length,3);assert.equal(pages[2].title,'结论');
  const end=step.conclusions.map(c=>c.cell),{cells,bound}=step.rule,first=bound===cells.length?cells:[];
  const content=p=>p.text.map(t=>t.text).join(''),bodies=pages.slice(0,2).map(content);
  const labels=new Map(), inScope=(cs,tag)=>cs.flatMap((tile,i)=>tile.marks.includes(tag)?[i]:[]);
  for(let j=0;j<2;j++){
    const cs=pages[j].figure.cells,use=j?x.receiver:x.source,all=j?end:first,newCells=j?end.filter(c=>!first.includes(c)):first;
    assert.deepEqual(inScope(cs,'use'),[use]);assert.equal(cs[use].clue,j?'②':'①');
    assert.deepEqual(inScope(cs,'new'),newCells);assert.deepEqual(inScope(cs,'assumed'),[]);
    assert.deepEqual(inScope(cs,'wr-shared'),j?cells.filter(c=>!end.includes(c)):cells);
    assert.deepEqual(inScope(cs,'wr-blue'),j?end:[]);
    for(const [i,tile] of cs.entries()){
      if(tile.badge){assert(ring(q.N,use).includes(i));if(labels.has(i))assert.equal(tile.badge,labels.get(i));labels.set(i,tile.badge);}
      if(q.facts[i]!==-1)continue;
      if(all.includes(i))assert.equal(tile.text,'雷');
      else {assert(!tile.marks.includes('safe')&&!tile.marks.includes('mine'));assert(tile.text===''||i===x.target&&tile.text==='!');}
    }
    for(const m of bodies[j].matchAll(/[A-Z]\d*/g))assert.equal(cs.filter(tile=>tile.badge===m[0]).length,1);
    assert(bodies[j].startsWith('结论 '+(j+1)+'：'));assert(!/全盘|全局/.test(bodies[j]));
  }
  assert(!bodies[0].includes('线索②'));assert(bodies[1].includes('结论 1'));
  if(x===shot||x===single){
    for(const [id,letter] of [[8,'A'],[14,'E'],[20,'G']])assert.equal(labels.get(id),letter);
    const title=bodies[0].split('\n')[0];
    if(x===shot){assert(title.includes('E')&&title.includes('G') && /至少|至少一|≥/.test(title));}
    else assert(title.includes('E')&&!title.includes('G'));
    for(const label of ['A','E','G'])assert(bodies[1].split('\n')[0].includes(label));
  }
  if(w.completed.length)assert(/两端|封闭|已成段|完整/.test(bodies[1]));
  if(workerBin){
    const native=JSON.parse(require('node:child_process').execFileSync(workerBin,[],{input:json,encoding:'utf8'}));
    assert(!native.error,native.error);assert.deepEqual(native.methods.find(m=>m.name===method)?.pages,pages);
  }
  return {ix,pages};
}
const readable=[shot,single,edge,quota,multi,closed,proper,four,opened,higher];
async function web(dir){
  const browser=await require('playwright').chromium.launch({headless:true,executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  try{
    const page=await browser.newPage({viewport:{width:1000,height:900},deviceScaleFactor:1.3}),origin='http://127.0.0.1:8769';
    const fixtures=readable.map((x,i)=>({source:'proof',variant:'W',level:'转交审查 #'+i,grid:x.rows,clues:[x.source,x.receiver],target:x.target}));
    await page.route(origin+'/**',r=>{const f=new URL(r.request().url()).pathname;return r.fulfill({path:path.join(__dirname,f==='/'?'index.html':f)});});
    await page.route('http://127.0.0.1:8765/**',r=>r.fulfill({headers:{'Access-Control-Allow-Origin':origin},
      ...(r.request().url().endsWith('/replay/review-problems')?{json:fixtures}:{status:404})}));
    await page.goto(origin+'/#review');const box=page.locator('#reviewProofBox');
    for(const [i,x] of readable.entries()){
      const {ix,pages}=comparePages(x);
      await page.getByRole('button',{name:fixtures[i].level}).click({timeout:5000});await page.locator('#reviewProofButton').click();
      await box.getByRole('combobox',{name:'证法'}).selectOption(String(ix),{timeout:5000});
      const cards=box.locator('.proof-content .pstep').filter({has:page.locator('.pstep-title')});assert.equal(await cards.count(),2);
      for(let j=0;j<2;j++){
        const card=cards.nth(j),state=await card.locator('.pfig .pc').evaluateAll(ns=>ns.map(n=>({
          text:[...n.childNodes].filter(v=>v.nodeType===3).map(v=>v.textContent).join(''),
          badge:n.querySelector('.pbadge:not(.c)')?.textContent??'',
          marks:[...n.classList].filter(m=>['new','use','wr-blue','wr-shared','assumed'].includes(m)).sort()})));
        assert.deepEqual(state,pages[j].figure.cells.map(t=>({text:t.text,badge:t.badge,
          marks:t.marks.filter(m=>['new','use','wr-blue','wr-shared','assumed'].includes(m)).sort()})));
        if(dir)await card.screenshot({path:path.join(dir,'transfer-'+i+'-'+(j+1)+'.png')});
      }
    }
    console.log('PASS: 正式网页逐格比对 '+readable.length+' 份两卡图文。');
  }finally{await browser.close();}
}
async function main(){
  screenshotTruth();positive();negative();sample();
  const args=process.argv.slice(2),w=args.indexOf('--worker'),bin=w<0?null:fs.realpathSync(args[w+1]);
  for(const x of readable)comparePages(x,bin);
  console.log('PASS: 侧栏 '+readable.length+' 盘、截图 A/E/G、首卡不提前定雷及单格真饱和立即显示'+(bin?'，真实 worker 逐页一致':'')+'。');
  const f=args.indexOf('--figures');if(f>=0||args.includes('--web'))await web(f>=0?fs.realpathSync(args[f+1]):null);
}
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
module.exports={ctx,oracle,bounds,shot,single,key,fixtures,input,comparePages};
