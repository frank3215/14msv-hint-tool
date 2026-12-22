'use strict';
const assert = require('node:assert/strict');
const offsets = [[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1],[1,0],[1,1]];
const values = [0,1,2,3,4,5,6,7,8,11,12,13,14,15,22,23,24,33,111,112,113,122,1111];
const codes = '012345678abcdefghijklmn';
const shot = {rows:['......','...b..','...bFF','...jk?','.jkF5F','?F?FFF'],src:15,dst:9,flag:16,target:4,val:0};
// Physical board first. No production geometry, run signatures, solver or
// proof data are used to decide which branch owns a layout or what it implies.
function ring(n,c) {
  return offsets.map(([y,x])=>{
    const r=Math.floor(c/n)+y,k=c%n+x;
    return r>=0&&k>=0&&r<n&&k<n ? r*n+k : -1;
  });
}
function domain(rows,id) {
  const board=rows.join(''), rr=ring(rows.length,id), local=[];
  for(let mask=0; mask<256; mask++) {
    const bits=mask.toString(2).padStart(8,'0');
    if(rr.some((c,i)=>board[c]!=='.' && (bits[i]==='1')!==(board[c]==='F'))) continue;
    const j=bits.indexOf('0'), cut=j<0?0:j;
    const rotated=bits.slice(cut)+bits.slice(0,cut), segments=[...rotated.matchAll(/1+/g)].map(m=>
      Array.from(m[0],(_,k)=>rr[(m.index+cut+k)%8]));
    const value=Number(segments.map(s=>s.length).sort().join(''));
    const mines=new Set(segments.flat());
    local.push({value,mines,segments});
  }
  return local;
}
const agrees=(a,b,cs)=>cs.every(c=>a.mines.has(c)===b.mines.has(c));
const both=(ms,c)=>new Set(ms.map(m=>+m.mines.has(c))).size===2;
function oracle(x) {
  const {rows,src,dst,flag}=x,board=rows.join(''),n=rows.length,rs=ring(n,src),rd=ring(n,dst);
  const shared=rs.filter(c=>c>=0&&rd.includes(c)), groups=new Map();
  const source=domain(rows,src).filter(l=>l.value===values[codes.indexOf(board[src])]);
  const focus=domain(rows,dst).filter(l=>l.value===values[codes.indexOf(board[dst])]);
  assert.equal(board[flag],'F'); assert(rs.includes(flag));
  for(const a of source) {
    const length=a.segments.find(s=>s.includes(flag)).length;
    if(!groups.has(length)) groups.set(length,{local:[],joint:[]});
    groups.get(length).local.push(a);
    for(const b of focus) if(agrees(a,b,shared)) groups.get(length).joint.push({a,b});
  }
  return {rs,rd,source,focus,groups,shared};
}
function fixed(ms,c,v){return ms.length>0 && ms.every(m=>+m.mines.has(c)===v);}
function targetTruth(x,o) {
  const pairs=[...o.groups.values()].flatMap(g=>g.joint), ringAt=o.rd.includes(x.target)?'b':'a';
  return [...new Set(pairs.map(pair=>+pair[ringAt].mines.has(x.target)))].sort();
}
function original() {
  const o=oracle(shot),{local:one}=o.groups.get(1),{local:two}=o.groups.get(2);
  assert.deepEqual([...o.groups.keys()].sort(),[1,2]);
  assert(fixed(two,10,1)); assert(fixed(one,10,0)); assert(fixed(one,14,1));
  assert.deepEqual(targetTruth(shot,o),[0]); assert(both(o.focus,4)); assert(!o.rs.includes(4));
  for(const m of one) assert(m.segments.find(s=>s.length===2).includes(14));
  const low=o.focus.filter(m=>!m.mines.has(10)&&m.mines.has(14));
  assert(low.length && low.every(m=>m.segments.find(s=>s.includes(16)).length===1 &&
    m.segments.find(s=>s.length===2).includes(14) && !m.mines.has(4)));
  assert(fixed(o.focus.filter(m=>m.mines.has(10)),4,0));
  const cd=o.focus.filter(m=>m.mines.has(16)&&m.mines.has(14));
  assert(fixed(cd,4,0) && both(cd,10));
  assert(cd.some(m=>m.segments.some(s=>s.includes(10)&&s.includes(16)))); // C and D alone do not isolate C
  console.log('原图：单环排布数',o.source.length,o.focus.length,'；按下环旗16段长分别计[段长,本环,双环]',[...o.groups].map(([k,g])=>[k,g.local.length,g.joint.length]));
}
function generated(visit,trials=7000,seed=405123) {
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(n*seed/4294967296);};
  for(let i=0;i<trials;i++){
    const n=4+rand(3),src=rand(n*n),dst=rand(n*n),rs=ring(n,src),rd=ring(n,dst);
    if(src===dst || !rs.some(c=>c>=0&&rd.includes(c)))continue;
    const board=Array(n*n).fill('.');board[src]=board[dst]='?';
    for(const c of new Set([...rs,...rd].filter(c=>board[c]==='.'))){
      const v=rand(10);if(v<3)board[c]=v===0?'F':'?';
    }
    const flags=rs.filter(c=>board[c]==='F');if(!flags.length)continue;
    const rows=()=>Array.from({length:n},(_,j)=>board.slice(j*n,j*n+n).join(''));
    const as=[...new Set(domain(rows(),src).map(m=>m.value))].filter(v=>v>10 && new Set(String(v)).size>1);
    const bs=[...new Set(domain(rows(),dst).map(m=>m.value))].filter(v=>v>0);
    if(!as.length||!bs.length)continue;
    board[src]=codes[values.indexOf(as[rand(as.length)])];board[dst]=codes[values.indexOf(bs[rand(bs.length)])];
    const flag=flags[rand(flags.length)],x={src,dst,flag,rows:rows()},o=oracle(x);
    for(const target of rd.filter(c=>board[c]==='.' && !rs.includes(c) && both(o.focus,c))){
      const t=targetTruth({...x,target},o);
      visit({...x,target,val:t.length===1?t[0]:null},o);
    }
  }
}
function input(x){
  const board=x.rows.join('');
  return {N:x.rows.length,rows:x.rows,wall:true,target:{cell:x.target,value:x.val},
    evidence:[x.src,x.dst].map(cell=>({cell,value:values[codes.indexOf(board[cell])],kind:'clue'}))};
}
function generatedStep(x) {
  const C=require('./proof_core'), q=input(x), facts=[...q.rows.join('')].map(c=>c==='.'?-1:c==='F'?1:0);
  const ctx={...q,clues:q.evidence};
  const step=C.wallCaseStep(ctx,facts,q.target,{source:x.src,other:x.dst,axisKind:'flag-length',flag:x.flag});
  return step && {version:1,mode:'direct',N:q.N,rows:q.rows,facts,clues:q.evidence,wall:true,target:q.target,root:{direct:true,steps:[step]}};
}
function checkCertificate(x,proof,o=oracle(x)) {
  const s=proof.root.steps.find(s=>s.rule?.axis?.kind==='flag-length'),rule=s.rule;
  assert.deepEqual([rule.source,rule.other,rule.axis.flag],[x.src,x.dst,x.flag]);
  assert.deepEqual(rule.cases.map(g=>g.key).sort(),[...o.groups.keys()].sort());
  assert.deepEqual(targetTruth(x,o),[x.val]);
  assert.deepEqual(s.conclusions,[{cell:x.target,val:x.val}]);
  for(const g of rule.cases) {
    const truth=o.groups.get(g.key);
    assert.equal(g.outcome,truth.joint.length?'goal':'conflict');
    const known=new Map();
    for(const w of g.trail) {
      const src=w.clue===x.src;assert(src||w.clue===x.dst);
      const sites=src?o.rs:o.rd;
      // The focus clue does not know the anchor length. Its only inputs
      // from the other ring are earlier explicit assignments in THIS branch.
      const local=(src?truth.local:o.focus).filter(m=>[...known].every(([c,v])=>!sites.includes(c)||+m.mines.has(c)===v));
      if(w.conflict){assert.equal(local.length,0);continue;}
      assert(sites.includes(w.cell) && local.length && fixed(local,w.cell,w.val),JSON.stringify({x,key:g.key,w}));
      if(w.via==='flag-inside'||w.via==='flag-end'){
        assert(src);
        for(const m of local){
          const span=m.segments.find(seg=>seg.includes(x.flag));
          assert.equal(span.length,g.key);
          if(w.via==='flag-inside')assert(span.includes(w.cell));
          else {
            const i=sites.indexOf(w.cell);
            assert(!m.mines.has(w.cell) && [sites[(i+1)%8],sites[(i+7)%8]].some(c=>span.includes(c)));
          }
        }
      }
      if(w.via.startsWith('other-core:')){
        const length=Number(w.via.split(':')[1]);
        for(const m of local)assert(m.segments.some(seg=>seg.length===length && !seg.includes(x.flag) && seg.includes(w.cell)));
      }
      assert(!known.has(w.cell));known.set(w.cell,w.val);
    }
    if(g.outcome==='goal')assert.equal(known.get(x.target),x.val);
  }
  assert(require('./prover').verifyProof(structuredClone(proof)).ok);
}
const edge={rows:['....','.2..','....','.FcF'],src:14,dst:5,flag:13,target:8,val:0};
const conflict={rows:['.....','.....','.F.F?','?k.g.','.?...'],src:18,dst:16,flag:13,target:10,val:0};
const repeated={rows:['......','......','......','...F..','.?ka..','......'],src:26,dst:27,flag:21,target:28,val:0};
const twoSides={rows:['.?...','.c...','.?bF.','.F...','.....'],src:12,dst:6,flag:13,target:2,val:1};
const openEnds={rows:['.?a..','.....','..c..','.F.?.','.....'],src:12,dst:2,flag:16,target:11,val:1};
const P=require('./prover'), vm=require('node:vm'), fs=require('node:fs'), path=require('node:path');
const sidebar={HintProver:P};vm.runInNewContext(fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8'),sidebar);
function publicPages(x,anchors=[x.flag]) {
  const q=input(x),result=P.proveHint(q,{alternatives:true});
  assert(result.ok,result.error);
  const ix=[result,...result.alternatives].findIndex(m=>m.proof.root.steps.some(s=>
    s.rule?.axis?.kind==='flag-length' && s.rule.source===x.src && anchors.includes(s.rule.axis.flag)));
  assert(ix>=0,'公开入口未提供指定旗段自然分类：'+JSON.stringify(x));
  const out=JSON.parse(sidebar.makeSidebarProof(JSON.stringify({...q,cell:x.target})));
  assert(!out.error,out.error);
  const {proof,method}=[result,...result.alternatives][ix],pages=out.methods[ix].pages;
  x={...x,flag:proof.root.steps[0].rule.axis.flag};
  assert.equal(method,out.methods[ix].name);checkCertificate(x,proof);
  const step=proof.root.steps[0], groups=step.rule.cases;
  const allLabels=new Map(),pageText=p=>[p.title,...p.text.map(t=>t.text)].join('');
  assert.deepEqual(P.proofComplexity(proof),{steps:pages.length-1,branches:groups.length});
  const marked=(p,cls)=>p.figure.cells.flatMap((t,i)=>t.marks.includes(cls)?[i]:[]);
  function page(p,j,known,merged=false,allowed=new Map()) {
    const s=pageText(p);assert(s.includes('第 '+(j+1)+' 步：'),s);
    assert.doesNotMatch(s,/undefined|NaN|按剩余雷的位置/);
    const cs=p.figure.cells;
    for(const m of s.matchAll(/[A-Z][0-9]*/g)){
      const ids=cs.flatMap((t,i)=>t.badge===m[0]?[i]:[]);
      assert.equal(ids.length,1,m[0]+' 没有唯一的图中格：'+s);
      if(allLabels.has(m[0]))assert.equal(ids[0],allLabels.get(m[0]));else allLabels.set(m[0],ids[0]);
    }
    for(const m of s.matchAll(/线索([①②])/g))assert.equal(cs[m[1]==='①'?x.src:x.dst].clue,m[1]);
    const shown=marked(p,'assumed');
    assert([...known.keys()].every(c=>shown.includes(c)));
    for(const c of shown)assert.equal(cs[c].text,(known.get(c)??allowed.get(c))===1?'雷':
      (known.get(c)??allowed.get(c))===0?'空':'未由本支推出');
    for(const [c,v] of known)assert.equal(cs[c].text,v?'雷':'空');
    assert.deepEqual(marked(p,'new'),merged?[x.target]:[]);
  }
  page(pages[0],0,new Map());assert.match(pageText(pages[0]),/段长/);
  assert(!pages[0].figure.cells.some(c=>c.caseMark));
  const anchor=pages[0].figure.cells[x.flag].badge;assert(anchor);
  let j=1;
  for(const [i,g] of groups.entries()){
    const known=new Map(), title=pages[j].title;
    const allowed=new Map(),o=oracle(x),branch=o.groups.get(g.key).local;
    for(const c of o.rs.filter(c=>x.rows.join('')[c]==='.')){
      const k=o.rs.indexOf(c),spans=branch.map(m=>m.segments.find(s=>s.includes(x.flag)));
      if(spans.every(s=>s.includes(c)))allowed.set(c,1);
      else if(spans.every(s=>!s.includes(c) && [o.rs[(k+7)%8],o.rs[(k+1)%8]].some(v=>s.includes(v))))allowed.set(c,0);
    }
    assert(title.includes('情况'+'①②'[i]) && title.includes(anchor) && title.includes('长 '+g.key),title);
    if(g.key===1){
      const rr=ring(x.rows.length,x.src),k=rr.indexOf(x.flag);
      for(const c of [rr[(k+7)%8],rr[(k+1)%8]])if(x.rows.join('')[c]==='.')known.set(c,0);
    }
    for(const w of g.trail){
      if(w.cell!=null)known.set(w.cell,w.val);
      assert.deepEqual(pages[j].figure.cells.flatMap((c,id)=>c.caseMark?[[id,c.caseMark]]:[]),[[x.flag,'长'+g.key]]);
      page(pages[j],j,known,false,allowed);j++;
    }
  }
  page(pages[j],j,new Map(),true);assert.match(pageText(pages[j]),/合并各情况/);
  assert(!pages[j].figure.cells.some(c=>c.caseMark));
  assert.equal(j+2,pages.length);assert.equal(pages[j+1].title,'结论');
  return {pages,ix,allLabels,proof,text:pages.map(pageText)};
}
function negatives() {
  const change=(x,i,v)=>{const a=x.rows.join('').split('');a[i]=v;return {...x,rows:a.join('').match(new RegExp('.{'+x.rows.length+'}','g'))};};
  for(const x of [shot,edge,conflict,repeated,twoSides]){
    const q=input(x);
    for(const cs of [[],[q.evidence[0]],[q.evidence[1]]])for(const value of [0,1])
      assert.match(P.proveHint({...q,evidence:cs,target:{cell:x.target,value}}).error,/存在反例/);
  }
  for(const [i,ch] of [[16,'.'],[16,'?'],[21,'.'],[22,'.']]){
    const x=change(shot,i,ch),q=input(x);
    assert.equal(generatedStep(x),null);
    for(const value of [0,1])assert.match(P.proveHint({...q,target:{cell:x.target,value}}).error,/存在反例/);
  }
  for(const [i,ch,k] of [[15,'f',2],[15,'c',1],[10,'F',2]]){
    const x=change(shot,i,ch),o=oracle(x);
    assert.deepEqual(targetTruth(x,o),[0]);assert.deepEqual([...o.groups.keys()],[k]);
    assert.equal(generatedStep(x),null);
  }
  const bad=(x,edit)=>{
    const q=generatedStep(x);assert(q);const step=q.root.steps[0];edit(step.rule,step,q);
    assert(!P.verifyProof(q).ok,JSON.stringify(step.rule));
  };
  const swap=generatedStep(edge);swap.root.steps[0].rule.axis.flag=15;
  checkCertificate({...edge,flag:15},swap); // the reflected proof is genuinely valid here
  bad({rows:['.b...','FcF..','.....','.....','.....'],src:1,dst:6,flag:5,target:11,val:0},r=>r.axis.flag=7);
  bad(shot,r=>r.axis.flag=17); // a real flag on the board but outside that ring
  bad(shot,r=>r.cases.reverse());bad(shot,r=>r.cases[0].key=1);
  bad(shot,r=>r.cases[1].trail[0].val^=1);bad(shot,r=>r.cases[1].trail.splice(0,1));
  bad(shot,r=>r.cases[1].trail.find(w=>w.cell===14).clue=9);bad(shot,r=>r.cases[1].trail=r.cases[0].trail);
  bad(shot,(_r,s)=>s.conclusions.push({cell:10,val:1}));
  bad(conflict,r=>r.cases=r.cases.filter(c=>c.outcome==='goal'));
  bad(conflict,r=>r.cases.find(c=>c.outcome==='conflict').outcome='goal');
  for(const j of [0,1])bad(shot,(_r,_s,q)=>q.clues.splice(j,1));
}
async function figures(dir,items) {
  const {chromium}=require('playwright');
  const origin='http://127.0.0.1:8769';
  const chrome=await chromium.launch({headless:true,executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  try{
    const page=await chrome.newPage({viewport:{width:920,height:940},deviceScaleFactor:1.3});
    const problems=Object.entries(items).map(([key,{proof}])=>({source:'proof',variant:'W',level:'审核-'+key,
      wall:true,grid:proof.rows,clues:proof.clues.map(c=>c.cell),target:proof.target.cell}));
    await page.route(origin+'/**',route=>{
      const file=new URL(route.request().url()).pathname;
      return route.fulfill({path:path.join(__dirname,file==='/'?'index.html':file)});
    });
    await page.route('http://127.0.0.1:8765/**',route=>route.fulfill({
      headers:{'Access-Control-Allow-Origin':origin},...(route.request().url().endsWith('/replay/review-problems')?{json:problems}:{status:404})}));
    await page.goto(origin+'/#review');
    const box=page.locator('#reviewProofBox'),method=box.getByRole('combobox',{name:'证法'});
    for(const [key,item] of Object.entries(items)){
      await page.getByRole('button',{name:'审核-'+key}).click({timeout:5000});
      await page.locator('#reviewProofButton').click();await method.selectOption(String(item.ix));
      const cards=box.locator('.proof-content .pstep.pcase').filter({has:page.locator('.pcase-title')});
      assert.equal(await cards.count(),2);
      const side=item.pages.filter(p=>p.title.includes('假设'));
      for(let j=0;j<2;j++){
        const card=cards.nth(j), web=await card.locator('.pfig .pc').evaluateAll(nodes=>nodes.map(node=>({
          text:[...node.childNodes].filter(c=>c.nodeType===3).map(c=>c.textContent).join(''),
          caseMark:node.querySelector('.pcase-mark')?.textContent??'',
          marks:[...node.classList].filter(m=>['wr-blue','wr-violet','assumed','new'].includes(m)).sort(),
        })));
        assert.deepEqual(web,side[j].figure.cells.map(c=>({text:c.text,caseMark:c.caseMark??'',
          marks:c.marks.filter(m=>['wr-blue','wr-violet','assumed','new'].includes(m)).sort()})));
        await card.screenshot({path:path.join(dir,key+'-'+(j+1)+'.png')});
      }
    }
  }finally{await chrome.close();}
}
async function main() {
  original();
  const s=publicPages(shot);
  assert.equal(s.ix,0);
  for(const [name,c] of [['A',4],['B',10],['C',16],['D',14]])assert.equal(s.allLabels.get(name),c);
  assert.deepEqual(s.proof.root.steps[0].rule.cases.map(c=>c.trail.map(w=>[w.cell,w.val])),[[[10,1],[4,0]],[[14,1],[4,0]]]);
  assert(s.text[2].includes('连续') && s.text[2].includes('2 格'));
  assert(s.text[3].includes('D') && s.text[3].includes('经过'));
  const fig=i=>s.pages[i].figure.cells;
  assert.deepEqual([10,16].map(c=>fig(1)[c].marks.includes('wr-blue')),[true,true]);
  assert.deepEqual([8,14,20,16].map(c=>fig(3)[c].marks.includes('wr-blue')),[true,true,true,true]);
  assert.equal(fig(1)[10].text,'雷');assert.equal(fig(3)[10].text,'空');assert.equal(fig(3)[14].text,'雷');
  assert.equal(fig(1)[14].text,''); // no relay from its sibling branch
  const items={shot:s,edge:publicPages(edge,[13,15]),conflict:publicPages(conflict),open:publicPages(openEnds)};
  const e=oracle(edge),c=oracle(conflict);
  assert(e.groups.get(3).local.some(m=>m.segments.some(seg=>[13,10,9].every(p=>seg.includes(p))))); // W, N, NW cross the slot boundary
  assert.deepEqual([c.groups.get(3).joint.length,c.groups.get(2).joint.length],[0,1]);
  const o=oracle(repeated);assert.deepEqual([...o.groups.keys()].sort(),[1,2]);checkCertificate(repeated,generatedStep(repeated),o);
  const two=oracle(twoSides).groups.get(2);assert.equal(two.local.length,2);
  for(const c of [8,18])assert(both(two.local,c));
  negatives();
  let valid=0,undecided=0;
  generated((x,o)=>{
    const truth=targetTruth(x,o);
    for(const val of [0,1]){
      const t={...x,val},p=generatedStep(t);
      if(p){assert.deepEqual(truth,[val]);checkCertificate(t,p,o);valid++;}
      else if(truth.length===2)undecided++;
    }
  });
  assert(valid>0 && undecided>0);
  console.log('PASS: 实际侧栏四盘、逐卡独立域、换旗/串支/删证、重复段与跨首尾；开发抽样短证 '+valid+' 条，未定目标双向拒绝 '+undecided+' 次。');
  const arg=process.argv.indexOf('--figures');
  if(arg!==-1)await figures(fs.realpathSync(process.argv[arg+1]),items);
  if(!process.argv.includes('--truth-only')){
    const first=items.conflict.pages.filter(p=>p.title.includes('假设')).map(p=>p.figure.cells);
    for(const [i,[len,v]] of [[3,1],[2,0]].entries()){
      assert.equal(first[i][13].caseMark,'长'+len);
      assert.equal(first[i][17].text,v?'雷':'空');assert(first[i][17].marks.includes('assumed'));
      assert(!first[i].some(c=>c.marks.includes('new')));
    }
    const group=oracle(openEnds).groups.get(3),firstOpen=items.open.pages.find(p=>p.title.includes('假设')&&p.title.includes('长 3'));
    const spans=new Set(group.joint.map(({a})=>a.segments.find(s=>s.includes(16)).slice().sort((a,b)=>a-b).join(',')));
    assert.deepEqual(spans,new Set(['6,11,16','11,16,17']));
    assert.deepEqual(firstOpen.figure.cells.flatMap((c,i)=>c.marks.includes('wr-violet')?[i]:[]),[6,17]);
    for(const id of [6,17]){
      const c=firstOpen.figure.cells[id];assert.equal(c.text,'');assert(c.marks.includes('blank'));
      assert(!c.marks.some(m=>['assumed','new','mine','safe'].includes(m)));
    }
    assert.match(firstOpen.text.map(t=>t.text).join(''),/可能延伸.*不代表整片有雷/);
    console.log('PASS: 格17在长3/长2首图分别为条件雷/空；双向长3只将格6、17画为候选，网页侧栏角标按支隔离。');
  }
}
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
module.exports={shot,ring,domain,oracle,values,codes,both,fixed,targetTruth,generated,input,generatedStep,checkCertificate,publicPages};
