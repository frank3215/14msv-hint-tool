'use strict';
// node hint-tool/test_wall_position_cases.js [--web | --figures DIR] [--worker PATH]
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path');
const Pos=require('./wall_position_cases'), P=require('./prover');
const {domain,ring,codes,values}=require('./test_wall_flag_case_generality');
const type='wall-position-cases', shot={id:'7514',rows:['FFF....','.4.c...','1a1....','.?.2...','.......','.......','.......'],s:16,r:10,h:24,t:4,v:0};
const round3={...mutate(shot,17,'?'),id:'7514 原生第3轮，格17已翻空'};
const inside={...shot,id:'四候选，长四段内',rows:[shot.rows[0],'.4.d...',shot.rows[2],'...2...',...shot.rows.slice(4)],v:1};
const spent={...shot,id:'来源扣旗、辅助扣封闭段、接收余量',rows:[shot.rows[0],'.4.b...','1aa....','.?Fb...','..?....',...shot.rows.slice(5)],t:3};
const cases=[shot,inside,spent],sort=a=>[...a].sort((a,b)=>a-b),sig=a=>sort(a).join(','),digits=n=>[...String(n)].map(Number);
const sum=a=>a.reduce((n,v)=>n+v,0),uniq=a=>[...new Set(a)],same=(a,b)=>assert.deepEqual(a,b);
function context(x,ids=[x.s,x.r,x.h]){
  const rows=x.rows,flat=rows.join('');
  return {N:rows.length,rows,wall:true,clues:ids.map(cell=>({cell,value:values[codes.indexOf(flat[cell])]})),
    facts:[...flat].map(c=>c==='.'?-1:c==='F'?1:0),target:{cell:x.t,value:x.v}};
}
const request=q=>({N:q.N,rows:q.rows,wall:true,evidence:q.clues.map(c=>({...c,kind:'clue'})),target:q.target});
const direct=q=>Pos.find(q,q.facts,q.target);
const proof=(q,step)=>({...q,version:1,mode:'direct',root:{direct:true,assume:null,steps:[step]}});
const read=(st,c)=>c<0?0:st[c];
// Each domain is obtained by reading physical runs of all 256 bit words.
// Keep all signatures as well: a quota-only contradiction must not assume its own shape.
function local(x,c){
  const sites=ring(x.rows.length,c),words=domain(x.rows,c),n=values[codes.indexOf(x.rows.join('')[c])];
  return {c,sites,n,words,models:words.filter(w=>w.value===n)};
}
const fits=(l,m,facts)=>[...facts].every(([c,v])=>!l.sites.includes(c)||+m.mines.has(c)===v);
const compatible=(a,b,cs)=>cs.every(c=>a.mines.has(c)===b.mines.has(c));
function join(ls,compare=compatible){
  const intersections=ls.map(a=>ls.map(b=>a.sites.filter(c=>c>=0&&b.sites.includes(c))));
  const out=[],t=[];
  function rec(i){
    if(i===ls.length){out.push(t.slice());return;}
    for(const m of ls[i].models)if(t.every((prev,j)=>compare(prev,m,intersections[i][j]))){t.push(m);rec(i+1);t.pop();}
  }
  rec(0);return out;
}
const possible=(ls,tuples,t)=>[0,1].filter(v=>tuples.some(ms=>ls.every((l,i)=>!l.sites.includes(t)||+ms[i].mines.has(t)===v)));
function oracle(x){
  const [s,r,h]=[x.s,x.r,x.h].map(c=>local(x,c)),ls=[s,r,h],tuples=join(ls);
  return {s,r,h,ls,tuples};
}
const matching=(l,f)=>l.models.filter(m=>fits(l,m,f));
function adjacent(l,c){const i=l.sites.indexOf(c);assert(i>=0);return [(i+7)%8,(i+1)%8].map(k=>l.sites[k]);}
function flanks(l,cs){
  return uniq(cs.flatMap(c=>adjacent(l,c)).filter(c=>!cs.includes(c)));
}
function helperPaths(l,st,models){
  return models.map(m=>{
    const open=m.segments.filter(cs=>m.segments.length===1||cs.some(c=>st[c]!==1)||flanks(l,cs).some(c=>read(st,c)!==0));
    same(open.length,1);return open[0];
  });
}
// Work from the current connected known mines, not the receiver's complete
// layouts. Singletons being impossible is only the first half of this argument.
function end(x,q,r,facts,w,key,detail){
  const at=c=>facts.get(c)??read(q.facts,c),block=new Set([key]),queue=[key];same(at(key),1);
  while(queue.length)for(const c of adjacent(r,queue.pop()))if(at(c)===1&&!block.has(c)){block.add(c);queue.push(c);}
  assert(block.size>=2);
  const paths=[];
  for(const n of uniq(digits(r.n)))for(let i=0;i<8;i++){
    const cs=Array.from({length:n},(_,k)=>r.sites[(i+k)%8]);
    if(cs.every(c=>at(c)!==0)&&[...block].every(c=>cs.includes(c))&&flanks(r,cs).every(c=>at(c)!==1))paths.push(cs);
  }
  same(paths.length,1);const [p]=paths;assert(p.length>=block.size);
  same(w.length,p.length);same(w.path,sort(p));same(sort(detail.block),sort(block));same(detail.path,[...p].reverse());
  const remaining=matching(r,facts);assert(remaining.length);
  assert(remaining.every(m=>m.segments.some(cs=>sig(cs)===sig(p))&&+m.mines.has(x.t)===x.v));
  const reason=p.includes(x.t)?'inside':flanks(r,p).includes(x.t)?'separator':'spent';
  same(x.v,+(reason==='inside'));same(detail.reason,reason);
  if(reason==='spent'){
    const used=r.sites.filter(c=>at(c)===1&&!p.includes(c));
    same(sort(detail.used),sort(used));same(used.length+p.length,sum(digits(r.n)));
  }
  for(const c of p)if(q.facts[c]===-1)facts.set(c,1);
  facts.set(x.t,x.v);return p;
}
function audit(x,q,step,truth=oracle(x)){
  const {s,r,h,tuples}=truth,rule=step.rule,info=Pos.inspect(q,q.facts,rule);assert(info);
  same([rule.type,rule.source,rule.receiver,rule.helper],[type,x.s,x.r,x.h]);same(rule.target,q.target);
  same(step.conclusions,[{cell:x.t,val:x.v}]);
  const cells=s.sites.filter(c=>read(q.facts,c)===-1);
  same(sum(digits(s.n))-s.sites.filter(c=>read(q.facts,c)===1).length,1);
  same(sort(rule.cases.map(c=>c.key)),sort(cells));same(sort(info.cells),sort(cells));
  const cards=[{facts:new Map(),used:[s.c],focus:cells}],groups=new Map();
  for(const [i,c] of rule.cases.entries()){
    const facts=new Map(cells.map(id=>[id,+(id===c.key)])),triples=tuples.filter(([m])=>fits(s,m,facts));
    groups.set(c.key,triples.length);
    same(c.outcome,triples.length?'goal':'conflict');
    assert(triples.every(([,m])=>+m.mines.has(x.t)===x.v));const ops=c.trail;
    assert(ops.length===1||ops.length===2);same(info.log[i].key,c.key);
    if(ops.length===2)same(ops[0].via,'support-run');
    same(ops.at(-1).via,c.outcome==='goal'?'end-run':'conflict');
    for(const [j,w] of ops.entries()){
      const l=[s,r,h].find(l=>l.c===w.clue);assert(l);
      const ms=matching(l,facts),detail=info.log[i].steps[j];let focus=[],bad=[];
      const card={used:uniq(j?[l.c]:[s.c,l.c]),start:j===0,key:c.key,w};
      if(w.via==='support-run'){
        same(l,h);assert(ms.length&&ms.length<h.models.length&&r.sites.includes(w.cell));
        assert(!facts.has(w.cell)&&q.facts[w.cell]===-1&&w.cell!==x.t);
        const before=helperPaths(h,q.facts,h.models),kept=helperPaths(h,q.facts,ms);
        const listed=arr=>arr.map(sig).sort();
        same(listed(info.run.windows),listed(before));same(listed(detail.kept),listed(kept));
        assert(before.some(p=>+p.includes(w.cell)!==w.val));
        assert(kept.every(p=>+p.includes(w.cell)===w.val)&&ms.every(m=>+m.mines.has(w.cell)===w.val));
        facts.set(w.cell,w.val);focus=kept.length===1?kept[0]:[w.cell];
      }else if(w.via==='conflict'){
        same(ms.length,0);const at=c=>facts.get(c)??read(q.facts,c),total=sum(digits(l.n));
        const fixed=l.sites.filter(c=>at(c)===1),free=l.sites.filter(c=>at(c)===-1);
        same(sort(detail.why.fixed),sort(fixed));same(sort(detail.why.free),sort(free));same(detail.why.total,total);
        const byCount=l.words.filter(m=>m.mines.size===total&&fits(l,m,facts));
        if(detail.why.kind==='shape'){
          same(byCount.length,1);const [only]=byCount;assert.notEqual(only.value,l.n);
          same(detail.why.runs.map(sig).sort(),only.segments.map(sig).sort());
          const tooLong=only.segments.filter(p=>p.length>Math.max(...digits(l.n)));
          focus=free;bad=tooLong.flat();card.shape=only.segments;
        }else{same(detail.why.kind,'quota');same(byCount.length,0);}
      }else{
        same(l,r);same([w.cell,w.val],[x.t,x.v]);
        focus=end(x,q,r,facts,w,c.key,detail);card.reason=detail.reason;
      }
      cards.push({...card,facts:new Map(facts),bad,focus});
    }
  }
  assert(rule.cases.length>=2 && [...groups.values()].some(n=>n>0));
  cards.push({facts:new Map(),used:[s.c,h.c,r.c],focus:[],merge:true});
  const checked=P.verifyProof(proof(q,step));assert(checked.ok,JSON.stringify(checked.errors));
  return {groups,cards,truth};
}
function transform(x,g){
  const n=x.rows.length,f=c=>{let y=c/n|0,z=c%n;if(g&4)z=n-1-z;
    for(let i=0;i<(g&3);i++)[y,z]=[z,n-1-y];return y*n+z;};
  const flat=[];[...x.rows.join('')].forEach((ch,c)=>flat[f(c)]=ch);
  return {...x,rows:flat.join('').match(new RegExp('.{'+n+'}','g')),s:f(x.s),r:f(x.r),h:f(x.h),t:f(x.t)};
}
function visibleExamples(){
  const q=context(shot),s=direct(q);assert(s);const {groups,truth:o}=audit(shot,q,s);
  same([o.s,o.r,o.h].map(l=>l.models.length),[3,7,6]);
  same([...groups],[[23,0],[9,4],[17,1]]);
  const [a,b,c]=s.rule.cases;same(a.trail.map(w=>[w.via,w.clue,w.cell,w.val]),[['support-run',24,18,0],['conflict',10,undefined,undefined]]);
  same(b.trail[0].path,[2,3,9]);same(c.trail[1].path,[11,17,18]);same([c.trail[0].cell,c.trail[0].val],[18,1]);
  const f=k=>new Map([9,17,23].map(v=>[v,+(v===k)]));
  const branch=(l,k)=>matching(l,f(k)),opts=(ms,t)=>sort(uniq(ms.map(m=>+m.mines.has(t))));
  same(opts(branch(o.r,23),18),[1]);same(opts(branch(o.h,23),18),[0]);same(opts(branch(o.r,17),4),[0,1]);
  same(opts(branch(o.r,9),11),[0,1]);assert(branch(o.r,9).every(m=>m.segments.some(p=>p.includes(9)&&p.includes(2))));
  // Counts on intersections permit this spurious target mine (9 and 17 swapped).
  const pseudo=join(o.ls,(a,b,cs)=>cs.filter(c=>a.mines.has(c)).length===cs.filter(c=>b.mines.has(c)).length);
  assert(pseudo.some(ms=>ms.every((m,i)=>sig(m.mines)===['9','2,3,4,17','18,25'][i])));
  same(possible(o.ls,o.tuples,4),[0]);
  let n=0;
  for(const x of cases)for(let g=0;g<8;g++){
    const y=transform(x,g),ids=[y.s,y.r,y.h],o=oracle(y);
    for(const a of ids)for(const b of ids.filter(c=>c!==a)){
      const q=context(y,[a,b,ids.find(c=>c!==a&&c!==b)]),saved=structuredClone(q),step=direct(q);
      assert(step,y.id);audit(y,q,step,o);same(q,saved);n++;
    }
  }
  console.log('PASS: 原图三环 3/7/6 种摆法；23、9、17 三支有 0/4/1 个共同布局。'+n+' 组八向与证据排列逐卡通过。');
}
function mutate(x,c,ch){const flat=[...x.rows.join('')];flat[c]=ch;return {...x,rows:flat.join('').match(new RegExp('.{'+x.rows.length+'}','g'))};}
function negatives(){
  const q=context(shot),step=direct(q),o=oracle(shot);
  for(const l of o.ls){
    const rest=o.ls.filter(v=>v!==l),sub=context(shot,rest.map(l=>l.c));
    same(possible(rest,join(rest),shot.t),[0,1]);same(direct(sub),null);
    assert(!P.verifyProof(proof(sub,step)).ok);
    for(const v of [0,1])assert.match(P.proveHint({...request(sub),target:{cell:shot.t,value:v}}).error,/存在反例/);
  }
  for(const x of [mutate(shot,2,'.'),mutate(shot,8,'.'),mutate(shot,22,'.'),{...shot,t:11}]){
    const u=oracle(x);same(possible(u.ls,u.tuples,x.t),[0,1]);
    for(const v of [0,1])same(direct(context({...x,v})),null);
  }
  for(const edit of [
    r=>r.cases.pop(),r=>r.cases.push(r.cases[0]),r=>r.cases[0].key=4,r=>r.cases[2].key=9,
    r=>r.cases[0].outcome='goal',r=>r.cases[2].outcome='conflict',r=>r.helper=r.receiver,
    r=>r.cases[0].trail.shift(),r=>r.cases[2].trail.shift(),r=>r.cases[1].trail[0].length=2,
    r=>r.cases[1].trail[0].path=[2,3,17],r=>r.cases[2].trail[1].path=[2,3,9],
    r=>r.cases[2].trail[0].val=0,r=>r.cases[0].trail[0].cell=25,r=>r.cases[0].trail[0].clue=10,
    r=>r.cases[0].trail[1].clue=24,r=>r.cases[1].trail[0].cell=11,r=>r.cases[2].trail.at(-1).val=1,
    r=>r.cases[1].trail[0].path=[2,2,9],r=>r.target.value=1,r=>r.target.cell=11,
  ]){const p=structuredClone(step);edit(p.rule);same(Pos.inspect(q,q.facts,p.rule),null);assert(!P.verifyProof(proof(q,p)).ok);}
  for(const concl of [[{cell:4,val:1}],[{cell:4,val:0},{cell:18,val:1}]])assert(!P.verifyProof(proof(q,{...step,conclusions:concl})).ok);
  const swapped=structuredClone(step);swapped.rule.cases.reverse();assert(P.verifyProof(proof(q,swapped)).ok);
  console.log('PASS: 删证、放宽盘面、等数异格与篡改证书；候选9不能作单雷并不能证明格11空。');
}
function sample(){
  let seed=7514003,ok=0,empty=0,opposite=0;
  const rand=n=>Math.floor(n*((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32));
  for(let i=0;i<700;i++){
    let x={...cases[rand(cases.length)]};
    const n=x.rows.length,ids=[x.s,x.r,x.h],sites=uniq(ids.flatMap(c=>ring(n,c))).filter(c=>c>=0&&![...ids,x.t].includes(c));
    const count=1+rand(3);for(let j=0;j<count;j++)x=mutate(x,sites[rand(sites.length)],'.?F'[rand(3)]);
    if(rand(4)===0)x=mutate(x,x.h,'123abc'[rand(6)]);
    const o=oracle(x),vs=possible(o.ls,o.tuples,x.t);
    for(const v of [0,1]){
      const q=context({...x,v}),step=direct(q);
      if(!vs.length){assert(!step);empty++;}else if(vs.includes(1-v)){assert(!step);opposite++;}
      if(step){same(vs,[v]);const r=step.rule;audit({...x,s:r.source,r:r.receiver,h:r.helper,v},q,step);ok++;}
    }
  }
  assert(ok&&empty&&opposite);console.log('PASS: 700 个可见变盘；'+ok+' 份证书逐卡通过，'+empty+' 次无模型、'+opposite+' 次有相反模型未出证。');
}

const sidebar={HintProver:P};
require('node:vm').runInNewContext(fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8'),sidebar);
const prose=p=>(p.title.startsWith('第 ')?p.title+'\n':'')+p.text.map(t=>t.text).join('');
function rendered(x,worker){
  const q=context(x),req=request(q),result=P.proveHint(req,{alternatives:true});assert(result.ok,result.error);
  const choices=[result,...result.alternatives],ix=choices.findIndex(r=>r.proof.root.steps[0]?.rule?.type===type);assert(ix>=0,x.id);
  const {proof,method}=choices[ix],step=proof.root.steps[0],{cards,groups}=audit(x,q,step);
  if(x===round3){
    same(q.facts[17],0);same([...groups],[[23,0],[9,4]]);
    const [lower,upper]=step.rule.cases;
    same(lower.trail.map(w=>[w.via,w.clue,w.cell,w.val]),[['support-run',24,18,0],['conflict',10,undefined,undefined]]);
    same(upper.trail,[{via:'end-run',clue:10,length:3,path:[2,3,9],cell:4,val:0}]);
  }
  if(x===shot){same(ix,0);same(P.proveHint(req).proof.root.steps[0].rule.type,type);}
  same(P.proofComplexity(proof),{steps:cards.length,branches:step.rule.cases.length});
  const raw=JSON.stringify({...req,cell:x.t}),out=JSON.parse(sidebar.makeSidebarProof(raw));assert(!out.error,out.error);
  const {pages}=out.methods[ix];same(out.methods[ix].name,method);
  if(worker){
    const res=JSON.parse(require('node:child_process').execFileSync(worker,[],{input:raw,encoding:'utf8'}));
    assert(!res.error,res.error);const m=res.methods.find(m=>m.name===method);assert(m,x.id+'：安装端没有对应证法');
    same(m.pages,pages);
  }
  same(pages.length,cards.length+1);same(pages.at(-1).title,'结论');
  const label=new Map();
  for(const [j,k] of cards.entries()){
    const p=pages[j],cs=p.figure.cells,txt=prose(p),withMark=m=>cs.flatMap((c,i)=>c.marks.includes(m)?[i]:[]);
    assert(txt.startsWith('第 '+(j+1)+' 步：'));assert(!/undefined|NaN/.test(txt));
    same(withMark('use'),sort(k.used));same(withMark('new'),k.merge?[x.t]:[]);
    same(withMark('assumed'),sort(k.facts.keys()));same(withMark('bad'),sort(k.bad||[]));
    same(withMark('wr-blue'),sort(k.focus));same(withMark('target'),[x.t]);
    for(const id of k.used)same(cs[id].clue,'①②③'[[x.s,x.h,x.r].indexOf(id)]);
    for(const [id,cell] of cs.entries()){
      if(q.facts[id]===-1)same(cell.text,k.facts.has(id)?(k.facts.get(id)?'雷':'空'):id!==x.t?'':k.merge?(x.v?'雷':'空'):'!');
      if(cell.badge){if(label.has(cell.badge))same(label.get(cell.badge),id);label.set(cell.badge,id);}
    }
    for(const [name] of txt.matchAll(/[A-Z]\d*/g))same(cs.filter(c=>c.badge===name).length,1);
    if(k.start){assert(p.title.includes('假设'));assert(p.title.includes(cs[k.key].badge));}
    const name=id=>id===x.t?'目标格 !':cs[id].badge;
    const routes=[...txt.replace(/(?:已知雷|旗)\s*(?=[A-Z])/g,'').matchAll(/(?:[A-Z]\d*|目标格 !)(?:–(?:[A-Z]\d*|目标格 !))+/g)]
      .map(m=>m[0].split('–').map(t=>t==='目标格 !'?x.t:label.get(t)));
    const pathInText=ids=>routes.some(p=>p.length===ids.length&&(p.every((v,i)=>v===ids[i])||p.every((v,i)=>v===ids[ids.length-i-1])));
    if(k.w?.via==='end-run'){
      assert(pathInText(k.focus),'正文必须指出完整雷段的位置，而不止排除单雷：'+txt);
      if(k.reason==='separator')assert(/端|隔/.test(txt)&&txt.includes(name(x.t)));
      if(k.reason==='spent')assert(/满|余量|剩余/.test(txt));
      if(k.reason==='inside')assert(k.focus.includes(x.t));
    }
    if(k.w?.via==='conflict'&&k.bad.length)assert(pathInText(k.bad)&&txt.includes(name(k.key)),'矛盾卡须指明哪段或哪格不成立');
  }
  if(x===shot){
    same(pages.length,8);same(pages[2].figure.cells.flatMap((c,i)=>c.marks.includes('bad')?[i]:[]),[2,3,4,11]);
    const loc=pages[1].figure.cells;assert(prose(pages[1]).includes(loc[18].badge)&&prose(pages[1]).includes(loc[23].badge));
    same(pages[2].figure.cells[4].text,'!');same(pages[3].figure.cells[4].text,'空');
    same(pages[4].figure.cells[4].text,'!');same(pages[4].figure.cells[3].text,'');same(pages[4].figure.cells[18].text,'雷');
  }
  if(x===round3)for(const p of pages.filter(p=>p.figure)){
    const tile=p.figure.cells[17];same(tile.text,'?');assert(tile.marks.includes('q'));
  }
  return {x,ix,pages,req};
}
async function web(items,dir){
  const browser=await require('playwright').chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  const origin='http://127.0.0.1:8769',compact=s=>s.replace(/\s+/g,'');
  try{
    const page=await browser.newPage({viewport:{width:1100,height:920},deviceScaleFactor:1.25});
    // Use the shipping review screen and JS entry point. Only the replay
    // catalog is synthetic; no verification, HTML or card JSON is injected.
    const demos=items.map(({x})=>({level:'雷位复核 '+x.id,source:'proof',wall:true,variant:'W',grid:x.rows,target:x.t,clues:[x.s,x.r,x.h]}));
    await page.route(origin+'/**',r=>{const f=new URL(r.request().url()).pathname;return r.fulfill({path:path.join(__dirname,f==='/'?'index.html':f)});});
    await page.route('http://127.0.0.1:8765/**',r=>r.fulfill({headers:{'Access-Control-Allow-Origin':origin},
      ...(r.request().url().endsWith('/replay/review-problems')?{json:demos}:{status:404})}));
    await page.goto(origin+'/#review');const box=page.locator('#reviewProofBox');
    for(const [i,{ix,pages}] of items.entries()){
      await page.locator('button.rv-row').filter({has:page.getByText(demos[i].level,{exact:true})}).click({timeout:5000});
      await page.locator('#reviewProofButton').click();
      const sel=box.getByRole('combobox',{name:'证法'});await sel.waitFor({timeout:5000});
      if(i===0)same(await sel.inputValue(),String(ix));
      await sel.selectOption(String(ix));const nodes=box.locator('.proof-content .pstep').filter({has:page.locator('.pstep-title')});
      same(await nodes.count(),pages.length-1);
      for(let j=0;j<pages.length-1;j++){
        const card=nodes.nth(j),p=pages[j];same(compact(await card.locator('.pstep-text').innerText()),compact(prose(p)));
        const cells=await card.locator('.pfig .pc').evaluateAll(ns=>ns.map(n=>({
          text:[...n.childNodes].filter(v=>v.nodeType===3).map(v=>v.textContent).join(''),
          badge:n.querySelector('.pbadge:not(.c)')?.textContent||'',clue:n.querySelector('.pbadge.c')?.textContent||'',
          marks:[...n.classList].filter(m=>m!=='pc').sort()})));
        same(cells,p.figure.cells.map(c=>({text:c.text,badge:c.badge,clue:c.clue,marks:c.marks.filter(m=>m!=='clue-inset').sort()})));
        if(dir)await card.screenshot({path:path.join(dir,'pos-'+i+'-'+(j+1)+'.png')});
      }
    }
    console.log('PASS: 正式 Chrome 复习页 '+items.length+' 盘，棋盘、用证、条件值和文字逐卡等同侧栏。');
  }finally{await browser.close();}
}
function malformed(){
  const q=context(shot),p=direct(q);p.rule.cases[0].trail[0]=null;
  assert(!P.verifyProof(proof(q,p)).ok);
  same(Pos.inspect(q,q.facts,p.rule),null);
}
async function main(){
  malformed();visibleExamples();negatives();sample();
  const args=process.argv.slice(2),wi=args.indexOf('--worker'),fi=args.indexOf('--figures');
  const worker=wi<0?null:fs.realpathSync(args[wi+1]),dir=fi<0?null:fs.realpathSync(args[fi+1]);
  const items=[...cases,round3].map(x=>rendered(x,worker));console.log('PASS: 空 trail 项返回 null；原图默认 7 卡 3 支，第3轮为 5 卡 2 支，仅上支可行，合并只发布目标'+(worker?'，安装端页数据一致':'')+'。');
  if(args.includes('--web')||dir)await web(items,dir);
}
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
module.exports={shot,inside,spent,context,request,oracle,audit,rendered};
