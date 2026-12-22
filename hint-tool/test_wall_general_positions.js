'use strict';
// node hint-tool/test_wall_general_positions.js [--before DIR --results FILE]
const assert=require('node:assert/strict'), fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const P=require('./prover'),Pos=require('./wall_position_cases');
const {domain,ring,values,codes}=require('./test_wall_flag_case_generality');
const original=require('./test_wall_position_cases');
const same=assert.deepEqual,sort=a=>[...a].sort((a,b)=>a-b),type='wall-position-cases';
function input(rows,ids,t,v){
  return {N:rows.length,rows,wall:true,evidence:ids.map(cell=>({kind:'clue',cell,value:values[codes.indexOf(rows.join('')[cell])]})),target:{cell:t,value:v}};
}
function change(q,c,ch){const b=[...q.rows.join('')];b[c]=ch;return {...q,rows:b.join('').match(new RegExp('.{'+q.N+'}','g'))};}
const shot=original.request(original.context(original.shot));
const four=input(['...????','?11????','.?..???','?1.1???','??.????','???????','???????'],[9,8,22,24],0,0);
const five=input(['?...???','?.11???','?....??','??11???','??..???','???????','???????'],[10,9,23,24],1,0);
const switched=input(['.???.','?.1..','?1?1.','?.1..','.???.'],[11,13,7,17],14,0);
const slide=input(['.....','...2?','..a..','.??F.','.....'],[12,8],14,0);
const core=input(['.F...','2....','?....','2....','.....'],[5,15],21,1);
const mixed=input(['....','.f.a','..?F','....'],[7,5],1,1);
const specs=[
  ['7514',shot,'原盘；三支分别排除、锚定上段、经辅助锚定下段。'],
  ['three',change(four,17,'?'),'对照：1、2、16 都直接占满 8 环；不需要 22、24。'],
  ['four',four,'只打开格 17 这一种新可能；前三支直接用 8。第四支用 24 使 23、30 为空，再用 22 使 14 为雷。'],
  ['five',five,'2、3、16、17、18 五支各有解。前四支直接占满 9 环；最后一支用 24 排除 30、31，再由 23 推出 15 为雷。'],
  ['switch',switched,'两支平行而非同一辅助：6 支须用 17；16 支须用 7。'],
  ['slide',slide,'13 不可行；6 和 11 支的二雷段可滑动，均避开 14；7 支唯一定位。'],
  ['core',core,'长二段可取 20–21 或 21–16，均经过目标；11 支违背来源形状。'],
  ['mixed',mixed,'两个长二段。3、2 两支的段位不同，均要求 1 为雷；6 支不成立。'],
  ['removed-helper',{...four,evidence:four.evidence.filter(c=>c.cell!==22)},'删去 22 后，新增的第四支可以使目标为雷。',[0,1]],
  ['open-gap',change(slide,9,'.'),'打开格 9，目标现在可以进入或避开长二段。',[0,1]],
  ['no-model',change(change(four,23,'F'),30,'F'),'22 环只需一雷却有两旗，所有分支均不可行，不应发布结论。',[]],
];
function ctx(q){return {...q,clues:q.evidence,facts:[...q.rows.join('')].map(c=>c==='.'?-1:c==='F'?1:0)};}
function step(q,pos=Pos){const d=ctx(q);return pos.find(d,d.facts,q.target);}
const proof=(q,s)=>({...ctx(q),version:1,mode:'direct',root:{direct:true,assume:null,steps:[s]}});

// The independent geometry helper reads circular strings of eight bits.
// Join on the actual shared cells (not counts); components outside evidence
// are unconstrained. The same function can verify an individual proof step
// using only that step's one named ring.
function rings(q){return q.evidence.map(e=>({id:e.cell,rr:ring(q.N,e.cell),ms:domain(q.rows,e.cell).filter(m=>m.value===e.value)}));}
const fits=(l,m,f)=>l.rr.every(c=>!f.has(c)||Number(m.mines.has(c))===f.get(c));
function count(ls,f=new Map()){
  if(!ls.length)return 1;
  const [l,...rest]=ls;let n=0;
  for(const m of l.ms)if(fits(l,m,f)){
    const next=new Map(f);for(const c of l.rr)if(c>=0)next.set(c,Number(m.mines.has(c)));
    n+=count(rest,next);
  }
  return n;
}
const truth=(ls,t)=>[0,1].filter(v=>count(ls,new Map([[t,v]])));
function audit(q,s,ds=rings(q)){
  const r=s.rule,t=q.target,source=ds.find(l=>l.id===r.source),cells=source.rr.filter(c=>q.rows.join('')[c]==='.');
  same(sort(r.cases.map(c=>c.key)),sort(cells));same(s.conclusions,[{cell:t.cell,val:t.value}]);
  const used=[r.source,r.receiver,...(r.helpers||('helper' in r?[r.helper]:[]))],ls=ds.filter(l=>used.includes(l.id));
  same(truth(ls,t.cell),[t.value]);const groups={};
  for(const c of r.cases){
    const f=new Map(cells.map(k=>[k,Number(k===c.key)])),n=count(ls,f);groups[c.key]=n;
    same(c.outcome,n?'goal':'conflict');
    for(const w of c.trail){
      const l=ls.find(l=>l.id===w.clue),ms=l.ms.filter(m=>fits(l,m,f));assert(l);
      if(w.via==='conflict'){same(ms.length,0);continue;}
      assert(ms.length);
      for(const cell of w.cells||[w.cell]){
        assert(!f.has(cell)&&l.rr.includes(cell));
        assert(ms.every(m=>+m.mines.has(cell)===w.val));
      }
      if(w.via==='end-run')assert(ms.every(m=>m.segments.some(p=>String(sort(p))===String(w.path))));
      for(const cell of w.cells||[w.cell])f.set(cell,w.val);
    }
    if(n)same(f.get(t.cell),t.value);
  }
  assert(P.verifyProof(proof(q,s)).ok);return groups;
}
const badgePages=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
function pages(api,q,saved){
  const box={HintProver:saved?{...api,proveHint:()=>({ok:true,proof:saved,method:'雷位分类',alternatives:[]})}:api};
  vm.runInNewContext(badgePages,box);
  return JSON.parse(box.makeSidebarProof(JSON.stringify({...q,cell:q.target.cell})));
}
function summary(lib,pos,q){
  const s=step(q,pos),def=lib.proveHint(q),out=pages(lib,q);
  const methods=out.methods?.map(m=>m.name)||[],i=methods.indexOf('雷位分类');
  if(s)assert(lib.verifyProof(proof(q,s)).ok);
  if(i>=0){
    assert(s);
    const cards=out.methods[i].pages;assert(!cards.some(c=>/undefined|NaN|\[object Object\]/.test(JSON.stringify(c))));
    assert(cards.filter(p=>p.title.includes('假设')).length===s.rule.cases.length);
  }
  return {recognized:!!s,publicDefault:def.ok?def.proof.root.steps[0]?.rule?.type||def.proof.mode||'contradiction':null,
    visible:i<0?'未列出':i===0?'默认':'备选',methods,...(out.error?{error:out.error}:{}),
    ...(s?{certificate:s.rule,cards:lib.proofComplexity(proof(q,s))}: {})};
}
function perms(a){return a.length?a.flatMap(v=>perms(a.filter(x=>x!==v)).map(rest=>[v,...rest])):[[]];}
function tamper(q,edits){
  const s=step(q);
  for(const edit of edits){
    const x=structuredClone(s);edit(x.rule);const d=ctx(q);
    same(Pos.inspect(d,d.facts,x.rule),null);assert(!P.verifyProof(proof(q,x)).ok);
  }
}
function fourFive(q,keys,via,second){
  const s=step(q),r=s.rule;same(r.cases.map(c=>c.key),keys);
  assert(r.cases.every(c=>c.outcome==='goal'));
  assert(r.cases.slice(0,-1).every(c=>c.trail.length===1&&c.trail[0].clue===r.receiver));
  same(r.cases.at(-1).trail.map(w=>[w.via,w.clue]),[['support-set',via],['support-run',second],['run-cover',r.receiver]]);
  const last=r=>r.cases.at(-1).trail;
  tamper(q,[r=>r.cases.pop(),r=>last(r).shift(),r=>last(r)[0].cells.pop(),r=>last(r).reverse(),
    r=>last(r)[0].cells.fill(last(r)[0].cells[0]),r=>last(r)[1].val=1-last(r)[1].val,r=>r.helpers.pop()]);
  const out=pages(P,q,proof(q,s)).methods[0],cards=out.pages;
  const marks=(p,m)=>p.figure.cells.flatMap((c,i)=>c.marks.includes(m)?[i]:[]);
  same(cards.filter(p=>p.title.includes('假设')).map(p=>marks(p,'assumed').filter(c=>keys.includes(c)).length),keys.map(()=>keys.length));
  const merged=cards.at(-2);same(marks(merged,'new'),[q.target.cell]);same(marks(merged,'assumed'),[]);
  const notes=cards.map(p=>p.text.map(t=>t.text).join(''));
  assert(notes.some(t=>t.includes('都为空')));assert(notes.some(t=>t.includes('只剩')&&t.includes('能放雷')));
}
function legacy(before){
  const {shot,inside,spent,context}=original;let seed=7514003,old=0,fresh=0,empty=0,opposite=0;
  const rand=n=>Math.floor(n*((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32));
  const seen=new Set();
  for(let i=0;i<700;i++){
    const x=[shot,inside,spent][rand(3)],ids=[x.s,x.r,x.h],sites=[...new Set(ids.flatMap(c=>ring(x.rows.length,c)))].filter(c=>c>=0&&![...ids,x.t].includes(c));
    let q=original.request(context(x));const n=1+rand(3);
    for(let j=0;j<n;j++)q=change(q,sites[rand(sites.length)],'.?F'[rand(3)]);
    if(rand(4)===0)q=change(q,x.h,'123abc'[rand(6)]);
    q=input(q.rows,ids,x.t,x.v);const ds=rings(q),vs=truth(ds,x.t);
    for(const value of [0,1]){
      q={...q,target:{cell:x.t,value}};const s=step(q);
      if(s){same(vs,[value]);audit(q,s,ds);fresh++;}
      if(!vs.length){assert(!s);empty++;}else if(vs.includes(1-value)){assert(!s);opposite++;}
      if(!before)continue;
      const previous=step(q,before.pos);if(!previous)continue;
      audit(q,previous,ds);old++;
      const sig=JSON.stringify([q.rows,value]);if(seen.has(sig))continue;seen.add(sig);
      const p=proof(q,previous),a=pages(before.api,q,p).methods[0].pages,b=pages(P,q,p).methods[0].pages;
      same(b.map(p=>p.title),a.map(p=>p.title));
      // Cell letters can move when prose names more cells. The evidence,
      // conditional facts, colors and published marks must remain identical.
      const view=pp=>pp.map(p=>p.figure?.cells.map(({text,marks,clue})=>[text,marks,clue]));
      same(view(b),view(a));
    }
  }
  assert(fresh&&empty&&opposite);if(before)assert(old>0);
  return {boards:700,newCertificates:fresh,baselineCertificatesReplayed:old,distinctOldCardsCompared:seen.size,empty,opposite};
}
function run(beforeDir){
  const before=beforeDir?{api:require(path.resolve(beforeDir,'prover')),pos:require(path.resolve(beforeDir,'wall_position_cases'))}:null;
  const examples=[],measurements={};
  for(const [name,q,note,negative] of specs){
    const ds=rings(q),vs=truth(ds,q.target.cell);same(vs,negative||[q.target.value]);
    const s=step(q);let groups=null;
    if(!negative){
      assert(s,name);groups=audit(q,s,ds);
      for(const evidence of perms(q.evidence))same(step({...q,evidence}),s);
    }else for(const value of [0,1])same(step({...q,target:{cell:q.target.cell,value}}),null);
    const deletions=ds.map(l=>{
      const sub={...q,evidence:q.evidence.filter(e=>e.cell!==l.id)},vs=truth(ds.filter(k=>k!==l),q.target.cell);
      if(!negative&&name!=='three'){assert(vs.includes(1-q.target.value));assert(!step(sub));assert(!P.verifyProof(proof(sub,s)).ok);}
      return {removed:l.id,truth:vs};
    });
    const after=summary(P,Pos,q);
    if(s)assert.notEqual(after.visible,'未列出',name+'：正式识别但未展示');
    if(name==='7514')same(after.visible,'默认');
    examples.push({name,input:q,note});
    measurements[name]={truth:vs,groups,deletions,...(before?{before:summary(before.api,before.pos,q)}:{}),after};
  }
  fourFive(four,[1,2,16,17],24,22);fourFive(five,[2,3,16,17,18],24,23);
  same(step(switched).rule.cases.map(c=>[c.key,c.trail[0].clue]),[[6,17],[16,7]]);
  tamper(switched,[r=>r.cases[1].trail[0].clue=17,r=>r.cases[0].outcome='conflict']);
  tamper(slide,[r=>r.cases[0].outcome='goal',r=>r.cases[1].key=r.cases[0].key]);
  const replay=legacy(before);
  return {examples,findings:{measurements,replay,limits:'八邻环自然界限；每支搜索最多三次单格传递、320 个状态；联合可行性预算 4096，预算不足不出证。'}};
}
if(require.main===module){
  const opt=k=>process.argv.includes(k)?process.argv[process.argv.indexOf(k)+1]:null;
  const results=run(opt('--before'));if(opt('--results'))fs.writeFileSync(opt('--results'),JSON.stringify(results,null,2)+'\n');
  console.log('通过：',results.examples.length,'组公开输入；四、五支全部可行；辅助换序、分支删证、独立真值与旧盘回验。',results.findings.replay);
}
module.exports={audit,run,specs,rings};
