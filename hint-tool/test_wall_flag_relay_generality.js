'use strict';
// --web: real Chrome review page; --figures DIR: capture its conclusion cards.
// --worker PATH: compare unmodified native-worker pages, including alternatives.
const assert=require('node:assert/strict');
const {ring,domain,codes,values}=require('./test_wall_flag_case_generality');
const C=require('./proof_core'),P=require('./prover');
const type='wall-flag-relay-cases', sorted=a=>[...a].sort((x,y)=>x-y), key=a=>sorted(a).join(',');
const shot={id:'截图',rows:['....1.','...b..','...bFF','...jk?','.jkF5F','?F?FFF'],s:15,r:9,p:4,f:16,t:3,v:0};
const padded={id:'带旗的双单雷支持',rows:['????F??','....a.?','...b..?','...bFF?','...jk??','.jkF5F?','?F?FFF?'],s:24,r:17,p:11,f:25,t:10,v:0};
const mixedCap={...padded,id:'一段双旗另加单雷',rows:['????FF?','....b.?','...b..?','...bFF?','...????','.??F?F?','?F?FFF?']};
const windowCap={...padded,id:'支持环双雷窗口',rows:['??..???','....2.?','...b..?','...bFF?','...jk??','.jkF5F?','?F?FFF?']};
const tripleCap={...windowCap,id:'支持环三连五个窗口',rows:['??....?','....3.?',...windowCap.rows.slice(2)]};
const lone={id:'接收仅一段',rows:['?.2.??','?1..??','?.b???','?F????','??????','??????'],s:14,r:2,p:7,f:19,t:1,v:0};
const otherFlag={id:'接收另有旗',rows:['???F????','??.b.???','??1..???','??.b????','??F?????','????????','????????','????????'],s:27,r:11,p:18,f:34,t:10,v:0};
function ctx(x,ids=[x.s,x.r,x.p]){
  const board=x.rows.join('');
  return {N:x.rows.length,rows:x.rows,wall:true,clues:ids.map(cell=>({cell,value:values[codes.indexOf(board[cell])]})),
    facts:[...board].map(c=>c==='.'?-1:c==='F'?1:0),target:{cell:x.t,value:x.v}};
}
const input=q=>({N:q.N,rows:q.rows,wall:true,evidence:q.clues.map(c=>({...c,kind:'clue'})),target:q.target});
function side(x,id){
  const board=x.rows.join(''),sites=ring(x.rows.length,id),n=values[codes.indexOf(board[id])];
  return {id,sites,n,layouts:domain(x.rows,id).filter(m=>m.value===n)};
}
function oracle(x){
  const s=side(x,x.s),r=side(x,x.r),p=side(x,x.p);
  const contact=(a,b)=>a.sites.filter(c=>c>=0 && b.sites.includes(c));
  const sr=contact(s,r),sp=contact(s,p),rp=contact(r,p);
  const agrees=(a,b,cells)=>cells.every(c=>a.mines.has(c)===b.mines.has(c));
  const groups=new Map();
  for(const a of s.layouts){
    const block=a.segments.find(z=>z.includes(x.f));if(!block)continue;
    const k=block.length;
    if(!groups.has(k))groups.set(k,{local:[],pairs:[],triples:[]});
    const g=groups.get(k);g.local.push(a);
    for(const b of r.layouts)if(agrees(a,b,sr)){
      g.pairs.push([a,b]);for(const d of p.layouts)if(agrees(a,d,sp)&&agrees(b,d,rp))g.triples.push([a,b,d]);
    }
  }
  return {s,r,p,sr,sp,rp,agrees,groups};
}
// Bit numbering is part of the wire format, not the oracle's orientation.
// Rotate the independently decoded physical layout back to NW-first clockwise.
const encoded=(l,m)=>[3,2,1,0,7,6,5,4].reduce((v,j,k)=>v|(+m.mines.has(l.sites[j])<<k),0);
const forced=(ms,c,v)=>ms.length>0&&ms.every(m=>+m.mines.has(c)===v);
const direct=(q)=>C.wallFlagRelayStep(q,q.facts,q.target);
const proofOf=(q,step)=>({...q,version:1,mode:'direct',root:{direct:true,assume:null,steps:[step]}});
const matches=(l,m,known)=>[...known].every(([c,v])=>!l.sites.includes(c)||+m.mines.has(c)===v);
const sameRun=(a,b)=>a.length===b.length&&[b,[...b].reverse()].some(z=>a.every((v,i)=>v===z[i]));
// The oracle reads runs counterclockwise. Only translate to a clockwise
// start when comparing the wire format, never when deciding what is forced.
function capRuns(l,q){
  const rr=l.sites,visible=c=>c<0?0:q.facts[c],runs=[];
  for(const m of l.layouts){
    const open=m.segments.filter(cs=>{
      const before=rr[(rr.indexOf(cs[0])+7)%8],after=rr[(rr.indexOf(cs.at(-1))+1)%8];
      return m.segments.length===1||!cs.every(c=>visible(c)===1)||visible(before)!==0||visible(after)!==0;
    });
    assert.equal(open.length,1,'支持卡只能使用一段尚未封闭的雷');runs.push([...open[0]].reverse());
  }
  return runs;
}
function anchorFoot(q,o,x,k){
  // Every statement on the first branch figure must be a common segment
  // cell or a common empty flank of that same flag, not another joint fact.
  const rr=o.s.sites,blocks=[];
  for(let i=0;i<8;i++){
    const s=Array.from({length:k},(_,j)=>rr[(i+j)%8]);
    if(s.includes(x.f)&&s.every(c=>c>=0&&q.facts[c]!==0)&&
      [rr[(i+7)%8],rr[(i+k)%8]].every(c=>q.facts[c]!==1))blocks.push(s);
  }
  assert(blocks.length);
  const fs=new Map();
  rr.forEach((c,i)=>{
    if(q.facts[c]!==-1)return;
    if(blocks.every(s=>s.includes(c)))fs.set(c,1);
    if(blocks.every(s=>!s.includes(c)&&[rr[(i+7)%8],rr[(i+1)%8]].some(n=>s.includes(n))))fs.set(c,0);
  });return fs;
}
function audit(x,q,step) {
  const rule=step.rule,o=oracle(x),info=C.inspectWallFlagRelay(q,q.facts,rule);assert(info);
  assert.equal(rule.type,type);assert.deepEqual([rule.source,rule.receiver,rule.cap,rule.axis.flag],[x.s,x.r,x.p,x.f]);
  assert.deepEqual(rule.target,q.target);assert.deepEqual(sorted(rule.cases.map(c=>c.key)),sorted(o.groups.keys()));
  assert.deepEqual(step.conclusions,[{cell:x.t,val:x.v}]);
  for(const c of rule.cases){
    const g=o.groups.get(c.key);assert.equal(c.outcome,'goal');assert(g.triples.length);
    assert(g.triples.every(([,b,d])=>+b.mines.has(x.t)===x.v && +d.mines.has(x.t)===x.v));
    const owner=[o.s,o.r,o.p];
    assert(g.triples.some(ms=>ms.every((m,i)=>encoded(owner[i],m)===c.support[i])),'支撑摆法必须逐物理格同时相容');
    const foot=anchorFoot(q,o,x,c.key),known=new Map(),via=c.trail.map(w=>w.via);
    assert.deepEqual(new Map(info.log.find(z=>z.key===c.key).fixed.map(f=>[f.cell,f.val])),foot);
    const receiverClosed=new Set(), remaining=c.trail.find(w=>w.via==='remaining-core');
    if(remaining)assert.deepEqual(via,['remaining-core',...via.filter(k=>k==='closed-run'),'shared-run','quota']);
    else assert(via.length===2&&via[0]==='anchor-cell');
    for(const w of c.trail){
      const l=owner.find(v=>v.id===w.clue);assert(l);
      const available=(l===o.s?g.local:l.layouts).filter(m=>matches(l,m,known));
      assert(available.length,'空的前提不能发布结论');
      switch(w.via){
        case 'anchor-cell':
          assert.equal(l,o.s);assert.equal(foot.get(w.cell),w.val);assert(forced(available,w.cell,w.val));break;
        case 'remaining-core':
          assert.equal(l,o.s);assert.equal(w.val,1);
          assert(available.every(m=>m.segments.some(z=>z.length===w.length&&z.includes(w.cell)&&!z.includes(x.f))));
          // Only the flag's geometrically fixed footprint may cross to receiver.
          for(const [id,v] of foot)known.set(id,v);
          break;
        case 'closed-run': {
          assert.equal(l,o.r);assert(w.cells.length>0&&w.cells.every(c=>(known.get(c)??q.facts[c])===1&&!receiverClosed.has(c)));
          assert(available.every(m=>m.segments.some(z=>key(z)===key(w.cells))));
          for(const cell of w.cells)receiverClosed.add(cell);
          // Establish the two empty boundaries IN THE RECEIVER'S order.
          for(let i=0;i<8;i++)if(w.cells.includes(l.sites[i]))for(const j of [(i+1)%8,(i+7)%8]){
            const n=l.sites[j];if(!w.cells.includes(n))assert.equal(known.get(n)??q.facts[n]??0,0);
          }
          break;
        }
        case 'shared-run': {
          assert.equal(l,o.r);assert.equal(w.source,x.s);assert.equal(w.cells.length,remaining.length);
          assert(w.cells.includes(remaining.cell)&&w.cells.every(c=>o.sr.includes(c)&&!receiverClosed.has(c)));
          assert.equal(receiverClosed.size+w.cells.length,[...String(l.n)].reduce((a,b)=>a+Number(b),0));
          assert(available.every(m=>m.segments.some(z=>key(z)===key(w.cells))));
          // Transfer back from the receiver. Do NOT assume that the source
          // alone selected this orientation before the return transfer.
          const returned=g.local.filter(m=>matches(o.s,m,known)&&w.cells.every(cell=>m.mines.has(cell)));
          assert(returned.length && returned.every(m=>m.segments.some(z=>!z.includes(x.f)&&key(z)===key(w.cells))));
          const path=available[0].segments.find(z=>key(z)===key(w.cells));
          assert(returned.every(m=>m.segments.some(z=>sameRun(z,path))),'共用段须按完整物理顺序相同，允许反向');
          for(const v of w.cells)known.set(v,1);break;
        }
        case 'quota': {
          assert.equal(l,remaining?o.r:o.p);assert.equal(w.cell,x.t);assert.equal(w.val,x.v);
          const sites=l.sites.filter(c=>c>=0),mines=sites.filter(c=>(known.get(c)??q.facts[c])===1);
          const free=sites.filter(c=>(known.get(c)??q.facts[c])===-1);
          const need=[...String(l.n)].reduce((n,d)=>n+Number(d),0)-mines.length;
          assert(free.includes(x.t));assert.equal(need,x.v*free.length);
          assert(forced(available,x.t,x.v));break;
        }
        case 'cap-window': {
          assert(!remaining && w===c.trail.at(-1) && l===o.p && w.cell===x.t && w.val===x.v);
          const head=c.trail[0];assert.equal(w.from,head.cell);assert.deepEqual([...known],[[head.cell,head.val]]);
          const runs=capRuns(l,q),eligible=runs.filter(cs=>+cs.includes(w.from)===head.val);
          assert(runs.every(cs=>cs.length===w.length));
          assert(eligible.length>0 && eligible.length<runs.length);
          assert.deepEqual(w.starts,sorted(eligible.map(cs=>cs[0])));
          assert(eligible.every(cs=>+cs.includes(x.t)===x.v));
          const detail=info.log.find(z=>z.key===c.key).steps.at(-1);
          const paths=ws=>ws.map(cs=>cs.join(',')).sort();
          assert.deepEqual(paths(detail.run.windows),paths(runs));
          assert.deepEqual(paths(detail.eligible),paths(eligible));
          assert(forced(available,x.t,x.v));assert(l.layouts.some(m=>+m.mines.has(x.t)!==x.v));
          break;
        }
        default: assert.fail('未独立验证的推理步骤：'+w.via);
      }
      if(w.cell!=null)known.set(w.cell,w.val);
    }
  }
  assert(P.verifyProof(structuredClone(proofOf(q,step))).ok);
  return o;
}
function stats(o){return [...o.groups].map(([k,g])=>[k,g.local.length,g.pairs.length,g.triples.length]).sort((a,b)=>b[0]-a[0]);}
function opposed(o,x,omit){
  const [l,r]=[o.s,o.r,o.p].filter(v=>v.id!==omit), cs=l.sites.filter(c=>c>=0&&r.sites.includes(c));
  return l.layouts.some(a=>r.layouts.some(b=>o.agrees(a,b,cs) &&
    (!l.sites.includes(x.t)||+a.mines.has(x.t)!==x.v)&&(!r.sites.includes(x.t)||+b.mines.has(x.t)!==x.v)));
}
function transform(x,s){
  const n=x.rows.length,grid=[],at=c=>{let r=c/n|0,k=c%n;if(s&4)k=n-1-k;
    for(let j=0;j<(s&3);j++)[r,k]=[k,n-1-r];return n*r+k;};
  [...x.rows.join('')].forEach((ch,c)=>grid[at(c)]=ch);
  return {...x,rows:grid.join('').match(new RegExp('.{'+n+'}','g')),s:at(x.s),r:at(x.r),p:at(x.p),f:at(x.f),t:at(x.t)};
}
function positives(xs){
  let n=0;
  for(const x of xs){
    const o=oracle(x),q=ctx(x),step=direct(q);assert(step,x.id);
    const decoded=audit(x,q,step);
    assert.deepEqual(stats(decoded),stats(o));
    if(x===shot)assert.deepEqual(stats(o),[[2,3,4,3],[1,2,1,2]]);
    if(x===windowCap){
      assert.deepEqual(new Set(o.p.layouts.map(m=>key(m.mines))),new Set(['18,19','3,10','12,19']));
      assert.deepEqual(stats(o),[[2,3,4,3],[1,2,1,1]]);
    }
    if(x===windowCap||x===tripleCap){
      const runs=capRuns(o.p,q);
      assert.equal(runs.length,x===windowCap?3:5);
      assert.deepEqual(runs.filter(cs=>cs.includes(18)).map(key),[x===windowCap?'18,19':'12,18,19']);
      assert.equal(step.rule.cases.find(c=>c.key===2).trail[1].via,'cap-window');
    }
    if([shot,padded,mixedCap,windowCap].includes(x))for(const id of [x.s,x.r,x.p]){
      assert(opposed(o,x,id));const cs=q.clues.filter(c=>c.cell!==id);
      assert.equal(direct({...q,clues:cs}),null);assert(!P.verifyProof({...proofOf(q,step),clues:cs}).ok);
      for(const v of [0,1])assert.match(P.proveHint({...input({...q,clues:cs}),target:{cell:x.t,value:v}}).error,/存在反例/);
    }
    for(let sym=0;sym<8;sym++){
      const y=transform(x,sym),abc=[y.s,y.r,y.p];
      for(const a of abc)for(const b of abc.filter(id=>id!==a)){
        const c=abc.find(id=>id!==a&&id!==b),u=ctx(y,[a,b,c]),saved=JSON.stringify(u),d=direct(u);
        assert(d,y.id);audit(y,u,d);assert.equal(JSON.stringify(u),saved);n++;
      }
    }
  }
  console.log('PASS: '+xs.length+' 盘、'+n+' 个变换/证据顺序，逐环及逐卡验真与验签。');
}
function negatives(){
  const q=ctx(shot),base=proofOf(q,direct(q)),oi=oracle(shot);
  function reject(edit){
    const bad=structuredClone(base),s=bad.root.steps[0];edit(s.rule,s,bad);
    assert(!P.verifyProof(bad).ok,JSON.stringify(s));
  }
  for(const edit of [
    r=>r.cases.pop(),r=>r.cases.reverse(),r=>r.cases[0].key=1,r=>r.cases[1].outcome='conflict',
    r=>r.cases[0].support=r.cases[1].support,r=>r.cases[0].support.pop(),
    r=>r.cases[0].trail[1].clue=r.receiver,r=>r.axis.flag=17,
    r=>r.cases[1].trail.splice(1,1),r=>r.cases[1].trail[2].cells=[14,20],
    r=>r.cases[1].trail[2].cells=[8,14,16],r=>r.cases[1].trail[2].cells=[8,8],
    r=>r.cases[1].trail[1].clue=r.source,r=>r.cases[1].trail[1].cells=[10,16],
    r=>r.cases[1].trail[0].cell=20,r=>r.cases[1].trail[2].source=r.cap,
    r=>r.cases[1].trail=r.cases[0].trail,r=>r.cases[1].trail.at(-1).val=1,
    r=>r.cap=r.receiver,(_r,s)=>s.conclusions.push({cell:14,val:1}),(_r,s)=>s.conclusions[0].cell=14,
    (_r,_s,p)=>p.wall=false,
  ])reject(edit);
  const owner=[oi.s,oi.r,oi.p],physicalMasks=ms=>ms.map((m,i)=>encoded(owner[i],m));
  const g=oi.groups.get(1),pairs=[[0,1,oi.sr],[0,2,oi.sp],[1,2,oi.rp]];
  let incompatible;
  for(const a of g.local)for(const b of oi.r.layouts)for(const d of oi.p.layouts){
    const ms=[a,b,d],count=(i,cs)=>cs.filter(c=>ms[i].mines.has(c)).length;
    if(pairs.every(([i,j,cs])=>count(i,cs)===count(j,cs))&&pairs.some(([i,j,cs])=>!oi.agrees(ms[i],ms[j],cs)))incompatible=ms;
  }
  assert(incompatible);reject(r=>r.cases[1].support=physicalMasks(incompatible));
  // Same proof, a different globally consistent branch support is valid.
  const alt=structuredClone(base),b=alt.root.steps[0].rule.cases[1];
  b.support=physicalMasks(g.triples.find(ms=>physicalMasks(ms).some((v,i)=>v!==b.support[i])));
  assert(P.verifyProof(alt).ok);
  const mutate=(x,i,ch)=>({...x,rows:(x.rows.join('').slice(0,i)+ch+x.rows.join('').slice(i+1)).match(new RegExp('.{'+x.rows.length+'}','g'))});
  const impossible=mutate(mutate(shot,4,'a'),9,'a'),lost=mutate(mutate(shot,4,'2'),21,'F');
  for(const x of [impossible,lost,mutate(shot,4,'a')]){
    const o=oracle(x);assert.equal(direct(ctx(x)),null);
    const g=o.groups.get(1);assert(g.local.length&&g.pairs.length&&!g.triples.length);
    assert(g.local.some(m=>o.p.layouts.some(c=>o.agrees(m,c,o.sp))));
    assert(o.r.layouts.some(b=>o.p.layouts.some(c=>o.agrees(b,c,o.rp))));
    const t=new Set([...o.groups.values()].flatMap(g=>g.triples.map(([,b])=>+b.mines.has(x.t))));
    assert.deepEqual(t,new Set(x===impossible?[]:x===lost?[0]:[0,1]));
  }
  // On this physical board the flag IS a singleton in the source but can
  // belong to the double run in the receiver in a fully consistent triple.
  const cross={rows:['..F.','.bb.','1...','....'],s:5,r:6,p:8,f:2,t:9,v:0},o=oracle(cross);
  assert(o.groups.get(1).triples.some(([a,b])=>a.segments.some(s=>key(s)==='2')&&b.segments.some(s=>key(s)==='2,3')));
  assert.deepEqual(new Set(o.groups.get(1).triples.map(([,b])=>+b.mines.has(9))),new Set([0,1]));
  assert.equal(direct(ctx(cross)),null);
  const partial={rows:['???????','?.?.???','F.b..??','.bFb???','??.????','???????','???????'],s:24,r:16,p:22,f:23,t:15,v:0};
  const po=oracle(partial),p1=po.groups.get(1);assert(p1.triples.length);
  assert([...po.groups.values()].every(g=>g.triples.length && g.triples.every(([,m])=>!m.mines.has(partial.t))));
  assert(p1.triples.every(([a,b])=>key(a.segments.find(z=>z.length===2))==='17,18'&&key(b.segments.find(z=>z.length===2))==='10,17'));
  const pq=ctx(partial);assert.equal(C.wallFlagRelayStep(pq,pq.facts,pq.target,{source:partial.s,receiver:partial.r,cap:partial.p,flag:partial.f}),null);
  const wq=ctx(windowCap),ws=direct(wq);assert(ws,'漏搜：支持 11=2 含18的双雷唯一为18–19，排除目标10');
  for(const fields of [{from:19},{length:1},{starts:[18]},{starts:[3,19]},{starts:[]},{starts:[19,19]},{clue:17},{val:1}]){
    const p=structuredClone(proofOf(wq,ws)),r=p.root.steps[0].rule;
    Object.assign(r.cases.find(c=>c.key===2).trail[1],fields);
    assert.equal(C.inspectWallFlagRelay(wq,wq.facts,r),null);
    assert(!P.verifyProof(p).ok);
  }
  const preSolved=mutate(windowCap,3,'?'),ps=side(preSolved,11);
  assert(ps.layouts.length>1&&forced(ps.layouts,10,0));
  assert.equal(direct(ctx(preSolved)),null,'支持环单独已经排除了目标，不能伪装成窗口接力');
  console.log('PASS: 等数异格伪支撑、两两可接但三环不通、异环旗段长不复制、删支/错环/错段/夹带落子。');
}
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const sidebar={HintProver:P};vm.runInNewContext(fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8'),sidebar);
function pages(x,worker) {
  const q=ctx(x),req=input(q),result=P.proveHint(req,{alternatives:true});assert(result.ok,result.error);
  const methods=[result,...result.alternatives],ix=methods.findIndex(m=>m.proof.root.steps.some(s=>s.rule?.type===type));
  assert(ix>=0,x.id+' 未提供真实分类');if(x===shot){assert.equal(ix,0);assert.equal(P.proveHint(req).proof.root.steps[0].rule.type,type);}
  const {proof,method}=methods[ix],s=proof.root.steps[0],rule=s.rule,o=audit(x,q,s);
  const raw=JSON.stringify({...req,cell:x.t}),out=JSON.parse(sidebar.makeSidebarProof(raw));assert(!out.error,out.error);
  const ps=out.methods[ix].pages;assert.equal(out.methods[ix].name,method);
  if(worker){const res=JSON.parse(require('node:child_process').execFileSync(worker,[],{input:raw,encoding:'utf8'}));
    assert(!res.error,res.error);assert.deepEqual(res.methods.find(m=>m.name===method)?.pages,ps);}
  const branchSteps=rule.cases.reduce((sum,g)=>sum+g.trail.length,0);
  assert.deepEqual(P.proofComplexity(proof),{steps:2+branchSteps,branches:rule.cases.length});
  assert.equal(ps.length,3+branchSteps);assert.equal(ps.at(-1).title,'结论');
  const labels=new Map(),ids=[x.p,x.r,x.s],byMark=(cs,m)=>cs.flatMap((v,i)=>v.marks.includes(m)?[i]:[]);
  const prose=p=>p.title+' '+p.text.map(t=>t.text).join('');
  function check(j,used,known,k=null,merged=false){
    const p=ps[j],text=prose(p),cs=p.figure.cells;assert(text.includes('第 '+(j+1)+' 步：'),text);
    assert.deepEqual(byMark(cs,'use'),sorted(used));assert.deepEqual(byMark(cs,'new'),merged?[x.t]:[]);
    assert.deepEqual(byMark(cs,'assumed'),sorted(known.keys()));
    assert.deepEqual(cs.flatMap((v,i)=>v.caseMark?[[i,v.caseMark]]:[]),k==null?[]:[[x.f,'长'+k]]);
    for(const id of used)assert.equal(cs[id].clue,'①②③'[ids.indexOf(id)]);
    for(const [i,t] of cs.entries()){
      if(t.badge){if(labels.has(t.badge))assert.equal(labels.get(t.badge),i);labels.set(t.badge,i);}
      if(known.has(i))assert.equal(t.text,known.get(i)?'雷':'空');
      else if(q.facts[i]===-1)assert.equal(t.text,merged&&i===x.t?(x.v?'雷':'空'):i===x.t?'!':'');
    }
    for(const m of text.matchAll(/[A-Z]\d*/g))assert.equal(cs.filter(tile=>tile.badge===m[0]).length,1,m[0]+' 未在本卡标明');
    assert(!/undefined|NaN/.test(text));return cs;
  }
  check(0,[x.s],new Map());let j=1;
  for(const g of rule.cases){
    const known=anchorFoot(q,o,x,g.key),start=j;
    for(const w of g.trail){
      if(w.cell!=null)known.set(w.cell,w.val);if(w.via==='shared-run')w.cells.forEach(c=>known.set(c,1));
      const cs=check(j,w.via==='shared-run'?[x.s,x.r]:[w.clue],known,g.key);
      if(w.via==='shared-run')assert(w.cells.every(c=>cs[c].marks.includes('wr-blue')));
      if(w.via==='cap-window'){
        const runs=capRuns(o.p,q),kept=runs.filter(v=>+v.includes(w.from)===known.get(w.from));
        const tag=id=>id===x.t?'目标格 !':cs[id].badge||'('+((id/q.N|0)+1)+','+(id%q.N+1)+')';
        const content=prose(ps[j]);
        // Decode the paths actually printed, including repeated mention of
        // the surviving window. For long lists the UI prints starts only.
        const shown=[...content.matchAll(/〔([^〕]+)〕/g)].map(m=>m[1]).sort();
        const spelled=ws=>ws.map(v=>v.map(tag).join('–'));
        assert.deepEqual(shown,[...(runs.length<=3?spelled(runs):[]),...(kept.length<=3?spelled(kept):[])].sort());
        const starts=[...content.matchAll(/从 ([^。；]+?) 之一顺时针起步/g)].map(m=>m[1].split('、').sort());
        assert.deepEqual(starts,[runs,kept].filter(ws=>ws.length>3).map(ws=>ws.map(cs=>tag(cs[0])).sort()));
        if(kept.length===1){
          const span=kept[0],previous=ps[j-1].figure.cells;
          assert(span.every(id=>cs[id].marks.includes('wr-blue')));
          for(const id of runs.flat().filter(id=>!span.includes(id)&&!previous[id].marks.includes('wr-blue')))
            assert(!cs[id].marks.includes('wr-blue'),'被淘汰窗口的格不应着成保留窗口的蓝色');
        }
      }
      if(j===start)assert(ps[j].title.includes('长 '+g.key));
      j++;
    }
  }
  check(j,[x.s,x.r,x.p],new Map(),null,true);
  if(x===shot){
    assert.equal(ps.length,9);for(const [role,cell] of Object.entries({B:10,C:14,D:16,E:20,F:8}))assert.equal(labels.get(role),cell);
    assert.deepEqual(rule.cases.map(g=>g.trail.map(w=>w.cell??w.cells)),[[10,3],[14,[16],[8,14],3]]);
    assert(prose(ps[4]).includes('B'));assert(prose(ps[5]).includes('C')&&prose(ps[5]).includes('F'));
    assert.equal(ps[2].figure.cells[3].text,'空');assert.equal(ps[3].figure.cells[3].text,'!');
    assert.equal(ps[1].figure.cells[10].text,'雷');assert.equal(ps[3].figure.cells[10].text,'空');
  }
  return {x,ix,ps};
}
function sample(){
  let seed=19305,ok=0,empty=0,nonforced=0;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(n*seed/4294967296)};
  for(let i=0;i<650;i++){
    const x={...[shot,padded,mixedCap,lone,otherFlag,windowCap][rand(6)]};
    const flat=[...x.rows.join('')],rr=[...new Set([x.s,x.r,x.p].flatMap(c=>ring(x.rows.length,c)).filter(c=>c>=0&&![x.s,x.r,x.p,x.f,x.t].includes(c)))];
    const edits=1+rand(3);for(let e=0;e<edits;e++)flat[rr[rand(rr.length)]]='..?F'[rand(4)];
    if(rand(4)===0)flat[x.p]='123abc'[rand(6)];x.rows=flat.join('').match(new RegExp('.{'+x.rows.length+'}','g'));
    const q=ctx(x),o=oracle(x),possible=new Set([...o.groups.values()].flatMap(g=>g.triples.map(([,b])=>+b.mines.has(x.t))));
    for(const value of [0,1]){
      q.target={cell:x.t,value};const s=direct(q);
      if(s){assert.deepEqual(possible,new Set([value]));const r=s.rule;
        audit({...x,s:r.source,r:r.receiver,p:r.cap,f:r.axis.flag,v:value},q,s);ok++;}
      if(!possible.size){assert(!s);empty++;}else if(possible.has(1-value)){assert(!s);nonforced++;}
    }
  }
  assert(ok&&empty&&nonforced);console.log('PASS: 650 个确定性变盘；'+ok+' 份返回证书逐卡通过，'+empty+' 次无一致模型、'+nonforced+' 次有相反模型未出证。');
}
async function web(items,dir){
  const browser=await require('playwright').chromium.launch({headless:true,executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  const origin='http://127.0.0.1:8769';
  try{
    const page=await browser.newPage({viewport:{width:1080,height:970},deviceScaleFactor:1.25});
    const demos=items.map(({x},i)=>({level:'三环审核 '+i,source:'proof',wall:true,variant:'W',grid:x.rows,target:x.t,clues:[x.s,x.r,x.p]}));
    await page.route(origin+'/**',r=>{const f=new URL(r.request().url()).pathname;return r.fulfill({path:path.join(__dirname,f==='/'?'index.html':f)});});
    await page.route('http://127.0.0.1:8765/**',r=>r.fulfill({headers:{'Access-Control-Allow-Origin':origin},
      ...(r.request().url().endsWith('/replay/review-problems')?{json:demos}:{status:404})}));
    await page.goto(origin+'/#review');const box=page.locator('#reviewProofBox');
    for(const [i,{ps,ix}] of items.entries()){
      await page.getByRole('button',{name:demos[i].level}).click({timeout:5000});await page.locator('#reviewProofButton').click();
      await box.getByRole('combobox',{name:'证法'}).selectOption(String(ix),{timeout:5000});
      const cards=box.locator('.proof-content .pstep').filter({has:page.locator('.pstep-title')});assert.equal(await cards.count(),ps.length-1);
      for(let j=0;j<ps.length-1;j++){
        const card=cards.nth(j),p=ps[j],cond=await card.locator('.pcase-title').count();
        const plain=s=>s.replace(/\s+/g,'');
        assert.equal(plain(await card.locator('.pstep-text').innerText()),plain((cond?p.title:'')+p.text.map(t=>t.text).join('')));
        const cs=await card.locator('.pfig .pc').evaluateAll(ns=>ns.map(n=>({
          text:[...n.childNodes].filter(c=>c.nodeType===3).map(c=>c.textContent).join(''),badge:n.querySelector('.pbadge:not(.c)')?.textContent??'',
          clue:n.querySelector('.pbadge.c')?.textContent??'',
          caseMark:n.querySelector('.pcase-mark')?.textContent??'',marks:[...n.classList].filter(m=>['use','assumed','new','wr-blue','wr-violet'].includes(m)).sort()})));
        assert.deepEqual(cs,ps[j].figure.cells.map(c=>({text:c.text,badge:c.badge,clue:c.clue,caseMark:c.caseMark??'',
          marks:c.marks.filter(m=>['use','assumed','new','wr-blue','wr-violet'].includes(m)).sort()})));
        if(dir)await card.screenshot({path:path.join(dir,'relay-'+i+'-'+(j+1)+'.png')});
      }
    }
    console.log('PASS: '+items.length+' 份公开网页实卡与侧栏逐格一致。');
  }finally{await browser.close();}
}
async function main(){
  negatives();sample();const args=process.argv.slice(2),i=args.indexOf('--worker'),bin=i<0?null:fs.realpathSync(args[i+1]);
  const xs=[shot,padded,mixedCap,lone,otherFlag,windowCap,tripleCap];
  positives(xs);
  const items=xs.map(x=>pages(x,bin));console.log('PASS: 默认八卡两支，条件标记不跨支，仅目标合并'+(bin?'，原生 worker 逐页一致':'')+'。');
  const f=args.indexOf('--figures');if(f>=0||args.includes('--web'))await web(items,f<0?null:fs.realpathSync(args[f+1]));
}
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
module.exports={shot,padded,mixedCap,windowCap,tripleCap,lone,otherFlag,ctx,input,oracle,audit,stats,side,direct,proofOf,encoded,pages};
