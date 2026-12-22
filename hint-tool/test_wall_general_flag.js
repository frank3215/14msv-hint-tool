'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const C=require('./proof_core'),P=require('./prover');
const values=[0,1,2,3,4,5,6,7,8,11,12,13,14,15,22,23,24,33,111,112,113,122,1111],codes='012345678abcdefghijklmn';
function input(rows,ids,t,v){
  return {N:rows.length,wall:true,rows,evidence:ids.map(cell=>({kind:'clue',cell,value:values[codes.indexOf(rows.join('')[cell])]})),target:{cell:t,value:v}};
}
const partial=['???????','?.?.???','F.b..??','.bFb???','??.????','???????','???????'];
const archived=['........','........','........','....F...','....Fca.','.....b.a','....j...','........'];
const examples=[
  {name:'7647 / 第2轮',input:input(['1.1..','.....','Fc...','..1..','.....'],[0,2,11],15,1),
    note:'开发轨迹原证据。长3用角上1筛起点；单雷支将核心6、7交给另一条1，一张冲突卡排除。'},
  {name:'7615 / 第4轮',input:input(archived,[37,45,47],29,0),
    note:'开发轨迹原证据。长2时44接上36、28，四连上界排除29；另一支向47传54、向37传46空，最后容量不足。'},
  {name:'局部相交',input:input(partial,[24,16,22],15,0),
    note:'长2经30由22配额收尾；短支只把17交给16，不把17–18冒称为接收环的10–17。'},
  {name:'同类收尾',input:input(partial.map((s,i)=>i===2?'F.a..??':s),[24,16,22],15,0),
    note:'接收环改为1+1，两活支分别在22、16用配额收尾，不要求一种收尾用一次。'},
  {name:'四窗口',input:input(['..2..','.....','.Fd.1','.....','.....'],[12,2,14],16,1),
    note:'四个长4起点中，只有11–6–7–8避开16；第四格8使顶部同时见6、7、8，超过2，故保留的三个窗口都经过16。'},
  {name:'四窗口反例',input:input(['..3..','.....','.Fd.1','.....','.....'],[12,2,14],16,1),
    note:'只把顶部2改为3。11–6–7–8可行且16空；另有16雷的兼容摆法。两个方向均不得出证。'},
];
const old6=input(['......','...b..','...bFF','...jk?','.jkF5F','?F?FFF'],[9,15],4,0);
const old8=input(['....1.',...old6.rows.slice(1)],[15,9,4],3,0);
const fourSites=[
  {name:'四格配额 / 4 > 3',input:input(['...F.','..3..','.....','.Fd.a','.....'],[17,7,19],21,1),
    note:'旗16属于长4时，若选唯一避开21的窗口16–11–12–13，则线索7同时看见已插旗的3和窗口的11、12、13。四雷超过3；删去任意一项后仅由该计数不再矛盾。单雷支把13、18、23交给线索19，三雷超过其配额2。'},
  {name:'四格配额 / 仅撤格3的旗',input:input(['.....','..3..','.....','.Fd.a','.....'],[17,7,19],21,1),
    note:'只把格3从F改为未定，线索和目标不变。原被淘汰的四格窗口兼容三条线索，目标21可空，其他窗口仍能令21为雷。'},
];
const pairExamples=[
  {name:'10024 / 第5轮',input:input(['.2...','.....','..cba','...F?','...F2'],[12,13],11,0),
    note:'开发轨迹原证据。短支先把17空交给13，用余段窗口推出8雷，再把8交回12确定11空；长支由旗段端点直接收尾。'},
  {name:'10732 / 第5轮',input:input(['......','.F.3..','.d....','.k....','FbFF..','?a3F..'],[13,19],6,1),
    note:'开发轨迹原证据。两支都交给13的长4窗口，一支留2个起点，另一支留3个；都必须经过6。区别于基线菜单中的非旗长分类。'},
];
const ctx=q=>({...q,clues:q.evidence}),facts=q=>[...q.rows.join('')].map(ch=>ch==='.'?-1:ch==='F'?1:0);
const step=q=>q.evidence.length===2?C.wallCaseStep(ctx(q),facts(q),q.target,{axisKind:'flag-length'}):
  C.wallFlagRelayStep(ctx(q),facts(q),q.target);
const proofOf=(q,s)=>({...ctx(q),facts:facts(q),version:1,mode:'direct',root:{direct:true,steps:[s]}});
const sum=xs=>xs.reduce((n,v)=>n+v,0), sorted=xs=>[...xs].sort((a,b)=>a-b);
const menus=(p,q)=>{const r=p.proveHint(q,{alternatives:true});return r.ok?[r,...r.alternatives]:[];};
const describe=(p,q)=>menus(p,q).map(m=>({method:m.method,type:m.proof.root.steps[0].rule?.type,...p.proofComplexity(m.proof)}));

// Physical S-first clockwise words. No production encoders, ring domains,
// adjacency, quotas, join, solver or geometry are used to compute truth.
const around=[[1,0],[1,-1],[0,-1],[-1,-1],[-1,0],[-1,1],[0,1],[1,1]];
function side(q,cl){
  const n=q.N,r=Math.floor(cl.cell/n),s=cl.cell%n,st=facts(q);
  const sites=around.map(([dy,dx])=>r+dy<0||r+dy>=n||s+dx<0||s+dx>=n?-1:(r+dy)*n+s+dx);
  const all=[],total=sum([...String(cl.value)].map(Number));
  for(let word=0;word<256;word++){
    const bs=Array.from(word.toString(2).padStart(8,'0'),Number);
    if(sum(bs)!==total || sites.some((c,i)=>c<0?bs[i]!==0:st[c]!==-1&&st[c]!==bs[i]))continue;
    const cut=bs.includes(0)?bs.indexOf(0):0;
    const runs=Array.from((bs.slice(cut).concat(bs.slice(0,cut))).join('').matchAll(/1+/g),
      m=>Array.from(m[0],(_,i)=>sites[(cut+m.index+i)%8]));
    const mines=new Set(runs.flat()),shape=Number(sorted(runs.map(z=>z.length)).join(''));
    const wire=sum(sites.map((c,i)=>mines.has(c)?2**((i+5)%8):0));
    all.push({runs,wire,get:c=>+mines.has(c),shape});
  }
  return {id:cl.cell,sites,all,models:all.filter(m=>m.shape===cl.value)};
}
function joins(rings,domains,known=new Map()){
  const entries=[];
  function go(i,st,ms){
    if(i===rings.length){entries.push({st,ms});return;}
    const sites=rings[i].sites.filter(c=>c>=0);
    for(const m of domains[i])if(sites.every(c=>!st.has(c)||st.get(c)===m.get(c))){
      const next=new Map(st);sites.forEach(c=>next.set(c,m.get(c)));go(i+1,next,[...ms,m]);
    }
  }
  go(0,known,[]);return entries;
}
function domain(o,key,flag){return o.models.filter(m=>m.runs.some(p=>p.includes(flag)&&p.length===key));}
function attainable(q,entries){
  const vals=new Set();for(const m of entries)for(const v of [0,1])
    if(!m.st.has(q.target.cell)||m.st.get(q.target.cell)===v)vals.add(v);
  return sorted(vals);
}
function windows(src,flag,n,read){
  const spans=[];
  for(let k=0;k<8;k++){
    const path=Array.from({length:n},(_,i)=>src.sites[(k+i)%8]),ends=[src.sites[(k+7)%8],src.sites[(k+n)%8]];
    if(path.includes(flag)&&path.every(c=>c>=0&&read(c)!==0)&&ends.every(c=>read(c)!==1))spans.push({path,ends});
  }
  return spans;
}
function footprint(ws,src,read){
  const ans=new Map();
  for(const c of src.sites.filter(c=>c>=0&&read(c)===-1))for(const [k,v] of [['path',1],['ends',0]])
    if(ws.every(w=>w[k].includes(c)))ans.set(c,v);
  return ans;
}
function audit(q,s){
  const r=s.rule,flag=r.axis.flag,pair=r.type==='wall-layout-cases';
  const rs=(pair?[r.source,r.other]:[r.source,r.receiver,r.cap]).map(id=>side(q,q.evidence.find(c=>c.cell===id)));
  const src=rs[0],st=facts(q),keys=sorted(new Set(src.models.map(m=>m.runs.find(w=>w.includes(flag)).length))).reverse();
  const info=(pair?C.inspectWallCases:C.inspectWallFlagRelay)(ctx(q),st,r);
  assert(info);assert.deepEqual(r.cases.map(c=>c.key),keys);
  assert.deepEqual(s.conclusions,[{cell:q.target.cell,val:q.target.value}]);
  assert(P.verifyProof(proofOf(q,s)).ok);if(!pair)assert.equal(r.trailKind,'local-bounds');
  const branchCounts=[];
  for(const [i,c] of r.cases.entries()){
    const groups=rs.map((l,j)=>j===0?domain(l,c.key,flag):l.models);
    const joint=joins(rs,groups);branchCounts.push([c.key,groups[0].length,joint.length]);
    assert.equal(c.outcome,joint.length?'goal':'conflict');
    if(joint.length){
      assert.deepEqual(attainable(q,joint),[q.target.value]);
      if(!pair)assert(joint.some(o=>o.ms.every((m,k)=>m.wire===c.support[k])));
    }else assert(!Object.hasOwn(c,'support'));
    const known=new Map(),read=id=>known.get(id)??st[id]??0;
    for(const [j,w] of c.trail.entries()){
      const owner=rs.find(l=>l.id===w.clue),{b}=info.log[i].steps[j],peer=b.geometry?.peer;
      const rings=[owner],domains=[groups[rs.indexOf(owner)]];
      if(peer){
        const p=rs.find(l=>l.id===peer.clue.cell);rings.push(p);domains.push(p.all); // ONLY its total, not its W shape
        const ws=windows(src,flag,c.key,read),kept=ws.filter(({path,ends})=>{
          const vs=p.sites.map(id=>id<0?0:path.includes(id)?1:ends.includes(id)?0:read(id));
          return vs.filter(v=>v===1).length<=peer.total&&vs.filter(v=>v!==0).length>=peer.total;
        });
        const starts=ws=>sorted(ws.map(w=>w.path[0]));
        assert.deepEqual(sorted(b.geometry.windows.map(w=>b.l.ring[w.start])),starts(ws));
        assert.deepEqual(sorted(b.geometry.kept.map(w=>b.l.ring[w.start])),starts(kept));
      }
      const models=joins(rings,domains,known);
      if(w.conflict){assert.equal(j,c.trail.length-1);assert.equal(models.length,0);continue;}
      assert(models.length,'不能从已经无解的前提取格值');
      // Check the whole claimed interval, not just the cell picked from it.
      const scope=b.l.ring.filter((_,i)=>b.mask&(1<<i));
      for(const m of models){const count=sum(scope.map(id=>m.st.get(id)||0));assert(b.lo<=count&&count<=b.hi);}
      for(const cell of w.cells||[w.cell]){
        assert(!known.has(cell)&&st[cell]===-1);
        assert(models.every(m=>m.st.get(cell)===w.val));known.set(cell,w.val);
      }
    }
    if(joint.length)assert.equal(known.get(q.target.cell),q.target.value);
  }
  return branchCounts;
}
const pageScript=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
function pages(q,lib,rule){
  const env={HintProver:lib};vm.runInNewContext(pageScript,env);
  const result=JSON.parse(env.makeSidebarProof(JSON.stringify({...q,cell:q.target.cell})));
  const method=rule?menus(lib,q).find(m=>JSON.stringify(m.proof.root.steps[0].rule)===JSON.stringify(rule))?.method:'雷段分类';
  return result.methods.find(m=>m.name===method).pages;
}
function figures(q,s){
  const r=s.rule,ps=pages(q,P,r),src=side(q,q.evidence.find(c=>c.cell===r.source)),st=facts(q),read=c=>st[c]??0;
  const slots=2+sum(r.cases.map(c=>c.trail.length));
  assert.deepEqual(P.proofComplexity(proofOf(q,s)),{steps:slots,branches:r.cases.length});
  assert.equal(ps.length,slots+1);let ix=1;
  for(const c of r.cases){
    const marked=footprint(windows(src,r.axis.flag,c.key,read),src,read);
    for(const w of c.trail){
      const p=ps[ix++],tiles=p.figure.cells;
      for(const cell of w.cells||(w.cell==null?[]:[w.cell]))marked.set(cell,w.val);
      assert.equal(tiles[r.axis.flag].caseMark,'长'+c.key);
      assert.deepEqual(tiles.flatMap((t,i)=>t.marks.includes('assumed')?[i]:[]),sorted(marked.keys()));
      assert(!tiles.some(t=>t.marks.includes('new')));
      for(const [cell,val] of marked)assert.equal(tiles[cell].text,val?'雷':'空');
      const prose=p.title+p.text.map(t=>t.text).join('');assert(!/NaN|undefined|两环共用整段/.test(prose));
      for(const m of prose.matchAll(/[A-Z]\d*/g))assert.equal(tiles.filter(t=>t.badge===m[0]).length,1);
    }
  }
  assert.deepEqual(ps[ix].figure.cells.flatMap((t,i)=>t.marks.includes('new')?[i]:[]),[q.target.cell]);
  assert(!ps[ix].figure.cells.some(t=>t.caseMark||t.marks.includes('assumed')));
}
function reject(q,s,edit){
  const p=structuredClone(proofOf(q,s));edit(p.root.steps[0].rule,p.root.steps[0],p);assert(!P.verifyProof(p).ok);
}
function baseHistory(baseline){
  for(const [q,n] of [[old6,6],[old8,8]]){
    const old=menus(baseline,q).find(m=>m.method==='雷段分类').proof,now=menus(P,q).find(m=>m.method==='雷段分类').proof;
    assert.equal(old.version,1);assert(P.verifyProof(old).ok);
    assert.deepEqual(old.root,now.root);assert.deepEqual(pages(q,baseline),pages(q,P));
    assert.deepEqual(P.proofComplexity(now),{steps:n,branches:2});
  }
}
function sample(){
  let seed=40361,valid=0,dual=0,dead=0;
  const rand=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
  for(let i=0;i<250;i++){
    const q=structuredClone(examples[rand(5)].input),board=[...q.rows.join('')],ids=q.evidence.map(c=>c.cell);
    const sites=[...new Set(q.evidence.flatMap(c=>side(q,c).sites))].filter(c=>c>=0&&!ids.includes(c)&&c!==q.target.cell);
    const n=1+rand(3);for(let j=0;j<n;j++)board[sites[rand(sites.length)]]='..F?'[rand(4)];
    q.rows=board.join('').match(new RegExp('.{'+q.N+'}','g'));
    const rs=q.evidence.map(c=>side(q,c)),truth=attainable(q,joins(rs,rs.map(l=>l.models)));
    for(const value of [0,1]){
      q.target.value=value;const s=step(q);
      if(truth.length!==1||truth[0]!==value)assert(!s);
      else if(s?.rule.trailKind){audit(q,s);valid++;}
    }
    if(!truth.length)dead++;
    if(truth.length===2)dual++;
  }
  assert(valid&&dual&&dead);return {boards:250,valid,dual,dead};
}
function run(){
  const stats=[];
  for(const {name,input:q} of examples.slice(0,-1)){
    const before=JSON.stringify(q),s=step(q);assert(s,name);stats.push(audit(q,s));figures(q,s);
    assert(menus(P,q).some(m=>m.proof.root.steps[0].rule?.trailKind==='local-bounds'));
    assert.equal(step({...q,target:{...q.target,value:1-q.target.value}}),null);
    for(const drop of q.evidence){
      const sub={...q,evidence:q.evidence.filter(l=>l!==drop)},rs=sub.evidence.map(c=>side(sub,c));
      assert.deepEqual(attainable(sub,joins(rs,rs.map(l=>l.models))),[0,1]);
      assert(!P.proveHint(sub).ok);reject(q,s,(_r,_s,p)=>p.clues=p.clues.filter(c=>c.cell!==drop.cell));
    }
    for(const edit of [r=>r.cases.pop(),r=>r.cases.reverse(),r=>r.cases[0].support.pop(),
      r=>r.cases[0].trail.at(-1).val^=1,(_r,s)=>s.conclusions.push({cell:0,val:1})])reject(q,s,edit);
    assert.equal(JSON.stringify(q),before);
  }
  const [game,,cross,twin,wider,negative]=examples.map(e=>e.input);
  const gs=step(game),grp=gs.rule.cases[1].trail[0];assert.deepEqual(grp.cells,[6,7]);
  for(const cs of [[6],[6,6],[7,6],[6,7,8]])reject(game,gs,r=>r.cases[1].trail[0].cells=cs);
  reject(game,gs,r=>r.cases[1].outcome='goal');reject(game,gs,r=>r.cases[1].trail.pop());
  reject(game,gs,r=>r.cases[1].support=r.cases[0].support);
  assert.equal(step(cross).rule.source,24);
  const [a,b,d]=cross.evidence.map(c=>side(cross,c));
  const short=joins([a,b,d],[domain(a,1,23),b.models,d.models]);
  assert(short.length&&short.every(o=>[a,b].every((_,i)=>String(sorted(o.ms[i].runs.find(z=>z.length===2)))===(i?'10,17':'17,18'))));
  assert.deepEqual(step(twin).rule.cases.map(c=>c.trail.at(-1).via),['total','total']);
  const wide=step(wider),info=C.inspectWallFlagRelay(ctx(wider),facts(wider),wide.rule),g=info.log[0].steps[0].b.geometry;
  assert.equal(g.windows.length,4);assert.equal(g.kept.length,3);assert.deepEqual(sorted(g.rejected[0].mines),[6,7,8]);
  const rs=negative.evidence.map(c=>side(negative,c)),joint=joins(rs,rs.map(l=>l.models));
  assert.deepEqual(attainable(negative,joint),[0,1]);
  assert(joint.some(o=>o.st.get(16)===0&&o.ms[0].runs.some(z=>String(sorted(z))==='6,7,8,11')));
  for(const v of [0,1]){
    const q={...negative,target:{cell:16,value:v}};assert.equal(step(q),null);assert.match(P.proveHint(q).error,/反例/);
  }
  reject(wider,wide,r=>r.cases[0].trail[0].via='span:anchor:4:14:run');
  const [four,loose]=fourSites.map(e=>e.input),fs=step(four);audit(four,fs);figures(four,fs);
  const block=C.inspectWallFlagRelay(ctx(four),facts(four),fs.rule).log[0].steps[0].b.geometry;
  assert.equal(block.windows.length,4);assert.equal(block.kept.length,3);assert.equal(block.peer.total,3);
  assert.deepEqual(sorted(block.rejected[0].mines),[3,11,12,13]);assert.deepEqual(fs.rule.cases[1].trail[0].cells,[13,18,23]);
  const owners=loose.evidence.map(c=>side(loose,c)),both=joins(owners,owners.map(l=>l.models));
  assert.deepEqual(attainable(loose,both),[0,1]);
  assert(both.some(o=>o.st.get(21)===0&&[11,12,13,16].every(c=>o.ms[0].get(c))&&o.st.get(3)===0));
  for(const value of [0,1]){
    const q={...loose,target:{cell:21,value}};assert(!step(q));assert.match(P.proveHint(q).error,/反例/);
  }
  for(const {input:q} of pairExamples){const s=step(q);assert(s);stats.push(audit(q,s));figures(q,s);}
  const sampled=sample();
  const baseline=process.argv[2]&&require(path.resolve(process.argv[2]));
  if(baseline)baseHistory(baseline);
  console.log('通过：正式输入、按物理格独立连接、逐卡界限及卡图、四候选正反、篡改重放'+(baseline?'、两份历史 v1 卡图完全相同':'')+'。',sampled);
  return stats;
}
if(require.main===module)run();
module.exports={examples,pairExamples,fourSites,old6,old8,side,joins,attainable,step,audit,describe,sample,run};
