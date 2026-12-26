'use strict';
// Exact A/B/C inputs were encoded from the issue snapshot
// issue-2-update-1798262297.json (SHA256 95b81ce06e0a07bc71b6327910aae396becdf2ed718f2fe9bd8725f63d7b510a).
// They keep the issue target/evidence and board facts; no total-mine number
// is added to evidence. The fourth case is a production-found generalization
// with different clue readings, board size, upper bound and target value.
const assert=require('node:assert/strict');
const P=require('./prover'), E=require('./engine'), Core=require('./proof_core');
const UNK=-1, SAFE=0, MINE=1;

const A={N:7,wall:true,
  rows:['...a...','.g.....','...c...','.c.....','.c.....','...1...','.......'],
  evidence:[{kind:'clue',cell:29,value:13},{kind:'clue',cell:38,value:1}],
  target:{cell:35,value:1}};
const B={N:7,wall:true,
  rows:['...a...','.g.....','...c...','.c.....','Fc.....','F..1...','.......'],
  evidence:[{kind:'clue',cell:3,value:11},{kind:'clue',cell:8,value:23},{kind:'clue',cell:22,value:13}],
  target:{cell:16,value:1}};
const C={N:7,wall:true,
  rows:['...a...','.g.....','..Fc...','.c.....','Fc.....','F..1...','.......'],
  evidence:[{kind:'clue',cell:22,value:13},{kind:'clue',cell:29,value:13}],
  target:{cell:30,value:0}};
const G={N:6,wall:true,
  rows:['...?F?','.bFja1','b.....','.F....','.....?','.?F...'],
  evidence:[{kind:'clue',cell:7,value:12},{kind:'clue',cell:9,value:111}],
  target:{cell:13,value:0}};
// Production-found multi-kept branch example: default P.proveHint returns the
// shared-structure relay, one branch has two kept joint arrangements, and the
// varying cells must stay this board's choice (blue dashed) rather than new.
const M={N:7,wall:true,
  rows:['....F..','...cF..','.......','...gF..','...F...','.......','.......'],
  evidence:[{kind:'clue',cell:24,value:23},{kind:'clue',cell:10,value:13}],
  target:{cell:17,value:0}};

const coord=(N,c)=>`(${Math.floor(c/N)+1},${c%N+1})`;
const plain=html=>html.replace(/<br\s*\/?>/gi,' ').replace(/<[^>]*>/g,'')
  .replace(/&amp;/g,'&').replace(/&lt;/g,'<').replace(/&gt;/g,'>').replace(/&quot;/g,'"').replace(/&#39;/g,"'");
const stateOf=proof=>Array.from(Core.parseRows(proof.N,proof.rows,true));
const clueOf=(proof,cell)=>proof.clues.find(c=>c.cell===cell);
const readingLengths=value=>[...String(value)].map(Number).sort((a,b)=>a-b);
const pop=n=>{let k=0;while(n){n&=n-1;k++;}return k;};
const comb=(n,k)=>{let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return Math.round(r);};

function localDomain(proof,state,cell){
  const clue=clueOf(proof,cell);
  const ring=E.wallRing(proof.N,proof.N,cell);
  const cells=[...new Set(ring.filter(c=>c>=0&&state[c]===UNK))].sort((a,b)=>a-b);
  const bits=cells.map(c=>1<<ring.indexOf(c));
  const masks=[...new Set(E.wallDomain(ring,clue.value,state).map(m=>{
    let out=0; bits.forEach((b,i)=>{if(b&&(m&b))out|=1<<i;}); return out;
  }))].sort((a,b)=>a-b);
  return {clue,ring,cells,masks};
}
function project(cells,mask,subset){
  let out=0; subset.forEach((c,i)=>{if(cells.includes(c)&&(mask&(1<<cells.indexOf(c))))out|=1<<i;}); return out;
}
function joinMasks(a,b){
  const cells=[...new Set([...a.cells,...b.cells])].sort((x,y)=>x-y), out=new Set();
  for(const ma of a.masks)for(const mb of b.masks){
    let ok=true,m=0;
    for(let i=0;i<cells.length;i++){
      const c=cells[i], va=a.cells.includes(c)?((ma>>a.cells.indexOf(c))&1):undefined,
        vb=b.cells.includes(c)?((mb>>b.cells.indexOf(c))&1):undefined;
      if(va!==undefined&&vb!==undefined&&va!==vb){ok=false;break;}
      if(va!==undefined?va:vb)m|=1<<i;
    }
    if(ok)out.add(m);
  }
  return {cells,masks:[...out].sort((x,y)=>x-y)};
}
function factValue(fact,state,valueAt){
  if(fact.kind==='count'){
    let n=0; for(const c of fact.cells){const v=valueAt(c); if(v<0)return null; n+=v;}
    return fact.lo<=n&&n<=fact.hi;
  }
  if(fact.kind==='exclude'){
    let sub=0; fact.cells.forEach((c,i)=>{if(valueAt(c))sub|=1<<i;});
    return sub!==fact.mask;
  }
  if(fact.kind==='same'){
    let n=0; for(const c of fact.cells){const v=valueAt(c); if(v<0)return null; n+=v;}
    return n===0||n===fact.cells.length;
  }
  return null;
}
function maskAllows(fact,state,cells,mask){
  return factValue(fact,state,c=>cells.includes(c)?((mask>>cells.indexOf(c))&1):(state[c]===MINE?1:state[c]===SAFE?0:-1))===true;
}
function windowsOf(proof,state,clueCell,priorFact){
  const dom=localDomain(proof,state,clueCell), lengths=readingLengths(dom.clue.value),
    maxLen=Math.max(...lengths), ring=dom.ring, windows=[], seen=new Set();
  for(let i=0;i<8;i++){
    if(maxLen===8&&i>0)break;
    const span=Array.from({length:maxLen},(_,k)=>ring[(i+k)&7]);
    if(span.some(c=>c<0||state[c]===SAFE))continue;
    const before=ring[(i+7)&7], after=ring[(i+maxLen)&7];
    const isMine=(mask,c)=>c>=0&&(state[c]===MINE||(dom.cells.includes(c)&&(mask&(1<<dom.cells.indexOf(c)))!==0));
    const completions=dom.masks.filter(m=>span.every(c=>isMine(m,c))&&
      (before<0||state[before]===SAFE||!isMine(m,before))&&
      (after<0||state[after]===SAFE||!isMine(m,after)));
    if(!completions.length)continue;
    const key=span.slice().sort((a,b)=>a-b).join(',');
    if(seen.has(key))continue; seen.add(key);
    const keptCompletions=completions.filter(m=>maskAllows(priorFact,state,dom.cells,m));
    windows.push({span,completions,keptCompletions,kept:keptCompletions.length>0});
  }
  return windows;
}
function localCards(html){
  const parts=html.split('<div data-proof-number="').slice(1);
  return parts.filter(p=>/^[0-9]+" class="pstep pwall-local-card/.test(p)).map(p=>{
    const statusPages=p.split('data-arrangement-status="').slice(1);
    const boards=statusPages.map(seg=>{
      const status=seg.slice(0,seg.indexOf('"'));
      const cells=[...seg.matchAll(/<div class="([^"]*)" style="grid-row:(\d+);grid-column:(\d+)[^"]*"[^>]*>([\s\S]*?)<\/div>/g)]
        .map(m=>({cls:m[1],r:+m[2],c:+m[3],text:plain(m[4]),raw:m[4]}));
      return {status,cells};
    });
    const captions=[...p.matchAll(/class="pwall-local-board-cap"[^>]*>([\s\S]*?)<\/div>/g)].map(m=>plain(m[1]));
    const contextStart=p.indexOf('pwall-local-context');
    let context=null;
    if(contextStart>=0){
      const end=p.indexOf('pwall-local-prose',contextStart);
      const slice=p.slice(contextStart,end>0?end:p.length);
      const cells=[...slice.matchAll(/<div class="([^"]*)" style="grid-row:(\d+);grid-column:(\d+)[^"]*"[^>]*>([\s\S]*?)<\/div>/g)]
        .map(m=>({cls:m[1],r:+m[2],c:+m[3],text:plain(m[4])}));
      context=cells;
    }
    return {
      html:p,boards,context,
      captions,
      statuses:boards.map(b=>b.status),
      contexts:(p.match(/class="pwall-local-context"/g)||[]).length,
      pfigs:(p.match(/class="pfig"/g)||[]).length,
      hasFullFig:/class="pstep-fig"/.test(p),
    };
  });
}
function verifyExcludedCaptions(cards,label){
  for(const [i,card] of cards.entries()){
    assert.equal(card.captions.length,card.boards.length,`${label} card ${i+1}: one caption per local board`);
    for(const [j,b] of card.boards.entries()){
      if(b.status!=='excluded')continue;
      const cap=card.captions[j];
      assert(cap&&cap.length>=10,`${label} card ${i+1} excluded board ${j+1}: caption must be present`);
      assert(!/^排除[^：]*（红框[=为]冲突格）$/.test(cap),`${label}: generic-only excluded caption`);
      assert(cap.includes('红框'),`${label} card ${i+1} excluded board ${j+1}: caption names red-frame cells`);
      assert(/(连成长?\s*\d+|超过读数最长\s*\d+|这里红框|连成长|要求 .* 为(雷|空)|总是恰有|雷位只能是|均为空|超过上限)/.test(cap),
        `${label} card ${i+1} excluded board ${j+1}: caption must state a concrete conflict, got: ${cap}`);
      assert(!/undefined|NaN/.test(cap));
      const bad=b.cells.filter(c=>c.cls.split(/\s+/).includes('bad'));
      assert(bad.length>0,`${label} card ${i+1} excluded board ${j+1}: has red-frame cells`);
      let unlettered=0,unletteredFlags=0;
      for(const c of bad){
        const m=c.raw.match(/<span class="pbadge">([^<]+)<\/span>/);
        if(m) assert(cap.includes(m[1]),`${label} card ${i+1} excluded board ${j+1}: caption covers red-frame cell ${m[1]}`);
        else {unlettered++; if(c.cls.split(/\s+/).includes('flag')||c.cls.split(/\s+/).includes('mine')&&c.text.includes('⚑'))unletteredFlags++;}
      }
      if(unlettered){
        const coords=[...new Set(cap.match(/\(\d+,\d+\)⚑?/g)||[])];
        assert(coords.length>=unlettered,`${label} card ${i+1} excluded board ${j+1}: caption coordinates cover all ${unlettered} unlettered red-frame cells`);
        if(unletteredFlags) assert(coords.filter(x=>x.endsWith('⚑')).length>=unletteredFlags,
          `${label} card ${i+1} excluded board ${j+1}: known-flag fallback marks ⚑`);
      }
    }
  }
}
function verifyStateOrder(cards,label){
  for(const [i,card] of cards.entries()){
    assert.equal(card.hasFullFig,false,`${label} card ${i+1} must not use a full-board .pstep-fig`);
    assert.equal(card.contexts,1,`${label} card ${i+1} has one before/context board`);
    const target=card.context.find(c=>c.cls.includes('target'));
    if(target){
      const derived=target.cls.includes('new');
      if(!derived) assert(target.text.endsWith('!')&&!/雷|空/.test(target.text),
        `${label} card ${i+1} context target must stay unknown (!), got ${target.text}`);
    }
    for(const b of card.boards){
      const t=b.cells.find(c=>c.cls.includes('target'));
      if(!t)continue;
      if(b.status==='excluded') assert(!t.cls.includes('new'),`${label} excluded board must not paint target as derived: ${t.text}`);
      if(b.status==='kept') assert(t.cls.includes('new'),`${label} kept board should mark derived target, got ${t.text}/${t.cls}`);
    }
  }
}
function assertSameSource(proof,text,html,label){
  assert(!/[\u0001\u0002]|undefined|NaN/.test(text+html),`${label}: no template leaks`);
  assert(!/<table/i.test(html)&&!/<table/i.test(text),`${label}: no full truth table`);
  for(const clue of proof.clues){
    const reading=readingLengths(clue.value).map(String).join(' ');
    assert(text.includes(reading),`${label}: text should include clue reading ${reading}`);
    assert(plain(html).includes(reading)||/wall-segments/.test(html),`${label}: HTML should render clue reading ${reading}`);
  }
  const expected=proof.target.cell;
  assert(text.includes(coord(proof.N,expected)),`${label}: text names target coordinate`);
}

function runExample(name,input){
  const r=P.proveHint(input,{alternatives:true});
  assert.ok(r.ok,`${name}: production proveHint must find a proof: ${r.error||''}`);
  const candidates=[{method:r.method,proof:r.proof,traits:r.traits},...(r.alternatives||[])];
  const chosen=candidates.find(entry=>entry.proof.root?.steps?.[0]?.rule?.type==='wall-chain' &&
    entry.proof.root.steps[0].rule.ops?.length===2);
  assert.ok(chosen,`${name}: production candidates include the two-op wall-chain local-arrangement proof`);
  const q=chosen.proof;
  assert.equal(q.root.steps[0].rule.type,'wall-chain',name);
  assert.equal(q.root.steps.length,1,name);
  assert.deepEqual(q.target,input.target,name);
  assert.deepEqual(q.clues.map(c=>[c.cell,c.value]).sort(),input.evidence.map(c=>[c.cell,c.value]).sort(),
    `${name}: proof uses only the original minimal evidence clues`);
  assert.ok(P.verifyProof(JSON.parse(JSON.stringify(q))).ok,`${name}: public verifyProof replay`);
  const d=P.proveHint(input);
  assert.ok(d.ok,`${name}: default production entry also succeeds`);
  assert.ok(P.verifyProof(JSON.parse(JSON.stringify(d.proof))).ok,`${name}: default proof public replay`);
  const text=P.renderProofText(q,input), html=P.renderProofHtml(q,input);
  assert(!/总雷|全盘.*20|剩余\s*20/.test(text),`${name}: must not introduce total-mine evidence`);
  assertSameSource(q,text,html,name);
  const cards=localCards(html);
  assert.ok(cards.length>=2,`${name}: local arrangement cards`);
  verifyStateOrder(cards,name);
  verifyExcludedCaptions(cards,name);
  return {q,state:stateOf(q),text,html,cards,defaultProof:d.proof};
}

// ---- A: upper bound + 5 windows (2 conflict, 3 kept, all kept contain target) ----
{
  const {q,state,text,html,cards}=runExample('A',A);
  const [op0,op1]=q.root.steps[0].rule.ops;
  const c0=clueOf(q,op0.clues[0]), c1=clueOf(q,op1.clues[0]);
  const over=comb(op0.fact.cells.length,op0.fact.hi+1);
  const wins=windowsOf(q,state,c1.cell,op0.fact);
  assert.equal(over,1); assert.equal(wins.length,5);
  assert.equal(wins.filter(w=>w.kept).length,3); assert.equal(wins.filter(w=>!w.kept).length,2);
  for(const w of wins.filter(w=>w.kept)){
    assert(w.span.includes(q.target.cell),'A: every kept window contains target');
    assert(w.keptCompletions.every(m=>((m>>localDomain(q,state,c1.cell).cells.indexOf(q.target.cell))&1)===1));
  }
  for(const w of wins.filter(w=>!w.kept)){
    const hit=op0.fact.cells.filter(c=>w.span.includes(c)||state[c]===MINE).length;
    assert(hit>op0.fact.hi,'A: every excluded window directly exceeds the prior upper bound');
  }
  assert.equal(cards.length,2);
  assert.deepEqual(cards.map(c=>c.statuses.slice().sort()),
    [[...Array(over).fill('excluded')].sort(),[...Array(wins.filter(w=>w.kept).length).fill('kept'),...Array(wins.filter(w=>!w.kept).length).fill('excluded')].sort()]);
  assert.equal(cards[0].contexts,1); assert.equal(cards[1].contexts,1);
  assert(text.includes('共 5 个')&&text.includes('2 个窗口')&&text.includes('其余 3 个窗口'));
  for(const w of wins) assert(text.includes('长段占 '+w.span.map(c=>coord(q.N,c)).join('、')),'A: each actual window span appears in text');
  const titleHtml=plain(html);
  assert(titleHtml.includes('至多有 1 颗雷'));
  assert(html.includes('class="pc mine target new'),'A: kept windows mark the derived target mine');
  assert(!html.includes('class="pc safe target new'),'C/G-style empty target marking is absent in A');
  const maxA=Math.max(...readingLengths(c0.value)), runA=maxA+1;
  assert(cards[0].captions[0].includes(`连成长 ${runA} 雷段，超过读数最长 ${maxA} 格`),
    'A: excluded upper-bound board caption states the actual run conflict');
  assert(text.includes(`连成长 ${runA} 雷段，超过读数最长 ${maxA} 格`));
}

// ---- B: no 8-joint table; upper bound, two-arc bound, pair subtraction, 2-premise implication, target ----
{
  const {q,state,text,html,cards}=runExample('B',B);
  const [op0,op1]=q.root.steps[0].rule.ops;
  const over=comb(op0.fact.cells.length,op0.fact.hi+1);
  const reasons=Core.WallChain.reasons(q,state,op1,[op0.fact]);
  const arcFact=reasons.flat().find(f=>f.kind==='count'&&f.lo>0);
  const impFact=reasons.flat().find(f=>f.kind==='exclude');
  assert.ok(arcFact&&impFact,'B: reasons expose arc lower bound and exclude implication');
  const arcClue=q.root.steps[0].rule.ops[1].clues.map(c=>clueOf(q,c))
    .find(c=>reasons[op1.clues.indexOf(c.cell)].some(f=>f.kind==='count'&&f.lo>0));
  const impClue=q.root.steps[0].rule.ops[1].clues.map(c=>clueOf(q,c))
    .find(c=>reasons[op1.clues.indexOf(c.cell)].some(f=>f.kind==='exclude'));
  const domArc=localDomain(q,state,arcClue.cell);
  const G=arcFact.cells.slice().sort((a,b)=>a-b);
  const H=domArc.ring.filter(c=>c>=0&&!G.includes(c));
  assert.equal(G.length,4); assert.equal(H.length,4);
  assert(domArc.masks.every(m=>pop(project(domArc.cells,m,G))>=arcFact.lo));
  const G0=op0.fact.cells.slice().sort((a,b)=>a-b);
  const G2=G.filter(c=>!G0.includes(c));
  const pairBound=arcFact.lo-op0.fact.hi;
  assert.deepEqual(G2,[15,16]); assert.equal(pairBound,1);
  const domImp=localDomain(q,state,impClue.cell);
  const [a,b]=impFact.cells;
  const Pcell=impFact.mask===1?a:b, Qcell=impFact.mask===1?b:a;
  assert.equal(Qcell,q.target.cell);
  const premise=domImp.masks.filter(m=>(m>>domImp.cells.indexOf(Pcell))&1);
  assert.equal(premise.length,2);
  assert(premise.every(m=>(m>>domImp.cells.indexOf(Qcell))&1));
  assert(domArc.masks.every(m=>{
    const dom=localDomain(q,state,arcClue.cell);
    return pop(project(dom.cells,m,H))<=Math.max(...readingLengths(arcClue.value));
  }));
  assert.equal(cards.length,5);
  assert.equal(cards[0].statuses.length,over);
  assert.equal(cards[1].statuses.length,2);
  assert.equal(cards[2].statuses.length,0);
  assert.equal(cards[3].statuses.length,premise.length);
  assert.equal(cards[4].statuses.length,0);
  for(const c of cards) assert(c.statuses.length<=3,'B: no card enumerates 8 joint layouts');
  assert(!/8\s*种|八种|全部\s*8/.test(text+' '+plain(html)),'B: eight joint layouts must not be listed');
  assert(!text.includes('八行')&&!plain(html).includes('八行'));
  assert(text.includes('两边对得上')||text.includes('保留摆法')||text.includes('全部列出'));
  assert(text.includes('共 2 种')&&text.includes('只列'));
  assert(text.includes('至少有 1 颗雷')&&text.includes('至少有 2 颗雷'));
  for(const c of [3]) for(const card of [cards[3]]) assert(card.statuses.every(s=>s==='kept'));
  assert(/class="[^"]*\btarget\b[^"]*\bnew\b/.test(html)&&/class="[^"]*\bassumed\b/.test(html));
  assert(cards[1].statuses.every(s=>s==='excluded'));
  assert(text.includes('长 4 雷段')||text.includes('长 4 段'));
  const maxB=Math.max(...readingLengths(arcClue.value)), runB=maxB+1;
  for(const cap of cards[1].captions){
    assert(cap.includes(`连成长 ${runB} 雷段，超过读数最长 ${maxB} 格`),'B: arc excluded caption gives the actual run conflict');
    assert(cap.includes('红框：'));
  }
  assert(text.includes(`连成长 ${runB} 雷段，超过读数最长 ${maxB} 格`));
}

// ---- C: gap-1 branch reduction without 4x5 pair listing ----
{
  const {q,state,text,html,cards}=runExample('C',C);
  const [op0,op1]=q.root.steps[0].rule.ops;
  const clues=[op0.clues[0],op0.clues[1]].map(c=>clueOf(q,c));
  let info=null;
  for(const R of clues){
    const O=clues.find(c=>c!==R);
    const domR=localDomain(q,state,R.cell), domO=localDomain(q,state,O.cell);
    const lengths=readingLengths(R.value);
    const ring=domR.ring;
    const flag=(c,i)=>c>=0&&state[c]===MINE;
    // cyclic flag runs on the R ring
    const truth=ring.map(flag);
    const runs=[];
    if(truth.every(Boolean)) runs.push(ring.slice());
    else for(let i=0;i<8;i++){
      if(truth[i]&&!truth[(i+7)&7]){
        const run=[]; let j=i; while(truth[j]){run.push(ring[j]);j=(j+1)&7;}
        runs.push(run);
      }
    }
    for(const block of runs){
      const L=block.length;
      if(!L||lengths.includes(L))continue;
      const longer=lengths.filter(x=>x>=L).sort((a,b)=>a-b);
      if(longer.length!==1||longer[0]!==L+1)continue;
      const T=longer[0];
      const i0=ring.indexOf(block[0]), i1=ring.indexOf(block[block.length-1]);
      const ends=[ring[(i0+7)&7],ring[(i1+1)&7]];
      if(ends.some(c=>c<0||state[c]!==UNK||!domR.cells.includes(c)))continue;
      const patterns=new Set(domR.masks.map(m=>`${(m>>domR.cells.indexOf(ends[0]))&1}${(m>>domR.cells.indexOf(ends[1]))&1}`));
      if(patterns.size!==2||!patterns.has('10')||!patterns.has('01'))continue;
      const oRing=E.wallRing(q.N,q.N,O.cell);
      const shared=ends.filter(e=>oRing.includes(e));
      if(!shared.length)continue;
      info={R,O,domR,domO,block,L,T,ends,shared,e:shared[0],eOther:ends.find(x=>x!==shared[0]),
        op0,domOcells:domO.cells};
      break;
    }
    if(info)break;
  }
  assert.ok(info,'C: production certificate has a gap-1 flag-run branch structure');
  assert.equal(info.T-info.L,1);
  assert.equal(op1.clues.length,1); assert.equal(op1.clues[0],info.O.cell);
  const target=q.target.cell;
  assert(E.wallRing(q.N,q.N,info.O.cell).includes(target));
  assert.deepEqual(info.ends.slice().sort((a,b)=>a-b),[21,36]);
  assert.equal(info.e,21); assert.equal(info.eOther,36);
  assert.equal(info.L,2); assert.equal(info.T,3);
  const sharedCells=info.domR.cells.filter(c=>info.domO.cells.includes(c));
  const fact=op0.fact;
  const branches=[];
  for(const val of [1,0]){
    const Rmasks=info.domR.masks.filter(m=>((m>>info.domR.cells.indexOf(info.e))&1)===val);
    assert(Rmasks.length&&!Rmasks.some(m=>((m>>info.domR.cells.indexOf(info.eOther))&1)===val));
    const Omasks=info.domO.masks.filter(m=>{
      if(info.domO.cells.includes(info.e)&&((m>>info.domO.cells.indexOf(info.e))&1)!==val)return false;
      if(info.domO.cells.includes(info.eOther)&&((m>>info.domO.cells.indexOf(info.eOther))&1)!==1-val)return false;
      return true;
    });
    assert(Omasks.length);
    const joint=joinMasks({cells:info.domR.cells,masks:Rmasks},{cells:info.domO.cells,masks:Omasks});
    const kept=joint.masks.filter(m=>maskAllows(fact,state,joint.cells,m));
    assert(kept.length===1,'C: each branch has one kept joint arrangement from certificate data');
    const Rkeys=new Set(Rmasks.map(m=>sharedCells.map(c=>(m>>info.domR.cells.indexOf(c))&1).join('')));
    const Okeys=new Set(Omasks.map(m=>sharedCells.map(c=>(m>>info.domO.cells.indexOf(c))&1).join('')));
    const sideO=Omasks.length>=Rmasks.length;
    const xKeptKeys=sideO?Rkeys:Okeys, otherKeptKeys=sideO?Okeys:Rkeys;
    const xMasks=sideO?Omasks:Rmasks, otherMasks=sideO?Rmasks:Omasks;
    const xCells=sideO?info.domO.cells:info.domR.cells, otherCells=sideO?info.domR.cells:info.domO.cells;
    const keyOf=(cells,m)=>sharedCells.map(c=>cells.includes(c)?((m>>cells.indexOf(c))&1):0).join('');
    const excludedCount=xMasks.filter(m=>!xKeptKeys.has(keyOf(xCells,m))).length;
    const otherCount=otherMasks.filter(m=>!otherKeptKeys.has(keyOf(otherCells,m))).length;
    branches.push({val,Rmasks,Omasks,joint,kept,excludedCount,otherCount});
  }
  assert.equal(branches.length,2);
  assert.equal(cards.length,4);
  for(let i=0;i<2;i++){
    const b=branches[i], card=cards[i];
    assert.equal(card.statuses.filter(s=>s==='kept').length,b.kept.length);
    const expectedExcluded=b.excludedCount+b.otherCount;
    assert.equal(card.statuses.filter(s=>s==='excluded').length,expectedExcluded);
    assert.equal(card.statuses.length,b.kept.length+expectedExcluded);
    assert.equal(card.captions.length,card.statuses.length);
    assert(text.includes(`其余 ${expectedExcluded} 种排除`),'C: branch summary counts come from actual domains');
    assert(text.includes('保留摆法 1'));
  }
  assert(branches.some(b=>b.otherCount>0),'C: the third excluded arrangement comes from the other clue side');
  assert(!text.includes('另：'),'C: third excluded arrangement is shown as a board, not only prose');
  const paired=info.domR.masks.length*info.domO.masks.length;
  const branchBoards=cards[0].statuses.length+cards[1].statuses.length;
  assert(paired>branchBoards,'C: branch cards must not list the full 4x5/domain pairing product');
  assert(text.includes('只差 1 格')&&text.includes('长 3 段固定在'));
  assert(text.includes(coord(q.N,info.e))&&text.includes(coord(q.N,info.eOther)));
  assert(text.includes('中恰有 1 颗雷')&&plain(html).includes('蓝区中恰有 1 颗雷'));
  // op0 shared-structure conclusion card (no layout boards)
  assert.equal(cards[2].statuses.length,0);
  assert.equal(cards[2].contexts,1);
  assert(text.includes('至多有 1 颗雷')&&plain(html).includes('至多有 1 颗雷'));
  // op1 window card from the other clue (the one in op1), with prior shared bound
  const domO=localDomain(q,state,info.O.cell);
  const prior=op0.fact;
  const wins=windowsOf(q,state,info.O.cell,prior);
  assert.equal(wins.length,4);
  assert.equal(wins.filter(w=>w.kept).length,3);
  assert.equal(wins.filter(w=>!w.kept).length,1);
  for(const w of wins.filter(w=>w.kept)) for(const m of w.keptCompletions)
    assert.equal((m>>domO.cells.indexOf(target))&1,0,'C: kept windows force target empty');
  const ex=wins.filter(w=>!w.kept)[0];
  const hit=prior.cells.filter(c=>ex.span.includes(c)).length;
  assert(hit>prior.hi,'C: excluded window directly exceeds shared upper bound');
  assert.equal(cards[3].statuses.filter(s=>s==='kept').length,3);
  assert.equal(cards[3].statuses.filter(s=>s==='excluded').length,1);
  assert(text.includes('共 4 个')&&text.includes('其中 1 个窗口'));
  assert(/class="[^"]*\bsafe\b[^"]*\btarget\b[^"]*\bnew\b/.test(html),'C: kept windows mark derived target empty');
  assert(/class="[^"]*\bmine\b[^"]*\btarget\b[^"]*\bbad\b/.test(html),'C: excluded window marks target conflict');
}

// ---- G: production-found generalization; changed conditions participate ----
{
  const r=runExample('G',G);
  const {q,state,text,html,cards,defaultProof}=r;
  assert.equal(q.N,6); assert.notEqual(q.N,A.N);
  const [op0,op1]=q.root.steps[0].rule.ops;
  assert.equal(op0.fact.hi,0); assert.notEqual(op0.fact.hi,1);
  assert.deepEqual(op0.fact.cells,[2,14]);
  const c0=clueOf(q,op0.clues[0]), c1=clueOf(q,op1.clues[0]);
  assert.equal(c0.value,111); assert.equal(c1.value,12);
  assert.equal(Math.max(...readingLengths(c1.value)),2);
  assert.equal(q.target.cell,13); assert.equal(q.target.value,0);
  const over=comb(op0.fact.cells.length,op0.fact.hi+1);
  assert.equal(over,2);
  const wins=windowsOf(q,state,c1.cell,op0.fact);
  assert.equal(wins.length,4);
  assert.equal(wins.filter(w=>w.kept).length,2);
  assert.equal(wins.filter(w=>!w.kept).length,2);
  for(const w of wins.filter(w=>w.kept)) for(const m of w.keptCompletions)
    assert.equal((m>>localDomain(q,state,c1.cell).cells.indexOf(q.target.cell))&1,0);
  for(const w of wins.filter(w=>!w.kept)){
    const hit=op0.fact.cells.filter(c=>w.span.includes(c)).length;
    assert(hit>op0.fact.hi);
  }
  assert.deepEqual(cards.map(c=>c.statuses.slice().sort()),
    [[...Array(over).fill('excluded')].sort(),
     [...Array(wins.filter(w=>w.kept).length).fill('kept'),...Array(wins.filter(w=>!w.kept).length).fill('excluded')].sort()]);
  assert.equal(cards.length,2);
  assert(text.includes('1 1 1')&&text.includes('1 2'));
  assert(text.includes('均为空')&&text.includes('共 4 个')&&text.includes('其中 2 个窗口'));
  assert(text.includes('这里 (1,3) 是雷（1 颗）')||text.includes('是雷（1 颗）'));
  assert(/class="[^"]*\bsafe\b[^"]*\btarget\b[^"]*\bnew\b/.test(html));
  const maxG=Math.max(...readingLengths(clueOf(q,op0.clues[0]).value)), runG=maxG+1;
  const readingG=readingLengths(clueOf(q,op0.clues[0]).value).map(String).join(' ');
  assert.equal(cards[0].captions.length,over);
  for(const cap of cards[0].captions){
    assert(cap.includes(`「${readingG}」`),'G: excluded upper-bound caption names the real clue reading');
    assert(cap.includes(`连成长 ${runG} 雷段，超过读数最长 ${maxG} 格`),'G: caption states actual run conflict');
    assert(cap.includes('红框：'));
    assert(cap.includes('(2,3)⚑'),'G: flagged conflict cell uses coordinate+flag fallback');
  }
  assert(cards[0].captions.some(c=>c.includes('(1,3)')));
  assert(cards[0].captions.some(c=>c.includes('(3,3)')));
  assert(text.includes(`连成长 ${runG} 雷段，超过读数最长 ${maxG} 格`));
  assert(text.includes('(2,3)⚑'));
  for(const clue of G.evidence){
    const only=P.proveHint({...G,evidence:[clue]},{alternatives:true});
    assert.equal(only.ok,false,`G: single clue ${clue.cell} must not derive the target`);
    assert.match(only.error,/反例/);
  }
  assert.equal(P.verifyProof(JSON.parse(JSON.stringify(defaultProof))).ok,true);
  assert.ok(html.includes('pwall-local-card'));
  // The changed clue readings/bound/window count really appear in the
  // generated output; none of A/B/C's target/clue constellation does.
  for(const w of wins) assert(text.includes('长段占 '+w.span.map(c=>coord(q.N,c)).join('、')));
  assert(!text.includes('(6,4)')&&!text.includes('(6,1)')&&!text.includes('(5,3)'));
}

// ---- M: production multi-kept branch; varying cells stay choices, constants new ----
{
  const r=runExample('M',M);
  const {q,text,html,cards,defaultProof}=r;
  const [op0,op1]=q.root.steps[0].rule.ops;
  assert.equal(op0.kind,'shared-structure');
  assert.equal(op0.fact.lo,0); assert(op0.fact.hi<op0.fact.cells.length);
  assert.equal(op1.clues.length,1); assert.equal(op1.fact.cells[0],q.target.cell);
  const multiCards=cards.slice(0,2).filter(c=>c.statuses.filter(s=>s==='kept').length>=2);
  assert(multiCards.length>=1,'M: production certificate has a multi-kept branch');
  const card=multiCards[0], keptBoards=card.boards.filter(b=>b.status==='kept');
  assert(keptBoards.length>=2);
  const positions=new Map();
  for(const b of keptBoards) for(const cell of b.cells){
    const tokens=cell.cls.split(/\s+/);
    if(tokens.includes('hl'))continue;
    const state=tokens.find(t=>['mine','safe','flag','q','blank'].includes(t))||'blank';
    const key=cell.r+','+cell.c;
    if(!positions.has(key))positions.set(key,{states:[],cells:[]});
    positions.get(key).states.push(state);positions.get(key).cells.push(cell);
  }
  let varying=0,constantNew=0,assumedConstant=0;
  for(const [key,rec] of positions){
    const uniq=new Set(rec.states);
    const anyNew=rec.cells.some(c=>c.cls.split(/\s+/).includes('new'));
    const allAssumed=rec.cells.every(c=>c.cls.split(/\s+/).includes('assumed'));
    if(rec.states.every(s=>s==='flag')){
      assert(!anyNew,`M: known flag ${key} stays known, not new`);
      continue;
    }
    if(uniq.size>1){
      varying++;
      for(const c of rec.cells){
        assert(!c.cls.split(/\s+/).includes('new'),`M: varying cell ${key} must not be marked new`);
        assert(c.cls.split(/\s+/).includes('assumed'),`M: varying cell ${key} is this board's choice`);
      }
    } else if(uniq.has('mine')||uniq.has('safe')){
      if(rec.cells.every(c=>c.cls.split(/\s+/).includes('new'))) constantNew++;
      else if(allAssumed) assumedConstant++;
    }
  }
  assert(varying>=1,'M: at least one cell differs between kept arrangements');
  assert(constantNew>=1,'M: constant unknown cells are marked new with their actual value');
  assert.equal(assumedConstant,1,'M: only the branch assumption endpoint stays assumed among constant cells');
  const targetCells=keptBoards.map(b=>b.cells.find(c=>c.cls.split(/\s+/).includes('target')));
  assert(targetCells.every(c=>c&&c.cls.split(/\s+/).includes('new')),'M: constant target is marked new');
  assert.equal(new Set(targetCells.map(c=>c.cls.split(/\s+/).find(t=>t==='mine'||t==='safe'))).size,1,
    'M: target value is the same across all kept arrangements');
  assert.equal(P.verifyProof(JSON.parse(JSON.stringify(defaultProof))).ok,true);
  assert.ok(html.includes('pwall-local-card'));
  for(const clue of M.evidence){
    const only=P.proveHint({...M,evidence:[clue]},{alternatives:true});
    assert.equal(only.ok,false,`M: single clue ${clue.cell} must not derive the target`);
    assert.match(only.error,/反例/);
  }
  assert(text.includes('保留摆法 2（本图取法）'));
  assert(html.includes('各摆法共同推出'));
}

// ---- structural fallback: single-run run-quota certificate keeps existing cards ----
{
  const input={N:5,wall:true,rows:['.3.b.','.F...','.....','.....','.....'],
    evidence:[{kind:'clue',cell:3,value:12},{kind:'clue',cell:1,value:3}],target:{cell:0,value:0}};
  const r=P.proveHint(input); assert.ok(r.ok); assert.ok(P.verifyProof(r.proof).ok);
  const html=P.renderProofHtml(r.proof), text=P.renderProofText(r.proof);
  assert(!html.includes('pwall-local-card'),'single-run quota proof keeps the existing card renderer');
  assert.match(text,/结论 1 要求/);
  assert.match(html,/class="pstep-fig"/);
  assert(!/pwall-local-board/.test(html));
}

console.log('PASS: 局部摆法卡三原例与生产推广例；生产入口+公共重放；窗口/弧/分支/前提数由证书计算；B非八联合；C不列配对积；同源文本HTML与状态顺序');
