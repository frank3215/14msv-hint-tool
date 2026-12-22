/* Display facts only. Rebuild them from the current branch, never from a
 * claimed plan or width in the certificate. Verification still replays the
 * original wall-unit and publishes exactly its cell assignments. */
(function(root,factory) {
  if (typeof module === 'object' && module.exports) module.exports=factory(require('./engine.js'),require('./proof_core.js'));
  else root.HintWallCardPlan=factory(root.HintEngine,root.HintProofCore);
})(typeof self !== 'undefined' ? self : this,function(E,Core) {
  'use strict';
  const count=(cells,lo,hi=lo)=>({kind:'count',cells,lo,hi});
  const eq=(xs,ys)=>xs.length===ys.length && xs.every(x=>ys.includes(x));
  const adjacent=(ring,a,b)=>ring.includes(a)&&ring.includes(b)&&[1,7].includes(Math.abs(ring.indexOf(a)-ring.indexOf(b)));
  function builder() {
    const cards=[];
    return {cards, add(fact,clues,from,kind,data={}) {
      cards.push({fact,clues,from,reason:{kind,...data}}); return cards.length-1;
    }};
  }
  function debit(p,layout,state,cells,amount,from) {
    const flags=layout.ring.filter(c=>state[c]===1);
    return p.add(count(cells,amount),[layout.clue.cell],[from],'debit',{flags,total:E.wallCount(layout.clue.value)});
  }
  // Assuming ALL members are mines violates just the upper bound |S|-1.
  // Only when that spends the entire quota are the intervening sites empty.
  function saturatedShapeWitness(state,{clue,ring},fact) {
    const cs=fact.cells;
    if (fact.kind!=='count' || fact.lo!==0 || !cs.length || fact.hi!==cs.length-1 ||
        new Set(cs).size!==cs.length || !cs.every(c=>c>=0 && ring.includes(c) && state[c]===Core.UNK)) return null;
    const known=ring.filter(c=>c>=0 && state[c]===Core.MINE), total=E.wallCount(clue.value);
    if (known.length+cs.length!==total) return null;
    const mines=new Set([...known,...cs]), gap=ring.findIndex(c=>!mines.has(c));
    if (gap<0) return null; // all eight mines already form the only possible eight-mine clue
    const runs=[]; let run=[];
    for (let j=1;j<=8;j++) {
      const c=ring[(gap+j)&7];
      if (mines.has(c)) run.push(c);
      else if (run.length) {runs.push(run);run=[];}
    }
    const actual=runs.map(r=>r.length).sort((a,b)=>a-b), wanted=[...String(clue.value)].map(Number);
    if (actual.length===wanted.length && actual.every((v,i)=>v===wanted[i])) return null;
    return {known,total,runs,wanted};
  }
  function localFact(p,l,state,f) {
    const saturation=saturatedShapeWitness(state,l,f);
    return p.add(f,[l.clue.cell],[],'local',saturation ? {saturation} : undefined);
  }
  // In a single k-run, every mine can be reached along that run in at most
  // k-1 ring edges from ANY known mine. An empty or off-board slot stops the
  // walk. The reachable sites are only candidates, not inferred mines.
  function anchorExclusion(layout,st,goals) {
    const {ring,clue:{value:k}}=layout;
    if(k<2 || k>8)return null; // encoded multi-run clues must never use this
    let best;
    for(const anchor of ring.filter(c=>c>=0 && st[c]===Core.MINE)){
      const center=ring.indexOf(anchor),reachable=new Set([anchor]);
      for(const dir of [-1,1])for(let d=1;d<k;d++){
        const cell=ring[(center+dir*d)&7];
        if(cell<0 || st[cell]===Core.SAFE)break;
        reachable.add(cell);
      }
      const outside=goals.filter(g=>g.val===Core.SAFE && !reachable.has(g.cell)).map(g=>g.cell);
      if(outside.length && (!best||outside.length>best.outside.length))best={anchor,k,outside,
        near:[...reachable].filter(c=>c!==anchor)};
    }
    return best;
  }
  // Every required k-run, including the longest of multiple runs, has to
  // fit inside an open arc. A full open ring has no distinguished ends.
  function forcedMiddle({ring,clue},st) {
    const k=Math.max(...[...String(clue.value)].map(Number));
    if(k<2)return null;
    const at=i=>ring[i&7], open=c=>c>=0&&st[c]!==Core.SAFE, arcs=[];
    for(let i=0;i<8;i++)if(open(at(i))&&!open(at(i-1))){
      const a=[];for(let j=i;open(at(j));j++)a.push(at(j));arcs.push(a);
    }
    const fits=arcs.filter(a=>a.length>=k);if(fits.length!==1)return null;
    const [arc]=fits;if(arc.length>=2*k)return null;
    const middle=arc.slice(arc.length-k,k).filter(c=>st[c]===Core.UNK);
    return middle.length?{arc,k,middle,otherMax:Math.max(0,...arcs.filter(a=>a!==arc).map(a=>a.length))}:null;
  }
  // A known empty fixes one end of a block of mines. If just one of the
  // displayed lengths can contain it, extend to that length, stop, then
  // spend the remaining quota. Publish this plan only if it covers exactly
  // the already certified assignments; branches and other runs stay free.
  function pinnedBlockPlan({ring,clue},st,goals){
    if(clue.value<11 || goals.length<2)return null;
    const lengths=[...String(clue.value)].map(Number), id=[clue.cell], total=E.wallCount(clue.value);
    const at=i=>ring[i&7], val=c=>c<0?Core.SAFE:st[c];
    const flags=ring.filter(c=>val(c)===Core.MINE);
    for(let k=0;k<8;k++)for(const dir of [-1,1]){
      const back=at(k-dir);if(val(back)!==Core.SAFE||val(at(k))!==Core.MINE)continue;
      const block=[];for(let j=0;j<8&&val(at(k+dir*j))===Core.MINE;j++)block.push(at(k+dir*j));
      const sizes=[...new Set(lengths.filter(n=>n>=block.length))];if(sizes.length!==1)continue;
      const [length]=sizes, line=Array.from({length},(_,j)=>at(k+dir*j));
      if(line.some(c=>val(c)===Core.SAFE))continue;
      const tail=at(k+dir*length);if(val(tail)===Core.MINE)continue;
      const grow=line.filter(c=>val(c)===Core.UNK);if(!grow.length)continue;
      const p=builder(), refs=[p.add(count(grow,grow.length),id,[],'extend-block',{block,back,length,lengths,line})];
      const explained=new Map(grow.map(c=>[c,1]));
      if(val(tail)===Core.UNK){
        refs.push(p.add(count([tail],0),id,[refs[0]],'stop-block',{length,line}));
        explained.set(tail,0);
      }
      const rest=ring.filter(c=>val(c)===Core.UNK&&!explained.has(c)),remaining=total-flags.length-grow.length;
      if(rest.length&&(remaining===0||remaining===rest.length)){
        p.add(count(rest,remaining),id,refs,'fill-remainder',{total,flags,grow,remaining});
        for(const c of rest)explained.set(c,Number(remaining>0));
      }
      if(explained.size===goals.length && goals.every(g=>explained.get(g.cell)===g.val))return p.cards;
    }
    return null;
  }
  function cutPlan(state,s,t,conclusions) {
    if (!/^1+$/.test(String(s.clue.value))) return null;
    const ns=[...String(t.clue.value)].map(Number).sort((a,b)=>a-b), a=ns[0], b=ns.at(-1);
    if (b<2) return null;
    const open=c=>c>=0 && state[c]!==0, ring=t.ring, cuts=[];
    const breaks=ring.map((c,k)=>{
      const d=ring[(k+1)&7];
      if (!open(c)||!open(d)) return true;
      if (!adjacent(s.ring,c,d)) return false;
      cuts.push([c,d]); return true;
    });
    if (!cuts.length || cuts.length>2) return null;
    const arcs=[], start=breaks.indexOf(true); let part=[];
    for (let j=1;j<=8;j++) {
      const k=(start+j)&7;
      if (open(ring[k])) part.push(ring[k]);
      if (breaks[k] && part.length) {arcs.push(part[0]>part.at(-1)?part.reverse():part);part=[];}
    }
    const fits=arcs.filter(g=>g.length>=b);
    if (fits.length!==1) return null;
    const [strip]=fits, outside=arcs.filter(g=>g!==strip), outer=outside.flat().sort((x,y)=>x-y);
    const center=strip.slice(Math.max(0,strip.length-b),b), p=builder(), {cards,add}=p;
    function run() {
      const edges=cuts.map(cs=>add(count(cs,0,1),[s.clue.cell],[],'no-neighbors'));
      return add({kind:'run',cells:strip,length:b},[t.clue.cell],edges,'only-arc',{outside});
    }
    function core(cell,span) { add(count([cell],1),[],[span],'center'); }
    if (conclusions.every(g=>g.val===1 && center.includes(g.cell))) {
      const span=run(); conclusions.forEach(g=>core(g.cell,span)); return cards;
    }
    if (ns.length!==2 || a===b || strip.length>=a+b+1 || !outer.length ||
        !outer.every(c=>s.ring.includes(c)&&state[c]===-1)) return null;
    const rest=s.ring.filter(c=>state[c]===-1&&!outer.includes(c)).sort((x,y)=>x-y);
    const q=E.wallCount(s.clue.value)-s.ring.filter(c=>state[c]===1).length-a;
    if (q<=0 || !rest.length) return null;
    const cleared=outer.filter(c=>rest.every(d=>adjacent(s.ring,c,d))), left=outer.filter(c=>!cleared.includes(c));
    if (!cleared.length) return null;
    // The flag can give a cheaper first premise on the *uncut* shape ring.
    const flag=strip.filter(c=>state[c]===1), pair=strip.filter(c=>state[c]===-1);
    const edges=ring.map((c,i)=>[c,ring[(i+1)&7]]).filter(e=>e.every(open));
    if (a===1 && b===2 && strip.length===3 && flag.length===1 && pair.length===2 && outer.length===2 &&
        rest.length===2 && cleared.length===1 && q===1 && edges.every(e=>e.some(c=>pair.includes(c)))) {
      const [f]=flag,[mine]=left,[empty]=cleared;
      const z=pair.find(c=>rest.includes(c)&&!adjacent(ring,f,c)&&!adjacent(ring,mine,c)&&!adjacent(ring,f,mine));
      if (z!==undefined) {
        const other=pair.find(c=>c!==z), last=rest.find(c=>c!==z);
        if (!conclusions.every(g=>(g.val?[mine,other,last]:[empty,z]).includes(g.cell))) return null;
        const one=add(count(pair,1),[t.clue.cell],[],'hits-edge',{edges,strip,flag:f});
        const two=debit(p,t,state,outer,1,one);
        const cap=add(count([mine,z],0,1),[t.clue.cell],[],'independent',{flag:f});
        const four=debit(p,s,state,rest,1,two);
        const five=add(count([empty],0),[s.clue.cell],[four],'neighbor-quota');
        const six=add(count([mine],1),[],[two,five],'residual');
        const seven=add(count([z],0),[],[cap,six],'residual');
        add(count([other],1),[],[one,seven],'residual');
        add(count([last],1),[],[four,seven],'residual');
        return cards;
      }
    }
    const mined=left.length===a?left:[];
    if (!conclusions.every(g=>g.val ? mined.includes(g.cell)||center.includes(g.cell) : cleared.includes(g.cell))) return null;
    const span=run(), exact=add(count(strip,b),[t.clue.cell],[span],'one-run',{short:a});
    // strip may contain flags: subtract its FULL count, not the flags again.
    const outerId=add(count(outer,a),[t.clue.cell],[exact],'complement',{total:a+b});
    const restId=debit(p,s,state,rest,q,outerId);
    const zeros=cleared.map(c=>add(count([c],0),[s.clue.cell],[restId],'neighbor-quota'));
    if (mined.length) add(count(mined,mined.length),[],[outerId,...zeros],'residual');
    for (const g of conclusions) if (g.val && center.includes(g.cell) && !mined.includes(g.cell)) core(g.cell,span);
    return cards;
  }

  function plan(ctx,st,step) {
    if (!ctx?.wall || !st || step.kind!=='derive' || step.rule?.type!=='wall-unit') return null;
    const info=Core.inspectWall(ctx,st,step.rule);
    if (!info) return null;
    const goals=Core.wallConclusions(st,info.layouts);
    if (!goals.length) return null;
    const p=builder(), {cards,add}=p, ids=step.rule.cells;
    if (ids.length===1) {
      const [l]=info.layouts, cells=goals.map(g=>g.cell);
      if (goals.every(g=>g.val===goals[0].val) && cells.length===l.ring.filter(c=>st[c]===-1).length)
        add(count(cells,goals[0].val*cells.length),ids,[],'single');
      else {
        const pinned=pinnedBlockPlan(l,st,goals);if(pinned)return pinned;
        const band=anchorExclusion(l,st,goals);
        if(band)add(count(band.outside,0),ids,[],'outside-run',band);
        const center=forcedMiddle(l,st);
        if(center)add(count(center.middle,center.middle.length),ids,[],'single-center',center);
        for(const g of goals)if(!band?.outside.includes(g.cell) && !center?.middle.includes(g.cell))add(count([g.cell],g.val),ids,[],'single');
      }
      return cards;
    }
    for (const [s,t] of [info.layouts,info.layouts.slice().reverse()]) {
      const cut=cutPlan(st,s,t,goals); if (cut) return cut;
    }
    const local=info.layouts.map(l=>Core.wallLocal(ctx.N,st,l.clue)), shared=info.shared;
    const common=(l,m)=>shared.reduce((n,c)=>n+((m>>l.ring.indexOf(c))&1),0);
    for (const [s,t] of [local,local.slice().reverse()]) {
      const counts=s.masks.map(m=>common(s,m)), lo=Math.min(...counts), hi=Math.max(...counts);
      const flags=t.ring.filter(c=>st[c]===1), rest=t.ring.filter(c=>st[c]===-1&&!shared.includes(c));
      const q=E.wallCount(t.clue.value)-flags.length-lo;
      if (lo===hi && rest.length && (q===0 || q===rest.length) && eq(rest,goals.map(g=>g.cell))) {
        const first=localFact(p,s,st,count(shared,lo));
        debit(p,t,st,rest,q,first); return cards;
      }
      if (goals.length!==1 || !shared.includes(goals[0].cell)) continue;
      const {cell,val}=goals[0], k=t.ring.indexOf(cell);
      const wrong=t.masks.filter(m=>((m>>k)&1)!==val).map(m=>common(t,m));
      if (!wrong.length) continue;
      const low=Math.min(...wrong), high=Math.max(...wrong), upper=low>hi;
      if (!upper && high>=lo) continue;
      const first=localFact(p,s,st,count(shared,upper?0:lo,upper?hi:shared.length));
      add(count([cell],val),[t.clue.cell],[first],'shared-limit',{upper,limit:upper?low:high,
        adjacentRun:upper && !val && [...String(t.clue.value)].every(v=>Number(v)>=2) &&
          [t.ring[(k+7)&7],t.ring[(k+1)&7]].every(c=>shared.includes(c))});
      return cards;
    }
    // Independent local projections are individually reusable facts. Deduplicate
    // the same fact across goals, but never infer a premise from the other ring.
    const seen=new Map();
    for (const {cell,val} of goals) {
      const fact=count([cell],val), why=Core.WallChain.reasons(ctx,st,{clues:ids,fact},[]);
      if (!why) { add(fact,ids,[],'agreement',{shared}); continue; }
      const refs=[];
      why.forEach((fs,i)=>fs.forEach(f=>{
        const key=JSON.stringify([f.kind,f.cells,f.lo,f.hi,f.mask]);
        if (!seen.has(key)) {
          const l=local[i], complement=l.ring.filter(c=>st[c]===-1 && !f.cells.includes(c));
          const need=E.wallCount(l.clue.value)-l.ring.filter(c=>st[c]===1).length;
          const j=f.kind==='count' && f.lo===f.hi ? cards.findIndex(({fact:g})=>g.kind==='count' &&
            g.lo===g.hi && g.lo+f.lo===need && eq(g.cells,complement)) : -1;
          seen.set(key,j<0 ? localFact(p,l,st,f) : debit(p,l,st,f.cells,f.lo,j));
        }
        refs.push(seen.get(key));
      }));
      if (!refs.some(i=>cards[i].fact.kind==='count' && eq(cards[i].fact.cells,[cell]) &&
          cards[i].fact.lo===val && cards[i].fact.hi===val))
        add(fact,[],[...new Set(refs)],'combine');
    }
    return cards;
  }
  return {plan,saturatedShapeWitness};
});
