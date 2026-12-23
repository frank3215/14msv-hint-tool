/* Split on the last mine, then pass only geometrically explained facts
 * between rings. Layouts check feasibility; they are never proof steps. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./engine'),require('./proof_core'));
  else root.HintWallPositions=factory(root.HintEngine,root.HintProofCore);
})(typeof self!=='undefined'?self:this,function(E,C){
  'use strict';
  const TYPE='wall-position-cases', {MINE,SAFE,UNK}=C;
  const sort=a=>a.slice().sort((x,y)=>x-y), read=(st,c)=>c<0?SAFE:st[c];
  const lengths=l=>[...String(l.clue.value)].map(Number);
  const near=(n,x,y,d)=>Math.max(Math.abs((x/n|0)-(y/n|0)),Math.abs(x%n-y%n))<=d;
  function spans(r,k,pred){
    const a=[];for(let i=0;i<(k===8?1:8);i++){const cs=Array.from({length:k},(_,j)=>r[(i+j)&7]);if(pred(cs,i))a.push(cs);}return a;
  }
  function arcs(r,keep){
    const cut=r.findIndex(c=>!keep(c));if(cut<0)return [r.slice()];
    const a=[];let z=[];for(let j=1;j<=8;j++){const c=r[(cut+j)&7];if(keep(c))z.push(c);else if(z.length){a.push(z);z=[];}}
    if(z.length)a.push(z);return a;
  }
  function localConflict(l,st){
    const ring=l.ring, total=E.wallCount(l.clue.value), fixed=ring.filter(c=>read(st,c)===MINE),free=ring.filter(c=>read(st,c)===UNK);
    const need=total-fixed.length;
    if(need<0||need>free.length)return {kind:'quota',fixed,free,total,need};
    if(need!==0&&need!==free.length){
      const ns=lengths(l),max=Math.max(...ns),readCell=c=>read(st,c);
      const block=arcs(ring,c=>readCell(c)===MINE).find(p=>p.length>max);
      if(block)return {kind:'long',block,max};
      const sealed=arcs(ring,c=>readCell(c)===MINE).find(p=>{
        const i=ring.indexOf(p[0]);
        return !ns.includes(p.length)&&[ring[(i+7)&7],ring[(i+p.length)&7]].every(c=>readCell(c)===SAFE);
      });
      if(sealed)return {kind:'sealed',sealed};
      const room=arcs(ring,c=>readCell(c)!==SAFE);
      if(!room.some(p=>p.length>=max))return {kind:'short',room,max};
      for(const n of new Set(ns)){
        const need=ns.filter(k=>k>=n).length;if(need<2)continue;
        const capacity=room.reduce((a,p)=>a+Math.floor((p.length+(p.length<8?1:0))/(n+1)),0);
        if(capacity<need)return {kind:'separated',room,n,need,capacity};
      }
      const open=lastSegment(l,st);
      if(open&&!open.windows.length)return {kind:'no-window',open};
      return null;
    }
    const fill=need?MINE:SAFE, runs=arcs(ring,c=>read(st,c)===MINE||(fill===MINE&&read(st,c)===UNK));
    if(Number(sort(runs.map(r=>r.length)).join(''))===l.clue.value)return null;
    return {kind:'shape',total,need,fixed,free,fill,runs};
  }
  // Remove only sealed segments. On what remains, a legal placement is
  // precisely a contiguous window covering every unspent flag.
  function lastSegment(l,st){
    const ns=lengths(l),ring=l.ring,completed=[];
    if(!ns[0])return null;
    if(ns.length>1)for(const p of arcs(ring,c=>read(st,c)===MINE)){
      const i=ring.indexOf(p[0]);
      if(read(st,ring[(i+7)&7])!==SAFE||read(st,ring[(i+p.length)&7])!==SAFE)continue;
      const at=ns.indexOf(p.length);if(at<0)return null;
      if(ns.length===1)break;
      ns.splice(at,1);completed.push(p);
    }
    if(ns.length!==1)return null;
    const length=ns[0],done=new Set(completed.flat()),open=c=>read(st,c)!==SAFE&&!done.has(c);
    const flags=ring.filter(c=>open(c)&&read(st,c)===MINE),room=arcs(ring,open);
    const windows=spans(ring,length,p=>p.every(open)&&flags.every(c=>p.includes(c)));
    return {length,completed,flags,room,windows};
  }
  function setup(ctx,st,s,r,helpers,target){
    if(!s.masks.length||!r.masks.length||!r.ring.includes(target.cell))return null;
    const cells=sort(s.ring.filter(c=>read(st,c)===UNK)),flags=s.ring.filter(c=>read(st,c)===MINE);
    if(E.wallCount(s.clue.value)-flags.length!==1||cells.length<2||cells.includes(target.cell))return null;
    const locals=[s,...helpers,r],h=helpers.length===1?helpers[0]:null;
    const connected=new Set([s]);
    for(const a of connected)for(const b of locals)if(!connected.has(b)&&a.ring.some(c=>read(st,c)===UNK&&b.ring.includes(c)))connected.add(b);
    if(connected.size!==locals.length)return null;
    return {ctx,st,s,r,helpers,h,cells,flags,target,locals,run:h&&lastSegment(h,st)};
  }
  function branch(d,key){
    const st=d.st.slice();for(const c of d.cells)st[c]=Number(c===key);
    return st;
  }
  function live(d,st){
    // One simultaneous witness, not pairwise compatibility. A budget miss
    // cannot stand in for a contradiction.
    let budget=4096;
    function visit(todo,board){
      if(!todo.length)return true;
      if(--budget<0)return null;
      let best,ms;
      for(const l of todo){
        const masks=E.wallDomain(l.ring,l.clue.value,board);if(!masks.length)return false;
        if(!ms||masks.length<ms.length){best=l;ms=masks;}
      }
      const rest=todo.filter(l=>l!==best);
      for(const m of ms){
        const next=board.slice();best.ring.forEach((c,i)=>{if(c>=0)next[c]=(m>>i)&1;});
        const ok=visit(rest,next);if(ok!==false)return ok;
      }
      return false;
    }
    return visit(d.locals,st);
  }
  function relay(d,st,h,cell,val,run){
    const k=h.ring.indexOf(cell);
    if(k<0||read(st,cell)!==UNK||cell===d.target.cell||!run?.windows.length||
       !d.locals.some(l=>l!==h&&l!==d.s&&l.ring.includes(cell))||
       !h.masks.some(m=>((m>>k)&1)!==val)||!run.windows.every(p=>Number(p.includes(cell))===val))return null;
    return {op:{via:'support-run',clue:h.clue.cell,cell,val},kept:run.windows,run};
  }
  function support(d,st,w){
    const l=d.helpers.find(l=>l.clue.cell===w.clue);if(!l)return null;
    const run=lastSegment(l,st);
    if(w.via==='support-run')return relay(d,st,l,w.cell,w.val,run);
    if(w.via!=='support-set'||!Array.isArray(w.cells)||w.cells.length<2||w.cells.length>8||
       !Array.from(w.cells).every((c,i)=>(!i||c>w.cells[i-1])&&relay(d,st,l,c,w.val,run)))return null;
    return {op:{via:'support-set',clue:w.clue,cells:w.cells.slice(),val:w.val},kept:run.windows,run};
  }
  function compact(d,key,ops){
    const st=branch(d,key),trail=[];
    for(let i=0;i<ops.length;){
      const w=ops[i++],cells=[w.cell];
      while(i<ops.length&&ops[i].via===w.via&&ops[i].clue===w.clue&&ops[i].val===w.val&&
        support(d,st,ops[i]))cells.push(ops[i++].cell);
      trail.push(cells.length>1?{via:'support-set',clue:w.clue,cells:sort(cells),val:w.val}:w);
      for(const c of cells)st[c]=w.val;
    }
    return trail;
  }
  function anchored(d,st,key){
    const {r,target}=d,ring=r.ring,ns=lengths(r);
    if(!ring.includes(key)||read(st,key)!==MINE||read(st,target.cell)!==UNK)return null;
    const block=arcs(ring,c=>read(st,c)===MINE).find(a=>a.includes(key));if(!block||block.length<2)return null;
    const room=arcs(ring,c=>read(st,c)!==SAFE).find(a=>a.includes(key));
    const allowed=[...new Set(ns.filter(n=>n>=block.length&&n<=room.length))];if(allowed.length!==1)return null;
    const [n]=allowed, windows=spans(ring,n,(cs,i)=>block.every(c=>cs.includes(c))&&cs.every(c=>read(st,c)!==SAFE)&&
      (n===8||[ring[(i+7)&7],ring[(i+n)&7]].every(c=>read(st,c)!==MINE)));
    if(windows.length!==1)return null;
    const [path]=windows,i=ring.indexOf(path[0]), ends=[ring[(i+7)&7],ring[(i+n)&7]];
    const used=ring.filter(c=>read(st,c)===MINE&&!path.includes(c)),total=E.wallCount(r.clue.value);
    const reason=target.value===MINE?(path.includes(target.cell)?'inside':null):
      path.includes(target.cell)?null:ends.includes(target.cell)?'separator':used.length+n===total?'spent':null;
    if(!reason)return null;
    const left=ring[(ring.indexOf(block[0])+7)&7],right=ring[(ring.indexOf(block.at(-1))+1)&7];
    return {op:{via:'end-run',clue:r.clue.cell,length:n,path:sort(path),cell:target.cell,val:target.value},
      block,room,path,ends,left,right,used,total,reason};
  }
  const match=(a,b)=>a&&Object.keys(a).length===Object.keys(b).length &&
    Object.keys(b).every(k=>Array.isArray(b[k])?Array.isArray(a[k])&&a[k].length===b[k].length&&b[k].every((v,i)=>v===a[k][i]):a[k]===b[k]);
  function finish(d,st,key,outcome,expected){
    if(outcome==='conflict'){
      for(const l of d.locals){
        if(expected&&expected.clue!==l.clue.cell)continue;
        const why=localConflict(l,st);if(why)return {op:{via:'conflict',clue:l.clue.cell},l,why};
      }
      return null;
    }
    const a=anchored(d,st,key);
    if(a&&(!expected||expected.via===a.op.via))return a;
    if(d.receiverFixed)return null; // An alternative must actually locate a conditional segment.
    const {r,target:{cell,value:val}}=d;
    const end=via=>({via,clue:r.clue.cell,cell,val});
    const run=lastSegment(r,st);
    if(run?.windows.length&&run.windows.every(p=>Number(p.includes(cell))===val)&&(!expected||expected.via==='run-cover'))
      return {op:end('run-cover'),run};
    // Test the opposite mark using the same visible quota/segment obstruction
    // as a dead source branch, never "all receiver masks happen to agree".
    const opposite=st.slice();opposite[cell]=1-val;
    const why=localConflict(r,opposite);
    return why?{op:end('opposite-conflict'),why}:null;
  }
  const MAX_RELAYS=3,MAX_STATES=320;
  function buildCase(d,key){
    const st=branch(d,key),possible=live(d,st);if(possible===null)return null;
    const outcome=possible?'goal':'conflict',queue=[{st,trail:[]}],seen=new Set();
    for(let i=0;i<queue.length;i++){
      const node=queue[i],f=finish(d,node.st,key,outcome);if(f)return {key,outcome,trail:[...compact(d,key,node.trail),f.op]};
      if(node.trail.length>=MAX_RELAYS)continue;
      for(const h of d.helpers){
        if(!h.ring.some(c=>read(node.st,c)!==read(d.st,c)))continue;
        const run=lastSegment(h,node.st);if(!run?.windows.length)continue;
        for(const cell of h.ring){
          const val=Number(run.windows[0].includes(cell)),w=relay(d,node.st,h,cell,val,run);
          if(!w)continue;
          const trail=[...node.trail,w.op],id=trail.map(p=>p.cell*2+p.val).sort((a,b)=>a-b).join(',');
          if(seen.has(id)||queue.length>=MAX_STATES)continue;
          seen.add(id);const next=node.st.slice();next[cell]=val;queue.push({st:next,trail});
        }
      }
    }
    return null;
  }
  function inspect(ctx,st,rule){
    if(!ctx.wall||rule?.type!==TYPE||!C.validTarget(rule.target,ctx.N*ctx.N)||st[rule.target.cell]!==UNK)return null;
    if(rule.helpers!==undefined&&(!Array.isArray(rule.helpers)||rule.helpers.length<2||rule.helper!==undefined))return null;
    const ids=[rule.source,...(rule.helpers??(rule.helper===undefined?[]:[rule.helper])),rule.receiver];
    if(!ids.every(Number.isInteger)||new Set(ids).size!==ids.length)return null;
    const clues=ids.map(id=>ctx.clues.find(c=>c.cell===id));if(clues.some(l=>!l))return null;
    const ls=clues.map(l=>C.wallLocal(ctx.N,st,l)),d=setup(ctx,st,ls[0],ls.at(-1),ls.slice(1,-1),rule.target);
    if(!d||!Array.isArray(rule.cases)||rule.cases.length!==d.cells.length)return null;
    const log=[],seen=new Set();
    for(const c of rule.cases){
      if(!c||!d.cells.includes(c.key)||seen.has(c.key)||!Array.isArray(c.trail)||!c.trail.length||c.trail.length>MAX_RELAYS+1||
         !Array.from(c.trail).every(w=>w && typeof w==='object' && !Array.isArray(w)))return null;
      seen.add(c.key);const next=branch(d,c.key),steps=[],outcome=c.outcome;
      if(outcome!=='conflict'&&(outcome!=='goal'||live(d,next)!==true))return null;
      for(const w of c.trail.slice(0,-1)){
        const h=support(d,next,w);
        if(!h||!match(w,h.op))return null;
        steps.push(h);for(const cell of w.cells||[w.cell])next[cell]=w.val;
      }
      const w=c.trail.at(-1),f=finish(d,next,c.key,outcome,w);if(!f||!match(w,f.op))return null;
      steps.push(f);log.push({key:c.key,outcome,steps});
    }
    if(!log.some(c=>c.outcome==='goal')||d.helpers.some(l=>!log.some(c=>c.steps.some(v=>v.op.clue===l.clue.cell))))return null;
    return {...d,log,conclusions:[{cell:d.target.cell,val:d.target.value}]};
  }
  function find(ctx,st,target){
    if(!ctx.wall||ctx.clues.length<2||!C.validTarget(target,ctx.N*ctx.N)||st[target.cell]!==UNK)return null;
    const clues=ctx.clues.filter(l=>near(ctx.N,l.cell,target.cell,5)).slice().sort((a,b)=>a.cell-b.cell).map(l=>C.wallLocal(ctx.N,st,l));
    let best=null,cost=Infinity,depth=Infinity;
    const touches=(a,b)=>a.ring.some(c=>read(st,c)===UNK&&b.ring.includes(c));
    for(const r of clues.filter(l=>l.ring.includes(target.cell))){
      const k=r.ring.indexOf(target.cell);
      const alreadyFixed=!r.masks.some(m=>((m>>k)&1)!==target.value);
      for(const s of clues.filter(l=>l!==r&&near(ctx.N,l.clue.cell,r.clue.cell,4))){
        if(E.wallCount(s.clue.value)-s.ring.filter(c=>read(st,c)===MINE).length!==1||s.ring.includes(target.cell))continue;
        const others=clues.filter(l=>l!==s&&l!==r),from=others.filter(l=>touches(l,s)),to=others.filter(l=>touches(l,r));
        const helpers=others.filter(l=>from.includes(l)&&(to.includes(l)||to.some(b=>touches(l,b)))||
          to.includes(l)&&from.some(b=>touches(l,b)));
        const d=setup(ctx,st,s,r,helpers,target);if(!d||d.cells.length*11>cost)continue;
        d.receiverFixed=alreadyFixed;
        const cases=[];
        for(const key of d.cells){const c=buildCase(d,key);if(!c)break;cases.push(c);}
        if(cases.length!==d.cells.length||!cases.some(c=>c.outcome==='goal'))continue;
        if(alreadyFixed&&!cases.some(c=>c.trail.length>1))continue;
        cases.sort((a,b)=>Number(a.outcome==='goal')-Number(b.outcome==='goal')||a.key-b.key);
        const used=helpers.map(l=>l.clue.cell).filter(id=>cases.some(c=>c.trail.some(w=>w.clue===id)));
        const rule={type:TYPE,source:s.clue.cell,receiver:r.clue.cell,...(used.length>1?{helpers:used}:used.length?{helper:used[0]}:{}),target:{...target},cases};
        const score=cases.length*10+cases.reduce((sum,c)=>sum+c.trail.length,0);
        const longest=Math.max(...cases.map(c=>c.trail.length));
        if(score<cost||score===cost&&longest<depth){cost=score;depth=longest;best={kind:'derive',rule,conclusions:[{cell:target.cell,val:target.value}]};}
      }
    }
    return best;
  }
  return {find,inspect};
});
