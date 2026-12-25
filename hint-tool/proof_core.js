/* Board facts and common geometry; no proof search or presentation. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./count_bounds_core.js'), require('./wall_chain.js'));
  } else {
    root.HintProofCore = factory(root.HintEngine, root.HintCountBoundsCore, root.HintWallChain);
  }
})(typeof self !== 'undefined' ? self : this, function (E, Count, WallChain) {
  'use strict';


  const MINE = 1, SAFE = 0, UNK = -1;
  const {runWindows:quotaWindows,windowEnds:transferEnds,placeWindows} = WallChain;
  const PATH_SPLIT_BUDGET = 160000; // dequeued states, shared by the entire discovery pass

  // ---------- basic helpers ----------
  function cellName(N, i) { return '(' + (Math.floor(i / N) + 1) + ',' + (i % N + 1) + ')'; }
  function cellsName(N, list) { return list.map(i => cellName(N, i)).join('、'); }
  function valText(v) { return v === MINE ? '雷' : '空'; }

  function buildAdj(N) {
    const n = N * N, adj = [];
    for (let i = 0; i < n; i++) {
      const r = Math.floor(i / N), c = i % N, list = [];
      for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
        if (!dr && !dc) continue;
        const rr = r + dr, cc = c + dc;
        if (rr >= 0 && rr < N && cc >= 0 && cc < N) list.push(rr * N + cc);
      }
      adj.push(list);
    }
    return adj;
  }

  const adjacentClues = (N, a, b) =>
    Math.abs(Math.floor(a / N) - Math.floor(b / N)) <= 1 && Math.abs(a % N - b % N) <= 1;

  function parseRows(N, rows, wall = false) {
    const n = N * N, facts = new Int8Array(n).fill(UNK);
    for (let r = 0; r < N; r++) {
      const row = rows[r];
      for (let c = 0; c < N; c++) {
        const ch = row[c], i = r * N + c;
        if (E.clueValue(ch, wall) >= 0) facts[i] = SAFE;
        else if (ch === '?') facts[i] = SAFE;
        else if (ch === 'F') facts[i] = MINE;
      }
    }
    return facts;
  }

  function validRows(N, rows, wall = false) {
    return Number.isInteger(N) && N > 0 && Array.isArray(rows) && rows.length === N &&
      rows.every(row => typeof row === 'string' && row.length === N &&
        (wall ? /^[.F?0-8a-n]+$/ : /^[.F?0-9ABCD]+$/).test(row));
  }

  function validTarget(target, n) {
    return target && Number.isInteger(target.cell) && target.cell >= 0 && target.cell < n &&
      (target.value === SAFE || target.value === MINE);
  }

  function clueEvidenceError(N, rows, facts, clues, multi, liar, wall = false, cancellation = false, cross = false, reading = {}) {
    const seen = new Set();
    for (const c of clues) {
      if (!Number.isInteger(c.cell) || facts[c.cell] !== SAFE) return '证据线索格不是已知安全格';
      const ch = rows[Math.floor(c.cell / N)][c.cell % N];
      // [N] display values are absolute signed differences, at most 8; the
      // board digit is already the displayed value, so reuse the digit check.
      // [X] reach-2 cross has at most 9 ordinary mine cells.
      const maxValue = reading.e ? 2 * N - 1 : reading.p ? 4 :
        cross ? 9 : cancellation ? 8 : (multi ? 12 : 8) + Number(liar);
      if (wall ? !E.WALL_VALUES.includes(c.value) || E.clueValue(ch, true) !== c.value :
          (!Number.isInteger(c.value) || c.value < (reading.e ? 1 : 0) || c.value > maxValue ||
            (ch !== '?' && E.clueValue(ch) !== c.value))) {
        return '证据线索与盘面数字不符：' + cellName(N, c.cell);
      }
      if (seen.has(c.cell)) return '证据线索格重复：' + cellName(N, c.cell);
      seen.add(c.cell);
    }
    return null;
  }

  // ---------- rule primitives (shared by generator & verifier) ----------
  function wallLocal(N, st, clue) {
    const ring = E.wallRing(N, N, clue.cell);
    return { clue, ring, masks: E.wallDomain(ring, clue.value, st) };
  }

  function wallConclusions(st, layouts) {
    const out = new Map();
    for (const { ring, masks } of layouts) {
      if (!masks.length) return [];
      const all = masks.reduce((a, b) => a & b), any = masks.reduce((a, b) => a | b);
      ring.forEach((cell, k) => {
        if (st[cell] !== UNK) return;
        const bit = 1 << k;
        if (all & bit) out.set(cell, MINE);
        else if (!(any & bit)) out.set(cell, SAFE);
      });
    }
    return [...out].sort(([a], [b]) => a - b).map(([cell, val]) => ({ cell, val }));
  }

  function wallPair(st, left, right) {
    const shared = left.ring.filter(cell => st[cell] === UNK && right.ring.includes(cell));
    if (!shared.length) return null;
    const project = ({ ring, masks }) => {
      const bits = shared.map(cell => 1 << ring.indexOf(cell));
      const byShape = new Map();
      for (const mask of masks) {
        const key = bits.reduce((p, bit, k) => mask & bit ? p | (1 << k) : p, 0);
        if (!byShape.has(key)) byShape.set(key, []);
        byShape.get(key).push(mask);
      }
      return byShape;
    };
    const a = project(left), b = project(right);
    const agreement = [...a.keys()].filter(key => b.has(key));
    return { shared, agreement, layouts: [
      { ...left, masks: agreement.flatMap(key => a.get(key)) },
      { ...right, masks: agreement.flatMap(key => b.get(key)) },
    ] };
  }

  function inspectWall(ctx, st, rule) {
    if (!ctx.wall || !Array.isArray(rule.cells) || ![1, 2].includes(rule.cells.length) ||
        new Set(rule.cells).size !== rule.cells.length) return null;
    const clues = rule.cells.map(cell => ctx.clues.find(c => c.cell === cell));
    if (clues.some(c => !c)) return null;
    const layouts = clues.map(clue => wallLocal(ctx.N, st, clue));
    if (layouts.length === 1) return { layouts, shared: [], agreement: null };
    return wallPair(st, ...layouts);
  }

  // [W] case certificates name an axis of ONE unjoined ring. Search may try
  // axes and intermediate facts; replay only follows the named axis and trail.
  const bits8 = m => { let n=0; for (;m;m &= m-1) n++; return n; };
  const arc8 = (k,n) => { let m=0; for (let j=0;j<n;j++) m |= 1<<((k+j)&7); return m; };
  const bit8 = k => 1<<(k&7);
  const keys8 = m => Array.from({length:8},(_,k)=>k).filter(k=>m & bit8(k));
  function caseRing(N,st,c) {
    const l=wallLocal(N,st,c), lengths=[...String(c.value)].map(Number);
    const flag=l.ring.reduce((m,i,k)=>st[i]===MINE?m|bit8(k):m,0);
    const free=l.ring.reduce((m,i,k)=>st[i]===UNK?m|bit8(k):m,0);
    return {...l,lengths,flag,free,total:E.wallCount(c.value), maxRun:Math.max(...lengths),
      maxGap:8-E.wallCount(c.value)-lengths.length+1};
  }
  function caseAxes(l,other) {
    const axes=[];
    if(new Set(l.lengths).size>=2)
      for(const k of keys8(l.flag)) axes.push({kind:'flag-length',flag:l.ring[k]});
    for (const n of new Set(l.lengths)) if (n>0 && n<8 && l.lengths.filter(x=>x===n).length===1)
      axes.push({kind:'start',length:n});
    const shared=other && l.ring.reduce((m,c,k)=>other.ring.includes(c)?m|bit8(k):m,0);
    for (const mask of new Set([l.free,l.free & (shared||0)])) {
      for (let k=0;k<8;k++) if ((mask&bit8(k)) && !(mask&bit8(k-1))) {
        let size=1;while (mask&bit8(k+size)) size++;
        if (size>=2 && size<=4 && !axes.some(a=>a.start===k && a.size===size)) axes.push({kind:'arc',start:k,size});
      }
    }
    axes.push({kind:'layout'});return axes;
  }
  const sameAxis=(a,b)=>a && a.kind===b.kind && Object.keys(a).length===Object.keys(b).length &&
    Object.keys(b).every(k=>a[k]===b[k]);
  function casePartition(l,axis) {
    const groups=new Map(), omit=[];
    const put=(key,m)=>{if(!groups.has(key))groups.set(key,[]);groups.get(key).push(m);};
    let extent=0,lo,hi,placements;
    if(axis.kind==='flag-length'){
      const k=l.ring.indexOf(axis.flag);
      if(k<0 || !(l.flag&bit8(k)))return null;
      for(const m of l.masks){
        let length=1;
        for(const dir of [-1,1])for(let d=1;d<8 && (m&bit8(k+d*dir));d++)length++;
        put(length,m);
      }
      // The split card cites the displayed lengths, not a hidden elimination
      // of a third length, and never discards an impossible *joint* branch.
      if(groups.size!==new Set(l.lengths).size)return null;
    }else if (axis.kind==='start') {
      const n=axis.length;
      for(let k=0;k<8;k++){
        const run=arc8(k,n), ends=bit8(k-1)|bit8(k+n);
        if (run & ~(l.flag|l.free) || ends & l.flag) continue;
        const masks=l.masks.filter(m=>(m&run)===run && !(m&ends));
        // Only offer starts whose completeness follows from this simple
        // visible window test, without enumerating the other segments in prose.
        if (!masks.length) return null;
        for(const m of masks)put(k,m);
      }
    } else if (axis.kind==='arc') {
      extent=arc8(axis.start,axis.size);
      const varies=l.masks.reduce((a,b)=>a|b,0)^l.masks.reduce((a,b)=>a&b,255);
      if(bits8(extent&varies)<2)return null;
      const need=l.total-bits8(l.flag);
      lo=Math.max(0,need-bits8(l.free&~extent),Number(axis.size>l.maxGap));
      hi=Math.min(need,axis.size-Number(axis.size>l.maxRun));
      for(const m of l.masks)put(bits8(m&extent),m);
      if(groups.size!==hi-lo+1 || [...groups.keys()].some(v=>v<lo||v>hi))return null;
    } else {
      if(l.masks.length>3)return null;
      for(const m of l.masks)put(m,m);
      if(l.lengths.length===2 && l.lengths[0]!==l.lengths[1]){
        const n=l.maxRun,s=Math.min(...l.lengths),runs=[];
        for(let k=0;k<8;k++){
          const run=arc8(k,n),ends=bit8(k-1)|bit8(k+n);
          if(run&~(l.free|l.flag) || ends&l.flag)continue;
          const choices=[];
          for(let j=0;j<8;j++){
            const short=arc8(j,s),mask=short|run;
            if(!(short&(run|ends)) && !(short&~(l.free|l.flag)) && !(l.flag&~mask))choices.push(short);
          }
          runs.push({run,choices});
        }
        // Explain the entire local domain by placing two separated blocks.
        // No need to list rejected pairs of individual mines as well.
        if(runs.every(r=>r.choices.length) && runs.flatMap(r=>r.choices).length===groups.size)
          placements=runs;
      }
      // Full layouts are useful only when the quota leaves a short checklist.
      // Record the other quota-respecting picks and their actual run lengths.
      const ok=new Set(l.masks);
      for(let m=0;!placements && m<256;m++)if((m&l.flag)===l.flag && !(m&~(l.flag|l.free)) && bits8(m)===l.total && !ok.has(m)){
        if(omit.length===3)return null;
        const lengths=[];for(let k=0;k<8;k++)if((m&bit8(k)) && !(m&bit8(k-1))){
          let n=1;while(m&bit8(k+n))n++;lengths.push(n);
        }
        omit.push({mask:m,lengths:lengths.sort((a,b)=>a-b)});
      }
    }
    if(groups.size<2 || groups.size>3 || [...groups.values()].reduce((n,g)=>n+g.length,0)!==l.masks.length)return null;
    return {groups:new Map([...groups].sort(([a],[b])=>axis.kind==='flag-length'?b-a:a-b)),extent,lo,hi,omit,placements};
  }
  function caseSetup(ctx,st,source,other,target,load) {
    if (!ctx.wall || !validTarget(target,ctx.N*ctx.N) || st[target.cell]!==UNK || other===source) return null;
    const get=id=>{const c=ctx.clues.find(c=>c.cell===id);return c && (load?load(c):caseRing(ctx.N,st,c));};
    const a=get(source), b=other===null?null:get(other);
    if (!a || a.masks.length<2 || (other!==null && !b?.masks.length)) return null;
    if (!a.ring.includes(target.cell) && !b?.ring.includes(target.cell)) return null;
    const shared=b?a.ring.filter(c=>st[c]===UNK && b.ring.includes(c)):[];
    return b&&!shared.length ? null : {a,b,shared,target,st};
  }
  function caseSeed(data,axis,key) {
    const {a,st}=data, mines=axis.kind==='layout'?key:axis.kind==='start'?arc8(key,axis.length):0;
    const scope=axis.kind==='layout'?a.free:axis.kind==='start'?mines|bit8(key-1)|bit8(key+axis.length):0;
    const fixed=keys8(scope&a.free).map(k=>({cell:a.ring[k],val:Number(!!(mines&bit8(k)))}));
    const local=st.slice(); for(const {cell,val} of fixed)local[cell]=val;
    return {fixed,local};
  }
  // A branch witness is either its named condition or saturation of a quota,
  // a consecutive window, or the complement of such a window in the clue.
  function caseBounds(data,axis,key) {
    const out=[];
    for(const l of [data.a,data.b].filter(Boolean)){
      const add=(id,mask,lo,hi)=>out.push({l,id,mask,lo,hi});
      add('total',255,l.total,l.total);
      function pair(id,mask,lo,hi){
        add(id,mask,lo,hi);add(id+'-rest',255^mask,Math.max(0,l.total-hi),Math.min(8-bits8(mask),l.total-lo));
      }
      if(axis.kind==='arc'){
        const cells=keys8(arc8(axis.start,axis.size)).map(k=>data.a.ring[k]);
        if(cells.every(c=>l.ring.includes(c)))pair('arc',cells.reduce((s,c)=>s|bit8(l.ring.indexOf(c)),0),key,key);
      }
      for(let k=0;k<8;k++){
        if(l.maxRun<7)pair('run:'+k,arc8(k,l.maxRun+1),0,l.maxRun);
        if(l.maxGap<7)pair('gap:'+k,arc8(k,l.maxGap+1),1,l.maxGap+1);
      }
    }
    return out;
  }
  function boundReading(bound,st){
    const ks=keys8(bound.mask), mines=ks.filter(k=>st[bound.l.ring[k]]===MINE);
    const free=ks.map(k=>bound.l.ring[k]).filter(c=>st[c]===UNK);
    const min=mines.length, max=min+free.length;
    return {min,max,free,conflict:min>bound.hi||max<bound.lo,
      fill:min===bound.hi?SAFE:max===bound.lo?MINE:null};
  }
  // Place only the named segment. Its possible footprint is a union, not a
  // mine assignment; only the two intersections are forced by these windows.
  function flagWindows(a,flag,key,st){
    const anchor=a.ring.indexOf(flag),read=c=>c<0?SAFE:st[c];
    const spans=[];
    for(let d=0;d<key;d++){
      const start=anchor-d,run=arc8(start,key),ends=bit8(start-1)|bit8(start+key);
      if(keys8(run).every(k=>read(a.ring[k])!==SAFE) && keys8(ends).every(k=>read(a.ring[k])!==MINE))
        spans.push({run,ends,start:start&7});
    }
    if(!spans.length)return null;
    return {spans,inside:spans.reduce((m,s)=>m&s.run,255),ends:spans.reduce((m,s)=>m&s.ends,255),
      possible:spans.reduce((m,s)=>m|s.run,0)};
  }
  function flagCaseBounds(data,axis,key,st,base){
    const {a,b}=data, flag=axis.flag, windows=flagWindows(a,flag,key,st);
    if(!windows)return [];
    const {spans,inside,ends}=windows,read=c=>c<0?SAFE:st[c],out=[];
    const add=(l,id,mask,val,geometry)=>{
      if(mask && keys8(mask).some(k=>read(l.ring[k])===UNK))
        out.push({l,id,mask,lo:val*bits8(mask),hi:val*bits8(mask),geometry});
    };
    const g={flag,key,spans};
    add(a,'flag-inside',inside,MINE,g);add(a,'flag-end',ends,SAFE,g);
    // A uniquely located anchor segment reserves its run and separators by
    // definition. Exclude them HERE; none need be written to the branch state.
    if(spans.length===1){
      const remaining=a.lengths.slice();remaining.splice(remaining.indexOf(key),1);
      const blocked=new Set(keys8(inside|ends).map(k=>a.ring[k]));
      const arcs=quotaArcs(a.ring,c=>!blocked.has(c)&&read(c)!==SAFE);
      for(const length of new Set(remaining)){
        const fits=arcs.filter(cs=>cs.length>=length);
        if(fits.length!==1)continue;
        const [strip]=fits,core=strip.slice(strip.length-length,length);
        const mask=core.reduce((m,c)=>m|bit8(a.ring.indexOf(c)),0);
        add(a,'other-core:'+length,mask,MINE,{flag,key,length,strip,span:spans[0]});
      }
    }
    for(const l of [a,b,data.extra].filter(Boolean)){
      const mines=l.ring.filter(c=>read(c)===MINE);
      if(l.total-mines.length!==1 || l.maxRun<=1)continue;
      const runs=quotaArcs(l.ring,c=>read(c)===MINE);
      if(runs.some(cs=>cs.length>=l.maxRun))continue;
      // One mine remains and a long run is still missing. An isolated
      // placement cannot lengthen any existing run or connect two runs.
      for(let k=0;k<8;k++)if(read(l.ring[k])===UNK &&
          [k-1,k+1].every(j=>read(l.ring[j&7])!==MINE))
        add(l,'last-extension:'+k,bit8(k),SAFE,{mines,runs,length:l.maxRun});
    }
    return [...out,...base.filter(b=>b.id==='total'||/^run:\d+$/.test(b.id))];
  }
  function caseOutcome(data,masks) {
    const {a,b,target,st}=data, first={...a,masks};
    const layouts=b?wallPair(st,first,b).layouts:[first];
    if(!layouts[0].masks.length)return 'conflict';
    return layouts.some(l=>l.ring.includes(target.cell) && l.masks.every(m=>
      ((m>>l.ring.indexOf(target.cell))&1)===target.value))?'goal':null;
  }
  const usesFlagLength=id=>id==='flag-inside'||id==='flag-end'||(typeof id==='string'&&id.startsWith('other-core:'));
  // Place ONE required segment. Crossing rings transfers assignments of physical
  // cells, never the segment order, length, or an existential support layout.
  function flagSpanBounds(data,key,st){
    const rings=[data.a,data.b,data.extra].filter(Boolean),out=[],read=c=>c<0?SAFE:st[c];
    function bounds(l,g,windows,rejected=[],peer=null){
      const kept=windows.filter(w=>!rejected.some(r=>r.w===w));
      const geometry={...g,windows,kept,rejected,peer},id='span:'+g.role+':'+g.length+':'+(peer?.clue.cell??'-')+':';
      if(!kept.length){
        out.push({id:id+'none',l,geometry,impossible:true});return;
      }
      const common=(ws,field)=>ws.reduce((m,w)=>m&w[field],255);
      for(const [field,val] of [['run',MINE],['empty',SAFE]]){
        const mask=common(kept,field)&l.free&~(peer?common(windows,field):0);
        if(mask)out.push({id:id+field,l,mask,lo:val*bits8(mask),hi:val*bits8(mask),geometry});
      }
    }
    const src=data.a,flag=data.flag,fw=flagWindows(src,flag,key,st);
    if(!fw)bounds(src,{role:'anchor',flag,length:key},[]);
    else if(data.extra)for(const peer of rings.slice(1)){
      const ws=fw.spans.map(w=>({...w,empty:w.ends})),rejected=[];
      for(const w of ws){
        const mines=[],open=[];
        for(const c of peer.ring){
          const i=src.ring.indexOf(c),bit=c>=0&&i>=0?bit8(i):0;
          const v=(bit&w.run)?MINE:(bit&w.empty)?SAFE:read(c);
          if(v===MINE)mines.push(c);if(v!==SAFE)open.push(c);
        }
        if(mines.length>peer.total || open.length<peer.total)rejected.push({w,mines,open});
      }
      if(rejected.length)bounds(src,{role:'anchor',flag,length:key},ws,rejected,peer);
    }
    for(const l of rings){
      const last=remainingRun(l,st,true),blocks=quotaArcs(l.ring,c=>read(c)===MINE);
      for(const n of new Set(last?[last.length]:l.lengths)){
        if(!n||n>=8)continue;
        // A known connected block too long for every OTHER segment has to
        // be in this one. This argument requires unique multiplicity.
        const other=l.lengths.slice();other.splice(other.indexOf(n),1);
        const must=last?last.flags:blocks.filter(b=>b.length>Math.max(0,...other)).flat();
        const paths=last?last.windows:quotaWindows(l.ring,n,read,false).filter(p=>must.every(c=>p.includes(c)));
        const ws=paths.map(p=>{
          const start=l.ring.indexOf(p[0]),run=arc8(start,n);
          const empty=last?(l.free&~run&~last.completed.flat().reduce((m,c)=>m|bit8(l.ring.indexOf(c)),0)):
            bit8(start-1)|bit8(start+n);
          return {start,run,empty};
        });
        bounds(l,{role:last?'last':'required',length:n,must,completed:last?.completed||[]},ws);
      }
    }
    return out;
  }
  const flagBoundReading=(b,st)=>b.impossible?{conflict:true}:boundReading(b,st);
  const flagRootBound=b=>usesFlagLength(b.id)||b.geometry?.role==='anchor';
  // In a rejected branch a dead ring may justify a contradiction, never a
  // vacuous ordinary assignment. A peer quota card cites both named rings.
  function flagHasPremise(data,key,b,st){
    const local=l=>{
      const masks=l===data.a?relayLengths(l,data.flag).get(key):l.masks;
      return {...l,masks:masks.filter(m=>l.ring.every((c,k)=>c<0||st[c]===UNK||((m>>k)&1)===st[c]))};
    };
    const a=local(b.l);if(!a.masks.length)return false;
    if(!b.geometry?.peer)return true;
    const p=local(b.geometry.peer),joint=wallPair(st,a,p);
    return !!p.masks.length&&(!joint||!!joint.agreement.length);
  }
  function flagLocalBounds(data,axis,key,st,base){
    return [...flagCaseBounds(data,axis,key,st,base),...flagSpanBounds(data,key,st)];
  }
  function flagBase(data,axis,key){
    return [...caseBounds(data,axis,key),...(data.extra?caseBounds({a:data.extra},axis,key):[])];
  }
  // Breadth first by displayed cards. A finite budget is a discovery limit,
  // not a reason to trust an inference: replay re-reads the named bound.
  function flagLocalTrail(data,axis,key,outcome,base){
    const rings=[data.a,data.b,data.extra].filter(Boolean),ids=[...new Set(rings.flatMap(l=>l.ring).filter(c=>data.st[c]===UNK))];
    const shared=new Set(ids.filter(c=>rings.filter(l=>l.ring.includes(c)).length>1));
    const queue=[{st:data.st,trail:[]}],seen=new Set(),{target}=data;
    for(let i=0;i<queue.length&&i<180;i++){
      const {st,trail}=queue[i],next=[];
      for(const b of flagLocalBounds(data,axis,key,st,base)){
        if(!trail.length&&!flagRootBound(b))continue;
        const via={via:b.id,clue:b.l.clue.cell},r=flagBoundReading(b,st);
        if(r.conflict){if(outcome==='conflict')return [...trail,{...via,conflict:true}];continue;}
        if(r.fill==null||outcome==='conflict'&&!flagHasPremise(data,key,b,st))continue;
        if(outcome==='goal'&&r.fill===target.value&&r.free.includes(target.cell))return [...trail,{...via,cell:target.cell,val:r.fill}];
        if(trail.length>=4)continue;
        // Several cells in the same core can be handed to a single peer in
        // one card. Do not transfer the rest of the window as if it were fixed.
        if(data.extra&&b.geometry?.strip)for(const peer of rings)if(peer!==b.l){
          const cells=relaySorted(r.free.filter(c=>peer.ring.includes(c)&&(outcome==='conflict'||c!==target.cell)));
          if(cells.length>=2)next.push({...via,cells,val:r.fill});
        }
        for(const cell of r.free)if((cell!==target.cell||outcome==='conflict')&&!next.some(w=>w.cell===cell&&w.val===r.fill))
          next.push({...via,cell,val:r.fill});
      }
      const priority=w=>w.cells?2:Number(shared.has(w.cell));
      next.sort((x,y)=>priority(y)-priority(x));
      for(const w of next){
        const after=st.slice();for(const c of w.cells||[w.cell])after[c]=w.val;
        const sig=ids.map(c=>after[c]+1).join('');if(seen.has(sig))continue;
        seen.add(sig);queue.push({st:after,trail:[...trail,w]});
      }
    }
    return null;
  }
  function caseTrail(data,axis,key,outcome,extended) {
    const {target,shared}=data,{local}=caseSeed(data,axis,key);
    const base=caseBounds(data,axis,key), flag=axis.kind==='flag-length';
    if(extended)return flagLocalTrail({...data,flag:axis.flag},axis,key,outcome,base);
    const relays=flag&&!data.b?data.a.ring:shared;
    function choices(st,helper) {
      if(!helper && outcome==='goal' && st[target.cell]===target.value) return [{via:'condition'}];
      const out=[];
      for(const b of flag?flagCaseBounds(data,axis,key,st,base):base){
        if(flag && st===local && !usesFlagLength(b.id))continue;
        const r=boundReading(b,st), via={via:b.id,clue:b.l.clue.cell};
        if(!helper && outcome==='conflict' && r.conflict)return [{...via,conflict:true}];
        if(r.conflict || r.fill==null || flag&&outcome==='conflict'&&!flagHasPremise({...data,flag:axis.flag},key,b,st))continue;
        if(!helper && outcome==='goal' && r.fill===target.value && r.free.includes(target.cell))
          return [{...via,cell:target.cell,val:r.fill}];
        if(helper)for(const cell of r.free)if(cell!==target.cell && relays.includes(cell) &&
            !out.some(x=>x.cell===cell&&x.val===r.fill))out.push({...via,cell,val:r.fill});
      }
      return out;
    }
    const direct=choices(local,false); if(direct.length)return direct;
    for(const h of choices(local,true)){
      const next=local.slice();next[h.cell]=h.val;const end=choices(next,false);if(end.length)return [h,...end];
    }
    if(flag)for(const h of choices(local,true)){
      const next=local.slice();next[h.cell]=h.val;
      for(const h2 of choices(next,true)){
        const third=next.slice();third[h2.cell]=h2.val;
        const end=choices(third,false);if(end.length)return [h,h2,...end];
      }
    }
    return null;
  }
  function inspectWallCases(ctx,st,rule) {
    if(rule?.type!=='wall-layout-cases' || !Array.isArray(rule.cases))return null;
    const data=caseSetup(ctx,st,rule.source,rule.other,rule.target);
    if(!data || !caseAxes(data.a,data.b).some(a=>sameAxis(rule.axis,a)))return null;
    const axis=rule.axis, part=casePartition(data.a,axis);
    if(!part || rule.cases.length!==part.groups.size)return null;
    const log=[],live=[];let i=0;
    for(const [key,masks] of part.groups){
      const c=rule.cases[i++], outcome=caseOutcome(data,masks);
      if(!outcome || c?.key!==key || c.outcome!==outcome || !Array.isArray(c.trail) ||
          !c.trail.length || c.trail.length>5)return null;
      const {fixed,local}=caseSeed(data,axis,key), bounds=caseBounds(data,axis,key), steps=[];
      for(const [j,w] of c.trail.entries()){
        const end=j===c.trail.length-1, {target}=data;
        if(w?.via==='condition'){
          if(Object.keys(w).length!==1 || j!==0 || !end || outcome!=='goal' || local[target.cell]!==target.value)return null;
          steps.push({w});continue;
        }
        const flag=axis.kind==='flag-length';
        if(flag && end && outcome==='goal' && w?.cell!==target.cell)return null;
        const available=flag?flagLocalBounds({...data,flag:axis.flag},axis,key,local,bounds):bounds;
        const b=available.find(b=>b.id===w?.via && b.l.clue.cell===w.clue);
        if(!b || flag && !j && !flagRootBound(b))return null;
        const r=flagBoundReading(b,local);
        if(w.conflict===true){
          if(Object.keys(w).length!==3 || !end || outcome!=='conflict'|| !r.conflict)return null;
        }else{
          if(Object.keys(w).length!==4 || r.conflict || r.fill==null || w.val!==r.fill || !r.free.includes(w.cell))return null;
          if(outcome==='conflict' && (end || (flag?!flagHasPremise({...data,flag:axis.flag},key,b,local):!data.shared.includes(w.cell))))return null;
        }
        steps.push({w,b,r});if(!w.conflict)local[w.cell]=w.val;
      }
      if(outcome==='goal'){
        if(local[data.target.cell]!==data.target.value)return null;
        live.push(local);
      }
      const entry={key,outcome,fixed,steps};
      // Stable condition for every picture in this branch, including rejected
      // branches. It must not depend on either the other ring or a later step.
      if(axis.kind==='flag-length') entry.windows=flagWindows(data.a,axis.flag,key,st);
      log.push(entry);
    }
    if(!live.length)return null;
    const publish=axis.kind==='flag-length'?[data.target.cell]:[...new Set([...data.a.ring,...(data.b?.ring||[])])];
    const conclusions=publish.filter(c=>
      st[c]===UNK && live[0][c]!==UNK && live.every(s=>s[c]===live[0][c])).sort((a,b)=>a-b)
      .map(cell=>({cell,val:live[0][cell]}));
    return {...data,part,log,conclusions};
  }
  function wallCaseStep(ctx,st,target,options={},extended=false) {
    if(!ctx.wall || !validTarget(target,ctx.N*ctx.N) || st[target.cell]!==UNK)return null;
    const cache=new Map(), load=c=>{if(!cache.has(c.cell))cache.set(c.cell,caseRing(ctx.N,st,c));return cache.get(c.cell);};
    const near=(a,b,r)=>Math.abs(a%ctx.N-b%ctx.N)<=r && Math.abs((a/ctx.N|0)-(b/ctx.N|0))<=r;
    const clues=ctx.clues.filter(c=>near(c.cell,target.cell,3));
    let best=null, bestCost=Infinity;
    for(const s of clues)for(const other of [null,...clues.filter(c=>c!==s&&near(s.cell,c.cell,2)).map(c=>c.cell)]){
      if(options.source!==undefined && options.source!==s.cell || options.other!==undefined && options.other!==other)continue;
      const data=caseSetup(ctx,st,s.cell,other,target,load);if(!data)continue;
      const joint=data.b?wallPair(st,data.a,data.b).layouts:[data.a];
      const common=wallConclusions(st,joint);
      if(!common.some(c=>c.cell===target.cell&&c.val===target.value))continue;
      if(other!==null && [data.a,data.b].some(l=>l.ring.includes(target.cell) && l.masks.every(m=>
          ((m>>l.ring.indexOf(target.cell))&1)===target.value)))continue;
      for(const axis of caseAxes(data.a,data.b)){
        if(extended&&axis.kind!=='flag-length')continue;
        if(options.axisKind && options.axisKind!==axis.kind)continue;
        if(options.flag!==undefined && (axis.kind!=='flag-length'||axis.flag!==options.flag))continue;
        const part=casePartition(data.a,axis);if(!part)continue;
        const cases=[];let cards=2;
        for(const [key,masks] of part.groups){
          const outcome=caseOutcome(data,masks), trail=outcome && caseTrail(data,axis,key,outcome,extended);
          if(!trail)break;
          if(axis.kind!=='flag-length' && outcome==='goal' && (axis.kind==='layout' || options.allConclusions)){
            const {local}=caseSeed(data,axis,key),bounds=caseBounds(data,axis,key);
            for(const w of trail)if(w.cell!=null)local[w.cell]=w.val;
            for(const {cell,val} of common)if(local[cell]===UNK && trail.length<5){
              const b=bounds.find(b=>{const r=boundReading(b,local);return !r.conflict && r.fill===val && r.free.includes(cell);});
              if(!b)continue;
              if(trail[0].via==='condition')trail.shift();
              trail.push({via:b.id,clue:b.l.clue.cell,cell,val});local[cell]=val;
            }
          }
          cases.push({key,outcome,trail});cards+=trail.length;
        }
        if(cases.length!==part.groups.size || !cases.some(c=>c.outcome==='goal'))continue;
        const cost=cards*100+cases.length*10+({start:0,'flag-length':0,arc:1,layout:2})[axis.kind]+part.omit.length;
        if(cost>=bestCost)continue;
        const rule={type:'wall-layout-cases',source:s.cell,other,target:{cell:target.cell,value:target.value},axis,cases};
        const checked=inspectWallCases(ctx,st,rule);
        if(!checked || options.allConclusions && checked.conclusions.length!==common.length)continue;
        best={kind:'derive',rule,conclusions:checked.conclusions};bestCost=cost;
      }
    }
    return best || (!extended && (!options.axisKind || options.axisKind==='flag-length') ?
      wallCaseStep(ctx,st,target,options,true):null);
  }

  // An unbroken interval of k available ring sites can contain at most
  // k-floor(k/(longest+1)) mines. Shared sites are unknown, so flags are
  // outside them and are already included in the source clue's total.
  function quotaArcs(ring,keep) {
    const cut=ring.findIndex(c=>!keep(c));
    if (cut<0) return [ring.slice()];
    const arcs=[]; let arc=[];
    for (let j=1;j<=8;j++) {
      const c=ring[(cut+j)&7];
      if (keep(c)) arc.push(c);
      else if (arc.length) { arcs.push(arc); arc=[]; }
    }
    return arcs;
  }
  // Return a sufficient geometric bound and how to read it. Nothing here
  // intersects complete layouts or combines choices for different segments.
  function quotaBound(l,shared,read,lower,need) {
    const {ring}=l, ns=[...String(l.clue.value)].map(Number), total=E.wallCount(l.clue.value);
    const longest=Math.max(...ns), inGroup=c=>shared.includes(c), open=c=>read(c)!==SAFE;
    const counted=c=>inGroup(c)!==lower;
    const arcs=quotaArcs(ring,c=>open(c)&&counted(c));
    const cap=arcs.reduce((s,a)=>s+a.length-Math.floor(a.length/(longest+1)),0);
    const meets=v=>lower?v>=need:v<=need;
    const flags=ring.filter(c=>read(c)===MINE && !counted(c));
    const fixed=lower?flags.length:total-flags.length;
    if (meets(fixed)) return {kind:'fixed',bound:fixed,flags,total,lower};
    const bound=lower?total-cap:cap;
    if (meets(bound)) return {kind:'capacity',bound,arcs,cap,longest,total,lower};
    if (!longest) return null;
    const room=quotaArcs(ring,open), distinct=[...new Set(ns)];
    // Disjoint stretches of (max gap + 1) need a mine, and stretches of
    // (max run + 1) need an empty. Known neighbors can supply the flanks.
    const stretch=lower?8-total-(ns.length-1):longest;
    const blocks=[];
    for(const a of quotaArcs(ring,c=>inGroup(c)||read(c)===(lower?SAFE:MINE)))
      for(let j=0;j+stretch<a.length;j+=stretch+1) blocks.push(a.slice(j,j+stretch+1));
    const forced=lower?blocks.length:shared.length-blocks.length;
    if(blocks.length && meets(forced))return {kind:'stretches',bound:forced,blocks,stretch,lower,total,runs:ns.length};
    // With exactly one gap per identical run, values repeat every n+1
    // slots. Read a known mate only; no choice of phase is needed.
    const period=longest+1;
    if(distinct.length===1 && ns.length>1 && ns.length*period===8) {
      const pairs=[];
      for(const c of shared){
        const i=ring.indexOf(c);
        for(let j=0;j<8;j+=period){
          const mate=ring[(i+j)&7];
          if(read(mate)===(lower?MINE:SAFE)){ pairs.push([c,mate]); break; }
        }
      }
      const bound=lower?pairs.length:shared.length-pairs.length;
      if(meets(bound))return {kind:'period',bound,period,pairs,lower};
    }
    // In a spaced set, one run covers at most one site. Try each first
    // site, keeping the earliest next site that leaves the wraparound gap.
    if(ns.length>1 && longest<=4) {
      const eligible=c=>open(c) && (counted(c)||read(c)===MINE);
      let apart=[];
      for(let i=0;i<8;i++)if(eligible(ring[i])){
        const pick=[ring[i]];
        for(let j=longest;j<=8-longest;j++)if(eligible(ring[(i+j)&7])){
          pick.push(ring[(i+j)&7]);j+=longest-1;
        }
        if(pick.length>apart.length)apart=pick;
      }
      const empty=apart.length-ns.length, cap=arcs.flat().length-empty, bound=lower?total-cap:cap;
      if(empty>0 && meets(bound))return {kind:'apart',bound,apart,empty,arcs,cap,longest,total,lower};
    }
    // How many runs can stay ENTIRELY on one side? Every additional copy
    // contributes at least one mine on the other side, without choosing starts.
    const slots=(k,n)=>Math.floor((k+1)/(n+1));
    const spills=distinct.map(n=>{
      const copies=ns.filter(k=>k===n).length;
      const fit=arcs.reduce((s,a)=>s+(a.length===8?Math.floor(8/(n+1)):slots(a.length,n)),0);
      return {n,copies,fit,spill:Math.max(0,copies-fit)};
    }).filter(p=>p.spill);
    const spill=spills.reduce((s,p)=>s+p.spill,0), limit=lower?spill:total-spill;
    if(spills.length && meets(limit))return {kind:'spill',bound:limit,arcs,spills,total,lower};
    // An open arc of length k fits floor((k+1)/(n+1)) separated n-runs.
    // At saturation we know the rank of each run, not the complete layout:
    // the jth start can move only by the slack left in its own arc.
    if (distinct.length===1 && ns.length>1 && room.every(a=>a.length<8) &&
        room.reduce((s,a)=>s+slots(a.length,longest),0)===ns.length) {
      const parts=room.map(a=>{
        const k=slots(a.length,longest), slack=a.length-(k*(longest+1)-1);
        const hits=Array.from({length:k},(_,j)=>{
          const start=j*(longest+1);
          const counts=Array.from({length:slack+1},(_,d)=>a.slice(start+d,start+d+longest).filter(inGroup).length);
          return lower?Math.min(...counts):Math.max(...counts);
        });
        return {arc:a,k,slack,hits};
      });
      const bound=parts.flatMap(p=>p.hits).reduce((s,n)=>s+n,0);
      if(meets(bound))return {kind:'packed',bound,parts,n:longest,lower};
    }
    const pieces=distinct.map(n=>{
      const spans=quotaWindows(ring,n,read,ns.length===1), counts=spans.map(s=>s.filter(inGroup).length);
      return {n,copies:ns.filter(k=>k===n).length,each:lower?Math.min(...counts):Math.max(...counts),
        onlySpan:spans.length===1?spans[0]:null};
    });
    if(pieces.some(p=>!Number.isFinite(p.each)))return null;
    const sum=pieces.reduce((s,p)=>s+p.copies*p.each,0);
    if(meets(sum))return {kind:'spans',bound:sum,room,pieces,lower,single:ns.length===1,
      flags:ring.filter(c=>read(c)===MINE)};
    return null;
  }
  // Bound one side by short arcs, disjoint pairs or the segment through a
  // required mine. These witnesses never need complete ring layouts.
  function overlapFillGeometry(l,group,read,lower,need) {
    const ring=l.ring,total=E.wallCount(l.clue.value),n=Math.min(...[...String(l.clue.value)].map(Number));
    if(!n)return null;
    const counted=c=>group.includes(c)!==lower, meets=v=>lower?v>=need:v<=need;
    const room=quotaArcs(ring,c=>read(c)!==SAFE);
    const short=room.filter(a=>a.length<n && a.some(counted));
    const available=room.flat().filter(counted),lost=short.flat().filter(counted);
    const cap=available.length-lost.length,b=lower?total-cap:cap;
    if(lost.length && meets(b))return {kind:'short-arcs',short,n,total,lower,bound:b,available,lost,cap};
    const flags=ring.filter(c=>read(c)===MINE),fixed=flags.filter(c=>!counted(c));
    // Pair adjacent sites without reusing an endpoint. Even when two pairs
    // lie on one long run, that run pays for at most floor(length/2) of them.
    const ns=[...String(l.clue.value)].map(Number),pairs=[],singles=[];
    for(const arc of quotaArcs(ring,c=>read(c)!==SAFE&&(counted(c)||read(c)===MINE))){
      for(let i=0;i+1<arc.length;i+=2)pairs.push(arc.slice(i,i+2));
      if(arc.length%2)singles.push(arc.at(-1));
    }
    const allowance=ns.reduce((v,k)=>v+Math.floor(k/2),0);
    if(pairs.length>allowance){
      const cap=singles.length+pairs.length+allowance-fixed.length,bound=lower?total-cap:cap;
      if(meets(bound))return {kind:'pair-budget',pairs,singles,ns,allowance,fixed,total,lower,bound,cap};
    }
    const longest=Math.max(...ns);
    if(total-flags.length===1 && longest>1 && quotaArcs(ring,c=>read(c)===MINE).every(a=>a.length<longest)){
      // The missing longest run must use the last mine. Keep only spans
      // whose other positions are already mines, without placing other runs.
      const spans=quotaWindows(ring,longest,read,ns.length===1).filter(p=>p.filter(c=>read(c)===UNK).length===1);
      const tips=[...new Set(spans.map(p=>p.find(c=>read(c)===UNK)))];
      const required=fixed.length+1,bound=lower?required:total-required;
      if(tips.length && tips.every(c=>!counted(c)) && meets(bound))
        return {kind:'last-run-tip',flags,fixed,longest,spans,tips,total,lower,bound};
    }
    // Every mine belongs to a contiguous piece of the minimum run length.
    for(const mine of flags){
      const k=ring.indexOf(mine),paths=[];
      // If the actual run is longer, it still contains such a piece through
      // the mine. Its ends need NOT be separators.
      for(let start=0;start<(n===8?1:n);start++){
        const p=Array.from({length:n},(_,i)=>ring[(k+8-start+i)&7]);
        if(p.every(c=>read(c)!==SAFE))paths.push(p);
      }
      if(!paths.length)continue;
      const required=Math.min(...paths.map(p=>fixed.length+p.filter(c=>!counted(c)&&!fixed.includes(c)).length));
      const bound=lower?required:total-required;
      if(required>fixed.length && meets(bound))return {kind:'mine-footprint',mine,n,paths,fixed,required,total,lower,bound};
    }
    // A touching pair must belong to the only non-singleton run. If that
    // run is located, bound the rest by the available isolated sites.
    if(ns.length>1 && ns.filter(k=>k>1).length===1){
      const anchors=quotaArcs(ring,c=>read(c)===MINE).filter(a=>a.length>1);
      if(!anchors.length)return null;
      const spans=quotaWindows(ring,longest,read,false).filter(p=>anchors.every(a=>a.every(c=>p.includes(c))));
      if(spans.length!==1)return null;
      const span=spans[0], singleFlags=flags.filter(c=>!span.includes(c)), free=ns.length-1-singleFlags.length;
      const occupied=c=>span.includes(c)||read(c)===MINE;
      const places=ring.filter((c,i)=>counted(c)&&read(c)===UNK&&!occupied(c)&&
        !occupied(ring[(i+7)&7])&&!occupied(ring[(i+1)&7]));
      const used=[...span,...singleFlags].filter(counted),cap=used.length+Math.min(free,places.length);
      const bound=lower?total-cap:cap;
      if(free>=0 && meets(bound))return {kind:'isolated-capacity',anchors,span,singleFlags,free,places,used,total,cap,lower,bound};
    }
    return null;
  }
  function overlapFillBound(l,cells,read,lower,need) {
    return quotaBound(l,cells,read,lower,need) || fullRunSideBound(l,cells,read,lower,need) ||
      overlapFillGeometry(l,cells,read,lower,need);
  }
  function runQuotaPair(st,src,dst,target,savedFact) {
    const length=dst.clue.value, pos=dst.ring.indexOf(target.cell);
    if (pos<0 || !length || !src.masks.length || !dst.masks.length) return null;
    const shared=src.ring.filter(c=>st[c]===UNK && dst.ring.includes(c)).sort((a,b)=>a-b);
    const srcPos=src.ring.indexOf(target.cell);
    if (!shared.length || (srcPos>=0 && src.masks.every(m=>((m>>srcPos)&1)===target.value))) return null;
    const wrong=dst.masks.filter(m=>((m>>pos)&1)!==target.value);
    if (!wrong.length || wrong.length===dst.masks.length) return null;
    const counts=(l,ms,cells)=>{
      const mask=cells.reduce((m,c)=>m|bit8(l.ring.indexOf(c)),0);
      return ms.map(m=>bits8(m&mask));
    };
    const read=c=>c<0?SAFE:st[c], opposite=c=>c===target.cell?1-target.value:read(c);
    let joint;
    function using(cells,boundFor) {
      if(savedFact && !sameCells(savedFact.cells,cells))return null;
      const sc=counts(src,src.masks,cells), dc=counts(dst,wrong,cells);
      const below=Math.min(...sc)>Math.max(...dc);
      if(!below && Math.max(...sc)>=Math.min(...dc))return null;
      // Counts screen the candidate; matching counts alone don't imply
      // agreement at the same physical cells. Neither test is a card reason.
      joint??=wallPair(st,src,dst);
      if(!joint.agreement.length)return null;
      const limit=below?Math.max(...dc):Math.min(...dc),dir=below?1:-1;
      const end=below?Math.min(...sc):Math.max(...sc);
      for(let need=limit+dir;dir*(end-need)>=0;need+=dir){
        const source=boundFor(src,cells,read,below,need);
        if(!source)break;
        const fact={kind:'count',cells,lo:below?source.bound:0,hi:below?cells.length:source.bound};
        const subset=cells.length!==shared.length;
        if(length<=8){
          const windows=quotaWindows(dst.ring,length,opposite,true),hits=windows.map(a=>a.filter(c=>cells.includes(c)).length);
          const limit=below?Math.max(...hits):Math.min(...hits);
          if(windows.length && dir*(source.bound-limit)>0)return {fact,below,source,subset,length,windows,
            arcs:quotaArcs(dst.ring,c=>read(c)!==SAFE),limit};
        }
        const focus=boundFor(dst,cells,opposite,!below,source.bound-dir);
        if(focus){
          const pair={fact,below,source,focus,subset};
          // If the incoming group is full, its completed runs close their
          // flanks unconditionally. Restore the goal and count forward.
          if(focus.kind==='closed-quota' && fact.lo===cells.length && target.value===MINE && !cells.includes(target.cell)){
            const flags=dst.ring.filter(c=>read(c)===MINE);
            const outside=dst.ring.filter(c=>read(c)===UNK && !cells.includes(c));
            const rest=outside.filter(c=>!focus.ends.includes(c));
            if(rest.includes(target.cell) && rest.length+flags.length+cells.length===focus.total)
              pair.remainder={flags,outside,rest};
          }
          return pair;
        }
        need=source.bound;
      }
      return null;
    }
    const whole=using(shared,quotaBound)||using(shared,overlapFillBound);
    if(whole || srcPos>=0)return whole;
    // Transfer a geometrically named subregion, not arbitrary powersets of
    // the border. The rest of the shared sites are part of its complement.
    const seen=new Set();
    for(const l of [src,dst])for(const arc of quotaArcs(l.ring,c=>shared.includes(c))){
      if(arc.length<2||arc.length===shared.length)continue;
      const cells=arc.slice().sort((a,b)=>a-b),key=cells.join(',');
      if(seen.has(key))continue;seen.add(key);
      const part=using(cells,overlapFillBound);if(part)return part;
    }
    return null;
  }
  // Only the two predicates and their authentic clue IDs go on the wire.
  // The ordinary forward wall-chain verifier checks both independently.
  function wallRunQuotaStep(ctx,st,target) {
    if (!ctx.wall || !validTarget(target,ctx.N*ctx.N) || st[target.cell]!==UNK) return null;
    const cache=new Map(), load=c=>{
      if (!cache.has(c.cell)) cache.set(c.cell,wallLocal(ctx.N,st,c));
      return cache.get(c.cell);
    };
    const near=(a,b,d)=>Math.abs(a%ctx.N-b%ctx.N)<=d && Math.abs((a/ctx.N|0)-(b/ctx.N|0))<=d;
    for (const dst of ctx.clues) if (dst.value>=1 && near(dst.cell,target.cell,1)) {
      for (const src of ctx.clues) if (src.cell!==dst.cell && near(src.cell,dst.cell,2)) {
        const pair=runQuotaPair(st,load(src),load(dst),target);
        if (!pair) continue;
        const rule={type:'wall-chain',ops:[{clues:[src.cell],from:[],fact:pair.fact},
          {clues:[dst.cell],from:[0],fact:{kind:'count',cells:[target.cell],lo:target.value,hi:target.value}}]};
        const checked=WallChain.inspect(ctx,st,rule);
        if (checked) return {kind:'derive',rule,conclusions:checked.conclusions};
      }
    }
    return null;
  }
  // Recover the geometric explanation from a replayed pair, not a claimed
  // template tag. Other relay cards retain their existing presentation.
  function inspectWallRunQuota(ctx,st,rule) {
    if (!ctx.wall || rule?.type!=='wall-chain' || rule.ops?.length!==2) return null;
    const [a,b]=rule.ops;
    if (a.kind || b.kind || a.from?.length!==0 || b.from?.length!==1 || b.from[0]!==0 ||
        a.clues?.length!==1 || b.clues?.length!==1 || a.clues[0]===b.clues[0] || a.fact?.kind!=='count' ||
        b.fact?.kind!=='count' || b.fact.cells?.length!==1 || b.fact.lo!==b.fact.hi) return null;
    const source=ctx.clues.find(c=>c.cell===a.clues[0]), focus=ctx.clues.find(c=>c.cell===b.clues[0]);
    const target={cell:b.fact.cells[0],value:b.fact.lo};
    if (!source || !focus || !validTarget(target,ctx.N*ctx.N) || st[target.cell]!==UNK) return null;
    const pair=runQuotaPair(st,wallLocal(ctx.N,st,source),wallLocal(ctx.N,st,focus),target,a.fact);
    return pair && pair.fact.lo===a.fact.lo && pair.fact.hi===a.fact.hi && sameCells(a.fact.cells,pair.fact.cells) ? pair : null;
  }

  // A completed longest run forces its immediate flanks empty. Apply this
  // first to visible mines; if the side is one short of saturation, try
  // filling that side and show why the rest of the ring cannot pay the total.
  function fullRunSideBound(src,shared,read,lower,need) {
    const ring=src.ring, total=E.wallCount(src.clue.value),longest=Math.max(...String(src.clue.value).split('').map(Number));
    if(longest<=0||longest===8)return null;
    const room=ring.filter(c=>read(c)!==SAFE),side=room.filter(c=>shared.includes(c)!==lower);
    const meets=v=>lower?v>=need:v<=need;
    function fullRuns(extra) {
      const blocks=quotaArcs(ring,c=>read(c)===MINE||extra.includes(c));
      if(blocks.some(a=>a.length>longest))return null;
      const runs=blocks.filter(a=>a.length===longest);
      const ends=[...new Set(runs.flatMap(a=>[ring[(ring.indexOf(a[0])+7)&7],ring[(ring.indexOf(a.at(-1))+1)&7]]))]
        .filter(c=>read(c)===UNK&&!extra.includes(c));
      return {runs,ends};
    }
    const facts=fullRuns([]);
    if(facts){
      const excluded=facts.ends.filter(c=>side.includes(c)),cap=side.length-excluded.length,bound=lower?total-cap:cap;
      if(excluded.length && meets(bound))return {kind:'closed-flanks',longest,total,lower,bound,runs:facts.runs,ends:excluded,cap};
    }
    const cap=side.length-1,bound=lower?total-cap:cap;
    if(cap<0||!meets(bound))return null;
    const w=fullRuns(side);
    if(!w?.ends.length || room.length-w.ends.length>=total)return null;
    return {kind:'closed-quota',longest,total,lower,bound,side,runs:w.runs,ends:w.ends,room:room.length,cap};
  }
  // Transfer ONE locally justified bound, then use only the receiving clue's
  // total. No assumption on an individual goal: the whole remainder is full
  // or empty by the same equality. Known mines are outside the unknown count.
  function overlapFillPair(st,src,dst,limit) {
    if(!src.masks.length || !dst.masks.length || !['upper','lower'].includes(limit))return null;
    const shared=src.ring.filter(c=>st[c]===UNK && dst.ring.includes(c)).sort((a,b)=>a-b);
    const outside=dst.ring.filter(c=>st[c]===UNK && !shared.includes(c)).sort((a,b)=>a-b);
    if(!shared.length||!outside.length)return null;
    const flags=dst.ring.filter(c=>st[c]===MINE), total=E.wallCount(dst.clue.value),need=total-flags.length;
    const lower=limit==='lower', bound=lower?need:need-outside.length;
    if(bound<0 || bound>shared.length || (lower?bound===0:bound===shared.length))return null;
    const read=c=>c<0?SAFE:st[c], mask=shared.reduce((m,c)=>m|bit8(src.ring.indexOf(c)),0);
    if(!src.masks.every(m=>lower?bits8(m&mask)>=bound:bits8(m&mask)<=bound))return null;
    const witness=overlapFillBound(src,shared,read,lower,bound);
    if(!witness||witness.bound!==bound)return null;
    const joint=wallPair(st,src,dst);
    if(!joint?.agreement.length)return null;
    const val=lower?SAFE:MINE, fact={kind:'count',cells:shared,lo:lower?bound:0,hi:lower?shared.length:bound};
    return {src,dst,fact,source:witness,flags,total,need,bound,limit,outside,joint,
      conclusions:outside.map(cell=>({cell,val}))};
  }
  function inspectWallOverlapFill(ctx,st,rule) {
    if(!ctx.wall || rule?.type!=='wall-overlap-fill' || rule.source===rule.receiver || !Number.isInteger(rule.bound))return null;
    const a=ctx.clues.find(c=>c.cell===rule.source),b=ctx.clues.find(c=>c.cell===rule.receiver);
    if(!a||!b)return null;
    const w=overlapFillPair(st,wallLocal(ctx.N,st,a),wallLocal(ctx.N,st,b),rule.limit);
    return w && w.bound===rule.bound?w:null;
  }
  function wallOverlapFillStep(ctx,st,target) {
    if(!ctx.wall||!validTarget(target,ctx.N*ctx.N)||st[target.cell]!==UNK)return null;
    const cache=new Map(),load=c=>{if(!cache.has(c.cell))cache.set(c.cell,wallLocal(ctx.N,st,c));return cache.get(c.cell);};
    const near=(a,b,d)=>Math.max(Math.abs(a%ctx.N-b%ctx.N),Math.abs((a/ctx.N|0)-(b/ctx.N|0)))<=d;
    const ordered=ctx.clues.slice().sort((a,b)=>a.cell-b.cell),limit=target.value?'upper':'lower';
    let best=null;
    for(const receiver of ordered)if(near(receiver.cell,target.cell,1)){
      const dst=load(receiver),k=dst.ring.indexOf(target.cell);
      if(k<0 || !dst.masks.some(m=>((m>>k)&1)!==target.value))continue;
      for(const source of ordered)if(source.cell!==receiver.cell && near(source.cell,receiver.cell,2)){
        const src=load(source);if(src.ring.includes(target.cell))continue;
        const w=overlapFillPair(st,src,dst,limit);
        if(w && (!best || w.outside.length>best.conclusions.length)){
          best={kind:'derive',rule:{type:'wall-overlap-fill',source:source.cell,receiver:receiver.cell,limit,bound:w.bound},conclusions:w.conclusions};
        }
      }
    }
    return best;
  }

  // A run bounded on BOTH ends by known empty slots is finished. Other
  // flags still constrain the position of the last unplaced segment.
  function transferRunParts(l,st) {
    const {ring}=l, lengths=[...String(l.clue.value)].map(Number), read=c=>c<0?SAFE:st[c];
    if(!l.masks.length || !lengths[0])return null;
    const completed=[];
    if(lengths.length>1){
      for(const block of quotaArcs(ring,c=>read(c)===MINE)){
        const i=ring.indexOf(block[0]),j=ring.indexOf(block.at(-1));
        if(read(ring[(i+7)&7])!==SAFE || read(ring[(j+1)&7])!==SAFE)continue;
        const at=lengths.indexOf(block.length);if(at<0)return null;
        lengths.splice(at,1);completed.push(block);
      }
    }
    const used=new Set(completed.flat()), open=c=>!used.has(c)&&read(c)!==SAFE;
    const flags=ring.filter(c=>open(c)&&read(c)===MINE),arcs=quotaArcs(ring,open);
    return {lengths,completed,flags,arcs,read:c=>used.has(c)?SAFE:read(c)};
  }
  function remainingRun(l,st,allowUnique=false) {
    const parts=transferRunParts(l,st);if(parts?.lengths.length!==1)return null;
    const {lengths:[length],completed,flags,arcs,read}=parts, windows=quotaWindows(l.ring,length,read,true);
    return windows.length>(allowUnique?0:1)?{completed,length,flags,arcs,windows}:null;
  }
  function runTransferPair(st,src,dst){
    const shared=src.ring.filter(c=>st[c]===UNK && dst.ring.includes(c)).sort((a,b)=>a-b);
    if(!shared.length||!src.masks.length)return null;
    const parts=transferRunParts(dst,st);if(!parts?.lengths.length)return null;
    const {lengths,completed,flags,arcs,read}=parts,single=lengths.length===1;
    const runs=[...new Set(lengths)].map(length=>({length,copies:lengths.filter(k=>k===length).length,
      windows:quotaWindows(dst.ring,length,read,single)}));
    if(!runs.some(r=>r.copies===1&&r.windows.length>1))return null;
    const joint=wallPair(st,src,dst);
    return joint?.agreement.length?{src,dst,shared,joint,completed,flags,arcs,runs,...(single?runs[0]:{})}:null;
  }
  function transferWitness(data,st,cells,bound) {
    const {src,dst,shared,windows}=data;
    if(!windows||!Array.isArray(cells)||!cells.length||cells.length>shared.length ||
       !cells.every((c,i)=>shared.includes(c)&&(!i||cells[i-1]<c)) ||
       !Number.isInteger(bound)||bound<1||bound>cells.length)return null;
    const mask=cells.reduce((m,c)=>m|bit8(src.ring.indexOf(c)),0);
    if(!src.masks.every(m=>bits8(m&mask)>=bound))return null;
    const {kept:eligible,mines}=placeWindows(dst.ring,windows,[{cells,lo:bound,hi:cells.length}],c=>st[c]);
    if(!eligible.length||eligible.length===windows.length)return null;
    const common=mines.sort((a,b)=>a-b);
    if(!common.length || !common.some(c=>!windows.every(a=>a.includes(c))))return null;
    // If the first card already settles the entire group, this isn't a relay.
    if(bound===cells.length && common.every(c=>cells.includes(c)))return null;
    const read=c=>c<0?SAFE:st[c], n=Math.max(...[...String(src.clue.value)].map(Number));
    const left=quotaArcs(src.ring,c=>read(c)!==SAFE&&!cells.includes(c));
    let source;
    if(bound===1 && n>0 && left.every(a=>a.length<n))source={kind:'must-hit',n,left};
    else source=quotaBound(src,cells,read,true,bound)||fullRunSideBound(src,cells,read,true,bound);
    if(!source || (source.kind!=='must-hit' && source.bound!==bound))return null;
    return {...data,source,eligible,fact:{kind:'count',cells,lo:bound,hi:cells.length},
      conclusions:common.map(cell=>({cell,val:MINE}))};
  }

  function transferLimit(src,st,cells,lower,need) {
    const read=c=>c<0?SAFE:st[c], mask=cells.reduce((m,c)=>m|bit8(src.ring.indexOf(c)),0);
    if(!src.masks.every(m=>lower?bits8(m&mask)>=need:bits8(m&mask)<=need))return null;
    const ns=[...String(src.clue.value)].map(Number), longest=Math.max(...ns);
    if(lower && need===1 && longest){
      const left=quotaArcs(src.ring,c=>read(c)!==SAFE&&!cells.includes(c));
      if(left.every(a=>a.length<longest))return {kind:'must-hit',n:longest,left};
    }
    const w=quotaBound(src,cells,read,lower,need)||fullRunSideBound(src,cells,read,lower,need);
    if(w?.bound===need)return w;
    // Count distinct forced sites, not disjoint blocks: a known empty
    // between two candidates may independently forbid both from being empty.
    const max=lower?8-E.wallCount(src.clue.value)-(ns.length-1):longest, blocks=[];
    if(max<=0||max>=8)return null;
    for(const cell of cells){
      const i=src.ring.indexOf(cell);
      for(let k=0;k<=max;k++){
        const arc=Array.from({length:max+1},(_,j)=>src.ring[(i-k+j+8)&7]);
        if(arc.every(c=>c===cell || read(c)===(lower?SAFE:MINE))){blocks.push({cell,arc});break;}
      }
    }
    return (lower?blocks.length:cells.length-blocks.length)===need?
      {kind:'forced-sites',lower,bound:need,blocks,max,total:E.wallCount(src.clue.value),runs:ns.length}:null;
  }
  // Bound the other runs separately. Their windows may overlap in this
  // relaxation; it can miss a proof, but cannot eliminate a real placement.
  function transferWindowWitness(pair,st,rule,source) {
    const {cells,lo,hi,length,goal}=rule,run=pair.runs.find(r=>r.length===length&&r.copies===1);
    if(!validTarget(goal,st.length)||Object.keys(goal).length!==2||st[goal.cell]!==UNK||!pair.dst.ring.includes(goal.cell))return null;
    if(!run || run.windows.length<2 || !Array.isArray(cells) || !cells.length || cells.length>pair.shared.length ||
       !cells.every((c,i)=>pair.shared.includes(c)&&(!i||cells[i-1]<c)) ||
       !Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||lo>hi||hi>cells.length||(!lo&&hi===cells.length))return null;
    source??={lower:lo>0&&transferLimit(pair.src,st,cells,true,lo),
      upper:hi<cells.length&&transferLimit(pair.src,st,cells,false,hi)};
    if(lo>0&&!source.lower || hi<cells.length&&!source.upper)return null;
    const hits=a=>a.filter(c=>cells.includes(c)).length, others=pair.runs.filter(r=>r!==run).map(r=>{
      const counts=r.windows.map(hits);
      return {length:r.length,copies:r.copies,min:Math.min(...counts),max:Math.max(...counts),windows:r.windows};
    });
    const debit=(field)=>others.reduce((s,p)=>s+p.copies*p[field],0);
    const min=Math.max(0,lo-debit('max')),max=Math.min(length,hi-debit('min'));
    const windows=run.windows, placement=placeWindows(pair.dst.ring,windows,[{cells,lo:min,hi:max}],c=>st[c],!others.length),
      eligible=placement.kept;
    if(!eligible.length||eligible.length===windows.length)return null;
    if(lo>0&&hi<cells.length && !(windows.some(a=>hits(a)<min)&&windows.some(a=>hits(a)>max)))return null;
    const flank=a=>transferEnds(pair.dst.ring,a).includes(goal.cell);
    // Only the last unfinished segment accounts for every remaining mine.
    // With another segment still open, absence from this window is not enough.
    const outsideLast=goal.value===SAFE&&!others.length&&!placement.ends.includes(goal.cell);
    const proves=goal.value===MINE?a=>a.includes(goal.cell):outsideLast?a=>!a.includes(goal.cell):flank;
    if(!(goal.value===MINE?placement.mines:placement.safe).includes(goal.cell)||windows.every(proves) ||
       cells.includes(goal.cell)&&(lo===cells.length||hi===0))return null;
    return {...pair,length,windows,eligible,others,min,max,source,goal,outsideLast,fact:{kind:'count',cells,lo,hi},
      conclusions:[{cell:goal.cell,val:goal.value}]};
  }
  function inspectWallRunTransfer(ctx,st,rule) {
    if(!ctx.wall||rule?.type!=='wall-run-transfer'||rule.source===rule.receiver)return null;
    const a=ctx.clues.find(c=>c.cell===rule.source),b=ctx.clues.find(c=>c.cell===rule.receiver);
    if(!a||!b)return null;
    const pair=runTransferPair(st,wallLocal(ctx.N,st,a),wallLocal(ctx.N,st,b));
    if(!pair)return null;
    const legacy=Object.hasOwn(rule,'bound'),keys=legacy?['bound']:['length','lo','hi','goal'];
    if(!Object.keys(rule).every(k=>['type','source','receiver','cells',...keys].includes(k)))return null;
    return legacy?transferWitness(pair,st,rule.cells,rule.bound):transferWindowWitness(pair,st,rule);
  }
  function wallRunTransferStep(ctx,st,target) {
    if(!ctx.wall||!validTarget(target,ctx.N*ctx.N)||st[target.cell]!==UNK)return null;
    const ids=ctx.clues.slice().sort((a,b)=>a.cell-b.cell), cache=new Map(), load=c=>{
      if(!cache.has(c.cell))cache.set(c.cell,wallLocal(ctx.N,st,c));return cache.get(c.cell);
    };
    const near=(a,b,d)=>Math.max(Math.abs(a%ctx.N-b%ctx.N),Math.abs((a/ctx.N|0)-(b/ctx.N|0)))<=d;
    let best=null,cost=Infinity;
    const pairs=[];
    for(const b of ids)if(near(b.cell,target.cell,1)){
      const dst=load(b),k=dst.ring.indexOf(target.cell);
      if(k<0||!dst.masks.some(m=>((m>>k)&1)!==target.value))continue;
      for(const a of ids)if(a.cell!==b.cell&&near(a.cell,b.cell,2)){
        const src=load(a),pair=runTransferPair(st,src,dst);if(!pair)continue;
        const j=src.ring.indexOf(target.cell);
        if((j<0||src.masks.some(m=>((m>>j)&1)!==target.value)) &&
            pair.joint.layouts[1].masks.every(m=>((m>>k)&1)===target.value))pairs.push(pair);
        if(target.value!==MINE||!pair.windows)continue;
        for(let m=1;m<1<<pair.shared.length;m++){
          const cells=pair.shared.filter((_,i)=>m&(1<<i));
          for(let bound=1;bound<=Math.min(cells.length,pair.length);bound++){
            const w=transferWitness(pair,st,cells,bound);
            if(!w||!w.conclusions.some(g=>g.cell===target.cell))continue;
            const score=-1000*w.conclusions.length+32*cells.length+8*Number(w.source.kind!=='must-hit')+w.eligible.length+bound;
            if(score>=cost)continue;
            best={kind:'derive',rule:{type:'wall-run-transfer',source:a.cell,receiver:b.cell,cells,bound},conclusions:w.conclusions};cost=score;
          }
        }
      }
    }
    if(best)return best; // Keep published single-remainder mine proofs unchanged.
    for(const pair of pairs)for(let m=1;m<1<<pair.shared.length;m++){
      const cells=pair.shared.filter((_,i)=>m&(1<<i)),n=cells.length;
      let lo=n,hi=0,lower,upper;
      for(;lo>0;lo--)if((lower=transferLimit(pair.src,st,cells,true,lo)))break;
      for(;hi<n;hi++)if((upper=transferLimit(pair.src,st,cells,false,hi)))break;
      for(const [l,h] of [[lo,n],[0,hi],...(lo&&hi<n?[[lo,hi]]:[])])if(l||h<n){
        for(const r of pair.runs){
          const rule={type:'wall-run-transfer',source:pair.src.clue.cell,receiver:pair.dst.clue.cell,cells,length:r.length,lo:l,hi:h,
            goal:{cell:target.cell,value:target.value}};
          const w=transferWindowWitness(pair,st,rule,{lower:l>0&&lower,upper:h<n&&upper});
          if(!w)continue;
          const score=100*Number(l>0&&h<n)+8*n+w.eligible.length;
          if(score<cost){cost=score;best={kind:'derive',rule,conclusions:w.conclusions};}
        }
      }
    }
    return best;
  }

  // Three local rings, no board solver. The support tuple proves ONLY that
  // this case exists. No witness from it is available to the forward trail.
  function relaySupport(data,group,claim) {
    const {src,recv,cap}=data, rings=[src,recv,cap];
    const contact=(a,b)=>a.ring.filter(c=>c>=0&&b.ring.includes(c));
    const ab=contact(src,recv),ac=contact(src,cap),bc=contact(recv,cap).filter(c=>!ac.includes(c));
    const project=(l,cells)=>{const bits=cells.map(c=>bit8(l.ring.indexOf(c)));
      return mask=>bits.reduce((p,b,i)=>p|((mask&b)?1<<i:0),0);};
    const as=project(src,ab),bs=project(recv,ab),at=project(src,ac),bt=project(recv,bc);
    const ct=project(cap,[...ac,...bc]),cKey=(x,y)=>at(x)|(bt(y)<<ac.length);
    if(claim!==undefined){
      if(!Array.isArray(claim)||claim.length!==3||!group.includes(claim[0])||
          !rings.every((l,i)=>l.masks.includes(claim[i])))return null;
      const [x,y,z]=claim;return as(x)===bs(y)&&cKey(x,y)===ct(z)?claim:null;
    }
    const caps=new Map(cap.masks.map(z=>[ct(z),z]));
    for(const x of group)for(const y of recv.masks)if(as(x)===bs(y)){
      const z=caps.get(cKey(x,y));if(z!==undefined)return [x,y,z];
    }
    return null;
  }
  const relaySorted=cs=>cs.slice().sort((a,b)=>a-b);
  const samePath=(a,b)=>a.length===b.length && (a.every((c,i)=>c===b[i])||a.every((c,i)=>c===b[b.length-1-i]));
  function relayLengths(src,flag){
    if(!src.ring.includes(flag)||!(src.flag&bit8(src.ring.indexOf(flag)))||new Set(src.lengths).size<2)return null;
    return casePartition(src,{kind:'flag-length',flag})?.groups||null;
  }
  function relayFootprint(l,w){
    return [[w.inside,MINE],[w.ends,SAFE]].flatMap(([mask,val])=>
      keys8(mask&l.free).map(k=>({cell:l.ring[k],val})));
  }
  function relayQuota(l,local,target){
    if(!l.ring.includes(target.cell)||local[target.cell]!==UNK)return null;
    const mines=l.ring.filter(c=>local[c]===MINE), free=l.ring.filter(c=>local[c]===UNK);
    const need=l.total-mines.length;
    return (target.value===SAFE?need===0:need===free.length)?{l,mines,free,need}:null;
  }
  function relayDirect(data,st,windows,cell,allowWindow=false){
    const {src,cap,target}=data;
    if(st[cell]!==UNK||cell===target.cell||!cap.ring.includes(cell))return null;
    const k=src.ring.indexOf(cell);if(k<0)return null;
    const val=windows.inside&bit8(k)?MINE:windows.ends&bit8(k)?SAFE:null;
    if(val===null)return null;
    const local=st.slice();local[cell]=val;
    const head={op:{via:'anchor-cell',clue:src.clue.cell,cell,val},l:src};
    const quota=relayQuota(cap,local,target);
    if(quota)return relayQuota(cap,st,target)?null:[head,
      {op:{via:'quota',clue:cap.clue.cell,cell:target.cell,val:target.value},quota}];
    if(!allowWindow)return null;
    // Place the cap's last segment using the PRE-branch board. Its windows
    // already cover the remaining flags and avoid all empties and closed runs.
    const run=remainingRun(cap,st);
    if(!run)return null;
    const wanted=w=>Number(w.includes(target.cell))===target.value;
    if(run.windows.every(wanted) || !run.windows.some(wanted))return null;
    const eligible=run.windows.filter(w=>Number(w.includes(cell))===val);
    if(!eligible.length || !eligible.every(wanted))return null;
    return [head,{op:{via:'cap-window',clue:cap.clue.cell,from:cell,length:run.length,
      starts:relaySorted(eligible.map(w=>w[0])),cell:target.cell,val:target.value},run,eligible,condition:head.op}];
  }
  function relaySourceRun(src,st,flag,windows,key){
    if(windows.spans.length!==1)return null;
    const local=st.slice();for(const f of relayFootprint(src,windows))local[f.cell]=f.val;
    const run=remainingRun(src,local,true),closed=run?.completed.find(cs=>cs.includes(flag));
    if(!closed||closed.length!==key)return null;
    const fits=run.arcs.filter(cs=>cs.length>=run.length);if(fits.length!==1)return null;
    const [strip]=fits, core=strip.slice(strip.length-run.length,run.length);
    return core.length?{local,run,strip,core,closed}:null;
  }
  function relayShared(data,sourceRun,cell) {
    const {src,recv,target}=data,{run,strip,core}=sourceRun;
    if(cell===target.cell || !core.includes(cell) || !recv.ring.includes(cell) || sourceRun.local[cell]!==UNK)return null;
    const local=sourceRun.local.slice();local[cell]=MINE;
    // Remove only runs independently closed in the RECEIVING order. A
    // single-segment receiver needs no such step and need not see the anchor.
    const rr=remainingRun(recv,local,true);
    if(!rr || !rr.flags.includes(cell) || rr.length!==run.length || rr.windows.length!==1)return null;
    const [path]=rr.windows,arc=rr.arcs.find(a=>rr.flags.every(c=>a.includes(c)));
    if(!arc)return null;
    const where=rr.flags.map(c=>arc.indexOf(c)), lo=Math.max(0,Math.max(...where)-rr.length+1);
    const hi=Math.min(Math.min(...where),arc.length-rr.length);
    if(lo!==hi || !samePath(path,arc.slice(lo,lo+rr.length)))return null;
    // Even an equal-length window with the same number of shared sites is
    // insufficient. Check the entire physical path, up to traversal direction.
    const twin=run.windows.find(s=>samePath(s,path));if(!twin)return null;
    if(!path.some(c=>local[c]===UNK) || relayQuota(recv,local,target))return null;
    path.forEach(c=>{local[c]=MINE;});
    const quota=relayQuota(recv,local,target);if(!quota)return null;
    return [
      {op:{via:'remaining-core',clue:src.clue.cell,length:run.length,cell,val:MINE},strip,closed:sourceRun.closed,completed:run.completed},
      ...rr.completed.map(closed=>{
        const i=recv.ring.indexOf(closed[0]),j=recv.ring.indexOf(closed.at(-1));
        return {op:{via:'closed-run',clue:recv.clue.cell,cells:relaySorted(closed)},closed,
          ends:[recv.ring[(i+7)&7],recv.ring[(j+1)&7]]};
      }),
      {op:{via:'shared-run',clue:recv.clue.cell,source:src.clue.cell,cells:relaySorted(path)},
        path,twin,arc,flags:rr.flags,length:rr.length,start:lo,completed:rr.completed},
      {op:{via:'quota',clue:recv.clue.cell,cell:target.cell,val:target.value},quota}
    ];
  }
  function relayData(ctx,st,rule,load){
    if(!ctx.wall || rule?.type!=='wall-flag-relay-cases' || rule.axis?.kind!=='flag-length' ||
        !validTarget(rule.target,ctx.N*ctx.N) || st[rule.target.cell]!==UNK)return null;
    const ids=[rule.source,rule.receiver,rule.cap], flag=rule.axis.flag;
    if(new Set(ids).size!==3 || !Number.isInteger(flag)||st[flag]!==MINE)return null;
    const rings=ids.map(id=>{const c=ctx.clues.find(c=>c.cell===id);return c && (load?load(c):caseRing(ctx.N,st,c));});
    if(rings.some(l=>!l?.masks.length))return null;
    const [src,recv,cap]=rings;
    if(!src.ring.includes(flag))return null;
    if(rule.trailKind==='local-bounds'){
      const touch=(a,b)=>a.ring.some(c=>st[c]===UNK && b.ring.includes(c));
      if(!rings.some(l=>l.ring.includes(rule.target.cell))||
          rings.some(l=>!rings.some(r=>l!==r&&touch(l,r))))return null;
    }else if(rule.trailKind!==undefined||!src.ring.some(c=>st[c]===UNK && recv.ring.includes(c))||
        ![recv,cap].every(l=>l.ring.includes(rule.target.cell)))return null;
    return {src,recv,cap,flag,target:rule.target};
  }
  function sameRelayOp(actual,op){
    return actual && Object.keys(actual).length===Object.keys(op).length &&
      Object.keys(op).every(k=>Array.isArray(op[k])?Array.isArray(actual[k]) &&
        actual[k].length===op[k].length && op[k].every((v,i)=>actual[k][i]===v):actual[k]===op[k]);
  }
  function inspectWallFlagRelay(ctx,st,rule){
    const d=relayData(ctx,st,rule);if(!d || !Array.isArray(rule.cases))return null;
    const groups=relayLengths(d.src,d.flag);
    if(!groups || groups.size!==rule.cases.length || !sameAxis(rule.axis,{kind:'flag-length',flag:d.flag}))return null;
    if(rule.trailKind==='local-bounds')return relayLocalReplay(d,st,rule,groups);
    const log=[];let i=0;
    for(const [key,masks] of groups){
      const c=rule.cases[i++];if(c?.key!==key || c.outcome!=='goal'||!Array.isArray(c.trail)||
        !Array.isArray(c.support)||!relaySupport(d,masks,c.support))return null;
      const windows=flagWindows(d.src,d.flag,key,st),w=c.trail[0];
      if(!windows||!Number.isInteger(w?.cell))return null;
      let steps;
      if(w.via==='anchor-cell')steps=relayDirect(d,st,windows,w.cell,c.trail[1]?.via==='cap-window');
      else if(w.via==='remaining-core'){
        const run=relaySourceRun(d.src,st,d.flag,windows,key);
        steps=run&&relayShared(d,run,w.cell);
      }
      if(!steps || steps.length!==c.trail.length || !steps.every((s,j)=>sameRelayOp(c.trail[j],s.op)))return null;
      log.push({key,windows,fixed:relayFootprint(d.src,windows),steps});
    }
    if(new Set(log.map(c=>c.steps[0].op.via)).size!==2)return null;
    return {...d,log,conclusions:[{cell:d.target.cell,val:d.target.value}]};
  }
  function relayWholeStep(ctx,st,target,options={}){
    if(!ctx.wall || ctx.clues.length<3 || !validTarget(target,ctx.N*ctx.N) || st[target.cell]!==UNK)return null;
    const cache=new Map(),load=c=>{if(!cache.has(c.cell))cache.set(c.cell,caseRing(ctx.N,st,c));return cache.get(c.cell);};
    const near=(a,b,n)=>Math.max(Math.abs(a%ctx.N-b%ctx.N),Math.abs((a/ctx.N|0)-(b/ctx.N|0)))<=n;
    const ends=ctx.clues.filter(c=>near(c.cell,target.cell,1)).sort((a,b)=>a.cell-b.cell);
    if(ends.length<2)return null;
    for(const s of ctx.clues){
      if(!near(s.cell,target.cell,3)||options.source!=null&&s.cell!==options.source)continue;
      const src=load(s);if(!src.flag || new Set(src.lengths).size<2)continue;
      for(const f of keys8(src.flag)){
        const flag=src.ring[f];if(options.flag!=null && flag!==options.flag)continue;
        const groups=relayLengths(src,flag);if(!groups)continue;
        for(const r of ends)for(const p of ends){
          if(options.receiver!=null&&r.cell!==options.receiver || options.cap!=null&&p.cell!==options.cap)continue;
          const rule={type:'wall-flag-relay-cases',source:s.cell,receiver:r.cell,cap:p.cell,axis:{kind:'flag-length',flag},
            target:{cell:target.cell,value:target.value},cases:[]};
          const d=relayData(ctx,st,rule,load);if(!d)continue;
          for(const [key,masks] of groups){
            const windows=flagWindows(src,flag,key,st);if(!windows)break;
            let steps;
            const footprint=relayFootprint(src,windows);
            for(const {cell} of footprint){
              steps=relayDirect(d,st,windows,cell);if(steps)break;
            }
            if(!steps){
              const run=relaySourceRun(src,st,flag,windows,key);
              if(run)for(const cell of run.core){steps=relayShared(d,run,cell);if(steps)break;}
            }
            if(!steps)for(const {cell} of footprint){
              steps=relayDirect(d,st,windows,cell,true);if(steps)break;
            }
            if(!steps)break;
            const support=relaySupport(d,masks);if(!support)break;
            rule.cases.push({key,outcome:'goal',trail:steps.map(s=>s.op),support});
          }
          if(rule.cases.length===groups.size && new Set(rule.cases.map(c=>c.trail[0].via)).size===2)
            return {kind:'derive',rule,conclusions:[{cell:target.cell,val:target.value}]};
        }
      }
    }
    return null;
  }

  function relayLocalData(d,st){
    return {a:d.src,b:d.recv,extra:d.cap,flag:d.flag,target:d.target,st};
  }
  function relayLocalReplay(d,st,rule,groups){
    const data=relayLocalData(d,st),axis=rule.axis,log=[],used=new Set();let live=0;
    for(const [key,masks] of groups){
      const c=rule.cases[log.length],goal=c?.outcome==='goal';
      if(c?.key!==key || !goal&&c.outcome!=='conflict'||!Array.isArray(c.trail)||!c.trail.length||c.trail.length>5)return null;
      if(goal){if(!Array.isArray(c.support)||!relaySupport(d,masks,c.support))return null;live++;}
      else if('support' in c)return null;
      const local=st.slice(),base=flagBase(data,axis,key),steps=[];
      for(const [i,w] of c.trail.entries()){
        const end=i===c.trail.length-1;
        const b=flagLocalBounds(data,axis,key,local,base).find(b=>b.id===w?.via&&b.l.clue.cell===w.clue);
        if(!b||!i&&!flagRootBound(b))return null;
        used.add(b.l);if(b.geometry?.peer)used.add(b.geometry.peer);
        const r=flagBoundReading(b,local),via={via:b.id,clue:b.l.clue.cell};
        if(r.conflict){
          if(!end||goal||!sameRelayOp(w,{...via,conflict:true}))return null;
        }else{
          if(r.fill==null || !goal&&!flagHasPremise(data,key,b,local) ||
              end&&(!goal||w.cell!==d.target.cell||w.val!==d.target.value))return null;
          if(Array.isArray(w.cells)){
            if(!b.geometry?.strip||w.cells.length<2||w.cells.length>8||
                !w.cells.every((c,j)=>r.free.includes(c)&&(!j||c>w.cells[j-1]))||
                ![d.src,d.recv,d.cap].some(p=>p!==b.l&&w.cells.every(c=>p.ring.includes(c)))||
                !sameRelayOp(w,{...via,cells:w.cells,val:r.fill}))return null;
          }else if(!r.free.includes(w.cell)||!sameRelayOp(w,{...via,cell:w.cell,val:r.fill}))return null;
          for(const c of w.cells||[w.cell])local[c]=w.val;
        }
        steps.push({w,b,r});
      }
      const windows=flagWindows(d.src,d.flag,key,st);
      log.push({key,outcome:c.outcome,windows,fixed:[],steps});
    }
    return live&&used.size===3?{...d,...data,part:{groups},log,conclusions:[{cell:d.target.cell,val:d.target.value}]}:null;
  }
  // Require all three clues for a new three-ring candidate. In particular a
  // last window which already settles the target is not a branch handoff.
  function relayNeedsThree(d,st){
    const opposite=l=>{
      const k=l.ring.indexOf(d.target.cell);
      return k<0?l:{...l,masks:l.masks.filter(m=>((m>>k)&1)!==d.target.value)};
    };
    const rings=[d.src,d.recv,d.cap].map(opposite);
    return rings.every(l=>l.masks.length)&&rings.every((a,i)=>rings.slice(i+1).every(b=>{
      const p=wallPair(st,a,b);return !p||p.agreement.length;
    })) && !relaySupport({src:rings[0],recv:rings[1],cap:rings[2]},rings[0].masks);
  }
  function wallFlagRelayStep(ctx,st,target,options={}){
    const historical=relayWholeStep(ctx,st,target,options);
    if(historical || !ctx.wall || ctx.clues.length<3 || !validTarget(target,ctx.N*ctx.N) || st[target.cell]!==UNK)return historical;
    const near=(a,b)=>Math.max(Math.abs(a%ctx.N-b%ctx.N),Math.abs((a/ctx.N|0)-(b/ctx.N|0)));
    const clues=ctx.clues.filter(c=>near(c.cell,target.cell)<=5).sort((a,b)=>a.cell-b.cell);
    const cache=new Map(),load=c=>{if(!cache.has(c.cell))cache.set(c.cell,caseRing(ctx.N,st,c));return cache.get(c.cell);};
    let best=null,bestCost=Infinity;
    for(const s of clues){
      if(options.source!=null&&options.source!==s.cell)continue;
      const src=load(s);if(!src.flag||new Set(src.lengths).size<2)continue;
      for(const r of clues)for(const p of clues){
        if(r===p||r===s||p===s||options.receiver!=null&&options.receiver!==r.cell||options.cap!=null&&options.cap!==p.cell||
            options.receiver==null&&options.cap==null&&r.cell>p.cell)continue;
        if(Math.min(...[s,r,p].map(c=>near(c.cell,target.cell)))!==1)continue;
        for(const k of keys8(src.flag)){
          const flag=src.ring[k];if(options.flag!=null&&flag!==options.flag)continue;
          const groups=relayLengths(src,flag);if(!groups)continue;
          const axis={kind:'flag-length',flag},rule={type:'wall-flag-relay-cases',trailKind:'local-bounds',
            source:s.cell,receiver:r.cell,cap:p.cell,axis,target:{cell:target.cell,value:target.value},cases:[]};
          const d=relayData(ctx,st,rule,load);if(!d||!relayNeedsThree(d,st))continue;
          const data=relayLocalData(d,st);
          for(const [key,masks] of groups){
            const support=relaySupport(d,masks),outcome=support?'goal':'conflict';
            const trail=flagLocalTrail(data,axis,key,outcome,flagBase(data,axis,key));if(!trail)break;
            rule.cases.push({key,outcome,trail,...(support?{support}:{})});
          }
          if(rule.cases.length===groups.size && rule.cases.some(c=>c.outcome==='goal')){
            const ns=rule.cases.map(c=>c.trail.length),cost=10*ns.reduce((x,y)=>x+y,0)+Math.max(...ns);
            if(cost<bestCost){bestCost=cost;best={kind:'derive',rule,conclusions:[{cell:target.cell,val:target.value}]};}
          }
        }
      }
    }
    return best;
  }

  function clueInfo(st, c, adj) {
    let m = 0; const U = [];
    for (const j of adj[c.cell]) {
      if (st[j] === MINE) m++;
      else if (st[j] === UNK) U.push(j);
    }
    return { m, U };
  }

  function weightedInfo(N, st, clue, adj, assumed) {
    let known = 0, singles = 0, doubles = 0;
    const unknown = [];
    for (const cell of adj[clue.cell]) {
      const v = cell === assumed?.cell ? assumed.val : st[cell];
      const w = E.mineWeight(Math.floor(cell / N), cell % N, true);
      if (v === MINE) known += w;
      else if (v === UNK) {
        unknown.push(cell);
        if (w === 1) singles++;
        else doubles++;
      }
    }
    const need = clue.value - known;
    // A single weight-1 cell fills every gap between the even sums of the weight-2 cells.
    const possible = need >= 0 && need <= singles + 2 * doubles && (singles > 0 || need % 2 === 0);
    return { known, singles, doubles, unknown, need, possible };
  }

  // Remainder = mines inside + mines outside. A legal split fits both groups.
  function totalPartitionInfo(ctx, st, clue) {
    if (ctx.total == null) return null;
    const local = Count.numericClueInfo(ctx, st, ctx.wall ? { ...clue, value: E.wallCount(clue.value) } : clue), outside = [];
    if (!local.cells.length || !local.need.length) return null;
    let known = 0;
    for (let i = 0; i < st.length; i++) {
      if (st[i] === MINE) known++;
      else if (st[i] === UNK && !local.cells.includes(i)) outside.push(i);
    }
    const remaining = ctx.total - known;
    if (!outside.length || remaining <= 0 || remaining >= local.cells.length + outside.length) return null;
    let localCounts = local.need;
    if (ctx.multi) {
      // [M] weights apply to the clue, while [R] counts every mine once.
      const doubles = local.cells.filter(c => Count.clueWeight(ctx, c) === 2).length;
      const singles = local.cells.length - doubles, counts = new Set();
      for (let d = 0; d <= doubles; d++) for (let s = 0; s <= singles; s++) {
        if (local.need.includes(2 * d + s)) counts.add(d + s);
      }
      localCounts = [...counts].sort((a, b) => a - b);
    }
    const splits = localCounts.map(inside => [inside, remaining - inside])
      .filter(([, other]) => other >= 0 && other <= outside.length);
    if (splits.length !== 1) return null;
    const [[insideCount, outsideCount]] = splits;
    const fill = (group, count) => count === 0 || count === group.length
      ? group.map(cell => ({ cell, val: Number(count > 0) })) : [];
    // If the clue already fixed the inside count, leave those cells to the simpler clue rule.
    const conclusions = [...(localCounts.length > 1 ? fill(local.cells, insideCount) : []),
      ...fill(outside, outsideCount)].sort((a, b) => a.cell - b.cell);
    return conclusions.length ? { local, localCounts, known, remaining, outside, insideCount, outsideCount, conclusions } : null;
  }

  function quadGroup(st, block) {
    return block && !block.some(i => st[i] === MINE) ? block.filter(i => st[i] === UNK) : [];
  }

  // Rebuild the groups from their square coordinates and the current proof state.
  function quadPackingInfo(N, st, clue, tops, adj) {
    if (!clue || !Array.isArray(tops) || tops.length > 8) return null;
    const { m, U } = clueInfo(st, clue, adj);
    const outside = new Set(U);
    const groups = [];
    for (const top of tops) {
      const group = quadGroup(st, E.quadBlock(N, top));
      if (!group.length || !group.every(i => outside.delete(i))) return null;
      groups.push(group);
    }
    return { groups, need: clue.value - m, outside: [...outside] };
  }

  // A clue has at most 8 unknown neighbors. Pack disjoint groups by their
  // occupied-neighbor mask, keeping the packing that guarantees the most mines.
  function findQuadPacking(st, U, blocks) {
    const bits = new Map(U.map((i, k) => [i, 1 << k]));
    const dp = new Array(1 << U.length);
    dp[0] = [];
    for (const block of blocks) {
      const group = quadGroup(st, block);
      if (!group.length || !group.every(i => bits.has(i))) continue;
      const mask = group.reduce((acc, i) => acc | bits.get(i), 0);
      for (let used = dp.length - 1; used >= 0; used--) {
        if (!dp[used] || (used & mask)) continue;
        const next = used | mask, k = dp[used].length + 1;
        if (!dp[next] || dp[next].length < k) dp[next] = dp[used].concat(block[0]);
      }
    }
    let best = null;
    for (let mask = 1; mask < dp.length; mask++) {
      const tops = dp[mask];
      if (!tops || (best && tops.length < best.tops.length)) continue;
      const outside = U.filter((_, k) => !(mask & (1 << k)));
      if (!best || tops.length > best.tops.length || outside.length > best.outside.length) best = { tops, outside };
    }
    return best;
  }

  function quadOverlapInfo(N, st, source, clue, tops, adj) {
    if (!source || !clue || source.cell === clue.cell) return null;
    const pack = quadPackingInfo(N, st, source, tops, adj);
    if (!pack) return null;
    const { S, B, r2, sMin, sMax } = diffInfo(st, source, clue, adj);
    const limit = pack.need - pack.groups.length;
    if (!S.length || !B.length || pack.groups.some(g => g.some(i => S.includes(i))) ||
        limit < sMin || limit >= sMax || r2 - limit !== B.length) return null;
    return { ...pack, shared: S, rest: B, limit, r2 };
  }

  // Decode older quad-joint-quota certificates saved before reusable bounds.
  function quadPairInfo(left, right) {
    const shared = left.filter(i => right.includes(i));
    const a = left.filter(i => !right.includes(i)), b = right.filter(i => !left.includes(i));
    return shared.length && a.length && b.length ? { groups: [left, right], shared, wings: [...a, ...b] } : null;
  }

  function quadJointInfo(N, st, source, clue, rule, adj) {
    if (!source || !clue || source.cell === clue.cell) return null;
    const pair = tops => Array.isArray(tops) && tops.length === 2 &&
      quadPairInfo(...tops.map(top => quadGroup(st, E.quadBlock(N, top))));
    const first = pair(rule.sourcePair), second = pair(rule.cluePair);
    if (!first || !second) return null;
    const p = quadPackingInfo(N, st, source, rule.sourcePacks, adj);
    const q = quadPackingInfo(N, st, clue, rule.cluePacks, adj);
    if (!p || !q || p.need - p.groups.length !== 1 || q.need - q.groups.length !== 2) return null;
    if (!first.wings.every(i => p.outside.includes(i))) return null;
    const union = [...second.shared, ...second.wings];
    if (!union.every(i => q.outside.includes(i)) ||
        !first.shared.every(i => q.outside.includes(i) && !union.includes(i))) return null;
    // The shared group from the first pair leaves at most one mine for the
    // entire second pair. That mine covers both squares at their intersection.
    const conclusions = second.wings.map(cell => ({ cell, val: SAFE }));
    if (second.shared.length === 1) conclusions.push({ cell: second.shared[0], val: MINE });
    conclusions.sort((a, b) => a.cell - b.cell);
    return { first, second, p, q, conclusions };
  }

  function knownMinesArr(st) {
    const a = [];
    for (let i = 0; i < st.length; i++) if (st[i] === MINE) a.push(i);
    return a;
  }

  // connected components of the non-safe graph (unknown or known mine), optionally removing `skip`
  // (skip may be a single cell index, -1, or a Set of cell indices)
  function connComps(st, skip, adj, n) {
    let skipSet = null;
    if (skip instanceof Set) skipSet = skip;
    else if (typeof skip === 'number' && skip >= 0) { skipSet = new Set(); skipSet.add(skip); }
    const comp = new Int16Array(n).fill(-1);
    let cid = 0;
    for (let i = 0; i < n; i++) {
      if ((skipSet && skipSet.has(i)) || st[i] === SAFE || comp[i] >= 0) continue;
      const stack = [i]; comp[i] = cid;
      while (stack.length) {
        const u = stack.pop();
        for (const v of adj[u]) {
          if ((skipSet && skipSet.has(v)) || st[v] === SAFE || comp[v] >= 0) continue;
          comp[v] = cid; stack.push(v);
        }
      }
      cid++;
    }
    return comp;
  }

  // Naive exact-k cardinality encoding (sequential counter) for the SAT oracle's [R] total constraint.
  // Adds auxiliary variables after s.nVars and clauses for at-most-k over `lits`.

  function findCorridor(st, U, mines, adj, n) {
    const k = U.length;
    if (k < 2 || mines.length < 2) return null;
    const check = (S) => {
      const comp = connComps(st, new Set(S), adj, n);
      let a = mines[0], b = null;
      for (let i = 1; i < mines.length; i++) if (comp[mines[i]] !== comp[a]) { b = mines[i]; break; }
      return b == null ? null : { S, pair: [a, b] };
    };
    for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) {
      const r = check([U[i], U[j]]);
      if (r) return r;
    }
    if (k >= 3) {
      for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) for (let l = j + 1; l < k; l++) {
        const r = check([U[i], U[j], U[l]]);
        if (r) return r;
      }
    }
    return null;
  }

  function pathSplitCase(st, clue, x, adj) {
    const { m, U } = clueInfo(st, clue, adj);
    const need = clue.value - m;
    if (!U.includes(x) || need < 1 || need >= U.length) return null;
    return { ...clue, m, need, outside: U.filter(v => v !== x) };
  }

  function pathQuotaInfo(st, outer, source, adj) {
    const { m, U: group } = clueInfo(st, source, adj);
    const exact = source.value - m;
    if (exact < 1 || exact >= group.length || exact >= outer.need ||
        group.some(v => !outer.outside.includes(v))) return null;
    const rest = outer.outside.filter(v => !group.includes(v));
    const remaining = outer.need - exact;
    if (remaining > rest.length) return null;
    return { group, exact, rest, remaining };
  }

  function pathQuotaCaps({ group, exact, rest, remaining }) {
    return [{ outside: group, need: exact + 1 }, { outside: rest, need: remaining }];
  }

  // Shortest paths by the number of unknown neighbours of one clue. Entering
  // one of those cells costs 1; other non-safe cells cost 0. Removing cycles
  // never increases the cost, so a finite minimum is at most group.length.
  function cluePathDistances(st, start, group, adj) {
    const charged = new Set(group);
    const dist = new Int8Array(st.length).fill(-1);
    const layers = Array.from({ length: group.length + 1 }, () => []);
    dist[start] = 0;
    layers[0].push(start);
    for (let d = 0; d < layers.length; d++) {
      const layer = layers[d];
      for (let i = 0; i < layer.length; i++) {
        const a = layer[i];
        if (dist[a] !== d) continue;
        for (const b of adj[a]) {
          if (st[b] === SAFE) continue;
          const next = d + Number(charged.has(b));
          if (next >= layers.length || (dist[b] >= 0 && dist[b] <= next)) continue;
          dist[b] = next;
          layers[next].push(b);
        }
      }
    }
    return dist;
  }

  // Reachability with every case kept below its threshold. A simple path with
  // these budgets is a walk counted here; any counted walk can also have its
  // cycles erased, which only reduces the costs. The unknown conclusion cell
  // remains passable and free. A shared cell contributes to all its cases.
  // A null result means the search was incomplete, never that a path is absent.
  function pathSplitReachable(st, a, cases, adj, work, goals) {
    const n = st.length;
    const mask = new Uint8Array(n), stride = [];
    let base = 1;
    for (let i = 0; i < cases.length; i++) {
      stride.push(base);
      base *= cases[i].need;
      for (const v of cases[i].outside) mask[v] |= 1 << i;
    }
    const pending = new Set(goals);
    const reached = new Uint8Array(n);
    const seen = new Set([a]);
    const q = [a]; // state = (mixed-radix visit counts) * n + cell
    for (let head = 0; head < q.length; head++) {
      if (work.left-- <= 0) return null;
      const v = q[head] % n, counts = Math.floor(q[head] / n);
      reached[v] = 1;
      if (pending.delete(v) && pending.size === 0) break;
      for (const nv of adj[v]) {
        if (st[nv] === SAFE) continue;
        let next = counts;
        for (let bits = mask[nv]; bits; bits &= bits - 1) {
          const i = 31 - Math.clz32(bits & -bits), need = cases[i].need;
          if (Math.floor(counts / stride[i]) % need === need - 1) { next = -1; break; }
          next += stride[i];
        }
        if (next < 0) continue;
        const key = next * n + nv;
        if (seen.has(key)) continue;
        seen.add(key);
        q.push(key);
      }
    }
    return reached;
  }

  function reachableCells(reached) {
    const cells = [];
    for (let i = 0; i < reached.length; i++) if (reached[i]) cells.push(i);
    return cells;
  }

  function sameCells(a, b) {
    return Array.isArray(a) && a.length === b.length && b.every((cell, i) => a[i] === cell);
  }

  function diffInfo(st, c1, c2, adj) {
    const i1 = clueInfo(st, c1, adj), i2 = clueInfo(st, c2, adj);
    const r1 = c1.value - i1.m, r2 = c2.value - i2.m;
    const set2 = new Set(i2.U);
    const set1 = new Set(i1.U);
    const S = i1.U.filter(x => set2.has(x));
    const A = i1.U.filter(x => !set2.has(x));
    const B = i2.U.filter(x => !set1.has(x));
    const nA = A.length, nB = B.length, nS = S.length;
    const sMin = Math.max(0, r1 - nA, r2 - nB);
    const sMax = Math.min(nS, r1, r2);
    const feasible = sMin <= sMax;
    const forced = { A: null, B: null, S: null };
    if (feasible) {
      if (nA > 0) {
        if (r1 - sMax === nA) forced.A = MINE;
        else if (r1 - sMin === 0) forced.A = SAFE;
      }
      if (nB > 0) {
        if (r2 - sMax === nB) forced.B = MINE;
        else if (r2 - sMin === 0) forced.B = SAFE;
      }
      if (nS > 0) {
        if (sMin === nS) forced.S = MINE;
        else if (sMax === 0) forced.S = SAFE;
      }
    }
    return { c1, c2, m1: i1.m, m2: i2.m, r1, r2, A, B, S, nA, nB, nS, sMin, sMax, feasible, forced,
      adjacent: adj[c1.cell].includes(c2.cell) };
  }

  function slimDiff(d) {
    return {
      m1: d.m1, m2: d.m2, r1: d.r1, r2: d.r2,
      A: d.A.slice(), B: d.B.slice(), S: d.S.slice(),
      nA: d.nA, nB: d.nB, nS: d.nS, sMin: d.sMin, sMax: d.sMax,
      forced: { A: d.forced.A, B: d.forced.B, S: d.forced.S },
    };
  }

  function diffConclusions(d) {
    const conclusions = [];
    for (const key of ['A', 'B', 'S']) {
      const val = d.forced[key];
      if (val === MINE || val === SAFE) for (const cell of d[key]) conclusions.push({ cell, val });
    }
    return conclusions;
  }

  // Decode legacy saved quad-diff-cover certificates.
  function quadDiffCoverInfo(N, st, c1, c2, cell, tops, adj) {
    if (st[cell] !== UNK || c1.cell === c2.cell) return null;
    const d = diffInfo(st, c1, c2, adj);
    // If T is in B and r2-r1 = |B|-1, then T >= m(A): even filling
    // every other cell of B cannot cover any of A without using T.
    if (!d.feasible || !d.S.length || !d.B.includes(cell) || d.r2 - d.r1 !== d.B.length - 1 ||
        !Array.isArray(tops) || tops.length !== d.r1 + 1 || new Set(tops).size !== tops.length) return null;
    const exclusive = new Set(d.A), source = new Set([...d.A, ...d.S]), hits = new Map();
    const groups = [];
    let targetHits = 0;
    for (const top of tops) {
      const g = quadGroup(st, E.quadBlock(N, top));
      if (!g.length) return null;
      groups.push(g);
      for (const i of g) {
        if (i === cell) { targetHits++; continue; }
        if (!source.has(i) || (hits.has(i) && !exclusive.has(i))) return null;
        hits.set(i, (hits.get(i) || 0) + 1);
      }
    }
    // The clue pays for the first copy of each covered neighbor. All
    // extra copies of A together cost at most maxRepeat * m(A).
    const maxRepeat = Math.max(0, ...[...hits.values()].map(k => k - 1));
    if (targetHits + maxRepeat === 0) return null;
    return { d, groups, hits, targetHits, maxRepeat };
  }

  function overlapUnitInfo(st, source, clue, adj) {
    const from = clueInfo(st, source, adj);
    const { m, U } = clueInfo(st, clue, adj);
    const S = from.U.filter(x => U.includes(x));
    // Even if every source-only unknown is a mine, S still needs this many.
    const need = source.value - from.m - (from.U.length - S.length);
    if (need < 1 || need > S.length || m + need !== clue.value || S.length === U.length) return null;
    return { S, m, need, rest: U.filter(x => !S.includes(x)) };
  }

  function sameCountConclusions(expected, actual) {
    if (!expected?.length || !Array.isArray(actual) || expected.length !== actual.length) return false;
    const sorted = actual.slice().sort((a, b) => a.cell - b.cell);
    return expected.every((x, i) => x.cell === sorted[i]?.cell && x.val === sorted[i].val);
  }

  function isPathCaseSplit(rule) { return rule?.type === 'path-split' || rule?.type === 'path-quota'; }

  // Share the local premises actually shown by wall-chain cards. A relation
  // used inside one card still counts as an implication dependency.
  function inspectWallChainReading(ctx, st, rule) {
    const checked = WallChain.inspect(ctx, st, rule);
    if (!checked) return null;
    const runQuota = inspectWallRunQuota(ctx, st, rule);
    const reasons = checked.log.map(op => runQuota || op.kind === 'remainder' ||
      op.structure || op.window || op.contact || op.run ? null :
      WallChain.reasons(ctx, st, op, op.from.map(j => rule.ops[j].fact)));
    const implications = [];
    const relation = f => f?.kind === 'same' || f?.kind === 'exclude' &&
      f.mask > 0 && f.mask < 2 ** f.cells.length - 1;
    checked.log.forEach((op, step) => {
      if (relation(op.fact)) implications.push({ step, source: 'conclusion', fact: op.fact });
      (reasons[step] || []).forEach((facts, clue) => facts.forEach(fact => {
        if (relation(fact)) implications.push({ step, source: 'clue', clue: op.clues[clue], fact });
      }));
    });
    return { checked, runQuota, reasons, implications, hasImplications: implications.length > 0 };
  }

  return { parseRows, cellName, MINE, SAFE, UNK, PATH_SPLIT_BUDGET, clueInfo, weightedInfo,
    totalPartitionInfo, quadPackingInfo, quadOverlapInfo, quadJointInfo, knownMinesArr, connComps,
    pathSplitCase, pathQuotaInfo, pathQuotaCaps, cluePathDistances, pathSplitReachable, reachableCells,
    sameCells, diffInfo, quadDiffCoverInfo, overlapUnitInfo, sameCountConclusions, isPathCaseSplit,
    buildAdj, validRows, validTarget, clueEvidenceError, quadGroup, findQuadPacking, findCorridor,
    crossRegion: E.crossRegion, crossSum: E.crossSum,
    slimDiff, diffConclusions, cellsName, valText, adjacentClues,
    wallLocal, wallPair, wallConclusions, inspectWall, inspectWallChainReading, wallRunQuotaStep, inspectWallRunQuota, wallOverlapFillStep, inspectWallOverlapFill,
    wallRunTransferStep, inspectWallRunTransfer, remainingWallRun:remainingRun, wallCaseStep, inspectWallCases, wallFlagRelayStep, inspectWallFlagRelay, WallChain };
});
