/* [O]: safe cells are four-connected; every mine reaches the board exterior.
 * Cut certificates contain a region, never a trusted precomputed boundary. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory();
  else root.HintOutside=factory();
})(typeof self!=='undefined'?self:this,function(){
  'use strict';
  function geometry(height,width=height){
    const n=height*width,adj=Array.from({length:n},(_,c)=>{
      const r=Math.floor(c/width),k=c%width;
      return [r?c-width:-1,k?c-1:-1,k+1<width?c+1:-1,r+1<height?c+width:-1].filter(x=>x>=0);
    }),edge=c=>c<width||c>=n-width||c%width===0||c%width===width-1;
    return {n,adj,edge};
  }
  // A side covers itself and the two corners sharing its edge. At most four
  // directions exist geometrically, including on clipped edge/corner rings.
  function sideCoverage(ctx,st,h,f){
    if(!ctx.outside||!Number.isInteger(h)||![0,1].includes(st[h])||!f)return null;
    const N=ctx.N,v=st[h],r=Math.floor(h/N),k=h%N,ring=[],sides=[];
    for(let y=-1;y<=1;y++)for(let x=-1;x<=1;x++){
      if(!(x||y)||r+y<0||r+y>=N||k+x<0||k+x>=N)continue;
      const c=(r+y)*N+k+x;ring.push(c);if(!x||!y)sides.push(c);
    }
    if(f.side===(v?'max':'min'))return null;
    const cells=f.cells.filter(c=>st[c]===-1);
    if(!cells.length||!cells.every(c=>ring.includes(c)))return null;
    const mines=f.value-f.cells.filter(c=>st[c]===1).length;
    const need=v?mines:cells.length-mines;if(need<1||need>cells.length)return null;
    const touch=c=>sides.reduce((m,d,i)=>m|((d===c||Math.abs(Math.floor(d/N)-Math.floor(c/N))+Math.abs(d%N-c%N)===1)?1<<i:0),0);
    const fixedCells=ring.filter(c=>st[c]===v),slots=cells.map(touch),fixed=fixedCells.map(touch),masks=[],capacities=[],withoutCoverage=[];
    for(let m=0;m<1<<sides.length;m++){
      if(sides.some((d,i)=>st[d]!==-1&&Boolean(m&(1<<i))!==(st[d]===v)))continue;
      if(cells.filter(c=>!sides.includes(c)||(m&touch(c))).length>=need)withoutCoverage.push(m);
      if(!fixed.every(t=>t&m))continue;
      const capacity=slots.filter(t=>t&m).length;
      capacities.push({m,capacity:capacity+fixed.length});if(capacity>=need)masks.push(m);
    }
    if(!masks.length)return null;
    return {sides,ring,masks,withoutCoverage,need,cells,v,fixedCells,capacities};
  }
  function sideBounds(w,st){
    const out=[];
    for(let s=1;s<1<<w.sides.length;s++){
      const cells=w.sides.filter((c,i)=>s&(1<<i));
      if(cells.some(c=>st[c]!==-1))continue;
      const size=m=>w.sides.filter((_,i)=>s&m&(1<<i)).length,n=Math.min(...w.masks.map(size));
      if(n&&w.withoutCoverage.some(m=>size(m)<n))out.push({cells,side:w.v?'min':'max',value:w.v?n:cells.length-n});
    }
    return out;
  }
  function components(g,allowed){
    const seen=new Set(),out=[];
    for(let c=0;c<g.n;c++)if(allowed(c)&&!seen.has(c)){
      const q=[c];seen.add(c);
      for(let i=0;i<q.length;i++)for(const u of g.adj[q[i]])if(allowed(u)&&!seen.has(u)){seen.add(u);q.push(u);}
      out.push(q.sort((a,b)=>a-b));
    }
    return out;
  }
  // Tabulate only one unit square and the endpoint of a touching split pair.
  // Keep implications that actually need the no-checkerboard rule.
  function splitFace(ctx,st,top,pairs){
    const N=ctx.N;
    if(!ctx.outside||!Number.isInteger(top)||top<0||top%N===N-1||top+N+1>=N*N)return [];
    const face=[top,top+1,top+N,top+N+1];
    if(!pairs.length||pairs.length>2||pairs.some(p=>p.length!==2||p.some(c=>st[c]!==-1)||
      Math.abs(p[0]%N-p[1]%N)+Math.abs(Math.floor(p[0]/N)-Math.floor(p[1]/N))!==1||!p.some(c=>face.includes(c))))return [];
    if(pairs.length===2&&(new Set(pairs.flat()).size!==4||!pairs.flat().every(c=>face.includes(c))))return [];
    const cells=[...new Set([...face,...pairs.flat()])],models=[],bad=[];
    for(let mask=0;mask<1<<cells.length;mask++){
      const bit=c=>mask>>cells.indexOf(c)&1;
      if(cells.some(c=>st[c]>=0&&st[c]!==bit(c))||pairs.some(([a,b])=>bit(a)===bit(b)))continue;
      (bit(face[0])===bit(face[3])&&bit(face[1])===bit(face[2])&&bit(face[0])!==bit(face[1])?bad:models).push(bit);
    }
    const out=[];
    for(const a of cells)for(const b of cells)if(a!==b&&st[a]===-1&&st[b]===-1)for(const v of [0,1])for(const w of [0,1]){
      const violates=bit=>bit(a)===v&&bit(b)!==w;
      if(bad.some(violates)&&!models.some(violates)&&models.some(bit=>bit(a)===v)&&models.some(bit=>bit(b)!==w))
        out.push({when:{cell:a,val:v},then:{cell:b,val:w}});
    }
    return out;
  }
  function safeGate(ctx,st,region,gate){
    if(!ctx.outside||!Array.isArray(region)||!region.length||st[gate]!==-1||
      region.some((c,i)=>!Number.isInteger(c)||st[c]!==-1||c===gate||(i&&region[i-1]>=c)))return null;
    const inside=new Set(region),anchor=st.findIndex((v,c)=>v===0&&!inside.has(c));
    if(anchor<0)return null;
    const g=geometry(ctx.N),boundary=new Set(region.flatMap(c=>g.adj[c]).filter(c=>!inside.has(c)));
    if(!boundary.delete(gate)||[...boundary].some(c=>st[c]!==1))return null;
    return {anchor,reads:[{cell:anchor,val:0},...[...boundary].map(cell=>({cell,val:1}))]};
  }
  function cut(ctx,st,kind,region){
    if(!ctx.outside||!['safe','mine'].includes(kind)||!Array.isArray(region)||!region.length||
      region.some((c,i)=>!Number.isInteger(c)||c<0||c>=st.length||(i&&region[i-1]>=c))||st.length!==ctx.N*ctx.N)return null;
    const g=geometry(ctx.N),R=new Set(region),boundary=[...new Set(region.flatMap(c=>g.adj[c]).filter(c=>!R.has(c)))].sort((a,b)=>a-b),
      val=kind==='safe'?0:1,anchor=region.find(c=>st[c]===val);
    if(anchor===undefined||kind==='mine'&&region.some(g.edge))return null;
    const other=kind==='safe'?st.findIndex((v,c)=>v===0&&!R.has(c)):null;
    if(kind==='safe'&&other<0||boundary.some(c=>st[c]===val))return null;
    const cells=boundary.filter(c=>st[c]===-1),reads=[anchor,...(kind==='safe'?[other]:[]),...boundary.filter(c=>st[c]!==-1)]
      .map(cell=>({cell,val:st[cell]}));
    return {kind,region:region.slice(),boundary,anchor,other,reads,
      bound:{cells,side:kind==='safe'?'max':'min',value:kind==='safe'?cells.length-1:1},conflict:!cells.length};
  }
  function* cuts(ctx,st){
    if(!ctx.outside)return;
    const g=geometry(ctx.N),seen=new Set();
    for(const kind of ['safe','mine']){
      const val=kind==='safe'?0:1;
      const regions=components(g,c=>st[c]===val);
      // Potential components expose forced bridges as singleton cut bounds.
      for(let removed=-1;removed<g.n;removed++)if(removed<0||st[removed]===-1)
        regions.push(...components(g,c=>c!==removed&&st[c]!==1-val));
      for(const region of regions){const w=cut(ctx,st,kind,region);if(!w)continue;
        const key=kind+':'+w.bound.cells.join(',');if(seen.has(key))continue;seen.add(key);yield w;}
    }
  }
  // A positive mine quota must reach the rim. Count how many of its
  // possible mines can reach it without using any of the proposed exits.
  function quotaExit(ctx,st,f,exits){
    if(!ctx.outside||ctx.multi||ctx.wall||ctx.liar||!f||f.side==='max'||
      !Array.isArray(exits)||!exits.length||exits.some((c,i)=>st[c]!==-1||i&&exits[i-1]>=c))return null;
    const g=geometry(ctx.N),blocked=new Set(exits),reachable=new Set(),queue=[];
    function visit(c){if(!blocked.has(c)&&st[c]!==0&&!reachable.has(c)){reachable.add(c);queue.push(c);}}
    for(let c=0;c<g.n;c++)if(g.edge(c))visit(c);
    for(let i=0;i<queue.length;i++)for(const c of g.adj[queue[i]])visit(c);
    const need=f.value-f.cells.filter(c=>st[c]===1).length,unknown=f.cells.filter(c=>st[c]===-1),
      inside=unknown.filter(c=>!reachable.has(c));
    return need>unknown.length-inside.length?{inside,bound:{cells:exits,side:'min',value:1}}:null;
  }
  function check(ctx,s,{step,claims,premises}){
    if(premises.length||Object.keys(step.args||{}).some(k=>k!=='region'))return false;
    const w=cut(ctx,s.st,step.op==='count.outside-safe-cut'?'safe':'mine',step.args.region);
    return w&&!w.conflict&&claims.length===1&&claims[0].prop.theory==='count'&&
      JSON.stringify(claims[0].prop.body)===JSON.stringify(w.bound)?{reads:w.reads}:false;
  }
  function checkConflict(ctx,st,cf){
    const w=cut(ctx,st,cf.kind,cf.region);return !!w?.conflict;
  }
  // Supergraph of possible mine paths: never remove an edge without an
  // explicit upper bound or an established mine => safe implication.
  function pathEdgeGraph(ctx,st,premises,val,findLeaves){
    if(!ctx.outside||st.length!==ctx.N*ctx.N)return null;
    const g=geometry(ctx.N),blocked=new Map(),leaves=new Map(),room=[],key=(a,b)=>Math.min(a,b)*g.n+Math.max(a,b);
    function block(a,b,i){
      const k=key(a,b);if(!blocked.has(k))blocked.set(k,i);
    }
    for(const [i,{fact:f,prop}] of premises.entries()){
      if(prop?.theory==='implication'){
        const {when:a,then:b}=prop.body;
        if(a.val===val&&b.val===1-val&&g.adj[a.cell]?.includes(b.cell))block(a.cell,b.cell,i);
        continue;
      }
      if(!f||prop&&prop.theory!=='count'||!['exact',val?'max':'min'].includes(f.side))continue;
      const free=new Set(f.cells.filter(c=>st[c]===-1)),mines=f.value-f.cells.filter(c=>st[c]===1).length,
        left=val?mines:free.size-mines;
      if(left<0||left>1||f.side==='exact'&&left>free.size)continue;
      room[i]=left;
      const near=new Set();
      for(const a of free)for(const b of g.adj[a])if(st[b]!==1-val){
        if(left===0||free.has(b))block(a,b,i);
        if(findLeaves)near.add(b);
      }
      // On a simple route an interior vertex needs TWO distinct neighbours.
      // A rim mine has an extra neighbour outside the board.
      for(const c of near)if(!leaves.has(c)&&!(val&&g.edge(c))){
        const ns=g.adj[c].filter(u=>st[u]!==1-val);
        if(ns.length>=2&&ns.filter(u=>!free.has(u)).length+left<=1)leaves.set(c,i);
      }
    }
    return {g,room,leaves,blocked,source:(a,b)=>blocked.get(key(a,b))};
  }
  function mineEdgeGraph(ctx,st,premises){
    return pathEdgeGraph(ctx,st,premises,1,false);
  }
  function mineReachFromEdge(graph,st){
    const {g,source}=graph,q=[];
    for(let c=0;c<g.n;c++)if(g.edge(c)&&st[c]!==0)q.push(c);
    const seen=new Set(q);
    for(let i=0;i<q.length;i++)for(const u of g.adj[q[i]])if(st[u]!==0&&!seen.has(u)&&source(q[i],u)===undefined){
      seen.add(u);q.push(u);
    }
    return seen;
  }
  function mineEdgeRegions(graph,st){
    const {g}=graph,seen=mineReachFromEdge(graph,st);
    // Group adjacent unreachable cells into one local explanation. A trapped
    // known mine is a conflict, not a region of new safe assignments.
    return components(g,c=>st[c]!==0&&!seen.has(c)).filter(cs=>cs.every(c=>st[c]===-1));
  }
  // Root the possible-mine graph at the exterior (DFS number 0). A child
  // subtree with no edge above its parent must exit via that parent. A flag
  // makes that exit an unconditional mine; otherwise the path is conditional.
  // All rim cells also touch the virtual root, even in the same DFS tree.
  function* mineGateRegions(graph,st,target,conditional=false){
    const {g,source}=graph;
    if(!conditional&&!st.some((v,c)=>v===1&&!g.edge(c)))return;
    const tin=new Int32Array(g.n),low=new Int32Array(g.n),order=[],stack=[],cuts=[];
    function enter(c){
      tin[c]=order.push(c);low[c]=g.edge(c)?0:tin[c];
      stack.push({c,i:0,mine:st[c]===1});
    }
    for(let start=0;start<g.n;start++){
      if(!g.edge(start)||st[start]===0||tin[start])continue;
      enter(start);
      while(stack.length){
        const node=stack.at(-1),c=node.c,parent=stack.at(-2);
        if(node.i<g.adj[c].length){
          const u=g.adj[c][node.i++];
          if(st[u]===0||u===parent?.c||source(c,u)!==undefined)continue;
          if(!tin[u])enter(u);else low[c]=Math.min(low[c],tin[u]);
          continue;
        }
        stack.pop();if(!parent)continue;
        const gate=parent.c;
        if((conditional||node.mine)&&low[c]>=tin[gate]&&st[gate]===-1&&(target===undefined||target===gate))
          cuts.push({gate,from:tin[c]-1,end:order.length});
        low[gate]=Math.min(low[gate],low[c]);parent.mine||=node.mine;
      }
    }
    // Prefer a small local witness when several mine regions share a gate.
    for(const {gate,from,end} of cuts.sort((a,b)=>(a.end-a.from)-(b.end-b.from)||a.gate-b.gate))
      yield {gate,region:order.slice(from,end).sort((a,b)=>a-b)};
  }
  // Independent replay: verify the boundary of the claimed region itself.
  // No flood-fill result, claimed edge list or source indices are trusted.
  function mineEdgeBoundary(graph,st,cells,gate,origins){
    if(!graph||!Array.isArray(cells)||!cells.length)return null;
    const {g,source}=graph,R=new Set(cells),safe=new Set(),exits=[],used=new Set();
    const gated=gate!==undefined,conditional=origins!==undefined,
      anchor=gated&&!conditional?cells.find(c=>st[c]===1):undefined;
    if(R.size!==cells.length||cells.some(c=>!Number.isInteger(c)||c<0||c>=g.n||
      (st[c]!==-1&&!(gated&&st[c]===1))||g.edge(c)))return null;
    if(conditional&&(!gated||!Array.isArray(origins)||!origins.length||new Set(origins).size!==origins.length||
      origins.some(c=>!R.has(c)||st[c]!==-1)))return null;
    if(gated&&(!conditional&&anchor===undefined||!Number.isInteger(gate)||st[gate]!==-1||R.has(gate)))return null;
    let gateOpen=false;
    const q=[cells[0]],seen=new Set(q);
    for(let i=0;i<q.length;i++)for(const u of g.adj[q[i]]){
      if(R.has(u)){
        if(!seen.has(u)&&(!gated||source(q[i],u)===undefined)){seen.add(u);q.push(u);}continue;
      }
      if(st[u]===0){safe.add(u);continue;}
      const index=source(q[i],u);
      if(gated&&u===gate){gateOpen||=index===undefined;continue;}
      if(index===undefined)return null;
      used.add(index);exits.push({from:q[i],to:u,index});
    }
    if(seen.size!==R.size||gated&&(!gateOpen||!mineReachFromEdge(graph,st).has(gate)))return null;
    return {anchor,safe:[...safe],exits,used:[...used].sort((a,b)=>a-b)};
  }
  // The three remaining cells form an L. At most one is mined, so their
  // connected safe cells must include the bend opposite the diagonal mine.
  // The diagonal endpoints cannot both have colour v: one is charged to
  // this quota, and any same-colour turn would consume a second place.
  function exclusionTurns(N,st,f,a,b,v){
    if(st[a]!==-1||st[b]!==-1||f.side===(v?'min':'max')||
      !f.cells.includes(a)&&!f.cells.includes(b))return null;
    const room=(v?f.value:f.cells.length-f.value)-f.cells.filter(c=>st[c]===v).length;
    if(room!==1||Math.abs(Math.floor(a/N)-Math.floor(b/N))!==1||Math.abs(a%N-b%N)!==1)return null;
    const turns=[Math.floor(a/N)*N+b%N,Math.floor(b/N)*N+a%N];
    return turns.every(c=>st[c]===1-v||st[c]===-1&&f.cells.includes(c))?turns:null;
  }
  function cornerTurns(N,st,slots,target,a){
    const r=Math.floor(target/N),q=target%N,y=Math.floor(a/N),x=a%N;
    if(Math.abs(r-y)!==1||Math.abs(q-x)!==1)return null;
    const turns=[r*N+x,y*N+q];
    return turns.every(c=>st[c]===0||st[c]===-1&&slots.includes(c))?turns:null;
  }
  function cornerCover(ctx,st,floor,cap,target){
    if(!ctx.outside||!floor||!cap||floor.side==='max'||cap.side==='min'||st[target]!==-1)return null;
    const project=f=>({cells:f.cells.filter(c=>st[c]===-1),value:f.value-f.cells.filter(c=>st[c]===1).length});
    const src=project(floor),slots=project(cap),N=ctx.N;
    if(src.value<1||!src.cells.length||src.value>src.cells.length||slots.value!==1||!slots.cells.includes(target))return null;
    const partners=new Set(),blocked=new Set();
    for(const a of src.cells){
      const turns=cornerTurns(N,st,slots.cells,target,a);if(!turns)return null;
      for(const c of turns){
        if(st[c]===0)blocked.add(c);
        else partners.add(c);
      }
    }
    if(!partners.size)return null;
    return {src:src.cells,slots:slots.cells,partners:[...partners],blocked:[...blocked]};
  }
  // Shortest path with vertex cost 1 for each *unknown* counted cell.
  // A shortest simple path pays for each distinct cell at most once.
  // Minimum number of charged unknowns on a four-neighbour path. An
  // uncharged square is traversable at zero cost, not an obstacle.
  function routeMap(ctx,st,f,val,restrictions=[]){
    if(!ctx.outside||!f||![0,1].includes(val)||!(val?['exact','max']:['exact','min']).includes(f.side))return null;
    const net=pathEdgeGraph(ctx,st,restrictions,val,true),{g,leaves,source}=net,
      area=f.cells.filter(c=>st[c]===-1),charged=new Set(area);
    const mines=f.value-f.cells.filter(c=>st[c]===1).length,capacity=val?mines:area.length-mines;
    if(capacity<0||capacity>=area.length||!val&&!st.includes(0))return null;
    const known=Array.from(st).flatMap((v,c)=>v===val?[c]:[]),rim=val?Array.from(st).flatMap((v,c)=>v!==0&&g.edge(c)?[c]:[]):[];
    function distances(starts,skip){
      const dist=Array(g.n).fill(Infinity),buckets=[],seeds=new Set(starts);
      function relax(c,k){if(k<dist[c]){dist[c]=k;(buckets[k]||=[]).push(c);}}
      for(const c of seeds)if(c!==skip)relax(c,Number(charged.has(c)));
      for(let k=0;k<buckets.length;k++)for(const c of buckets[k]||[]){
        if(dist[c]!==k||leaves.has(c)&&!seeds.has(c))continue;
        for(const u of g.adj[c])if(u!==skip&&st[u]!==1-val&&source(c,u)===undefined)relax(u,k+Number(charged.has(u)));
      }
      return dist;
    }
    // Structural cuts without any numerical restriction already have their
    // own certificates. A justified blocked edge or terminal can also close
    // the last route; do not discard that stronger result as "not finite".
    const exceeds=n=>n>capacity&&(Number.isFinite(n)||net.blocked.size>0||net.leaves.size>0);
    return {area,capacity,known,rim,net,distances,exceeds};
  }
  function pathQuota(ctx,st,f,val,anchor,restrictions=[]){
    if(anchor!==undefined&&(val!==0||!Number.isInteger(anchor)||st[anchor]!==0))return null;
    const m=routeMap(ctx,st,f,val,restrictions);if(!m)return null;
    return {...m,dist:m.distances(anchor!==undefined?[anchor]:val?m.rim:m.known)};
  }
  // Without a supplied pair discover a witness. Verification always supplies
  // explicit endpoints: two safe cells, or one flag and the virtual exterior.
  function routeDetour(m,st,gate,ends,val){
    if(!m||!Number.isInteger(gate)||st[gate]!==-1)return null;
    if(ends&&(!Array.isArray(ends)||ends.length!==(val?1:2)||new Set(ends).size!==ends.length||
      !ends.every(c=>Number.isInteger(c)&&st[c]===val)))return null;
    const {area,capacity,known,rim,distances,net}=m;
    const find=(starts,goals)=>{
      const avoid=distances(starts,gate),over=c=>m.exceeds(avoid[c]);
      if(!goals.some(over))return null;
      const base=distances(starts),b=goals.find(c=>over(c)&&base[c]<=capacity);
      return b===undefined?null:{ends:val?[b]:[starts[0],b],area,capacity,need:avoid[b],net};
    };
    if(val)return find(rim,ends||known);
    if(ends)return find([ends[0]],[ends[1]]);
    // With unmodified geometry connected known cells have zero mutual cost,
    // so one representative per known component suffices.
    const anchors=!net.blocked.size&&!net.leaves.size?
      components(net.g,c=>st[c]===0).map(cs=>cs[0]):known;
    for(let i=0;i<anchors.length-1;i++){
      const w=find([anchors[i]],anchors.slice(i+1));if(w)return w;
    }
    return null;
  }
  function detour(ctx,st,f,gate,ends,val=0,restrictions=[]){
    return routeDetour(routeMap(ctx,st,f,val,restrictions),st,gate,ends,val);
  }
  // A safe target needs a distinct safe first neighbour to reach a known
  // safe anchor. Reserve the empty cells required by the disjoint exit first.
  function exitQuota(ctx,st,whole,exit,target){
    if(!ctx.outside||!whole||!exit||whole.side==='max'||exit.side==='min'||st[target]!==-1)return null;
    const project=f=>({cells:f.cells.filter(c=>st[c]===-1),value:f.value-f.cells.filter(c=>st[c]===1).length});
    const q=project(whole),e=project(exit),required=e.cells.length-e.value,capacity=q.cells.length-q.value;
    if(required<1||capacity<required||capacity-required!==1||!e.cells.every(c=>q.cells.includes(c)))return null;
    const rest=q.cells.filter(c=>!e.cells.includes(c)),adj=geometry(ctx.N).adj[target],anchor=st.findIndex(v=>v===0);
    if(anchor<0||!rest.includes(target)||!adj.every(c=>st[c]===1||rest.includes(c)))return null;
    return {required,capacity,rest,adj,anchor};
  }
  function makeOutsideTheory(height,width=height){
    const g=geometry(height,width),n=g.n;
    function side(val,st){
      const active=[],blocked=[];for(let c=0;c<n;c++)if(st[c+1]===val)active.push(c);else if(st[c+1]===-val)blocked.push(c);
      if(val===-1&&!active.length)return null;
      const roots=val===1?Array.from({length:n},(_,c)=>c).filter(c=>g.edge(c)&&st[c+1]!==-val):[active[0]];
      function reach(skip=-1){
        const seen=new Set(roots.filter(c=>c!==skip)),q=[...seen];
        for(let i=0;i<q.length;i++)for(const u of g.adj[q[i]])if(u!==skip&&st[u+1]!==-val&&!seen.has(u)){seen.add(u);q.push(u);}
        return seen;
      }
      const seen=reach(),reason=(anchors)=>[...anchors.map(c=>val*(c+1)),...blocked.map(c=>-val*(c+1))],
        anchors=val===1?[]:[active[0]];
      for(const c of active)if(!seen.has(c))return {conflict:reason([...anchors,c])};
      const props=[];
      for(let c=0;c<n;c++)if(st[c+1]===0){
        if(!seen.has(c)){props.push({lit:-val*(c+1),reason:reason(anchors)});continue;}
        const without=reach(c),missing=active.find(a=>!without.has(a));
        if(missing!==undefined)props.push({lit:val*(c+1),reason:reason([...anchors,missing])});
      }
      return props.length?{props}:null;
    }
    return {propagate(s){return side(-1,s.val)||side(1,s.val);}};
  }
  function combineTheories(...theories){
    const list=theories.filter(Boolean);return list.length?{propagate(s){for(const t of list){const r=t.propagate(s);if(r)return r;}return null;}}:null;
  }
  return {sideCoverage,sideBounds,quotaExit,geometry,components,splitFace,safeGate,cut,cuts,check,checkConflict,mineEdgeGraph,mineEdgeRegions,mineGateRegions,mineEdgeBoundary,
    exclusionTurns,cornerTurns,cornerCover,exitQuota,detour,pathQuota,routeMap,routeDetour,makeOutsideTheory,combineTheories};
});
