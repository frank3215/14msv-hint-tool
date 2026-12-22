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
  function components(g,allowed){
    const seen=new Set(),out=[];
    for(let c=0;c<g.n;c++)if(allowed(c)&&!seen.has(c)){
      const q=[c];seen.add(c);
      for(let i=0;i<q.length;i++)for(const u of g.adj[q[i]])if(allowed(u)&&!seen.has(u)){seen.add(u);q.push(u);}
      out.push(q.sort((a,b)=>a-b));
    }
    return out;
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
  function mineEdgeGraph(ctx,st,premises){
    if(!ctx.outside||st.length!==ctx.N*ctx.N)return null;
    const g=geometry(ctx.N),blocked=new Map(),room=[],key=(a,b)=>Math.min(a,b)*g.n+Math.max(a,b);
    function block(a,b,i){
      const k=key(a,b);if(!blocked.has(k))blocked.set(k,i);
    }
    for(const [i,{fact:f,prop}] of premises.entries()){
      if(prop?.theory==='implication'){
        const {when:a,then:b}=prop.body;
        if(a.val===1&&b.val===0&&g.adj[a.cell]?.includes(b.cell))block(a.cell,b.cell,i);
        continue;
      }
      if(!f||prop&&prop.theory!=='count'||!['max','exact'].includes(f.side))continue;
      const free=new Set(f.cells.filter(c=>st[c]===-1)),left=f.value-f.cells.filter(c=>st[c]===1).length;
      if(left<0||left>1||f.side==='exact'&&left>free.size)continue;
      room[i]=left;
      for(const a of free)for(const b of g.adj[a])if(st[b]!==0&&(left===0||free.has(b)))block(a,b,i);
    }
    return {g,room,source:(a,b)=>blocked.get(key(a,b))};
  }
  function mineEdgeRegions(graph,st){
    const {g,source}=graph,q=[];
    for(let c=0;c<g.n;c++)if(g.edge(c)&&st[c]!==0)q.push(c);
    const seen=new Set(q);
    for(let i=0;i<q.length;i++)for(const u of g.adj[q[i]])if(st[u]!==0&&!seen.has(u)&&source(q[i],u)===undefined){
      seen.add(u);q.push(u);
    }
    // Group adjacent unreachable cells into one local explanation. A trapped
    // known mine is a conflict, not a region of new safe assignments.
    return components(g,c=>st[c]!==0&&!seen.has(c)).filter(cs=>cs.every(c=>st[c]===-1));
  }
  // Independent replay: verify the boundary of the claimed region itself.
  // No flood-fill result, claimed edge list or source indices are trusted.
  function mineEdgeBoundary(graph,st,cells){
    if(!graph||!cells.length)return null;
    const {g,source}=graph,R=new Set(cells),safe=new Set(),exits=[],used=new Set();
    if(R.size!==cells.length||cells.some(c=>st[c]!==-1||g.edge(c)))return null;
    const q=[cells[0]],seen=new Set(q);
    for(let i=0;i<q.length;i++)for(const u of g.adj[q[i]]){
      if(R.has(u)){if(!seen.has(u)){seen.add(u);q.push(u);}continue;}
      if(st[u]===0){safe.add(u);continue;}
      const index=source(q[i],u);if(index===undefined)return null;
      used.add(index);exits.push({from:q[i],to:u,index});
    }
    return seen.size===R.size?{safe:[...safe],exits,used:[...used].sort((a,b)=>a-b)}:null;
  }
  // The three remaining cells form an L. At most one is mined, so their
  // connected safe cells must include the bend opposite the diagonal mine.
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
  function detour(ctx,st,f,gate,ends){
    if(!ctx.outside||!f||!['min','exact'].includes(f.side)||!Number.isInteger(gate)||st[gate]!==-1)return null;
    const g=geometry(ctx.N),area=f.cells.filter(c=>st[c]===-1),charged=new Set(area),
      capacity=area.length-f.value+f.cells.filter(c=>st[c]===1).length;
    if(capacity<0||capacity>=area.length)return null;
    const known=Array.from(st).flatMap((v,c)=>v===0?[c]:[]),a=ends?ends[0]:known[0];
    if(known.length<2||st[a]!==0||ends&&(ends.length!==2||!ends.every(Number.isInteger)||st[ends[1]]!==0))return null;
    function distances(skip){
      const dist=Array(g.n).fill(Infinity),buckets=[[a]];dist[a]=0;
      for(let k=0;k<buckets.length;k++){
        const q=buckets[k];for(let i=0;i<q.length;i++){
          const c=q[i];if(dist[c]!==k)continue;
          for(const u of g.adj[c])if(u!==skip&&st[u]!==1){
            const v=k+Number(charged.has(u));if(dist[u]<=v)continue;
            dist[u]=v;(buckets[v]||=[]).push(u);
          }
        }
      }
      return dist;
    }
    const avoid=distances(gate),goals=ends?[ends[1]]:known;
    if(!goals.some(b=>Number.isFinite(avoid[b])&&avoid[b]>capacity))return null;
    const base=distances(-1),b=goals.find(b=>Number.isFinite(avoid[b])&&avoid[b]>capacity&&base[b]<=capacity);
    return b===undefined?null:{ends:[a,b],area,capacity,need:avoid[b]};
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
  return {geometry,components,cut,cuts,check,checkConflict,mineEdgeGraph,mineEdgeRegions,mineEdgeBoundary,
    cornerTurns,cornerCover,exitQuota,detour,makeOutsideTheory,combineTheories};
});
