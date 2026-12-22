/* Propositions and proof composition. No search, board mutation or UI here. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./outside_rules.js'));
  else root.HintProofComposition=factory(root.HintOutside);
})(typeof self!=='undefined'?self:this,function(Outside){
  'use strict';
  const copy=x=>JSON.parse(JSON.stringify(x));
  const ordered=x=>x&&typeof x==='object'?(Array.isArray(x)?x.map(ordered):
    Object.fromEntries(Object.keys(x).sort().map(k=>[k,ordered(x[k])]))):x;
  const stable=x=>JSON.stringify(ordered(x));
  const fields=(x,keys)=>x&&typeof x==='object'&&!Array.isArray(x)&&Object.keys(x).every(k=>keys.includes(k));
  const cellOK=(c,s)=>Number.isInteger(c)&&c>=0&&c<s.st.length;
  const countBody=(b,s)=>fields(b,['cells','side','value'])&&Array.isArray(b.cells)&&b.cells.length>0&&
    b.cells.every(c=>cellOK(c,s))&&new Set(b.cells).size===b.cells.length&&['min','max','exact'].includes(b.side)&&
    Number.isInteger(b.value)&&b.value>=0&&b.value<=b.cells.length?
    {cells:b.cells.slice().sort((a,b)=>a-b),side:b.side,value:b.value}:null;
  const boolBody=(b,s)=>fields(b,['cell','val'])&&cellOK(b.cell,s)&&[0,1].includes(b.val)?{cell:b.cell,val:b.val}:null;
  const implicationBody=(b,s)=>fields(b,['when','then'])&&boolBody(b.when,s)&&boolBody(b.then,s)?
    {when:boolBody(b.when,s),then:boolBody(b.then,s)}:null;
  const prop=(theory,body)=>({theory,body});
  const count=b=>prop('count',copy(b)),bool=(cell,val)=>prop('bool',{cell,val});
  const implies=(when,then)=>prop('implication',{when:copy(when),then:copy(then)});
  const isCount=f=>f?.kind==='bound'||f?.kind==='prop'&&f.content?.theory==='count';
  const body=f=>f?.kind==='prop'?f.content.body:f?.content||f?.bound||f;
  function asProp(x){
    if(x?.theory)return x;
    if(x?.prop)return x.prop;
    if(x?.bound)return count(x.bound);
    if(x?.kind==='count'||x?.kind==='bound'){const b=body(x);return count({cells:b.cells,side:b.side||'exact',value:b.value});}
    if(x&&Number.isInteger(x.cell))return bool(x.cell,x.val??x.value);
    return null;
  }
  // A bounded, independent truth-table check over explicit count premises.
  function localLayouts(cells,facts){
    if(!Array.isArray(cells)||!cells.length||cells.length>8||new Set(cells).size!==cells.length||
      !Array.isArray(facts)||!facts.length||facts.some(f=>!f||!Array.isArray(f.cells)||
        !f.cells.length||new Set(f.cells).size!==f.cells.length||f.cells.some(c=>!cells.includes(c))||
        !['min','max','exact'].includes(f.side)||!Number.isInteger(f.value)||f.value<0||f.value>f.cells.length))return null;
    const index=new Map(cells.map((c,i)=>[c,i])),out=[];
    for(let bits=0;bits<2**cells.length;bits++)if(facts.every(f=>{
      const n=f.cells.reduce((sum,c)=>sum+((bits>>index.get(c))&1),0);
      return f.side==='min'?n>=f.value:f.side==='max'?n<=f.value:n===f.value;
    }))out.push(cells.map((cell,i)=>({cell,val:(bits>>i)&1})));
    return out;
  }
  function checkLocalLayout(ctx,s,{step,claims,premises}){
    if(!fields(step.args,['cells'])||!Array.isArray(step.args.cells)||
      step.args.cells.some(c=>!cellOK(c,s)||s.st[c]!==-1)||
      premises.some(p=>p.prop&&p.prop.theory!=='count'))return false;
    const layouts=localLayouts(step.args.cells,premises.map(p=>p.fact));
    return !!layouts?.length&&claims.every(({prop:p})=>p.theory==='bool'&&step.args.cells.includes(p.body.cell)&&
      layouts.every(layout=>layout.find(a=>a.cell===p.body.cell).val===p.body.val));
  }
  const noArgs=step=>fields(step.args||{},[]);
  const implicationOf=p=>p.prop?.theory==='implication'?p.prop.body:null;
  function checkCountImplication(ctx,s,{step,claims,premises}){
    if(!noArgs(step)||premises.length!==1||premises[0].prop&&premises[0].prop.theory!=='count')return false;
    const f=premises[0].fact;if(!f)return false;
    return claims.every(({prop:p})=>{
      if(p.theory!=='implication')return false;
      const {when:a,then:b}=p.body;
      if(a.cell===b.cell||!f.cells.includes(a.cell)||!f.cells.includes(b.cell))return false;
      return a.val===1&&b.val===0&&f.side!=='min'&&f.value<=1||
        a.val===0&&b.val===1&&f.side!=='max'&&f.value>=f.cells.length-1;
    });
  }
  function checkTransitive(ctx,s,{step,claims,premises}){
    if(!noArgs(step)||premises.length!==2)return false;
    const [a,b]=premises.map(implicationOf);
    return !!a&&!!b&&stable(a.then)===stable(b.when)&&claims.every(({prop:p})=>p.theory==='implication'&&
      stable(p.body.when)===stable(a.when)&&stable(p.body.then)===stable(b.then));
  }
  function checkApply(ctx,s,{step,claims,premises}){
    if(!noArgs(step)||premises.length!==1)return false;
    const f=implicationOf(premises[0]);
    return !!f&&s.st[f.when.cell]===f.when.val&&claims.every(({prop:p})=>p.theory==='bool'&&stable(p.body)===stable(f.then))?
      {reads:[{...f.when}]}:false;
  }
  function checkCover(ctx,s,{step,claims,premises}){
    if(!noArgs(step)||premises.length<2||premises[0].prop&&premises[0].prop.theory!=='count')return false;
    const floor=premises[0].fact,implications=premises.slice(1).map(implicationOf);
    if(!floor||floor.side==='max'||floor.value<1||implications.some(f=>!f))return false;
    return claims.every(({prop:p})=>p.theory==='bool'&&floor.cells.filter(cell=>!implications.some(f=>
      f.when.cell===cell&&f.when.val===1&&stable(f.then)===stable(p.body))).length<floor.value);
  }
  // The target itself is a witness of its own colour; other witnesses need
  // explicit implications. Count only distinct unknown positions.
  function witnessRegion(f,st,v){
    if(!f||![0,1].includes(v)||(v?f.side==='max':f.side==='min'))return null;
    const cells=f.cells.filter(c=>st[c]===-1),need=(v?f.value:f.cells.length-f.value)-f.cells.filter(c=>st[c]===v).length;
    return need>0&&need<=cells.length?{cells,need}:null;
  }
  function anchoredCover(f,st,target,links){
    const {cell,val}=target,area=witnessRegion(f,st,val);
    if(!area||!area.cells.includes(cell)||!links.length)return null;
    const covered=new Set([cell]);
    for(const l of links){
      if(!l||l.when.val!==val||l.then.val!==val||l.then.cell!==cell||
        !area.cells.includes(l.when.cell)||covered.has(l.when.cell))return null;
      covered.add(l.when.cell);
    }
    const rest=area.cells.filter(c=>!covered.has(c));
    return rest.length<area.need?{...area,covered:[...covered],rest}:null;
  }
  // Independent arithmetic over count premises, including established Props.
  // Positive lower bounds and negative upper bounds are safe to add.
  function combineCounts(facts,signs,s){
    if(!Array.isArray(facts)||!facts.length||facts.length>32||!Array.isArray(signs)||signs.length!==facts.length||
      signs.some(k=>!Number.isInteger(k)||!k||Math.abs(k)>16))return null;
    const terms=new Map(),sources=[];let min=0;
    for(let i=0;i<facts.length;i++){
      const f=countBody(facts[i],s),k=signs[i];
      if(!f||k>0&&f.side==='max'||k<0&&f.side==='min')return null;
      const cells=f.cells.filter(c=>s.st[c]===-1),value=f.value-f.cells.filter(c=>s.st[c]===1).length;
      sources.push({cells,side:f.side,value});min+=k*value;
      for(const c of cells)terms.set(c,(terms.get(c)||0)+k);
    }
    const form={terms:[...terms].filter(([,k])=>k).sort((a,b)=>a[0]-b[0]),min},
      max=form.terms.reduce((n,[,k])=>n+Math.max(0,k),0);
    if(!form.terms.length||max<min)return null;
    const items=form.terms.filter(([,k])=>max-Math.abs(k)<min).map(([cell,k])=>({cell,val:k>0?1:0}));
    return {form,max,items,sources};
  }
  function checkCombination(ctx,s,{step,claims,premises}){
    if(ctx.multi||ctx.liar||ctx.wall||!fields(step.args,['signs'])||
      premises.some(p=>p.prop&&p.prop.theory!=='count'))return false;
    const info=combineCounts(premises.map(p=>p.fact),step.args.signs,s);
    if(!info||!claims.every(({prop:p})=>p.theory==='bool'&&info.items.some(a=>stable(a)===stable(p.body))))return false;
    return {reads:[...new Set(premises.flatMap(p=>p.fact.cells))].filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
  }
  // Enumerate the location of the single remaining mine. Reject a location
  // only when the completed local clues create a fully known alternating face.
  function oneMineLayouts(ctx,st,f){
    if(!ctx.outside||f?.side!=='exact'||f.value!==1||f.cells.length<2||f.cells.length>8||
      !f.cells.every(c=>st[c]===-1))return null;
    const N=ctx.N,grid=Outside.geometry(N),faces=new Map();
    for(const c of f.cells)for(const dr of [-1,0])for(const dc of [-1,0]){
      const r=Math.floor(c/N)+dr,k=c%N+dc;
      if(r<0||k<0||r+1>=N||k+1>=N)continue;
      const t=r*N+k;faces.set(t,[t,t+1,t+N,t+N+1]);
    }
    const layouts=f.cells.map(mine=>{
      const val=c=>f.cells.includes(c)?Number(c===mine):st[c];
      const neighbors=grid.adj[mine];
      if(!grid.edge(mine)&&neighbors.every(c=>val(c)===0))
        return {mine,sealed:neighbors,forcedSafe:neighbors.filter(c=>st[c]===-1)};
      const face=[...faces.values()].find(([a,b,c,d])=>val(a)>=0&&val(b)===1-val(a)&&val(c)===val(b)&&val(d)===val(a));
      return {mine,face};
    }),valid=layouts.filter(l=>!l.sealed&&!l.face);
    if(!valid.length||valid.length===layouts.length)return null;
    return {layouts,items:f.cells.flatMap(cell=>valid.every(l=>l.mine!==cell)?[{cell,val:0}]:
      valid.every(l=>l.mine===cell)?[{cell,val:1}]:[])};
  }
  function uniqueIntersection(facts,v){
    if(![0,1].includes(v)||facts.length<2||facts.some(f=>!f||!f.cells.length))return null;
    const [whole,...parts]=facts;
    if(whole.side!=='exact'||whole.value!==(v?1:whole.cells.length-1))return null;
    const domain=new Set(whole.cells);
    if(parts.some(f=>!f.cells.every(c=>domain.has(c))||
      !(v?f.side!=='max'&&f.value>=1:f.side!=='min'&&f.value<f.cells.length)))return null;
    const common=whole.cells.filter(c=>parts.every(p=>p.cells.includes(c)));
    if(!common.length)return null;
    return {common,items:whole.cells.flatMap(cell=>common.includes(cell)?
      common.length===1?[{cell,val:v}]:[]:[{cell,val:1-v}])};
  }
  function createRegistry(extension={}){
    const theories={implication:{normalize:implicationBody,negate:b=>[[bool(b.when.cell,b.when.val),bool(b.then.cell,1-b.then.val)]],
      holds:(b,s)=>s.st[b.when.cell]===1-b.when.val||s.st[b.then.cell]===b.then.val},
    bool:{normalize:boolBody,negate:b=>[[bool(b.cell,1-b.val)]],
      split:b=>[[bool(b.cell,0)],[bool(b.cell,1)]],holds:(b,s)=>s.st[b.cell]===b.val},
    count:{normalize:countBody,negate:b=>{
      const out=[];if(b.side!=='max'&&b.value>0)out.push([count({...b,side:'max',value:b.value-1})]);
      if(b.side!=='min'&&b.value<b.cells.length)out.push([count({...b,side:'min',value:b.value+1})]);return out;
    },split:b=>Array.from({length:b.cells.length+1},(_,value)=>[count({...b,side:'exact',value})]),holds:(b,s)=>{
      const mines=b.cells.filter(c=>s.st[c]===1).length,unknown=b.cells.filter(c=>s.st[c]===-1);
      let low=mines,high=mines+unknown.length;
      for(const f of s.facts||[])if(isCount(f)){
        const q=body(f),cells=q.cells.filter(c=>s.st[c]===-1),value=q.value-q.cells.filter(c=>s.st[c]===1).length;
        if(stable(cells)!==stable(unknown))continue;
        if(q.side!=='max')low=Math.max(low,mines+value);if(q.side!=='min')high=Math.min(high,mines+value);
      }
      return b.side==='min'?low>=b.value:b.side==='max'?high<=b.value:low>=b.value&&high<=b.value;
    }}};
    for(const [name,api] of Object.entries(extension.theories||{})){
      if(theories[name]||!name||typeof api.normalize!=='function'||typeof api.negate!=='function')throw new Error('Invalid theory: '+name);
      theories[name]={...api};
    }
    const operators={};
    for(const name of ['source','source-cover','project','sum','remainder','reduce-known','tight','partition-tight','intersection','clique','fill'])
      operators['count.'+name]={bridge:name==='fill'?'count-fill':name};
    for(const name of ['clue-unit','triple-unit','triple-batch'])operators['bool.'+name]={bridge:name};
    operators['count.local-layout']={check:checkLocalLayout};
    operators['bool.count-implication']={check:checkCountImplication};
    operators['bool.transitive']={check:checkTransitive};
    operators['bool.apply']={check:checkApply};
    operators['bool.cover']={check:checkCover};
    operators['bool.anchored-cover']={check(ctx,s,{step,premises,claims}){
      if(!noArgs(step)||premises.length<2||claims.length!==1||claims[0].prop.theory!=='bool')return false;
      const [{fact,ref,prop},...routes]=premises;
      if(prop&&prop.theory!=='count'||!anchoredCover(fact,s.st,claims[0].prop.body,routes.map(implicationOf)))return false;
      const support=ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?s.st.keys():ref.kind==='triple'?ref.cells:fact.cells;
      return {reads:Array.from(support).filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.count-combination']={check:checkCombination};
    operators['bool.one-mine-layouts']={check(ctx,s,{step,premises,claims}){
      if(!noArgs(step)||premises.length!==1||premises[0].ref.kind!=='clue')return false;
      const {fact,ref}=premises[0],r=oneMineLayouts(ctx,s.st,fact);
      if(!r||!claims.every(({prop:p})=>p.theory==='bool'&&r.items.some(a=>a.cell===p.body.cell&&a.val===p.body.val)))return false;
      return {reads:[...new Set([...ctx.adj[ref.cell],...r.layouts.flatMap(l=>l.sealed||l.face||[])])].filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.unique-intersection']={check(ctx,s,{step,claims,premises}){
      if(!fields(step.args,['val'])||premises.some(p=>!p.fact||p.prop&&p.prop.theory!=='count'))return false;
      const reads=new Set(),facts=premises.map(({fact:f,ref})=>{
        const support=ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?Array.from(s.st.keys()):f.cells;
        for(const c of support)if(s.st[c]!==-1)reads.add(c);
        return {...f,cells:f.cells.filter(c=>s.st[c]===-1),value:f.value-f.cells.filter(c=>s.st[c]===1).length};
      });
      const r=uniqueIntersection(facts,step.args.val);
      return r&&claims.every(({prop:p})=>p.theory==='bool'&&r.items.some(a=>a.cell===p.body.cell&&a.val===p.body.val))?
        {reads:[...reads].map(cell=>({cell,val:s.st[cell]}))}:false;
    }};
    operators['implication.outside-corner']={check(ctx,s,{step,claims,premises}){
      if(ctx.outside!==true||premises.length||!fields(step.args,['anchors'])||
        !Array.isArray(step.args.anchors)||step.args.anchors.length!==claims.length)return false;
      const reads=[];
      for(const [i,{prop:p}] of claims.entries()){
        if(p.theory!=='implication')return false;
        const {when:a,then:b}=p.body,h=step.args.anchors[i],N=ctx.N;
        if(!cellOK(h,s)||s.st[h]!==a.val||a.val!==b.val||s.st[a.cell]!==-1||s.st[b.cell]!==-1||
          Math.abs(Math.floor(h/N)-Math.floor(a.cell/N))!==1||Math.abs(h%N-a.cell%N)!==1)return false;
        const corners=[Math.floor(h/N)*N+a.cell%N,Math.floor(a.cell/N)*N+h%N];
        if(!corners.includes(b.cell))return false;
        const blocked=corners.find(c=>c!==b.cell);
        if(s.st[blocked]!==1-a.val)return false;
        reads.push({cell:h,val:a.val},{cell:blocked,val:1-a.val});
      }
      return {reads};
    }};
    operators['bool.outside-corner-quota']={check(ctx,s,{step,claims,premises}){
      if(ctx.outside!==true||!fields(step.args,['pair','val'])||premises.length!==1)return false;
      const {pair,val}=step.args,N=ctx.N,f=premises[0].fact;
      if(![0,1].includes(val)||!Array.isArray(pair)||pair.length!==2||!f||f.side!=='exact')return false;
      const [a,b]=pair;
      if(!pair.every(c=>cellOK(c,s)&&s.st[c]===-1&&f.cells.includes(c))||
        Math.abs(Math.floor(a/N)-Math.floor(b/N))!==1||Math.abs(a%N-b%N)!==1)return false;
      const anchors=[Math.floor(a/N)*N+b%N,Math.floor(b/N)*N+a%N];
      if(!anchors.every(c=>s.st[c]===val))return false;
      const free=f.cells.filter(c=>s.st[c]===-1),remaining=f.value-f.cells.filter(c=>s.st[c]===1).length;
      // The pair needs at least one anchor-coloured cell; it consumes the
      // only such cell in the whole counted region.
      if((val?remaining:free.length-remaining)!==1||!claims.every(({prop:p})=>p.theory==='bool'&&
        p.body.val===1-val&&free.includes(p.body.cell)&&!pair.includes(p.body.cell)))return false;
      const ref=premises[0].ref,support=ref.kind==='clue'?ctx.adj[ref.cell]:f.cells;
      return {reads:[...new Set([...anchors,...support])].filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.outside-corner']={check(ctx,s,{step,claims,premises}){
      if(ctx.outside!==true||premises.length||!fields(step.args,['anchors'])||
        !Array.isArray(step.args.anchors)||step.args.anchors.length!==claims.length)return false;
      const reads=[];
      for(const [i,{prop:p}] of claims.entries()){
        if(p.theory!=='bool')return false;
        const {cell:a,val:v}=p.body,h=step.args.anchors[i],N=ctx.N;
        if(!cellOK(h,s)||s.st[a]!==-1||s.st[h]!==1-v||
          Math.abs(Math.floor(h/N)-Math.floor(a/N))!==1||Math.abs(h%N-a%N)!==1)return false;
        const corners=[Math.floor(h/N)*N+a%N,Math.floor(a/N)*N+h%N];
        if(!corners.every(c=>s.st[c]===v))return false;
        reads.push({cell:h,val:1-v},...corners.map(cell=>({cell,val:v})));
      }
      return {reads};
    }};
    operators['bool.implication-cap']={check(ctx,s,{step,claims,premises}){
      if(!noArgs(step)||premises.length<2)return false;
      const [first,...routes]=premises,f=first.fact;
      if(!f||first.prop&&first.prop.theory!=='count'||f.side==='min')return false;
      const links=routes.map(implicationOf);
      if(links.some(l=>!l||l.when.val!==1||l.then.val!==1))return false;
      const known=f.cells.filter(c=>s.st[c]===1);
      return claims.every(({prop:p})=>{
        if(p.theory!=='bool'||p.body.val!==0||s.st[p.body.cell]!==-1)return false;
        const charged=new Set([p.body.cell,...links.filter(l=>l.when.cell===p.body.cell).map(l=>l.then.cell)]
          .filter(c=>f.cells.includes(c)&&s.st[c]===-1));
        return charged.size+known.length>f.value;
      })?{reads:known.map(cell=>({cell,val:1}))}:false;
    }};
    operators['count.outside-safe-cut']={check:Outside.check};
    operators['bool.outside-mine-edge-cut']={check(ctx,s,{step,premises,claims}){
      if(!noArgs(step)||claims.some(({prop:p})=>p.theory!=='bool'||p.body.val!==0))return false;
      const graph=Outside.mineEdgeGraph(ctx,s.st,premises),cells=claims.map(c=>c.prop.body.cell);
      const w=Outside.mineEdgeBoundary(graph,s.st,cells);
      if(!w||w.used.length!==premises.length)return false;
      const reads=new Set(w.safe);
      for(const {ref,fact,prop} of premises)if(fact&&(!prop||prop.theory==='count')){
        const support=ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?s.st.keys():ref.kind==='triple'?ref.cells:fact.cells;
        for(const c of support)if(s.st[c]!==-1)reads.add(c);
      }
      return {reads:[...reads].map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.outside-neighbor-cover']={check(ctx,s,{step,premises,claims}){
      if(!ctx.outside||!noArgs(step)||claims.length!==1||premises.length>4)return false;
      const p=claims[0].prop,c=p.body.cell,g=Outside.geometry(ctx.N);
      if(p.theory!=='bool'||p.body.val!==0||s.st[c]!==-1||g.edge(c))return false;
      const reads=new Set(),open=new Set(g.adj[c]);
      for(const u of g.adj[c])if(s.st[u]===0){open.delete(u);reads.add(u);}
      for(const {ref,fact:f,prop} of premises){
        if(!f||prop&&prop.theory!=='count'||f.side==='min'||!f.cells.includes(c)||
          f.value-f.cells.filter(u=>s.st[u]===1).length!==1||
          !g.adj[c].some(u=>s.st[u]===-1&&f.cells.includes(u)))return false;
        for(const u of f.cells)if(s.st[u]===-1)open.delete(u);
        const support=ref.kind==='total'?s.st.keys():ref.kind==='clue'?ctx.adj[ref.cell]:f.cells;
        for(const u of support)if(s.st[u]!==-1)reads.add(u);
      }
      return !open.size&&{reads:[...reads].map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.outside-corner-cover']={check(ctx,s,{step,premises,claims}){
      if(!noArgs(step)||premises.length!==2||premises.some(p=>!p.fact||p.prop&&p.prop.theory!=='count'))return false;
      const reads=new Set();
      for(const {prop:p} of claims){
        if(p.theory!=='bool'||p.body.val!==0)return false;
        const w=Outside.cornerCover(ctx,s.st,premises[0].fact,premises[1].fact,p.body.cell);
        if(!w)return false;w.blocked.forEach(c=>reads.add(c));
      }
      for(const {ref,fact} of premises){
        const support=ref.kind==='total'?s.st.keys():ref.kind==='clue'?ctx.adj[ref.cell]:fact.cells;
        for(const c of support)if(s.st[c]!==-1)reads.add(c);
      }
      return {reads:[...reads].map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.outside-detour']={check(ctx,s,{step,claims,premises}){
      if(!fields(step.args,['ends'])||!Array.isArray(step.args.ends)||premises.length!==1||
        !premises[0].fact||claims.length!==1)return false;
      const p=claims[0].prop,f=premises[0].fact;
      if(p.theory!=='bool'||p.body.val!==0||!Outside.detour(ctx,s.st,f,p.body.cell,step.args.ends))return false;
      // Include obstacles, anchors and known cells used to project the count.
      const support=new Set([...step.args.ends,...f.cells,...s.st.flatMap((v,c)=>v===1?[c]:[])]);
      if(premises[0].ref.kind==='clue')ctx.adj[premises[0].ref.cell].forEach(c=>support.add(c));
      if(premises[0].ref.kind==='total')s.st.forEach((_,c)=>support.add(c));
      return {reads:[...support].filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.outside-exit-quota']={check(ctx,s,{step,claims,premises}){
      if(!noArgs(step)||premises.length!==2||premises.some(p=>!p.fact||p.prop&&p.prop.theory!=='count'))return false;
      const [q,e]=premises,reads=new Set([...q.fact.cells,...e.fact.cells]);
      for(const p of premises)if(p.ref.kind==='clue')ctx.adj[p.ref.cell].forEach(c=>reads.add(c));
      else if(p.ref.kind==='total')s.st.forEach((_,c)=>reads.add(c));
      for(const {prop:p} of claims){
        if(p.theory!=='bool'||p.body.val!==1)return false;
        const w=Outside.exitQuota(ctx,s.st,q.fact,e.fact,p.body.cell);if(!w)return false;
        reads.add(w.anchor);w.adj.forEach(c=>reads.add(c));
      }
      return {reads:[...reads].filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['count.outside-mine-cut']={check:Outside.check};
    for(const [name,api] of Object.entries(extension.operators||{})){
      if(operators[name]||['refute','cases','sequence'].includes(name)||typeof api.check!=='function')throw new Error('Invalid operator: '+name);
      operators[name]={...api};
    }
    return Object.freeze({theories:Object.freeze(Object.fromEntries(Object.entries(theories).map(([k,v])=>[k,Object.freeze(v)]))),
      operators:Object.freeze(Object.fromEntries(Object.entries(operators).map(([k,v])=>[k,Object.freeze(v)])))});
  }
  const registry=createRegistry();
  function normalize(p,s,ctx,r=registry){
    if(!fields(p,['theory','body'])||typeof p.theory!=='string')return null;
    const b=r.theories[p.theory]?.normalize(p.body,s,ctx);return b?prop(p.theory,copy(b)):null;
  }
  function holds(p,s,ctx,r=registry){
    p=normalize(p,s,ctx,r);if(!p)return false;
    return (s.facts||[]).some(f=>f.kind==='prop'&&stable(f.content)===stable(p))||!!r.theories[p.theory].holds?.(p.body,s,ctx);
  }
  function alternatives(p,s,ctx,r,method){
    p=normalize(p,s,ctx,r);if(!p)return null;
    const groups=r.theories[p.theory][method]?.(p.body,s,ctx);
    if(!Array.isArray(groups))return null;
    const out=groups.map(g=>Array.isArray(g)&&g.map(q=>normalize(q,s,ctx,r)));
    return out.every(g=>g&&g.length&&g.every(Boolean))&&new Set(out.map(stable)).size===out.length?out:null;
  }
  const negate=(p,s,ctx,r=registry)=>alternatives(p,s,ctx,r,'negate');
  const split=(p,s,ctx,r=registry)=>alternatives(p,s,ctx,r,'split');
  function incompatible(p,q,s,ctx,r=registry){
    p=normalize(p,s,ctx,r);q=normalize(q,s,ctx,r);if(!p||!q)return false;
    return !!negate(p,s,ctx,r)?.some(g=>g.length===1&&stable(g[0])===stable(q));
  }
  function assumption(p){return p.theory==='bool'?{kind:'cell',...p.body}:p.theory==='count'?
    {kind:'count',...p.body}:{kind:'prop',prop:copy(p)};}
  const claimAssignments=claims=>claims.filter(c=>c.prop.theory==='bool').map(c=>({...c.prop.body}));
  function claimsOf(step,s,ctx,r=registry){
    if(!Array.isArray(step.claims)||!step.claims.length)return null;
    const claims=step.claims.map(c=>fields(c,['id','prop'])&&Number.isSafeInteger(c.id)&&c.id>0?
      {id:c.id,prop:normalize(c.prop,s,ctx,r)}:null);
    return claims.every(c=>c&&c.prop)&&new Set(claims.map(c=>c.id)).size===claims.length?claims:null;
  }
  function describe(step,s,ctx,r=registry,legacySplit){
    if(step?.kind==='operator'){
      if(!fields(step,['kind','op','premises','args','claims','children'])||!Array.isArray(step.premises)||
        !fields(step.args||{},Object.keys(step.args||{}))||!Array.isArray(step.children||[]))return null;
      if(step.op==='sequence')return step.claims?.length||step.premises.length||Object.keys(step.args||{}).length?null:{type:'sequence',steps:step.children||[]};
      const claims=claimsOf(step,s,ctx,r);if(!claims)return null;
      if(step.op==='refute'){
        if(claims.length!==1||step.premises.length||Object.keys(step.args||{}).length)return null;
        const domain=negate(claims[0].prop,s,ctx,r);return domain?.length?{type:'refute',claims,domain,children:step.children||[],scopeKind:'refute'}:null;
      }
      if(step.op==='cases'){
        if(step.premises.length||!fields(step.args,['split'])||claims.length!==1)return null;
        const domain=split(step.args.split,s,ctx,r);return domain?.length?{type:'cases',claims,domain,children:step.children||[],scopeKind:'case'}:null;
      }
      return r.operators[step.op]&&!(step.children||[]).length?{type:'atomic',claims,operator:r.operators[step.op]}:null;
    }
    if(step?.kind==='lemma'&&step.conclusions===undefined&&boolBody({cell:step.cell,val:step.val},s))return {type:'refute',claims:[{prop:bool(step.cell,step.val)}],
      domain:[[{theory:'bool',body:{cell:step.cell,val:1-step.val}}]],children:[step.proof||step.subproof],scopeKind:'lemma',legacy:true};
    if(step?.kind==='bound'&&step.rule?.type==='count-refutation'){
      if(!fields(step.rule,['type','proof'])||step.conclusions!==undefined)return null;
      const p=normalize(count(step.bound),s,ctx,r),domain=p&&negate(p,s,ctx,r);
      return domain?.length===1?{type:'refute',claims:[{id:step.id,prop:p}],domain,children:[step.rule.proof],scopeKind:'count-lemma',legacy:true}:null;
    }
    if(step?.kind==='derive'&&step.rule?.type==='cases'&&legacySplit){
      if(!fields(step.rule,['type','split','cases'])||step.conclusions?.length!==1)return null;
      const d=legacySplit(step.rule.split),p=normalize(asProp(step.conclusions[0]),s,ctx,r);
      if(!Array.isArray(step.rule.cases)||!d||step.rule.cases.length!==d.values.length||
        step.rule.cases.some(c=>!fields(c,['value','node']))||new Set(step.rule.cases.map(c=>stable(c.value))).size!==d.values.length)return null;
      return d&&p?{type:'cases',claims:[{prop:p}],domain:d.domain,children:d.values.map(v=>step.rule.cases?.find(c=>stable(c.value)===stable(v))?.node),
        scopeKind:'case',legacy:true,values:d.values}:null;
    }
    return null;
  }
  const refute=(id,p,children)=>({kind:'operator',op:'refute',premises:[],args:{},claims:[{id,prop:copy(p)}],children});
  return Object.freeze({registry,createRegistry,normalize,holds,negate,split,assumption,asProp,count,bool,implies,isCount,body,
    describe,claimsOf,claimAssignments,refute,incompatible,stable,localLayouts,combineCounts,uniqueIntersection,oneMineLayouts,witnessRegion,anchoredCover});
});
