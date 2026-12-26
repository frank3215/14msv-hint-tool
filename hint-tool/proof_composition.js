/* Propositions and proof composition. No search, board mutation or UI here. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./outside_rules.js'),require('./proof_domino_implication.js'),require('./proof_color_difference.js'),require('./proof_cross_count_source.js'),require('./proof_eye_extreme.js'),require('./proof_wall2_simple.js'),require('./proof_snake_local.js'),require('./proof_domino_partner_cover.js'),require('./proof_eye_prefix.js'),require('./proof_liar_count_source.js'),require('./proof_group_parity.js'),require('./proof_count_difference.js'),require('./proof_conn_reach_group.js'),require('./proof_weighted_side_comparison.js'),require('./proof_balance_count_source.js'),require('./proof_domino_partner_exclusion.js'),require('./proof_domino_known_mine_contact.js'),require('./proof_balance_equal_line_floor.js'),require('./proof_p_arc_saturation.js'),require('./proof_connected_small_region.js'),require('./proof_eye_visible_relation.js'),require('./proof_p_segment_groups.js'),require('./proof_snake_block_count.js'),require('./proof_weighted_group_bounds.js'),require('./proof_domino_partner_existence.js'));
  else root.HintProofComposition=factory(root.HintOutside,root.HintProofDominoImplication,root.HintProofColorDifference,root.HintProofCrossCountSource,root.HintProofEyeExtreme,root.HintProofWall2Simple,root.HintProofSnakeLocal,root.HintProofDominoPartnerCover,root.HintProofEyePrefix,root.HintProofLiarCountSource,root.HintProofGroupParity,root.HintProofCountDifference,root.HintProofConnReachGroup,root.HintProofWeightedSideComparison,root.HintProofBalanceCountSource,root.HintProofDominoPartnerExclusion,root.HintProofDominoKnownMineContact,root.HintProofBalanceEqualLineFloor,root.HintProofPArcSaturation,root.HintProofConnectedSmallRegion,root.HintProofEyeVisibleRelation,root.HintProofPSegmentGroups,root.HintProofSnakeBlockCount,root.HintProofWeightedGroupBounds,root.HintProofDominoPartnerExistence);
})(typeof self!=='undefined'?self:this,function(Outside,DominoImplication,ColorDifference,CrossCountSource,EyeExtreme,Wall2Simple,SnakeLocal,DominoPartnerCover,EyePrefix,LiarCountSource,GroupParity,CountDifference,ConnReachGroup,WeightedSideComparison,BalanceCountSource,DominoPartnerExclusion,DominoKnownMineContact,BalanceEqualLineFloor,PArcSaturation,ConnectedSmallRegion,EyeVisibleRelation,PSegmentGroups,SnakeBlockCount,WeightedGroupBounds,DominoPartnerExistence){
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
  function rulesModule(){
    let Rules=null;
    try{ if(typeof require==='function') Rules=require('./proof_rules.js'); }catch(_){ Rules=null; }
    if(!Rules && typeof globalThis!=='undefined' && globalThis.HintProofRules) Rules=globalThis.HintProofRules;
    return Rules;
  }
  // Each edge cites one exact opposite pair or two equal counts differing
  // at one position each. Only relative colour is propagated.
  function stateEdges(facts){
    const edges=[];
    for(const [i,f] of facts.entries()){
      if(!f||f.side!=='exact')continue;
      if(f.value===1&&f.cells.length===2)edges.push({a:f.cells[0],b:f.cells[1],flip:1,refs:[i]});
      for(let j=0;j<i;j++){
        const g=facts[j];if(!g||g.side!=='exact'||g.value!==f.value||g.cells.length!==f.cells.length)continue;
        const a=f.cells.filter(c=>!g.cells.includes(c)),b=g.cells.filter(c=>!f.cells.includes(c));
        if(a.length===1&&b.length===1)edges.push({a:a[0],b:b[0],flip:0,refs:[i,j]});
      }
    }
    return edges;
  }
  function stateGroup(edges,start){
    const parity=new Map([[start,0]]),parents=new Map(),q=[start];
    for(let i=0;i<q.length;i++)for(const e of edges){
      const a=q[i],b=e.a===a?e.b:e.b===a?e.a:null;if(b===null)continue;
      const v=parity.get(a)^e.flip;if(parity.has(b)){if(parity.get(b)!==v)return null;continue;}
      parity.set(b,v);parents.set(b,{a,e});q.push(b);
    }
    return {cells:q.filter(c=>!parity.get(c)),parents};
  }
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
    if(!floor||!implications.length||implications.some(f=>!f))return false;
    const v=implications[0].when.val,need=v?floor.value:floor.cells.length-floor.value;
    if(floor.side===(v?'max':'min')||implications.some(l=>l.when.val!==v))return false;
    return claims.every(({prop:p})=>p.theory==='bool'&&floor.cells.filter(cell=>!implications.some(f=>
      f.when.cell===cell&&stable(f.then)===stable(p.body))).length<need);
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
  function separatorSource(s,premise){
    const {ref,fact,prop}=premise||{};
    if(!fact)return null;
    if(ref?.kind==='flag'){
      return cellOK(ref.cell,s)&&s.st[ref.cell]===1?{cells:[ref.cell]}:null;
    }
    if(prop&&prop.theory!=='count')return null;
    const b=countBody(fact,s);
    if(!b)return null;
    const known=b.cells.filter(c=>s.st[c]===1).length;
    const unknown=b.cells.filter(c=>s.st[c]===-1).length;
    if(b.side==='exact'&&(b.value<known||b.value>known+unknown)||
      b.side==='min'&&b.value>known+unknown||b.side==='max'&&b.value<known)return null;
    const lower=b.side==='max'?known:Math.max(known,b.value);
    if(lower<1)return null;
    const cells=b.cells.filter(c=>s.st[c]!==0);
    return cells.length?{cells}:null;
  }
  function checkConnSeparator(ctx,s,{step,claims,premises}){
    if(!(ctx.conn||ctx.snake)||!noArgs(step)||premises.length!==2||claims.length!==1)return false;
    // [S] requires orthogonal mine paths, including when [C] is also active.
    // Keep ctx.adj unchanged: ordinary numeric clues still see eight neighbours.
    if(ctx.snake&&(!Number.isInteger(ctx.N)||ctx.N<1||s.st.length!==ctx.N*ctx.N))return false;
    const adj=ctx.snake?Outside.geometry(ctx.N).adj:ctx.adj;
    const q=claims[0].prop,b=q?.body;
    if(q?.theory!=='count'||b.side!=='min'||b.value!==1)return false;
    const gate=b.cells.filter(c=>cellOK(c,s)&&s.st[c]===-1);
    if(gate.length!==b.cells.length||!gate.length||!Array.isArray(adj))return false;
    const left=separatorSource(s,premises[0]),right=separatorSource(s,premises[1]);
    if(!left||!right)return false;
    const blocked=new Set(gate),goals=new Set(right.cells.filter(c=>!blocked.has(c))),
      frontier=left.cells.filter(c=>!blocked.has(c));
    if(!frontier.length||!goals.size)return false;
    const seen=new Set(frontier),queue=frontier.slice();
    for(let i=0;i<queue.length;i++){
      const c=queue[i];
      if(goals.has(c))return false;
      for(const n of adj[c]||[]){
        if(!cellOK(n,s)||blocked.has(n)||s.st[n]===0||seen.has(n))continue;
        seen.add(n);queue.push(n);
      }
    }
    return {reads:s.st.flatMap((val,cell)=>val===-1?[]:[{cell,val}])};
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
    for(const [name,api] of Object.entries({...ColorDifference?.extension.theories,...EyeVisibleRelation?.extension.theories}))theories[name]={...api};
    for(const [name,api] of Object.entries(extension.theories||{})){
      if(theories[name]||!name||typeof api.normalize!=='function'||typeof api.negate!=='function')throw new Error('Invalid theory: '+name);
      theories[name]={...api};
    }
    const operators={};
    for(const name of ['source','source-cover','project','sum','remainder','reduce-known','tight','partition-tight','intersection','clique','fill'])
      operators['count.'+name]={bridge:name==='fill'?'count-fill':name};
    for(const name of ['clue-unit','triple-unit','triple-batch'])operators['bool.'+name]={bridge:name};
    operators['count.local-layout']={check:checkLocalLayout};
    operators['count.conn-separator']={check:checkConnSeparator};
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
    if(DominoImplication&&typeof DominoImplication.check==='function'&&typeof DominoImplication.generate==='function')
      operators['bool.domino-partner-implication']={check:DominoImplication.check,generate:DominoImplication.generate};
    Object.assign(operators,ColorDifference?.operators||{});
    Object.assign(operators,CrossCountSource?.operators||{});
    Object.assign(operators,EyeExtreme?.operators||{});
    // The required-prefix relation includes the former maximum-view fill.
    delete operators['bool.eye-visible-fill-safe'];
    Object.assign(operators,EyePrefix?.operators||{});
    Object.assign(operators,Wall2Simple?.operators||{});
    Object.assign(operators,SnakeLocal?.operators||{});
    // [D] and [S] both require every mine to have an orthogonal mine
    // neighbor. This atom reads only current cell states; clue-reading
    // guards remain in their own source checkers.
    operators['bool.domino-no-partner-safe']={check(ctx,s,{step,claims,premises}){
      if(!(ctx.domino||ctx.snake)||!Number.isInteger(ctx.N)||ctx.N<1||
        s.st.length!==ctx.N*ctx.N||!fields(step.args,['type','target','neighbors'])||
        step.args.type!==undefined&&step.args.type!=='domino-no-partner-safe'||
        !cellOK(step.args.target,s)||s.st[step.args.target]!==-1||
        step.premises.length||premises.length||step.children.length||claims.length!==1)return false;
      const target=step.args.target,N=ctx.N,r=Math.floor(target/N),c=target%N,
        neighbors=[r?target-N:null,r+1<N?target+N:null,c?target-1:null,c+1<N?target+1:null]
          .filter(cell=>cell!==null).sort((a,b)=>a-b);
      if(!neighbors.length||!neighbors.every(cell=>s.st[cell]===0)||
        !Array.isArray(step.args.neighbors)||stable(step.args.neighbors)!==stable(neighbors))return false;
      const p=claims[0].prop;
      if(p.theory!=='bool'||p.body.cell!==target||p.body.val!==0)return false;
      return {reads:[target,...neighbors].map(cell=>({cell,val:s.st[cell]}))};
    }};
    Object.assign(operators,DominoPartnerCover?.operators||{});
    Object.assign(operators,DominoPartnerExclusion?.operators||{});
    Object.assign(operators,DominoKnownMineContact?.operators||{});
    Object.assign(operators,DominoPartnerExistence?.operators||{});
    Object.assign(operators,BalanceEqualLineFloor?.operators||{});
    Object.assign(operators,PArcSaturation?.operators||{});
    Object.assign(operators,ConnectedSmallRegion?.operators||{});
    Object.assign(operators,EyeVisibleRelation?.operators||{});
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
    // [D-E] domino-quota-overflow 的 v2 原子检查：重算唯一真源在 proof_rules。
    // Node 直接 require；浏览器运行时取全局 HintProofRules（其脚本晚于本模块加载）。
    operators['bool.domino-quota-overflow']={check(ctx,s,{step,claims}){
      const Rules=rulesModule();
      if(!Rules || typeof Rules.inspectDominoQuotaOverflow!=='function') return false;
      const args=step?.args;
      if(!args || !Array.isArray(claims)||claims.length!==1) return false;
      const insp=Rules.inspectDominoQuotaOverflow(ctx,s.st,{...args,type:'domino-quota-overflow'});
      if(!insp) return false;
      const p=claims[0].prop;
      if(p?.theory!=='bool'||p.body.cell!==insp.exit||p.body.val!==1) return false;
      const reads=new Set([...insp.S,...insp.B,insp.anchor,insp.exit]);
      for(const clue of [insp.capClue,insp.clue]) for(const c of (ctx.adj?.[clue.cell]||[])) reads.add(c);
      return {reads:[...reads].filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
    }};
    // 旧共享搭档规则只做 v2 协议适配，独立判定仍由 proof_rules 重算。
    operators['bool.domino-shared-partner-safe']={check(ctx,s,{step,claims,premises}){
      const Rules=rulesModule();
      if(!ctx.domino||!Rules||typeof Rules.createLocalRules!=='function'||
          !noArgs(step)||!Array.isArray(premises)||premises.length||
          !Array.isArray(claims)||claims.length!==1)return false;
      const p=claims[0].prop;
      if(p?.theory!=='bool'||p.body.val!==0||!cellOK(p.body.cell,s)||s.st[p.body.cell]!==-1)return false;
      let candidates;
      try{ candidates=Rules.createLocalRules(ctx).capacityCandidates(s.st); }catch(_){ return false; }
      for(const legacy of candidates||[]){
        const r=legacy?.rule,c=legacy?.conclusions?.[0];
        if(r?.type!=='domino-shared-partner-safe'||legacy.conclusions.length!==1||
            c.cell!==p.body.cell||c.val!==0)continue;
        try{ if(Rules.verifyDerive(ctx,legacy,s.st,new Map())!==null)continue; }
        catch(_){ continue; }
        const reads=new Set([r.target,...(r.neighbors||[]),...(r.partners||[]),...(r.group||[]),
          ...(r.cover||[]),...(r.anchors||[]),...(Number.isInteger(r.mine)?[r.mine]:[])]);
        return {reads:[...reads].filter(cell=>cellOK(cell,s)).sort((a,b)=>a-b)
          .map(cell=>({cell,val:s.st[cell]}))};
      }
      return false;
    }};
    operators['implication.outside-split-face']={check(ctx,s,{step,claims,premises}){
      if(!fields(step.args,['tops'])||!Array.isArray(step.args.tops)||step.args.tops.length!==claims.length||
        !premises.length||premises.length>2)return false;
      const reads=new Set(),pairs=[];
      for(const {fact:f,ref,prop} of premises){
        if(!f||prop&&prop.theory!=='count'||f.side!=='exact'||f.value-f.cells.filter(c=>s.st[c]===1).length!==1)return false;
        pairs.push(f.cells.filter(c=>s.st[c]===-1));
        for(const c of ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?s.st.keys():f.cells)if(s.st[c]>=0)reads.add(c);
      }
      for(const [i,c] of claims.entries()){
        const t=step.args.tops[i],l=implicationOf(c);
        if(!l||!Outside.splitFace(ctx,s.st,t,pairs).some(x=>stable(x)===stable(l)))return false;
        for(const k of [t,t+1,t+ctx.N,t+ctx.N+1])if(s.st[k]>=0)reads.add(k);
      }
      return {reads:[...reads].map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['count.outside-split-face']={check(ctx,s,args){
      // At most one mine on {a,b} is exactly a mine at a implying b is safe.
      const claims=[];
      for(const {id,prop:p} of args.claims){
        if(p.theory!=='count'||p.body.side!=='max'||p.body.value!==1||p.body.cells.length!==2)return false;
        const [a,b]=p.body.cells;
        claims.push({id,prop:implies({cell:a,val:1},{cell:b,val:0})});
      }
      return operators['implication.outside-split-face'].check(ctx,s,{...args,claims});
    }};
    operators['implication.corner-exclusion']={check(ctx,s,{step,claims,premises}){
      if(!ctx.outside||!noArgs(step)||premises.length!==1)return false;
      const [{fact:f,ref,prop}]=premises;if(!f||prop&&prop.theory!=='count')return false;
      const reads=new Set();
      for(const c of ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?s.st.keys():f.cells)if(s.st[c]>=0)reads.add(c);
      for(const claim of claims){
        const l=implicationOf(claim);if(!l||l.when.val===l.then.val)return false;
        const a=l.when.cell,b=l.then.cell,v=l.when.val;
        const turns=Outside.exclusionTurns(ctx.N,s.st,f,a,b,v);
        if(!turns)return false;
        for(const c of turns)if(s.st[c]>=0)reads.add(c);
      }
      return {reads:[...reads].map(cell=>({cell,val:s.st[cell]}))};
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
    operators['count.outside-corner']={check(ctx,s,{step,claims,premises}){
      if(!ctx.outside||!noArgs(step)||premises.length||!claims.length)return false;
      const reads=[],N=ctx.N;
      for(const {prop:p} of claims){
        if(p.theory!=='count'||p.body.cells.length!==2||p.body.value!==1)return false;
        const [a,b]=p.body.cells,r=Math.floor(a/N),t=Math.floor(b/N);
        if(Math.abs(r-t)!==1||Math.abs(a%N-b%N)!==1||s.st[a]!==-1||s.st[b]!==-1)return false;
        const anchors=[r*N+b%N,t*N+a%N],val=s.st[anchors[0]];
        if(![0,1].includes(val)||s.st[anchors[1]]!==val||p.body.side!==(val?'min':'max'))return false;
        reads.push(...anchors.map(cell=>({cell,val})));
      }
      return {reads};
    }};
    operators['count.side-coverage']={check(ctx,s,{step,claims,premises}){
      if(!fields(step.args,['center'])||premises.length!==1||claims.length!==1)return false;
      const {ref,fact,prop:p}=premises[0],h=step.args.center,q=claims[0].prop;
      if(q.theory!=='count'||p&&p.theory!=='count')return false;
      const w=Outside.sideCoverage(ctx,s.st,h,fact);
      if(!w||!Outside.sideBounds(w,s.st).some(f=>stable(f)===stable(q.body)))return false;
      const support=ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?[...s.st.keys()]:ref.cells||fact.cells;
      return {reads:[...new Set([h,...w.ring,...support])].filter(c=>s.st[c]>=0).map(cell=>({cell,val:s.st[cell]}))};
    }};
    operators['bool.outside-corner-majority']={check(ctx,s,{step,claims,premises}){
      if(!ctx.outside||!fields(step.args,['anchor'])||claims.length!==1||premises.length!==1)return false;
      const {anchor:h}=step.args,{prop:p}=claims[0],{fact:f}=premises[0],N=ctx.N;
      if(p.theory!=='bool'||!cellOK(h,s)||!f)return false;
      const {cell:a,val:v}=p.body;
      if(s.st[h]!==1-v||s.st[a]!==-1||Math.abs(Math.floor(h/N)-Math.floor(a/N))!==1||Math.abs(h%N-a%N)!==1)return false;
      const trio=[a,Math.floor(h/N)*N+a%N,Math.floor(a/N)*N+h%N];
      if(f.cells.length!==3||!trio.every(c=>f.cells.includes(c))||
        !(v?f.side!=='max'&&f.value>=2:f.side!=='min'&&f.value<=1))return false;
      return {reads:[{cell:h,val:1-v}]};
    }};
    operators['bool.outside-corner-quota']={check(ctx,s,{step,claims,premises}){
      if(ctx.outside!==true||!fields(step.args,['pair','val','edge'])||premises.length!==1)return false;
      const {pair,val,edge}=step.args,N=ctx.N,f=premises[0].fact;
      if(![0,1].includes(val)||!Array.isArray(pair)||pair.length!==2||!f||f.side!=='exact')return false;
      if(edge){
        if(!Array.isArray(edge)||edge.length!==2||claims.length!==1)return false;
        const [h,k]=edge,[a,b]=pair;
        if(![h,k,a,b].every(c=>cellOK(c,s))||new Set([h,k,a,b]).size!==4)return false;
        const adjacent=(x,y)=>Math.abs(Math.floor(x/N)-Math.floor(y/N))+Math.abs(x%N-y%N)===1;
        if(!adjacent(h,k)||!adjacent(h,a)||!adjacent(k,b)||!adjacent(a,b))return false;
        if(s.st[h]!==val||s.st[k]!==1-val||s.st[a]!==-1||s.st[b]!==-1||
          !f.cells.includes(a)||!f.cells.includes(b))return false;
        const free=f.cells.filter(c=>s.st[c]===-1),remaining=f.value-f.cells.filter(c=>s.st[c]===1).length;
        if((val?remaining:free.length-remaining)!==1)return false;
        const {prop:p}=claims[0];
        if(p.theory!=='bool'||p.body.cell!==b||p.body.val!==1-val)return false;
        const ref=premises[0].ref,support=ref.kind==='clue'?ctx.adj[ref.cell]:f.cells;
        return {reads:[...new Set([h,k,...support])].filter(c=>s.st[c]!==-1).map(cell=>({cell,val:s.st[cell]}))};
      }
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
    function checkMineBoundary(ctx,s,premises,cells,gate,origins){
      const graph=Outside.mineEdgeGraph(ctx,s.st,premises),w=Outside.mineEdgeBoundary(graph,s.st,cells,gate,origins);
      if(!w||w.used.length!==premises.length)return false;
      const reads=new Set(w.safe);
      if(w.anchor!==undefined)reads.add(w.anchor);
      for(const {ref,fact,prop} of premises)if(fact&&(!prop||prop.theory==='count')){
        const support=ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?s.st.keys():ref.kind==='triple'?ref.cells:fact.cells;
        for(const c of support)if(s.st[c]!==-1)reads.add(c);
      }
      return {reads:[...reads].map(cell=>({cell,val:s.st[cell]}))};
    }
    operators['bool.outside-mine-edge-cut']={check(ctx,s,{step,premises,claims}){
      if(!noArgs(step)||claims.some(({prop:p})=>p.theory!=='bool'||p.body.val!==0))return false;
      return checkMineBoundary(ctx,s,premises,claims.map(c=>c.prop.body.cell));
    }};
    operators['bool.outside-mine-gate']={check(ctx,s,{step,premises,claims}){
      if(!fields(step.args,['region'])||claims.length!==1)return false;
      const p=claims[0].prop;
      return p.theory==='bool'&&p.body.val===1&&checkMineBoundary(ctx,s,premises,step.args.region,p.body.cell);
    }};
    operators['implication.outside-safe-gate']={check(ctx,s,{step,premises,claims}){
      if(!fields(step.args,['region'])||premises.length||!claims.length)return false;
      const region=step.args.region,links=claims.map(implicationOf),gate=links[0]?.then.cell;
      if(!Array.isArray(region)||links.some(l=>!l||l.when.val!==0||l.then.val!==0||l.then.cell!==gate||!region.includes(l.when.cell)))return false;
      return Outside.safeGate(ctx,s.st,region,gate)||false;
    }};
    operators['implication.outside-mine-gate']={check(ctx,s,{step,premises,claims}){
      if(!fields(step.args,['region'])||!claims.length)return false;
      const links=claims.map(implicationOf),gate=links[0]?.then.cell;
      if(links.some(l=>!l||l.when.val!==1||l.then.val!==1||l.then.cell!==gate))return false;
      return checkMineBoundary(ctx,s,premises,step.args.region,gate,links.map(l=>l.when.cell));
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
    operators['bool.same-state-fill']={check(ctx,s,{step,claims,premises}){
      if(!noArgs(step)||!claims.length||premises.length<2||premises.some(p=>!p.fact||p.prop&&p.prop.theory!=='count'||
        p.fact.cells.some(c=>s.st[c]!==-1)))return false;
      const facts=premises.map(p=>p.fact),w=facts.pop(),{cell,val}=claims[0].prop.body;
      if(!(val?w.side!=='max'&&w.value>0:w.side!=='min'&&w.value<w.cells.length))return false;
      const group=stateGroup(stateEdges(facts),cell);
      if(!group||!w.cells.every(c=>group.cells.includes(c))||!claims.every(({prop:p})=>
        p.theory==='bool'&&p.body.val===val&&group.cells.includes(p.body.cell)))return false;
      const reads=new Set();for(const {ref} of premises){
        const support=ref.kind==='clue'?ctx.adj[ref.cell]:ref.kind==='total'?s.st.keys():[];
        for(const c of support)if(s.st[c]!==-1)reads.add(c);
      }
      return {reads:[...reads].map(cell=>({cell,val:s.st[cell]}))};
    }};
    function checkRoute(ctx,s,{step,claims,premises}){
      const via=step.op==='bool.outside-detour',[p,...limits]=premises,args=step.args||{};
      if(!fields(args,via?['ends']:['anchor'])||via&&!Array.isArray(args.ends)||claims.length!==1||
        claims[0].prop.theory!=='bool'||!p?.fact||p.prop&&p.prop.theory!=='count')return false;
      const {cell,val}=claims[0].prop.body;if(s.st[cell]!==-1)return false;
      const w=via?Outside.detour(ctx,s.st,p.fact,cell,args.ends,val,limits):
        Outside.pathQuota(ctx,s.st,p.fact,1-val,args.anchor,limits);
      if(!w||!via&&!w.exceeds(w.dist[cell]))return false;
      const used=new Set([...w.net.blocked.values(),...w.net.leaves.values()]);
      if(limits.some((_,i)=>!used.has(i)))return false;
      return {reads:s.st.flatMap((val,cell)=>val===-1?[]:[{cell,val}])};
    }
    operators['bool.outside-path-quota']={check:checkRoute};
    operators['bool.outside-detour']={check:checkRoute};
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
    operators['count.outside-quota-exit']={check(ctx,s,{step,claims,premises}){
      if(!noArgs(step)||claims.length!==1||claims[0].prop.theory!=='count'||premises.length!==1||
        premises[0].prop&&premises[0].prop.theory!=='count')return false;
      const b=claims[0].prop.body,w=Outside.quotaExit(ctx,s.st,premises[0].fact,b.cells);
      return w&&b.side==='min'&&b.value===1&&{reads:s.st.flatMap((val,cell)=>val===-1?[]:[{cell,val}])};
    }};
    operators['count.outside-mine-cut']={check:Outside.check};
    for(const [name,api] of Object.entries(extension.operators||{})){
      if(operators[name]||['refute','cases','sequence'].includes(name)||typeof api.check!=='function')throw new Error('Invalid operator: '+name);
      operators[name]={...api};
    }
    return Object.freeze({theories:Object.freeze(Object.fromEntries(Object.entries(theories).map(([k,v])=>[k,Object.freeze(v)]))),
      operators:Object.freeze(Object.fromEntries(Object.entries(operators).map(([k,v])=>[k,Object.freeze(v)])))});
  }
  // The L atoms are public in the default registry so certificates replay
  // through verifyProof. Their default generators stay on [L] boards so the
  // existing P/E/S, ordinary-count, wall and scan searches keep their order.
  function liarOnly(api){
    return api.generate?{...api,generate:function*(ctx,...args){
      if(ctx&&ctx.liar===true)yield* api.generate(ctx,...args);
    },liarOnly:true}:api;
  }
  const lOperators={};
  for(const api of [LiarCountSource?.operators])
    for(const [name,operator] of Object.entries(api||{}))lOperators[name]=liarOnly(operator);
  for(const [name,api] of Object.entries(CountDifference?.operators||{}))
    lOperators[name]=api.generate?{...api,generate:function*(ctx,...args){
      if(ctx&&(ctx.liar===true||ctx.balance===true))yield* api.generate(ctx,...args);
    }}:api;
  const registry=createRegistry({
    theories:{...GroupParity?.extension?.theories,...WeightedSideComparison?.extension?.theories,...PSegmentGroups?.extension?.theories},
    operators:{...lOperators,...GroupParity?.extension?.operators,...ConnReachGroup?.operators,...WeightedSideComparison?.operators,...BalanceCountSource?.operators,...PSegmentGroups?.extension?.operators,...SnakeBlockCount?.operators,...WeightedGroupBounds?.operators}
  });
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
  function adjacentDifference(ctx,step,refs){
    if(ctx.multi||ctx.liar||ctx.wall)return false;
    const r=step.rule||{};
    let pair;
    if(r.type==='clue-diff')pair=[r.c1.cell,r.c2.cell];
    else if(r.type==='clue-difference-capacity')pair=r.clues;
    else if(step.op==='bool.count-combination'&&refs?.length===2&&refs.every(p=>p.ref.kind==='clue')&&
      Math.abs(step.args.signs[0])===1&&step.args.signs[0]===-step.args.signs[1])pair=refs.map(p=>p.ref.cell);
    else if(step.kind==='linear-bound'&&r.from?.length===2&&r.from.every(p=>p.kind==='clue'&&(p.factor??1)===1)&&
      r.from[0].side!==r.from[1].side)pair=r.from.map(p=>p.cell);
    return !!pair&&ctx.adj[pair[0]].includes(pair[1]);
  }
  function combinationStyle(entry,prefs,ctx){
    const signs=entry.step.args.signs,parents=entry.premises,items=claimAssignments(entry.step.claims);
    const info=combineCounts(parents.map(p=>p.fact),signs,{st:entry.before});
    if(!info)return {kind:'arithmetic'};
    const [hi,lo,cut]=info.sources,a=items[0]?.cell;
    if(ctx&&adjacentDifference(ctx,entry.step,parents))return {kind:'adjacent'};
    if(items.length===1&&info.form.terms.length===1&&info.form.terms[0][0]===a){
      const kt=info.form.terms[0][1],positive=[],caps=[];
      for(let i=0;i<info.sources.length;i++){
        const f=info.sources[i],k=signs[i];
        if(k>0)positive.push(i);else caps.push({i,weight:-k,fact:f});
      }
      if(positive.length===1){
        const pi=positive[0],floor=info.sources[pi],m=signs[pi];
        const coverage=new Map();
        for(const cap of caps)for(const c of cap.fact.cells)coverage.set(c,(coverage.get(c)||0)+cap.weight);
        const inside=c=>floor.cells.includes(c);
        const ok=floor.side==='exact'&&m>0&&
          caps.every(cap=>cap.fact.side==='max'&&cap.weight>0)&&
          [...coverage].every(([c,w])=>c===a?w>=0:inside(c)&&w===m)&&
          floor.cells.every(c=>c===a||coverage.get(c)===m);
        if(ok){
          const ct=coverage.get(a)||0;
          const totalSlots=m*floor.value,capSum=caps.reduce((n,x)=>n+x.weight*x.fact.value,0);
          if(kt===(inside(a)?m:0)-ct)return {kind:'double-cover',a,floor,floorIndex:pi,m,caps,totalSlots,capSum,ct,kt,
            extra:ct-(inside(a)?m:0),val:items[0].val};
        }
      }
    }
    // Count slots of the target state, so the same witness handles mines and safe cells.
    if(prefs?.avoidArithmetic!==false&&items.length===1){
      const val=items[0].val,rows=info.sources.map((f,i)=>({i,cells:f.cells,n:val?f.value:f.cells.length-f.value,
        cap:signs[i]===(val?-1:1)})),caps=rows.filter(r=>r.cap),floors=rows.filter(r=>!r.cap);
      if(signs.every(k=>Math.abs(k)===1)&&caps.length===1&&!caps[0].cells.includes(a)){
        const cap=caps[0],domain=new Set(cap.cells),touch=floors.filter(r=>r.cells.includes(a)),
          reserved=floors.filter(r=>!r.cells.includes(a)),used=reserved.flatMap(r=>r.cells);
        if(touch.length===2&&reserved.every(r=>r.n>0)&&new Set(used).size===used.length&&used.every(c=>domain.has(c))){
          const room=cap.n-reserved.reduce((n,r)=>n+r.n,0);
          for(const gate of touch){
            const limit=touch.find(r=>r!==gate),peers=limit.cells.filter(c=>c!==a),triggers=gate.cells.filter(c=>c!==a);
            if(gate.n<1||limit.n!==peers.length||!peers.length||!triggers.length||room!==peers.length)continue;
            const slots=[...peers,...triggers];
            if(new Set(slots).size===slots.length&&slots.every(c=>domain.has(c)&&!used.includes(c)))
              return {kind:'slot-cover',cap,reserved,gate,limit,room,peers,triggers,a,val};
          }
        }
      }
    }
    if(prefs?.avoidArithmetic!==false&&items.length===1&&items[0].val===1&&signs.join(',')==='1,-1,1'){
      const top=hi.cells.filter(c=>!lo.cells.includes(c)),bottom=lo.cells.filter(c=>!hi.cells.includes(c));
      if(hi.side==='exact'&&lo.side==='exact'&&bottom.length===1&&top.includes(a)&&top.length>1&&
        hi.value-lo.value===top.length-1&&cut.side!=='max'&&cut.value>=1&&cut.cells.length===2&&cut.cells.includes(a)&&cut.cells.includes(bottom[0]))
        return {kind:'implication',a,b:bottom[0],top,gap:hi.value-lo.value};
    }
    const [w,...parts]=info.sources,cells=parts.flatMap(p=>p.cells),v=signs[0]===-1?1:0,quota=v?w.value:w.cells.length-w.value;
    if(items.length===1&&items[0].val===0&&parts.length&&signs[0]===1&&!w.cells.includes(a)&&
      parts.every((p,i)=>signs[i+1]===-1&&p.cells.length===2&&p.value===1&&p.cells.includes(a))){
      const others=new Set(cells.filter(c=>c!==a));
      if([...others].every(c=>w.cells.includes(c))&&w.cells.length-others.size<w.value)return {kind:'cover'};
    }
    if(parts.length>=2&&w.side==='exact'&&parts.every((p,i)=>signs[i+1]===-signs[0]&&p.cells.every(c=>w.cells.includes(c)))&&
      new Set(cells).size===cells.length&&parts.reduce((s,p)=>s+(v?p.value:p.cells.length-p.value),0)===quota&&
      items.every(a=>!cells.includes(a.cell)&&a.val===1-v))return {kind:'filled'};
    return {kind:'arithmetic'};
  }
  const refute=(id,p,children)=>({kind:'operator',op:'refute',premises:[],args:{},claims:[{id,prop:copy(p)}],children});
  return Object.freeze({registry,createRegistry,normalize,holds,negate,split,assumption,asProp,count,bool,implies,isCount,body,
    describe,claimsOf,claimAssignments,refute,incompatible,stable,adjacentDifference,combinationStyle,localLayouts,combineCounts,uniqueIntersection,oneMineLayouts,witnessRegion,anchoredCover,stateEdges,stateGroup});
});
