/* Search exact mine counts under the selected evidence, without assuming the hint target. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./engine'),require('./minisat_js'),require('./theory_conn'),require('./proof_core'));
  else root.HintProperties=factory(root.HintEngine,root.HintMiniSat,root.HintConnTheory,root.HintProofCore);
})(typeof self!=='undefined'?self:this,function(E,MS,CT,Core){
  'use strict';
  function context(input){
    const N=input.N,rows=Array.isArray(input.rows)?input.rows.slice():String(input.rows).trim().split(/\r?\n/);
    if(!Core.validRows(N,rows,input.wall))throw Error('盘面行格式不正确');
    const facts=Core.parseRows(N,rows,input.wall),clues=[],constraints=[],allowed=new Set(['clue','total','quad','triple','conn']);
    let conn=false;
    for(const ev of input.evidence||[]){
      if(['multi','liar','wall'].includes(ev.kind))continue;
      if(!allowed.has(ev.kind))throw Error('不支持的证据类型：'+ev.kind);
      if(ev.kind==='clue'){
        const value=ev.value ?? E.clueValue(rows[Math.floor(ev.cell/N)]?.[ev.cell%N],input.wall);
        const clue={cell:ev.cell,value};clues.push(clue);constraints.push({...clue,kind:'clue',multi:input.multi===true,liar:input.liar===true,wall:input.wall===true});
      }else if(ev.kind==='conn')conn=true;
      else constraints.push({...ev});
    }
    const error=Core.clueEvidenceError(N,rows,facts,clues,input.multi===true,input.liar===true,input.wall===true);
    if(error)throw Error(error);
    const encoded=E.encodeConstraints(N,constraints),clauses=encoded.enc.flat(),stats={satCalls:0};
    function model(cells,min=0,max=cells?.length||0){
      const solver=new MS.FastSatSolver();solver.nVars=encoded.varCount;
      clauses.forEach(c=>solver.addClause(c.slice()));
      facts.forEach((v,c)=>{if(v!==-1)solver.addClause([v?c+1:-(c+1)]);});
      if(cells){const extra=[];E.addCardinalityRange(extra,cells.map(c=>c+1),min,max,()=>++solver.nVars);extra.forEach(c=>solver.addClause(c));}
      if(conn)solver.theory=CT.makeConnTheory(N);
      stats.satCalls++;
      if(!solver.ok||!solver.solve())return null;
      return Int8Array.from({length:N*N},(_,c)=>solver.val[c+1]===1?1:0);
    }
    return {N,rows,facts,clues,adj:Core.buildAdj(N),model,stats};
  }
  function checkedCells(ctx,cells){
    if(!Array.isArray(cells)||!cells.length||new Set(cells).size!==cells.length||cells.some(c=>!Number.isInteger(c)||c<0||c>=ctx.N*ctx.N||ctx.facts[c]!==-1))throw Error('集合必须由互不重复的未知格组成');
    return cells.slice().sort((a,b)=>a-b);
  }
  function query(input,cells){
    try{
      const ctx=context(input);cells=checkedCells(ctx,cells);const base=ctx.model();
      if(!base)return {ok:false,error:'当前盘面与提示证据不相容'};
      const value=cells.reduce((n,c)=>n+base[c],0);let lo=0,hi=value;
      while(lo<hi){const mid=Math.floor((lo+hi)/2);if(ctx.model(cells,0,mid))hi=mid;else lo=mid+1;}
      const min=lo;lo=value;hi=cells.length;
      while(lo<hi){const mid=Math.ceil((lo+hi)/2);if(ctx.model(cells,mid,cells.length))lo=mid;else hi=mid-1;}
      return {ok:true,cells,min,max:lo,exact:min===lo,value:min===lo?min:null,stats:ctx.stats};
    }catch(e){return {ok:false,error:e.message};}
  }
  function verify(input,property){
    try{
      const ctx=context(input),cells=checkedCells(ctx,property.cells),k=property.value;
      if(!Number.isInteger(k)||k<0||k>cells.length||!ctx.model())return {ok:false};
      return {ok:!ctx.model(cells,0,k-1)&&!ctx.model(cells,k+1,cells.length),stats:ctx.stats};
    }catch(e){return {ok:false,error:e.message};}
  }
  function search(input,options={}){
    const start=Date.now();
    try{
      const ctx=context(input),base=ctx.model();if(!base)return {ok:false,error:'当前盘面与提示证据不相容'};
      const maxSize=Math.max(1,Math.min(8,options.maxSize||8)),limit=options.maxCandidates||2500,timeLimit=options.timeLimitMs||3000;
      const candidates=new Map(),original=new Set(),neighborhoods=ctx.clues.map(q=>ctx.adj[q.cell].filter(c=>ctx.facts[c]===-1));
      let generationLimited=false;
      const add=cells=>{cells=cells.slice().sort((a,b)=>a-b);if(!cells.length||cells.length>maxSize)return;const key=cells.join(',');if(candidates.has(key))return;if(candidates.size>=limit){generationLimited=true;return;}candidates.set(key,cells);};
      neighborhoods.forEach(cells=>{original.add(cells.slice().sort((a,b)=>a-b).join(','));for(let mask=1;mask<1<<cells.length;mask++)add(cells.filter((_,i)=>mask&1<<i));});
      if(options.crossClues!==false)for(let a=0;a<neighborhoods.length;a++)for(let b=a+1;b<neighborhoods.length;b++){
        if(!neighborhoods[a].some(c=>neighborhoods[b].includes(c)))continue;
        const cells=[...new Set([...neighborhoods[a],...neighborhoods[b]])].sort((a,b)=>a-b);
        function combinations(at,selected){if(candidates.size>=limit){generationLimited=true;return;}if(selected.length)add(selected);if(selected.length>=Math.min(4,maxSize))return;for(let i=at;i<cells.length;i++)combinations(i+1,[...selected,cells[i]]);}
        combinations(0,[]);
      }
      const models=[base],properties=[];let checked=0,rejected=0,limited=false;
      const ordered=[...candidates.values()].sort((a,b)=>a.length-b.length||a.join(',').localeCompare(b.join(',')));
      for(const cells of ordered){
        if(Date.now()-start>timeLimit){limited=true;break;}
        const value=cells.reduce((n,c)=>n+base[c],0);
        if(models.some(m=>cells.reduce((n,c)=>n+m[c],0)!==value)){rejected++;continue;}
        let counter=value>0?ctx.model(cells,0,value-1):null;
        if(!counter&&value<cells.length)counter=ctx.model(cells,value+1,cells.length);
        checked++;
        if(counter){models.push(counter);rejected++;continue;}
        properties.push({cells,value,original:original.has(cells.join(',')),checked:true,kind:value===0||value===cells.length?'fixed':'mixed'});
      }
      const singles=new Set(properties.filter(p=>p.cells.length===1).map(p=>p.cells[0]));
      properties.forEach(p=>{p.fromSingles=p.cells.every(c=>singles.has(c));});
      properties.sort((a,b)=>(a.kind==='mixed'?0:1)-(b.kind==='mixed'?0:1)||Number(a.original)-Number(b.original)||Number(a.fromSingles)-Number(b.fromSingles)||a.cells.length-b.cells.length);
      return {ok:true,properties,scope:{maxSize,crossClueMaxSize:Math.min(4,maxSize),candidates:candidates.size,checked,rejected,limited:limited||generationLimited,
        description:'启用线索的未知邻格子集，以及有共有邻格的两条线索之间至多4格的集合'},stats:{...ctx.stats,ms:Date.now()-start}};
    }catch(e){return {ok:false,error:e.message};}
  }
  return {search,query,verify};
});
