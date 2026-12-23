/* A single remaining run can reach only so many disjoint groups. Transfer
 * the number of OCCUPIED groups, not just the total number of mines. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./engine'),require('./proof_core'));
  else root.HintWallGroupCover=factory(root.HintEngine,root.HintProofCore);
})(typeof self!=='undefined'?self:this,function(E,C){
  'use strict';
  const {UNK,MINE,SAFE}=C,type='wall-group-cover', at=(st,c)=>c<0?SAFE:st[c];
  function arcs(r,allow){
    const cut=r.findIndex(c=>!allow(c));if(cut<0)return [r.slice()];
    const out=[];let a=[];for(let j=1;j<=8;j++){const c=r[(cut+j)&7];if(allow(c))a.push(c);else if(a.length){out.push(a);a=[];}}if(a.length)out.push(a);return out;
  }
  function* partitions(cells,i=0,gs=[]){
    if(i===cells.length){if(gs.length>=2)yield gs.map(g=>g.slice());return;}
    for(let j=0;j<gs.length;j++){gs[j].push(cells[i]);yield*partitions(cells,i+1,gs);gs[j].pop();}
    gs.push([cells[i]]);yield*partitions(cells,i+1,gs);gs.pop();
  }
  const near=(n,a,b,d)=>Math.max(Math.abs(a%n-b%n),Math.abs((a/n|0)-(b/n|0)))<=d;
  function pair(ctx,st,a,b,target){
    if(!ctx.wall||!C.validTarget(target,ctx.N*ctx.N)||st[target.cell]!==UNK||a.cell===b.cell)return null;
    const src=C.wallLocal(ctx.N,st,a),dst=C.wallLocal(ctx.N,st,b),k=dst.ring.indexOf(target.cell),j=src.ring.indexOf(target.cell);
    if(k<0||!src.masks.length||!dst.masks.some(m=>(m>>k&1)!==target.value)||
       (j>=0&&src.masks.every(m=>(m>>j&1)===target.value)))return null;
    const shared=src.ring.filter(c=>c!==target.cell&&st[c]===UNK&&dst.ring.includes(c)).sort((x,y)=>x-y);
    if(shared.length<2)return null;
    const run=C.remainingWallRun(src,st,true);if(!run)return null;
    const joint=C.wallPair(st,src,dst);if(!joint?.agreement.length||!joint.layouts[1].masks.every(m=>(m>>k&1)===target.value))return null;
    const opposite=st.slice();opposite[target.cell]=1-target.value;
    const longest=Math.max(...String(b.value).split('').map(Number)),total=E.wallCount(b.value),endBlocks=[];
    for(const strip of arcs(dst.ring,c=>at(opposite,c)===MINE)){
      if(strip.length>longest)return null;
      if(strip.length!==longest||longest===8)continue;
      const start=dst.ring.indexOf(strip[0]),end=dst.ring.indexOf(strip.at(-1));
      const edges=[dst.ring[(start+7)%8],dst.ring[(end+1)%8]].filter(c=>c>=0&&opposite[c]===UNK);
      if(edges.length)endBlocks.push({strip,edges});
    }
    for(const g of endBlocks)for(const c of g.edges)opposite[c]=SAFE;
    return {st,src,dst,target,shared,run,total,longest,endBlocks,opposite};
  }
  function cover(data,groups){
    // Canonical disjoint partition of the actual physical interface. A
    // certificate cannot substitute a convenient nonshared or missing cell.
    const {shared,run,dst,opposite,longest,total}=data;
    if(!Array.isArray(groups)||groups.length<2||groups.length>shared.length||
      groups.some((g,i)=>!Array.isArray(g)||!g.length||(i>0&&g[0]<=groups[i-1][0])||
        g.some((c,j)=>!shared.includes(c)||(j>0&&c<=g[j-1]))))return null;
    const all=groups.flat().sort((a,b)=>a-b);if(all.length!==shared.length||!all.every((c,i)=>c===shared[i]))return null;
    const hits=w=>groups.filter(g=>g.some(c=>w.includes(c))).length;
    // Geometric proof on the source: even allowing every start in every
    // available arc (ignoring any extra flags required inside the run) gives
    // this upper bound. No use of the receiver's enumeration.
    function slices(n){const out=[];for(const a of run.arcs){if(a.length<n)continue;
      const full=a.length===8,nn=full?8:a.length-n+1;for(let j=0;j<nn;j++)out.push(Array.from({length:n},(_,i)=>a[(j+i)%a.length]));}
      return out;}
    const windows=slices(run.length);if(!windows.length)return null;
    const limit=Math.max(...windows.map(hits));if(limit<=0||limit>=groups.length)return null;
    let stretch=null;for(let n=run.length+1;n<=8;n++){if(slices(n).some(a=>hits(a)>limit)){stretch=n;break;}}
    const bucket=(g,board=opposite)=>{
      const aa=arcs(dst.ring,c=>at(board,c)!==SAFE&&g.includes(c));
      return {arcs:aa,capacity:aa.reduce((s,a)=>s+a.length-Math.floor(a.length/(longest+1)),0)};
    };
    const outer=bucket(dst.ring.filter(c=>!all.includes(c))),bounds=groups.map(g=>bucket(g)),top=bounds.map(x=>x.capacity).sort((a,b)=>b-a).slice(0,limit);
    const capacity=outer.capacity+top.reduce((s,v)=>s+v,0);
    if(capacity>=total)return null;
    // Sometimes the same group limit settles a whole open strip directly.
    // A strip of (q+1)*L+q cells holding (q+1)*L mines has q gaps: each
    // intervening run must have length L. Do not anchor a strip on a full
    // circle: it has no first endpoint.
    const normal=groups.map(g=>bucket(g,data.st));
    const outside=bucket(dst.ring.filter(c=>!all.includes(c)),data.st);
    const groupCap=normal.map(b=>b.capacity).sort((a,b)=>b-a).slice(0,limit).reduce((s,n)=>s+n,0);
    const need=total-groupCap,strip=outside.arcs.find(a=>a.includes(data.target.cell)),n=strip?.length||0,idx=strip?.indexOf(data.target.cell);
    const packed=strip&&n<8&&need===outside.capacity&&(n<=longest||n%(longest+1)===longest)&&
      Number(n<=longest||idx%(longest+1)!==longest)===data.target.value ?
      {outside,normal,need,groupCap,strip}:null;
    return {...data,groups,limit,stretch,bounds,outer,top,capacity,packed,conclusions:[{cell:data.target.cell,val:data.target.value}]};
  }
  function inspect(ctx,st,r){
    if(r?.type!==type || !ctx.wall || !['source','receiver','groups','target','type'].every(k=>Object.hasOwn(r,k)))return null;
    const src=ctx.clues.find(c=>c.cell===r.source),dst=ctx.clues.find(c=>c.cell===r.receiver);
    if(!src||!dst)return null;const d=pair(ctx,st,src,dst,r.target);return d&&cover(d,r.groups);
  }
  function find(ctx,st,target){
    if(!ctx.wall||ctx.clues.length<2||!C.validTarget(target,ctx.N*ctx.N)||st[target.cell]!==UNK)return null;
    const clues=ctx.clues.slice().sort((a,b)=>a.cell-b.cell);let best=null,cost=Infinity;
    for(const b of clues)if(near(ctx.N,b.cell,target.cell,1))for(const a of clues)if(a.cell!==b.cell&&near(ctx.N,a.cell,b.cell,2)){
      const d=pair(ctx,st,a,b,target);if(!d)continue;
      for(const gs of partitions(d.shared)){
        const w=cover(d,gs);if(!w)continue;
        const rank=gs.length*12+w.limit*3+w.endBlocks.length+gs.filter(g=>g.length===1).length;
        if(rank>=cost)continue;cost=rank;
        best={kind:'derive',rule:{type,source:a.cell,receiver:b.cell,target:{cell:target.cell,value:target.value},groups:gs},conclusions:w.conclusions};
      }
    }return best;
  }
  function cards(proof,st,rule,first,opts,V){
    const d=inspect(proof,st,rule),{src,dst,groups,run,limit,stretch,target}=d;
    const labels=V.labeler(d.shared),mentioned=new Set(),colors=['blue','violet','orange','shared'];
    const nm=c=>{mentioned.add(c);return opts?(c===target.cell?'目标格 !':labels.of(c)):C.cellName(proof.N,c);};
    const site=c=>(c>=0&&st[c]===MINE?'旗 ':'')+nm(c),path=a=>a.map(site).join('–');
    const group=g=>'〔'+g.map(nm).join('、')+'〕',cl=(l,i)=>'线索'+V.caseBadge(i)+'「'+E.wallLabel(l.clue.value)+'」'+(opts?'':' '+C.cellName(proof.N,l.clue.cell));
    const render=(i,title,body)=>{
      if(!opts)return {outcome:title,text:body};
      const use=i?dst.clue.cell:src.clue.cell,current=st.slice();if(i)current[target.cell]=target.value;
      const region=new Map();groups.forEach((g,j)=>g.forEach(c=>region.set(c,colors[j%colors.length])));
      const fig=V.renderFigure(proof,current,{...opts,useCells:new Set([use]),clueBadges:new Map([[use,V.caseBadge(i)]]),
        regionColors:region,letters:new Map([...mentioned].filter(c=>c!==target.cell).map(c=>[c,labels.of(c)])),
        insetClueBadges:true,newCells:new Set(i?[target.cell]:[])});
      mentioned.clear();return V.conclusionCard(fig,first+i,title,body);
    };
    const groupsText=groups.map(group).join('、'),claim=groups.length===2&&limit===1?'两组不能同时有雷':'至多 '+limit+' 组能有雷';
    const head=cl(src,0)+(run.completed.length?'扣去两端已空的 '+run.completed.map(path).join('、')+' 后，只剩':'只有')+'一段长 '+run.length+' 的雷。';
    const walk='可用位置沿环是 '+run.arcs.map(a=>path(a)+(a.length===8?'（首尾相接）':'')).join('；')+'。';
    const why=stretch?'要碰到'+(groups.length===2?'两组':'至少 '+(limit+1)+' 组')+'，最短也要连续 '+stretch+' 格，超过段长 '+run.length+'。':
      '单个连续段不能跨空格，每条可用弧最多碰到 '+limit+' 组。';
    const one=render(0,claim,head+'把共有格分成 '+groupsText+'。'+walk+why);
    const describeGroups=bounds=>bounds.map((b,j)=>{const g=group(groups[j]);if(!b.capacity)return g+' 放不下雷';
      if(b.capacity===1&&b.arcs.length===1&&b.arcs[0].length===2&&d.longest===1)return g+' 两格相邻，不能同为单雷，至多 1 雷';
      const slots=b.arcs.flat().length;
      return g+' 有 '+slots+' 个可用位置'+(slots>b.capacity?'（沿环 '+b.arcs.map(path).join('、')+'，每连续 '+(d.longest+1)+' 格须留一空）':'')+'，至多 '+b.capacity+' 雷';}).join('；');
    const title=nm(target.cell)+' 必为'+C.valText(target.value);
    if(d.packed){
      const {outside,normal,need,groupCap,strip}=d.packed, max=d.longest;
      const pairs=groups.every((g,i)=>g.length<=2&&normal[i].capacity===1)&&max===1;
      const premise=pairs?'每组只含一格或两格相邻格，所以每组至多一颗单雷':describeGroups(normal);
      const rest=outside.arcs.length===1?'其余 '+path(strip)+' 至少要放 '+d.total+' − '+groupCap+' = '+need+' 雷。':
        '其余的弧 '+outside.arcs.map(path).join('、')+' 至少要放 '+need+' 雷。每条长 n 的弧至多放 n − ⌊n/'+(max+1)+'⌋ 雷，各弧上限合计也只有 '+outside.capacity+' 雷，因此每条弧都要放满。';
      const compact=strip.length<=max?'整条弧必须填满':max===1&&strip.length===3?'三格中要放两颗不相邻的雷，只能放在两端':
        '这条弧只剩 '+Math.floor(strip.length/(max+1))+' 个空位，每段最多 '+max+' 雷；从弧端起每 '+max+' 雷隔一空，才能放足';
      return [one,render(1,title,cl(dst,1)+'共需 '+d.total+' 雷。'+premise+'；据结论 '+first+'，共有格合计至多 '+groupCap+' 雷。'+rest+compact+'，因此'+title+'。')];
    }
    const assumed='若 '+nm(target.cell)+' 为'+C.valText(1-target.value)+'，';
    const flanks=d.endBlocks.map(b=>path(b.strip)+' 已占满最长的 '+d.longest+' 格，紧挨段端的 '+b.edges.map(nm).join('、')+' 要空').join('；');
    const rest=d.outer.arcs.length?'各组以外还能放雷的位置是 '+d.outer.arcs.map(path).join('、')+'，'+
      (d.outer.arcs.some(a=>a.length>d.longest)?'每连续 '+(d.longest+1)+' 格须留一空，':'')+'合计至多 '+d.outer.capacity+' 雷。':'各组以外不能放雷。';
    const count='据结论 '+first+'，至多 '+limit+' 组有雷；即使选容量最大的'+(limit===1?'一组':limit+' 组')+'，全环也至多 '+[d.outer.capacity,...d.top].join(' + ')+' = '+d.capacity+' 雷，不够所需的 '+d.total+' 雷。';
    return [one,render(1,title,cl(dst,1)+'共需 '+d.total+' 雷。'+assumed+(flanks?flanks+'。':'')+rest+describeGroups(d.bounds)+'。'+count)];
  }
  return {find,inspect,cards};
});
