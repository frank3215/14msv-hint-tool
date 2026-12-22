/* Costs are unions of substantive arguments, independent of cards and IDs. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./proof_composition.js'),require('./outside_rules.js'));
  else root.HintProofCost=factory(root.HintProofComposition,root.HintOutside);
})(typeof self!=='undefined'?self:this,function(Composition,Outside){
  'use strict';
  const union=(...sets)=>new Set(sets.flatMap(s=>[...(s||[])]));
  const sorted=s=>[...s].sort();
  const stable=x=>JSON.stringify(normalize(x));
  function normalize(x){
    if(Array.isArray(x))return x.map(normalize);
    if(!x||typeof x!=='object')return x;
    return Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalize(x[k])]));
  }
  const empty=()=>({arguments:new Set(),assumptions:new Set()});
  const merge=xs=>({arguments:union(...xs.map(x=>x?.arguments)),assumptions:union(...xs.map(x=>x?.assumptions))});
  const factKey=b=>stable({cells:b.cells,side:b.side,value:b.value});
  const refKey=(r,scope)=>stable([r.kind||'prop',r.scope??scope,r.id]);
  const content=f=>f.kind==='prop'?f.content.body:f.content||f.bound||f;
  function create(ctx,snapshot){
    const st=Array.from(snapshot.st||snapshot),ledger={ctx,st,scope:snapshot.scope||'root',facts:new Map(),cells:new Map(),literals:new Map(),used:new Set()};
    for(const f of snapshot.facts||[])ledger.facts.set(refKey(f,ledger.scope),{bound:content(f),prop:f.kind==='prop'?f.content:null,...empty()});
    return assume(ledger,snapshot.assumptions||[],ledger.scope);
  }
  function copy(l){return {...l,st:l.st.slice(),facts:new Map(l.facts),cells:new Map(l.cells),literals:new Map(l.literals||[]),used:new Set(l.used)};}
  function assume(base,assumptions,scope=base.scope){
    const l=copy(base);l.scope=scope;let id=1,propId=1;
    for(const a of assumptions){
      if(a.kind==='prop'){
        const p={arguments:new Set(),assumptions:new Set([stable({prop:a.prop})])};
        l.facts.set(refKey({kind:'prop',scope,id:propId++},scope),{prop:a.prop,bound:a.prop.body,...p});continue;
      }
      const b=a.bound||a.content||(a.kind==='count'||a.kind==='bound'?{cells:a.cells,side:a.side||'exact',value:a.value}:null);
      const literal=b?{bound:b}:{cell:a.cell,val:a.val},p={arguments:new Set(),assumptions:new Set([stable(literal)])};
      if(b)l.facts.set(refKey({kind:'bound',scope,id:a.id??id++},scope),{bound:b,...p});
      else {
        l.literals.set(stable([scope,a.cell,a.val]),p);
        // Forking cannot replace the proof of an already established literal.
        if(l.st[a.cell]===-1){l.cells.set(a.cell,p);l.st[a.cell]=a.val;}
      }
    }
    return l;
  }
  function known(l,cells){return cells.filter(c=>l.st[c]!==-1).map(c=>({cell:c,val:l.st[c]}));}
  function resolve(l,r){
    if(!r)return null;
    if(r.kind==='linear')return l.facts.get(refKey({...r,kind:'linear-bound'},l.scope))||null;
    if(r.kind==='bound'||r.kind==='prop'||r.kind===undefined&&r.id!==undefined)return l.facts.get(refKey(r,l.scope))||null;
    let cells,value,side;
    if(r.kind==='clue'){
      cells=l.ctx.adj?.[r.cell]||[];value=l.ctx.clues?.find(q=>q.cell===r.cell)?.value??r.value;side=r.side||'exact';
    }else if(r.kind==='triple'){cells=r.cells;value=2;side='max';}
    else if(r.kind==='capacity'){cells=r.cells;value=cells.length;side='max';}
    else if(r.kind==='total'){
      if(!Number.isInteger(l.ctx.total))return null;
      cells=l.st.map((_,c)=>c);value=l.ctx.total;side='exact';
    }
    else return null;
    const deps=merge(known(l,cells).map(x=>l.cells.get(x.cell))),remaining=cells.filter(c=>l.st[c]===-1);
    value-=cells.filter(c=>l.st[c]===1).length;
    if(side==='max')value=Math.min(value,remaining.length);
    if(side==='min')value=Math.max(value,0);
    return {bound:{cells:remaining.slice().sort((a,b)=>a-b),side,value},...deps};
  }
  function refs(rule){return [...[].concat(rule.from||[]),...(rule.replacements||[]).flatMap(x=>x.comparison?
    [...[].concat(x.comparison.lower||[]),...[].concat(x.comparison.upper||[])]:[])];}
  function atom(l,operation,inputs,outputs,deps){
    const key=stable({operation,inputs,outputs,assumptions:sorted(deps.assumptions)});
    const p={arguments:union(deps.arguments,[key]),assumptions:deps.assumptions};l.used.add(key);return p;
  }
  function advance(base,step,effect={}){
    const l=copy(base),r=step.kind==='operator'?{...(step.args||{}),type:effect.variant||step.op.replace(/^count\./,'').replace(/^bool\./,''),from:step.premises}:
      typeof step.rule==='string'?{...step,type:step.rule}:step.rule||{},references=effect.refs||refs(r);
    const parents=[...references,...(r.type==='total-unit'?[{kind:'total'}]:[])].map(ref=>resolve(l,ref)).filter(Boolean);
    const reads=(effect.provider==='legacy-rules'?[]:effect.reads||[]).filter(x=>x.val!==-1);
    const support=union(reads.map(x=>x.cell),parents.flatMap(x=>x.bound.cells||[]),
      r.type==='clue-unit'?l.ctx.adj?.[r.clue?.cell??r.cell]:r.type==='triple-unit'?r.cells:
      r.type==='triple-batch'?r.links.flatMap(x=>x.cells):r.type==='total-unit'?l.st.map((_,c)=>c):[]);
    const literals=known(l,[...support]).sort((a,b)=>a.cell-b.cell);
    const deps=merge([...parents,...literals.map(x=>l.cells.get(x.cell))]);
    const b=step.kind==='operator'?step.claims?.find(c=>c.prop.theory==='count')?.prop.body:
      step.bound||(step.kind==='bound'?{cells:step.cells,side:step.side,value:step.value}:null);
    const assignments=effect.assignments||(step.kind==='operator'?Composition.claimAssignments(step.claims||[]):step.conclusions||[]);
    const operation=Object.fromEntries(Object.entries(r).filter(([k])=>!['from','partial','cases','premises','trace','steps',
      'layouts','excluded','search','replacements'].includes(k)));
    if(r.replacements)operation.replacements=r.replacements.map(x=>({index:x.index,low:x.low,high:x.high}));
    const facts=parents.map(x=>x.prop&&!['count','bool'].includes(x.prop.theory)?x.prop:x.bound);
    // Sum inputs and partition caps commute; the partition whole keeps its role.
    if(r.type==='sum')facts.sort((a,b)=>factKey(a).localeCompare(factKey(b)));
    if(r.type==='partition-tight')facts.splice(1,facts.length-1,...facts.slice(1).sort((a,b)=>factKey(a).localeCompare(factKey(b))));
    const inputs={facts,known:literals};
    let outputs=b?{bound:b}:step.kind==='operator'&&step.claims.some(c=>!['bool','count'].includes(c.prop.theory))?
      {props:step.claims.map(c=>c.prop)}:{cells:assignments.slice().sort((a,b)=>a.cell-b.cell)};
    if(r.type==='partition-tight')outputs={bounds:parents.slice(1).map(x=>({...x.bound,side:'exact'})).sort((a,b)=>factKey(a).localeCompare(factKey(b)))};
    let p=['source','reduce-known'].includes(r.type)?deps:atom(l,operation,inputs,outputs,deps);
    // Filled bounds and a separate count-fill denote the same final inference.
    if(b&&assignments.length){
      p=atom(l,{type:'count-fill'},{facts:[b],known:known(l,b.cells||b.terms?.map(([c])=>c)||[])},
        {cells:assignments.slice().sort((a,b)=>a.cell-b.cell)},p);
    }
    if(b&&step.kind!=='operator')l.facts.set(refKey({kind:'bound',id:step.id},l.scope),{bound:b,...p});
    const definitions=effect.facts||(step.kind==='operator'?step.claims.map(c=>({kind:'prop',id:c.id,content:c.prop})):[]);
    for(const f of definitions)if(f.kind!=='bound')l.facts.set(refKey(f,l.scope),{bound:content(f),prop:f.kind==='prop'?f.content:null,...p});
    for(const a of assignments){l.cells.set(a.cell,p);l.st[a.cell]=a.val;}
    return l;
  }
  function terminal(l,conflict){
    if(conflict.type==='count-capacity-conflict'&&Array.isArray(conflict.caps)){
      for(const step of conflict.caps)l=advance(l,step);
      conflict={type:'bound-pair-conflict',lower:{kind:'clue',cell:conflict.clue.cell},upper:conflict.from};
    }
    if(conflict.kind==='bound')conflict={type:'bound-conflict',from:conflict};
    else if(conflict.kind==='triple')conflict={type:'triple-conflict',cells:conflict.cells};
    else if(conflict.kind==='clue')conflict={type:'clue-conflict',clue:{cell:conflict.cell}};
    else if(conflict.type==='bound-conflict'&&!conflict.from&&conflict.ref)conflict={...conflict,from:conflict.ref};
    const references=[...['from','against','lower','upper'].flatMap(k=>conflict[k]?[conflict[k]]:[]),
      ...(conflict.type==='total-conflict'?[{kind:'total'}]:[])],parents=references.map(r=>resolve(l,r)).filter(Boolean);
    const cells=conflict.type==='outside-conflict'?(Outside.cut(l.ctx,l.st,conflict.kind,conflict.region)?.reads||[]).map(x=>x.cell):conflict.type==='clue-conflict'?l.ctx.adj?.[conflict.clue?.cell]||[]:
      conflict.type==='total-conflict'?l.st.map((_,c)=>c):
      conflict.type==='assume-conflict'?[conflict.cell]:[...union(conflict.cells,parents.flatMap(x=>x.bound.cells||[]))];
    const literals=known(l,cells).sort((a,b)=>a.cell-b.cell),deps=merge([...parents,...literals.map(x=>l.cells.get(x.cell)),
      ...(conflict.type==='assume-conflict'?[l.literals.get(stable([conflict.scope??l.scope,conflict.cell,conflict.val]))]:[])]);
    const operation={type:conflict.type,...(conflict.type==='outside-conflict'?{kind:conflict.kind,region:conflict.region}:{}),...(conflict.clue?{clue:conflict.clue}:{}),...(conflict.type==='assume-conflict'?{cell:conflict.cell,val:conflict.val}: {})};
    return atom(l,operation,{facts:parents.map(x=>x.prop&&!['count','bool'].includes(x.prop.theory)?x.prop:x.bound),known:literals},{conflict:true},deps);
  }
  function advanceTrace(l,entry){
      if(entry.step.rule?.type==='triple-local-relay')return advanceLocalRelay(l,entry.step);
      if(entry.step.rule?.type==='triple-forward-exclusion')return advanceForward(l,entry.step);
      if(entry.step.rule?.type==='triple-deficit-cover')return advanceDeficit(l,entry.step);
      const packed=packedChildren(entry.step,l),branches=entry.children?.length?entry.children:packed;
      if(branches?.length){
        const children=branches.map(c=>walkTrace(c.trace,l)),p=merge(children);
        const inherited=union(...[...l.cells.values(),...l.facts.values()].map(x=>x.assumptions));
        p.assumptions=new Set([...p.assumptions].filter(a=>inherited.has(a)));
        l=copy(l);l.used=union(l.used,...children.map(x=>x.arguments));
        const out=entry.step.kind==='operator'?Composition.claimAssignments(entry.step.claims):
          entry.step.kind==='lemma'?[{cell:entry.step.cell,val:entry.step.val}]:entry.step.conclusions||[];
        if(entry.step.kind==='bound')l.facts.set(refKey({kind:'bound',id:entry.step.id},l.scope),{bound:entry.step.bound,...p});
        const definitions=entry.facts||(entry.step.kind==='operator'?entry.step.claims.map(c=>({kind:'prop',id:c.id,content:c.prop})):[]);
        for(const f of definitions)if(f.kind==='prop')l.facts.set(refKey(f,l.scope),{bound:f.content.body,prop:f.content,...p});
        for(const a of out){l.st[a.cell]=a.val;l.cells.set(a.cell,p);}
      }else l=advance(l,entry.step,{refs:entry.refs,reads:entry.reads,facts:entry.facts,provider:entry.provider,
        assignments:entry.step.kind==='operator'?Composition.claimAssignments(entry.step.claims):entry.step.conclusions});
    return l;
  }
  // The old compound certificate contains count work and per-cell routes.
  // Charge its actual arguments instead of treating the whole cover as one.
  function advanceLocalRelay(base,step){
    const unit=t=>({kind:'derive',rule:t.ref.kind==='triple'?{type:'triple-unit',cells:t.ref.cells}:
      {type:'clue-unit',clue:t.ref},conclusions:t.cells.map(cell=>({cell,val:t.val}))});
    function cover(l,node){
      for(const s of [...node.caps,node.group])l=advance(l,s);
      const group=l.facts.get(refKey({kind:'bound',id:node.group.id},l.scope)),routes=node.routes.map(route=>{
        let branch=assume(l,[{kind:'cell',cell:route.start,val:1}]);
        for(const t of route.trace||route.units||[])branch=advance(branch,unit(t));
        if(route.cover)return cover(branch,route.cover);
        return branch.cells.get(step.rule.target)||empty();
      });
      const p=merge([group,...routes]),inherited=union(...[...l.cells.values(),...l.facts.values()].map(x=>x.assumptions));
      p.assumptions=new Set([...p.assumptions].filter(a=>inherited.has(a)));
      return p;
    }
    const p=cover(base,step.rule.cover),l=copy(base);
    l.used=union(l.used,p.arguments);
    for(const a of step.conclusions||[]){l.st[a.cell]=a.val;l.cells.set(a.cell,p);}
    return l;
  }
  function advanceForward(base,step){
    const r=step.rule,group=resolve(base,r.from),routes=r.routes.map(route=>{
      let l=assume(base,[{kind:'cell',cell:route.start,val:1}]);
      for(const t of route.trace){const rule=t.ref.kind==='triple'?{type:'triple-unit',cells:t.ref.cells}:
        t.ref.kind==='bound'?{type:'count-fill',from:t.ref}:{type:'clue-unit',clue:t.ref};
        l=advance(l,{kind:'derive',rule,conclusions:t.cells.map(cell=>({cell,val:t.val}))});}
      return l.cells.get(r.target)||empty();
    }),deps=merge([group,...routes]),inherited=union(...[...base.cells.values(),...base.facts.values()].map(x=>x.assumptions));
    deps.assumptions=new Set([...deps.assumptions].filter(a=>inherited.has(a)));
    const l=copy(base),p=atom(l,{type:'cover'},{facts:[group?.bound],conditions:r.routes.map(route=>route.start)},
      {cells:step.conclusions},deps);
    l.used=union(l.used,p.arguments);for(const a of step.conclusions){l.st[a.cell]=a.val;l.cells.set(a.cell,p);}return l;
  }
  function advanceDeficit(base,step){
    const r=step.rule,source=resolve(base,r.from),parts=r.parts.map(ref=>resolve(base,ref)),l=copy(base),
      exact=parts.map(p=>({...p.bound,side:'exact'})),
      split=atom(l,{type:'deficit-saturation'},{facts:[source.bound,...parts.map(p=>p.bound)]},
        {saturated:exact,outside:r.routes.map(route=>route.start)},merge([source,...parts]));
    const unit=t=>({kind:'derive',rule:t.ref.kind==='triple'?{type:'triple-unit',cells:t.ref.cells}:
      t.ref.kind==='bound'?{type:'count-fill',from:t.ref}:{type:'clue-unit',clue:t.ref},
      conclusions:t.cells.map(cell=>({cell,val:t.val}))});
    let saturated=assume(base,exact.map(bound=>({kind:'count',...bound})),base.scope+'/saturation');
    for(const t of r.saturation)saturated=advance(saturated,unit(t));
    const routes=r.routes.map(route=>{
      let branch=assume(base,[{kind:'cell',cell:route.start,val:1}]);
      for(const t of route.trace)branch=advance(branch,unit(t));
      return branch.cells.get(r.target)||empty();
    }),deps=merge([split,saturated.cells.get(r.target),...routes]),
      inherited=union(...[...base.cells.values(),...base.facts.values()].map(x=>x.assumptions));
    deps.assumptions=new Set([...deps.assumptions].filter(a=>inherited.has(a)));
    const p=atom(l,{type:'deficit-cover'},{facts:[source.bound,...parts.map(p=>p.bound)]},
      {cells:step.conclusions},deps);
    l.used=union(l.used,p.arguments);for(const a of step.conclusions){l.st[a.cell]=a.val;l.cells.set(a.cell,p);}return l;
  }
  function walkTrace(trace,base){
    let l=assume(base,trace.assumptions||[],trace.scope);
    for(const entry of trace.steps||[])l=advanceTrace(l,entry);
    if(trace.finish?.type==='cases-refuted')return merge((trace.children||[]).map(c=>walkTrace(c.trace,l)));
    if(trace.finish?.conflict)return terminal(l,trace.finish.conflict);
    const target=trace.target||l.ctx.target;
    if(target?.prop){
      const f=[...l.facts.values()].find(f=>stable(f.prop)===stable(target.prop));if(f)return f;
      if(target.prop.theory==='bool')return l.cells.get(target.prop.body.cell)||empty();
      if(target.prop.theory==='count')return walkTargetBound(l,target.prop.body);
      return empty();
    }
    if(target?.bound){
      return walkTargetBound(l,target.bound);
    }
    if(target&&l.st[target.cell]===target.value)return l.cells.get(target.cell)||empty();
    const changed=l.st.map((v,cell)=>v!==trace.before?.[cell]?l.cells.get(cell):null).filter(Boolean);
    return merge(changed);
  }
  function walkTargetBound(l,b){
    const f=[...l.facts.values()].filter(f=>f.bound.cells).find(f=>factKey(f.bound)===factKey(b));
    if(f)return f;return merge(b.cells.map(c=>l.cells.get(c)));
  }
  function packedChildren(step,l){
    const r=step.rule||{};
    const unit=x=>({step:{kind:'derive',rule:x.ref.kind==='triple'?{type:'triple-unit',cells:x.ref.cells}:
      x.ref.kind==='layout-pack'?{type:'layout-pack',from:[{kind:'clue',cell:x.ref.cell},...x.ref.lines.map(cells=>({kind:'triple',cells}))]}:
      x.ref.kind==='bound'?{type:'count-fill',from:x.ref}:{type:'clue-unit',clue:x.ref},
      conclusions:x.cells.map(cell=>({cell,val:x.val}))}});
    const conflict=cf=>cf&&(cf.kind==='triple'?{type:'triple-conflict',cells:cf.cells}:
      cf.kind==='bound'?{type:'bound-conflict',from:cf}:{type:'clue-conflict',clue:{cell:cf.cell??cf.clue?.cell}});
    if(r.type==='triple-pivot-cases')return r.cases.map(item=>({trace:{scope:l.scope+'/pivot',before:l.st,
      assumptions:[{kind:'cell',cell:r.pivot,val:item.value}],steps:[...item.steps.map(step=>({step})),...(item.finish||[]).map(unit)],finish:{type:'goal'}}}));
    if(r.type==='clue-exclusive-counts'){
      const a=resolve(l,{kind:'clue',cell:r.clues[0]}),b=resolve(l,{kind:'clue',cell:r.clues[1]}),cells=a.bound.cells.filter(c=>!b.bound.cells.includes(c));
      return r.cases.map(item=>({trace:{scope:l.scope+'/exclusive',before:l.st,
        assumptions:[{kind:'count',cells,value:item.count}],steps:[...(item.premises||[]).map(step=>({step})),...(item.trace||[]).map(unit)],
        finish:{type:item.conflict?'conflict':'goal',conflict:conflict(item.conflict)}}}));
    }
    if(r.type!=='clue-layout-cases')return null;
    return [...(r.excluded||[]),...(r.layouts||[])].map(item=>{
      const assumptions=r.cells.map(cell=>({kind:'cell',cell,val:Number(item.mines.includes(cell))}));
      const steps=(item.trace||[]).map(unit),cf=conflict(item.conflict);
      return {trace:{scope:l.scope+'/layout',before:l.st,assumptions,steps,finish:{type:cf?'conflict':'goal',conflict:cf}}};
    });
  }
  function fromTrace(ctx,trace,base){
    const l=base||create(ctx,{st:trace.before,scope:trace.scope}),p=walkTrace(trace,l);
    return {...p,effort:p.arguments.size};
  }
  // Unverified candidate ranking uses the same content model. Acceptance still
  // requires certificate replay; no cost metadata is trusted as a certificate.
  function fromNode(ctx,st,node){
    function trace(nd,before,scope='root',assumptions=[]){
      const local=nd.assumptions||assumptions.length&&assumptions||
        (nd.assume?[{kind:'cell',...nd.assume}]:[]),l=assume(create(ctx,{st:before,scope}),local,scope),entries=[];
      const flatten=steps=>steps.flatMap(s=>s.op==='sequence'?flatten(s.children||[]):[s]);
      for(const step of flatten(nd.steps||[])){
        const r=step.rule||{},children=[];
        if(step.kind==='operator')for(const c of step.children||[])children.push({trace:trace(c,l.st,c.scope)});
        if(step.kind==='lemma')children.push({trace:trace(step.proof||step.subproof,l.st,scope+'/lemma', [{kind:'cell',cell:step.cell,val:1-step.val}])});
        if(r.type==='count-refutation')children.push({trace:trace(r.proof,l.st,r.proof.scope)});
        if(r.type==='cases')for(const c of r.cases)children.push({trace:trace(c.node,l.st,c.node.scope)});
        if(['cell-count-cases','group-count-cases','clue-overlap-cases'].includes(r.type))for(const c of r.cases)
          children.push({trace:trace(c,l.st,scope+'/case',[{kind:'count',cells:r.shared,value:c.count}])});
        entries.push({step,children});
        for(const a of step.kind==='operator'?Composition.claimAssignments(step.claims):step.conclusions||[]){l.st[a.cell]=a.val;}
      }
      return {scope,before,assumptions:local,steps:entries,finish:nd.finish||{type:nd.conflict?'conflict':'goal',conflict:nd.conflict},
        children:nd.finish?.cases?.map(c=>({trace:trace(c.node,l.st,c.node.scope)}))};
    }
    return fromTrace(ctx,trace(node,Array.from(st),node.scope));
  }
  function key(l){return stable({used:sorted(l.used),facts:[...l.facts.values()].map(f=>[f.prop||f.bound,sorted(f.arguments),sorted(f.assumptions)])
    .sort((a,b)=>stable(a).localeCompare(stable(b))),cells:[...l.cells].map(([c,p])=>[c,sorted(p.arguments),sorted(p.assumptions)]).sort((a,b)=>a[0]-b[0])});}
  function* combinations(groups,previous=[]){
    const seen=new Set();
    const counts=Array.isArray(previous)?previous:[],hasNew=groups.map((g,i)=>g.length>(counts[i]||0));
    function* visit(index,arguments_,assumptions,choices,changed){
      if(index===groups.length){
        if(!changed)return;
        const k=stable([sorted(arguments_),sorted(assumptions),choices.map(c=>[c.status,c.stateKey])]);
        if(!seen.has(k)){seen.add(k);yield {arguments:arguments_,assumptions,choices};}return;
      }
      const start=!changed&&!hasNew.slice(index+1).some(Boolean)?counts[index]||0:0;
      for(let i=start;i<groups[index].length;i++){
        const c=groups[index][i];yield null;
        yield* visit(index+1,union(arguments_,c.arguments),union(assumptions,c.assumptions),[...choices,c],changed||i>=(counts[index]||0));
      }
    }
    yield* visit(0,new Set(),new Set(),[],false);
  }
  return {create,copy,assume,advance,advanceTrace,terminal,fromTrace,fromNode,key,union,combinations};
});
