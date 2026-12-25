/* One resumable proof search for direct, assumed and classified states. */
(function(root,factory){
  if(typeof module==='object'&&module.exports)module.exports=factory(require('./proof_state.js'),require('./proof_operators.js'),require('./count_bounds_core.js'),require('./proof_shortest.js'),require('./proof_cost.js'),require('./proof_composition.js'));
  else root.HintProofCases=factory(root.HintProofState,root.HintProofOperators,root.HintCountBoundsCore,root.HintProofShortest,root.HintProofCost,root.HintProofComposition);
})(typeof self!=='undefined'?self:this,function(State,Operators,Count,Shortest,Cost,Composition){
  'use strict';
  const UNK=-1, cloneJSON=x=>x===undefined?undefined:JSON.parse(JSON.stringify(x)), clone=cloneJSON;
  function createSession(options={}) {
    const records=[],tasks=[],reasons=new Set(),leases=new Set();let nextId=0;
    const session={deadline:options.deadline??Date.now()+(options.ms??1500),workLeft:options.work??200000,
      checksLeft:options.checks??12000,cancelled:false,records,tasks,reasons,countLemmas:[],countLemmaFailures:[],
      quantum:options.quantum??256,checkQuantum:options.checkQuantum??16,maxDispatchWork:0,
      maxDepth:options.maxDepth??2,maxStates:options.maxStates??2048,
      structureSlots:options.structureSlots??4,
      structureWork:options.structureWork??8192,totalWork:0,leaseAdmissions:0,maxActiveStructures:0,maxActiveByDepth:{},
      propagationWork:options.propagationWork??8192,
      upper:options.upper??Infinity,domain:{maxGroup:8,maxDepth:options.maxDepth??2,labels:'distinct argument unions',
        effortBound:Number.isFinite(options.upper)?options.upper:null},
      take(work=1,checks=0,slice=null){
        if(session.cancelled){reasons.add('cancelled');return false;}
        if(Date.now()>=session.deadline){reasons.add('deadline');return false;}
        if(session.workLeft<work||session.checksLeft<checks){reasons.add('total-budget');return false;}
        if(slice&&(slice.workLeft<work||slice.checksLeft<checks))return false;
        session.workLeft-=work;session.checksLeft-=checks;
        session.totalWork+=work;
        if(slice){slice.workLeft-=work;slice.checksLeft-=checks;}
        return true;
      },
      register(domain){const r={id:++nextId,domain,exhausted:false,stopReason:'running'};records.push(r);return r;},
      serviceLimit(s){return session.structureWork*(s.children.some(c=>c.handle.pendingProof)?2:1);},
      release(s){
        for(const child of [...leases])if(child.parentLease===s)session.release(child);
        leases.delete(s);s.slotted=false;s.serviceWork=0;
      },
      admit(s){
        if(s.parentLease&&!s.parentLease.slotted)return false;
        if(s.slotted)return true;
        const running=[...leases].filter(x=>x.depth===s.depth);
        if(running.length>=session.structureSlots){
          const park=running.filter(x=>x.serviceWork>=session.serviceLimit(x)).sort((a,b)=>a.lastService-b.lastService)[0];
          if(!park)return false;session.release(park);
        }
        s.slotted=true;s.serviceWork=0;leases.add(s);session.leaseAdmissions++;
        session.maxActiveStructures=Math.max(session.maxActiveStructures,leases.size);
        const count=[...leases].filter(x=>x.depth===s.depth).length;
        session.maxActiveByDepth[s.depth]=Math.max(session.maxActiveByDepth[s.depth]||0,count);return true;
      },
      stopped(){return session.cancelled||Date.now()>=session.deadline||session.workLeft<=0||session.checksLeft<=0;},
      stats(){const exhausted=records.every(r=>r.exhausted),within=exhausted&&[...reasons].every(r=>r==='effort-bound');
        return {algorithm:'uniform-cost',costModel:'distinct necessary arguments',scheduling:'bounded effort/progress/oldest lanes',optimal:false,
        complete:!Number.isFinite(session.upper)&&reasons.size===0&&exhausted,
        completeWithinEffortBound:Number.isFinite(session.upper)&&within,
        termination:[...reasons],records:clone(records),tasks:clone(tasks),domain:clone(session.domain),
        workLeft:session.workLeft,checksLeft:session.checksLeft,maxDispatchWork:session.maxDispatchWork,
        maxActiveStructures:session.maxActiveStructures,maxActiveByDepth:{...session.maxActiveByDepth},
        structureWork:session.structureWork,activeStructures:leases.size,leaseAdmissions:session.leaseAdmissions,
        countLemmas:clone(session.countLemmas),countLemmaFailures:clone(session.countLemmaFailures)};}
    };
    return session;
  }
  function sliceFor(session,slice){return slice||{workLeft:session.quantum,checksLeft:session.checkQuantum};}
  function clueSignature(step,spec){
    if(step?.bound!==undefined)return cloneJSON(step.bound);
    if(step?.kind==='operator'){
      const signature={kind:'operator'};
      if(step.op!==undefined)signature.op=step.op;
      if(step.args!==undefined)signature.args=cloneJSON(step.args);
      if(step.claims!==undefined)signature.claims=cloneJSON(step.claims);
      if(step.premises!==undefined)signature.premises=cloneJSON(step.premises);
      return signature;
    }
    if(step?.kind==='lemma')return {kind:'lemma',cell:step.cell,val:step.val};
    if(step?.kind==='derive'&&step.rule?.type==='cases')
      return {kind:'derive',ruleType:'cases',split:cloneJSON(step.rule.split)};
    const signature={};
    if(step?.kind!==undefined)signature.kind=step.kind;
    if(step?.op!==undefined)signature.op=step.op;
    if(step?.rule?.type!==undefined)signature.ruleType=step.rule.type;
    if(step?.args!==undefined)signature.args=cloneJSON(step.args);
    if(step?.claims!==undefined)signature.claims=cloneJSON(step.claims);
    if(step?.bound!==undefined)signature.bound=cloneJSON(step.bound);
    return signature;
  }
  function factContent(f){return f.kind==='prop'?f.content.body:f.content||f.bound||f.fact||f;}
  function visibleFacts(state){return State.snapshot(state).facts||[];}
  function factRef(f){return {kind:f.kind||'bound',scope:f.scope,id:f.id};}
  function childScope(scope,type,index){return scope+'/'+type+':'+index;}
  function relocateNodeScope(node,from,to){
    const out=clone(node),scope=s=>s===from?to:s?.startsWith(from+'/')?to+s.slice(from.length):s;
    const ref=r=>r?.id!==undefined&&r.scope!==undefined?{...r,scope:scope(r.scope)}:r;
    function walk(nd){
      nd.scope=scope(nd.scope);nd.imports=nd.imports.map(ref);
      nd.steps.forEach(walkStep);
      if(nd.finish.type==='cases-refuted')nd.finish.cases.forEach(c=>walk(c.node));
      if(nd.finish.type==='conflict')for(const k of ['from','against','lower','upper'])if(nd.finish.conflict[k])nd.finish.conflict[k]=ref(nd.finish.conflict[k]);
    }
    function walkStep(step){
        if(step.kind==='operator'){
          step.premises=step.premises.map(ref);
          for(const x of step.args?.replacements||[])if(x.comparison)for(const k of ['lower','upper'])x.comparison[k]=[].concat(x.comparison[k]).map(ref);
          for(const child of step.children||[])(step.op==='sequence'?walkStep:walk)(child);return;
        }
        if(step.kind==='lemma'){walk(step.proof);return;}
        const r=step.rule;if(!r)return;
        if(r.type==='count-refutation'){walk(r.proof);return;}
        if(r.from)r.from=Array.isArray(r.from)?r.from.map(ref):ref(r.from);
        if(r.replacements)for(const x of r.replacements)if(x.comparison)for(const k of ['lower','upper'])x.comparison[k]=[].concat(x.comparison[k]).map(ref);
        if(r.type==='cases')r.cases.forEach(c=>walk(c.node));
    }walk(out);return out;
  }
  function assumptionsFor(split,value){
    if(split.type==='cell')return [{kind:'cell',cell:split.cell,val:value}];
    if(split.type==='group')return [{kind:'count',cells:split.cells.slice(),value}];
    if(split.type==='layout')return split.cells.map(cell=>({kind:'cell',cell,val:value.includes(cell)?1:0}));
    return null;
  }
  function validateSplit(ctx,snapshot,split){
    const st=snapshot.st,n=ctx.n||ctx.N*ctx.N;
    if(!split||!st)return null;
    if(split.type==='cell')return Number.isInteger(split.cell)&&split.cell>=0&&split.cell<n&&st[split.cell]===UNK?[0,1]:null;
    if(!['group','layout'].includes(split.type)||!Array.isArray(split.cells)||!split.cells.length||
      split.cells.length>(split.type==='group'?4:8)||split.cells.some((c,i)=>!Number.isInteger(c)||c<0||c>=n||st[c]!==UNK||i&&c<=split.cells[i-1]))return null;
    let low=0,high=split.cells.length;
    for(const f of snapshot.facts||[]){const p=factContent(f);if(!Array.isArray(p.cells)||p.cells.length!==split.cells.length||p.cells.some((c,i)=>c!==split.cells[i]))continue;
      if(p.side!=='max')low=Math.max(low,p.value);if(p.side!=='min')high=Math.min(high,p.value);
    }
    if(high<low||high===low&&split.type==='group')return null;
    if(split.type==='group')return Array.from({length:high-low+1},(_,i)=>low+i);
    if(!Number.isInteger(split.count)||split.count<low||split.count>high||low!==high)return null;
    const out=[];for(let mask=0;mask<1<<split.cells.length;mask++){
      const cells=split.cells.filter((_,i)=>mask&1<<i);if(cells.length===split.count)out.push(cells);
    }return out.length>1?out:null;
  }
  function effort(node,ctx,st){return Cost.fromNode(ctx,st,node).effort;}
  function relatedCells(ctx,state,objective){
    const snapshot=State.snapshot(state),cells=new Set();
    if(Number.isInteger(objective.target?.cell))cells.add(objective.target.cell);
    for(const clue of ctx.clues||[])for(const c of ctx.adj[clue.cell])cells.add(c);
    for(const f of snapshot.facts||[])for(const c of factContent(f).cells||[])cells.add(c);
    const score=new Map();
    for(const f of snapshot.facts){
      const p=State.projectKnown(factContent(f),snapshot);
      if(!p||p.conflict||p.side!=='exact'||p.value<=0||p.value>=p.cells.length)continue;
      for(const c of p.cells)score.set(c,(score.get(c)||0)+1/p.cells.length);
    }
    return [...cells].filter(c=>snapshot.st[c]===UNK).sort((a,b)=>Number(b===objective.target?.cell)-Number(a===objective.target?.cell)||
      (score.get(b)||0)-(score.get(a)||0)||a-b);
  }
  function logicalKey(state){return State.key?State.key(state):JSON.stringify(State.snapshot(state));}
  function progressOf(state){
    const snap=State.snapshot(state),assigned=snap.st.reduce((n,v)=>n+Number(v!==UNK),0);
    const exact=snap.facts.filter(f=>factContent(f).side==='exact'&&
      ['partition-tight','tight'].includes(f.step?.rule?.type)).length;
    return assigned*64+exact;
  }
  function checkSegment(ctx,state,segment,session,slice,progress={state,index:0},services={}){
    let next=progress.state;
    for(;progress.index<(segment.steps||[]).length;progress.index++){
      const step=segment.steps[progress.index];
      const snap=State.snapshot(next),spec=Composition.describe(step,snap,ctx,services.registry||Composition.registry,split=>{
        const values=validateSplit(ctx,snap,split);return values&&{values,domain:values.map(v=>assumptionsFor(split,v).map(Composition.asProp))};
      });
      if(spec?.type==='sequence'){
        if((progress.sequenceDepth=(progress.sequenceDepth||0)+1)>128)return null;
        segment.steps.splice(progress.index,1,...spec.steps);progress.index--;continue;
      }
      if(spec&&['refute','cases'].includes(spec.type)){
        if(!progress.compound){
          if(!session.take(1,0,slice))return {paused:true};
          const snap=State.snapshot(next),checkedStep=clone(step),expected=childScope(snap.scope,spec.type==='cases'?'step':spec.scopeKind,0);
          const children=spec.children.map((child,i)=>relocateNodeScope(child,child.scope,
            spec.type==='cases'?childScope(expected,'case',i):spec.domain.length===1?expected:childScope(expected,'alternative',i)));
          if(checkedStep.kind==='operator')checkedStep.children=children;
          else if(checkedStep.kind==='lemma')checkedStep.proof=children[0];
          else if(checkedStep.rule.type==='cases')checkedStep.rule.cases=spec.values.map((value,i)=>({value,node:children[i]}));
          else checkedStep.rule.proof=children[0];
          const node={scope:snap.scope,imports:[],assumptions:[],steps:[checkedStep],finish:{type:'goal'}};
          const target=spec.claims?.length===1?{prop:spec.claims[0].prop}:null;
          progress.compound={node,target,handle:services.createReplayHandle?.(ctx,node,next,{type:'segment',target},[])};
        }
        let replay;
        if(progress.compound.handle){const result=progress.compound.handle.advance(slice,session);if(result.status==='paused')return {paused:true};replay=result.result;}
        else {if(!session.take(1,1,slice))return {paused:true};replay=services.replayNode(ctx,progress.compound.node,next,{type:'segment',target:progress.compound.target},[]);}
        progress.compound=null;if(replay?.status!=='proved'){
          const error=replay?.error||'replay-open';
          if(step?.bound!==undefined)session.countLemmaFailures.push({bound:clueSignature(step,spec),error});
          else session.countLemmaFailures.push({signature:clueSignature(step,spec),error});
          return null;
        }
        next=replay.state;progress.state=next;
        if(spec.type==='refute'&&spec.claims[0].prop.theory==='count')session.countLemmas.push({bound:clone(spec.claims[0].prop.body),scope:State.snapshot(next).scope,
          effort:Cost.fromTrace(ctx,replay.trace,progress.ledger).effort});
        if(progress.ledger)progress.ledger=Cost.advanceTrace(progress.ledger,replay.trace.steps[0]);continue;
      }
      if(!session.take(1,1,slice))return {paused:true};
      const checked=(services.inspectOperator||Operators.inspectOperator)(ctx,next,step);if(!checked)return null;
      try{next=State.commitChecked(next,checked);if(!next)return null;}catch(_){return null;}
      if(progress.ledger)progress.ledger=Cost.advance(progress.ledger,step,checked);
      progress.state=next;
    }
    return {state:next,ledger:progress.ledger};
  }
  // The public v1 adapter may propose old Count segments. They enter the same
  // frontier and are inspected step by step; they never own a branch state or
  // validator. The legacy mathematical call itself is explicitly atomic.
  function createLegacyCountHandle(ctx,state,target,session){
    const snap=State.snapshot(state),offset=snap.facts.filter(f=>f.kind==='bound'&&f.scope===snap.scope).length;
    const cells=relatedCells(ctx,state,{type:'goal',target}).slice(0,24),goals=[];
    if(snap.st[target.cell]===UNK)goals.push(target);
    for(const cell of cells)for(const value of [1,0])
      if(cell!==target.cell||value!==target.value)goals.push({cell,value});
    const record=session.register({type:'v1-count-candidates',legacy:true,atomicCheckPreemption:false});
    let cursor=0,closed=false;
    return {
      advance(slice){
        if(closed)return {status:'done'};
        while(cursor<goals.length){
          if(!session.take(1,0,slice))return {status:'paused'};
          const started=Date.now(),node=Count.prove(ctx,Int8Array.from(snap.st),goals[cursor++]);
          record.calls=(record.calls||0)+1;record.atomicMilliseconds=(record.atomicMilliseconds||0)+Date.now()-started;
          if(!node)continue;
          const steps=node.steps.map(s=>Operators.rebaseStep(s,{bound:offset}));
          if(steps.every(Boolean))return {status:'candidate',candidate:{steps,provider:'v1-count-compatibility'}};
        }
        closed=true;record.exhausted=true;record.stopReason='done';return {status:'done'};
      },
      close(reason='consumer-close'){if(!closed){closed=true;record.stopReason=reason;}}
    };
  }
  /* A task owns its frontier and open generators. A dispatch shares its slice
     with children; no branch receives a fresh recursive quantum. */
  function createSearchHandle(ctx,initial,objective,session,services={},options={}){
    const entrySnapshot=State.snapshot(initial),entryScope=entrySnapshot.scope||'root';
    const scope=options.scope||(entrySnapshot.version===2&&entrySnapshot.facts.length?
      childScope(entryScope,'continuation',session.records.length+1):entryScope),assumptions=options.assumptions||[],depth=options.depth||0;
    const record=session.register({type:'branch',scope,depth,assumptions:clone(assumptions)}),task={taskId:record.id,parentId:options.parentId??null,type:'branch',dispatches:0,work:0,checks:0,pauses:0};session.tasks.push(task);
    const imports=visibleFacts(initial).map(factRef),entry=initial;
    let start;
    try{start=State.forkState(initial,assumptions,{scope,imports});}catch(_){start=null;}
    const frontier=[],labels=new Map(),active=[],structures=[],ready=[];
    let expanded=0,turn=0,incumbent=null,closed=false,pendingSegment=null,pendingExpansion=null;
    const pendingOffers=[];
    let atomicAdvances=0,frontierTurns=0,nextOrder=0,expandedProgress=-1;
    let focusedStructure=null;
    const baseLedger=options.costLedger||Cost.create(ctx,entrySnapshot);
    const startLedger=Cost.assume(baseLedger,assumptions,scope);
    const push=(state,steps,ledger)=>{
      const cost=ledger.used.size;
      // Prefix U may contain work unused by the terminal dependency closure.
      // Only independently replayed terminals may be cut by the effort bound.
      const key=logicalKey(state),sig=Cost.key(ledger),ls=labels.get(key)||[];
      const same=ls.find(x=>x.sig===sig);if(same&&same.cost<=cost)return;
      if(same)ls.splice(ls.indexOf(same),1);
      ls.push({sig,cost});ls.sort((a,b)=>a.cost-b.cost||a.sig.localeCompare(b.sig));
      const progress=progressOf(state);
      labels.set(key,ls);frontier.push({state,steps,ledger,cost,key,sig,progress,order:nextOrder++});frontier.sort((a,b)=>a.cost-b.cost||a.steps.length-b.steps.length);
    };
    if(start){
      if(options.initialSteps?.length)pendingSegment={item:{state:start,steps:[],ledger:startLedger,cost:0},candidate:{steps:options.initialSteps}};
      else push(start,[],startLedger);
    }
    function nodeOf(item,finish){return {scope,imports:clone(imports),assumptions:clone(assumptions),steps:item.steps,finish,...(objective.type==='goal'?{direct:assumptions.length===0}:{} )};}
    function offer(node,status){
      if(!services.replayNode)throw new Error('统一搜索必须显式传入独立证书回放服务');
      pendingOffers.push({node,status,handle:null});
    }
    function advanceOffer(slice){
      const pending=pendingOffers[0];if(!pending)return false;
      let replay=pending.replay;
      if(!replay&&services.createReplayHandle){
        if(!pending.handle){
          if(!session.take(1,0,slice))return false;
          pending.handle=services.createReplayHandle(ctx,pending.node,entry,objective,assumptions);
        }
        const result=pending.handle.advance(slice,session);
        if(result.status==='paused')return false;
        replay=result.result;
      }else if(!replay){
        if(!session.take(1,1,slice))return false;
        session.synchronousReplay=true;
        replay=services.replayNode(ctx,pending.node,entry,objective,assumptions);
      }
      pending.replay=replay;
      if(!replay||replay.status!==pending.status){pendingOffers.shift();return;}
      if(options.legacyCountCandidates&&!pending.trimDone&&pending.node.steps.length){
        if(!session.take(1,1,slice))return false;
        const shortened={...pending.node,steps:pending.node.steps.slice(0,-1)};
        const checked=services.replayNode(ctx,shortened,entry,objective,assumptions);
        if(checked?.status===pending.status){pending.node=shortened;pending.replay=checked;return true;}
        pending.trimDone=true;
      }
      pendingOffers.shift();const {node,status}=pending;
      const arguments_=Cost.fromTrace(ctx,replay.trace,baseLedger);
      const candidate={node,status,state:replay.state,stateKey:logicalKey(replay.state),effort:arguments_.effort,
        arguments:arguments_.arguments,assumptions:arguments_.assumptions,trace:replay.trace};
      if(candidate.effort>session.upper){session.reasons.add('effort-bound');return true;}
      if(!incumbent||candidate.effort<incumbent.effort)incumbent=candidate;
      ready.push(candidate);
      return true;
    }
    function buildStructure(item,split){
      const domain=split.type==='count-bound'?[0]:validateSplit(ctx,State.snapshot(item.state),split);if(!domain)return;
      const key=JSON.stringify([item.key,item.sig,split]);if(structures.some(s=>s.key===key))return;
      structures.push({item,split,domain,next:0,children:[],cursor:0,offered:new Set(),order:nextOrder++,key,
        depth,parentLease:options.parentLease,slotted:false,serviceWork:0,lastService:session.totalWork,work:0,revision:0,combinedRevision:-1});
    }
    function discoverStructures(item){
      if(depth>=session.maxDepth){session.reasons.add('depth-limit');return;}
      if(!assumptions.length)discoverCountLemmas(item);
      for(const cell of relatedCells(ctx,item.state,objective))buildStructure(item,{type:'cell',cell});
      const snap=State.snapshot(item.state);
      for(const f of snap.facts){const p=factContent(f);if(p.cells?.length>=2&&p.cells.length<=4&&p.side!=='exact')buildStructure(item,{type:'group',cells:p.cells});}
    }
    function discoverCountLemmas(item){
      const snap=State.snapshot(item.state),bounds=snap.facts.filter(Composition.isCount).map(f=>State.projectKnown(factContent(f),snap)).filter(p=>p&&!p.conflict&&p.cells.length);
      for(const clue of ctx.clues||[]){const cells=ctx.adj[clue.cell].filter(c=>snap.st[c]===UNK),value=clue.value-ctx.adj[clue.cell].filter(c=>snap.st[c]===1).length;
        if(cells.length&&value>=0)bounds.push({cells,side:'exact',value});}
      for(const whole of bounds.filter(b=>b.side==='exact'&&b.cells.length<=8)){
        const caps=bounds.filter(b=>b.side!=='min'&&b.value<b.cells.length&&b.cells.every(c=>whole.cells.includes(c)));
        for(let i=0;i<caps.length;i++)for(const b of caps.slice(i+1)){
          const a=caps[i];if(a.cells.some(c=>b.cells.includes(c)))continue;
          const rest=whole.cells.filter(c=>!a.cells.includes(c)&&!b.cells.includes(c)),need=whole.value-a.value-b.value;
          if(rest.length<2||rest.length>4||need<=rest.length-2)continue;
          for(let x=0;x<rest.length;x++)for(const y of rest.slice(x+1)){
            const bound={cells:[rest[x],y].sort((u,v)=>u-v),side:'min',value:2};
            if(!Operators.boundHolds(item.state,bound))buildStructure(item,{type:'count-bound',bound});
          }
        }
      }
    }
    function startExpansion(item){
      expandedProgress=Math.max(expandedProgress,item.progress);
      if(expanded++>=session.maxStates){session.reasons.add('state-limit');return;}
      record.expanded=expanded;
      const handle=(services.generateOperators||Operators.generateOperators)(ctx,item.state,objective,session);
      const useful=visibleFacts(item.state).some(f=>
        (f.step?.kind==='assumption'||!['source','sum'].includes(f.step?.rule?.type)));
      active.push({item,handle,deferred:!useful});
      active.push({item,handle:Operators.createPropagationHandle(ctx,item.state,session,objective.type==='goal'?objective.target:null),fast:true});
      active.push({item,handle:(services.createConflictHandle||Operators.createConflictHandle)(ctx,item.state,Object.assign(Object.create(session),{conflictLane:'pairs'})),conflict:true});
      if(options.legacyCountCandidates&&entrySnapshot.version===1)
        active.push({item,handle:createLegacyCountHandle(ctx,item.state,objective.target,session),compatibility:true});
      if(useful)discoverStructures(item);
    }
    function advanceAtomic(slice){
      if(pendingOffers.length)return advanceOffer(slice);
      if(pendingExpansion){
        const p=pendingExpansion,result=p.handle.advance(slice);
        if(result.status==='paused')return false;
        pendingExpansion=null;
        if(result.status==='candidate'){
          p.handle.close('conflict-found');offer(nodeOf(p.item,{type:'conflict',conflict:result.candidate}),'refuted');
        }else if(objective.type==='goal'&&Composition.holds(Composition.asProp(objective.target),State.snapshot(p.item.state),ctx,services.registry||Composition.registry))
          offer(nodeOf(p.item,{type:'goal'}),'proved');
        else startExpansion(p.item);
        return true;
      }
      if(pendingSegment){
        const p=pendingSegment;p.progress=p.progress||{state:p.item.state,index:0,ledger:p.item.ledger};
        const result=checkSegment(ctx,p.item.state,p.candidate,session,slice,p.progress,services);
        if(result?.paused)return false;pendingSegment=null;
        if(result&&logicalKey(result.state)!==logicalKey(p.item.state)){
          if(p.candidate.steps.some(s=>s.rule?.type==='count-refutation'||s.op==='refute'&&s.claims[0]?.prop.theory==='count'))record.countLemmas=(record.countLemmas||0)+1;
          push(result.state,p.item.steps.concat(p.candidate.steps),result.ledger);
        }
        return true;
      }
      if(frontier.length&&(!active.length||atomicAdvances>=32||frontier.some(i=>i.progress>expandedProgress))){
        // Give progress three turns, with one FIFO and one oldest-state turn.
        // These are scheduling weights; proof and work budgets are unchanged.
        const lane=frontierTurns%5;let index=0;
        for(let i=1;lane!==0&&i<frontier.length;i++)
          if(lane===3?frontier[i].order<frontier[index].order:frontier[i].progress>frontier[index].progress)index=i;
        const item=frontier[index],ls=labels.get(item.key);
        const valid=ls?.some(x=>x.sig===item.sig&&x.cost===item.cost);
        if(valid&&!session.take(1,0,slice))return false;
        frontier.splice(index,1);frontierTurns++;atomicAdvances=0;
        if(valid)pendingExpansion={item,handle:(services.createConflictHandle||Operators.createConflictHandle)(ctx,item.state,Object.assign(Object.create(session),{conflictLane:'basic'}))};
        return true;
      }
      if(!active.length)return false;
      const preferred=options.basicFirst||atomicAdvances%4!==3?active.findIndex(a=>a.fast):0;
      const a=active.splice(Math.max(0,preferred),1)[0],result=a.handle.advance(slice);atomicAdvances++;
      if(result.status==='candidate'){
        if(a.conflict){a.handle.close('conflict-found');offer(nodeOf(a.item,{type:'conflict',conflict:result.candidate}),'refuted');}
        else pendingSegment={item:a.item,candidate:result.candidate};
      }
      if(a.conflict?result.status==='paused':result.status!=='done')active.push(a);
      else if(a.deferred)discoverStructures(a.item);
      return result.status!=='paused';
    }
    function advanceStructure(slice){
      if(!structures.length)return false;
      let s=focusedStructure;
      if(!s?.slotted||!structures.includes(s)||s.serviceWork>=session.serviceLimit(s)){
        const waiting=structures.filter(x=>!x.slotted);
        if(s?.slotted&&waiting.length)session.release(s);
        const oldest=session.leaseAdmissions%4===3;
        const candidates=structures.slice().sort((a,b)=>oldest?a.lastService-b.lastService||a.order-b.order:
          b.item.progress-a.item.progress||a.domain.length-b.domain.length||a.lastService-b.lastService||a.order-b.order);
        s=candidates.find(x=>session.admit(x));
        if(!s)return false;focusedStructure=s;
      }
      const before=slice.workLeft,result=advanceSelected(s,slice),work=before-slice.workLeft;
      s.work+=work;s.serviceWork+=work;s.lastService=session.totalWork;
      record.structureWork=(record.structureWork||0)+work;
      record.maxStructureService=Math.max(record.maxStructureService||0,s.serviceWork);
      return result;
    }
    function advanceSelected(s,slice){
      if(s.split.type==='count-bound'){
        if(pendingSegment)return false;
        if(!s.children.length){
          if(!session.take(1,0,slice))return false;
          const child=createSearchHandle(ctx,s.item.state,{type:'refute'},session,services,{scope:childScope(scope,'refute',s.item.steps.length),
            assumptions:[Operators.countComplement(s.split.bound)],depth:depth+1,parentId:record.id,parentLease:s,costLedger:s.item.ledger,basicFirst:true});
          s.children.push({handle:child});s.seen=new Set();return true;
        }
        const result=s.children[0].handle.advance(slice);
        const label=result.status==='candidate'?JSON.stringify([[...result.candidate.arguments].sort(),[...result.candidate.assumptions].sort(),result.candidate.stateKey]):null;
        if(result.status==='candidate'&&result.candidate.status==='refuted'&&!s.seen.has(label)){
          s.seen.add(label);
          const step=Composition.refute(State.nextId(s.item.state,'prop'),Composition.count(s.split.bound),[result.candidate.node]);
          pendingSegment={item:s.item,candidate:{steps:[step]}};return true;
        }
        if(result.status==='done'){session.release(s);structures.splice(structures.indexOf(s),1);return true;}return result.status!=='paused';
      }
      if(s.next<s.domain.length){
        if(!session.take(1,0,slice))return false;
        const i=s.next++,value=s.domain[i],baseScope=objective.type==='goal'?childScope(scope,'step',s.item.steps.length):scope;
        const child=createSearchHandle(ctx,s.item.state,objective,session,services,
          {scope:childScope(baseScope,'case',i),assumptions:assumptionsFor(s.split,value),depth:depth+1,parentId:record.id,
            parentLease:s,costLedger:s.item.ledger});
        s.children.push({value,handle:child,results:[],seen:new Set(),done:false});return true;
      }
      const unfinished=s.children.filter(c=>!c.done);
      const canCombine=s.children.every(c=>c.results.length);
      if(canCombine&&!s.combinations&&s.combinedRevision<s.revision){
        s.combinations=Cost.combinations(s.children.map(c=>c.results.slice()),s.combinedCounts);
        s.combinedCounts=s.children.map(c=>c.results.length);s.combinedRevision=s.revision;s.combinationWork=0;
      }
      if(unfinished.length&&(!s.combinations||s.combinationWork>=32)){
        s.combinationWork=0;
        const c=unfinished[s.cursor++%unfinished.length],r=c.handle.advance(slice);
        if(r.status==='candidate'){
          const sig=JSON.stringify([[...r.candidate.arguments].sort(),[...r.candidate.assumptions].sort(),r.candidate.stateKey,r.candidate.status]);
          if(!c.seen.has(sig)){c.seen.add(sig);c.results.push(r.candidate);s.revision++;}
        }
        else if(r.status==='done')c.done=true;
        return r.status!=='paused';
      }
      if(!s.combinations){
        if(!unfinished.length){session.release(s);structures.splice(structures.indexOf(s),1);return true;}
        return false;
      }
      if(!session.take(1,0,slice))return false;
      s.combinationWork++;
      const next=s.combinations.next();
      if(next.done){s.combinations=null;return true;}
      const combination=next.value;if(!combination)return true;
      const sig=JSON.stringify([[...combination.arguments].sort(),[...combination.assumptions].sort(),
        combination.choices.map(c=>[c.stateKey,c.status])]);if(s.offered.has(sig))return true;s.offered.add(sig);
      const cases=s.children.map((c,i)=>({value:c.value,node:combination.choices[i].node}));
      if(combination.choices.every(c=>c.status==='refuted')){
        if(objective.type==='goal')for(const c of cases)c.node=relocateNodeScope(c.node,childScope(scope,'step',s.item.steps.length),scope);
        offer(nodeOf(s.item,{type:'cases-refuted',split:s.split,cases}),'refuted');
      }else if(objective.type==='goal'&&combination.choices.every(c=>['proved','refuted'].includes(c.status))){
        const step={kind:'derive',rule:{type:'cases',split:s.split,cases},conclusions:[{cell:objective.target.cell,val:objective.target.value}]};
        offer(nodeOf({...s.item,steps:s.item.steps.concat(step)},{type:'goal'}),'proved');
      }
      return true;
    }
    function close(reason='consumer-close'){
      if(closed)return;closed=true;record.stopReason=reason;record.exhausted=reason==='done';
      pendingExpansion?.handle.close(reason);
      for(const p of pendingOffers)p.handle?.close(reason);
      for(const a of active)a.handle.close(reason);
      for(const s of structures){session.release(s);for(const c of s.children)c.handle.close(reason);}
      if(reason!=='done')session.reasons.add(reason);
    }
    return {recordId:record.id,close,
      advance(slice=null){
        if(closed)return {status:'done'};
        slice=sliceFor(session,slice);const w=slice.workLeft,c=slice.checksLeft;task.dispatches++;
        let idle=0;
        while(slice.workLeft>0&&slice.checksLeft>0&&!session.stopped()&&!ready.length){
          const progressed=turn++%2?advanceStructure(slice):advanceAtomic(slice);
          if(!progressed&&++idle>=2)break;if(progressed)idle=0;
          if(!frontier.length&&!active.length&&!structures.length&&!pendingSegment&&!pendingExpansion&&!pendingOffers.length)break;
        }
        const work=w-slice.workLeft,checks=c-slice.checksLeft;task.work+=work;task.checks+=checks;session.maxDispatchWork=Math.max(session.maxDispatchWork,work);
        record.waitingStructures=structures.filter(s=>!s.slotted).length;record.runnableStructures=structures.filter(s=>s.slotted).length;
        if(ready.length)return {status:'candidate',candidate:ready.shift()};
        if(session.stopped()){close([...session.reasons].at(-1)||'total-budget');return {status:'done'};}
        if(!frontier.length&&!active.length&&!structures.length&&!pendingSegment&&!pendingExpansion&&!pendingOffers.length){close('done');return {status:'done'};}
        task.pauses++;record.stopReason='paused';return {status:'paused'};
      },get incumbent(){return incumbent;},get pendingProof(){return pendingOffers.length>0||!!pendingSegment?.progress?.compound;}
    };
  }
  function searchBranch(ctx,initial,objective,session,services={},options={}){
    const h=createSearchHandle(ctx,initial,objective,session,services,options);
    let best=null;
    while(!session.stopped()){
      const r=h.advance();if(r.status==='candidate'&&(!best||r.candidate.effort<best.effort))best=r.candidate;
      if(r.status==='done')break;
    }
    h.close(session.stopped()?'total-budget':'done');return best?{...best,stats:session.stats()}:{status:'open',stats:session.stats()};
  }
  // A clue chooses the layouts; each child uses the same atomic search as
  // the root. No search timeout can stand in for a refuted child.
  function proveRegisteredLayouts(ctx,initial,target,services,options={}){
    if(ctx.multi||ctx.liar||ctx.wall)return null;
    const session=createSession({ms:400,work:80000,...options,maxDepth:0});
    const base=State.createState(ctx,initial,{scope:'root',version:2});
    for(const clue of ctx.clues){
      const q=Count.physicalClue(ctx,initial,clue.cell);
      if(!q||!q.need||q.need>=q.cells.length)continue;
      const split={type:'layout',cells:q.cells,count:q.need};
      const prop=Composition.count({cells:q.cells,side:'exact',value:q.need});
      const source={kind:'operator',op:'count.source',args:{},premises:[{kind:'clue',cell:clue.cell}],claims:[{id:1,prop}],children:[]};
      const effect=Operators.inspectOperator(ctx,base,source);
      const parent=effect&&State.commitChecked(base,effect);if(!parent)continue;
      const domain=validateSplit(ctx,State.snapshot(parent),split);
      if(!domain||domain.length>4)continue;
      const cases=[];let proved=false;
      for(const [i,value] of domain.entries()){
        const h=createSearchHandle(ctx,parent,{type:'goal',target},session,services,{
          scope:childScope(childScope('root','step',1),'case',i),assumptions:assumptionsFor(split,value)});
        try{
          while(!session.stopped()){
            const r=h.advance();if(r.status==='done')break;
            if(r.status==='candidate'){
              cases.push({value,node:r.candidate.node});proved ||= r.candidate.status==='proved';break;
            }
          }
        }finally{h.close('layout-complete');}
        if(cases.length!==i+1)break;
      }
      if(cases.length===domain.length&&proved)return {scope:'root',imports:[],assumptions:[],direct:true,
        steps:[source,{kind:'derive',rule:{type:'cases',split,cases},conclusions:[{cell:target.cell,val:target.value}]}],finish:{type:'goal'}};
      if(session.stopped())break;
    }
    return null;
  }
  function generateProof(ctx,initial,target,options={},services={}){
    const session=options.session||createSession(options),state=State.createState(ctx,initial,{scope:'root',version:2});
    const direct=options.forceRefutation?null:createSearchHandle(ctx,state,{type:'goal',target},session,services,{scope:'root'});
    const refute=options.avoidRefutation?null:createSearchHandle(ctx,state,{type:'refute'},session,services,
      {scope:'root',assumptions:[{kind:'cell',cell:target.cell,val:1-target.value}]});
    const handles=[direct,refute].filter(Boolean);let turn=0,result=null;
    while(handles.length&&!session.stopped()){
      const i=turn++%handles.length,h=handles[i],r=h.advance();
      if(r.status==='candidate'&&(h===direct?r.candidate.status==='proved':r.candidate.status==='refuted')&&
        (!result||r.candidate.effort<result.effort))result=r.candidate;
      if(r.status==='done')handles.splice(i,1);
    }
    handles.forEach(h=>h.close(result?'incumbent':'total-budget'));
    return result?{...result,version:2,stats:session.stats()}:{status:'open',stats:session.stats()};
  }
  function generateBoundProof(ctx,initial,bound,options={},services={}){
    const result=generatePropProof(ctx,initial,Composition.count(bound),options,services);
    return {...result,bound:clone(bound)};
  }
  function generatePropProof(ctx,initial,prop,options={},services={}){
    const session=options.session||createSession({...options,maxDepth:options.maxDepth??0}),state=State.snapshot(initial)?initial:State.createState(ctx,initial,{scope:'root',version:2});
    const snap=State.snapshot(state),scope=snap.scope,registry=services.registry||Composition.registry,domain=Composition.negate(prop,snap,ctx,registry);
    if(!domain?.length)return {status:'open',error:'命题没有可用的互补假设'};
    prop=Composition.normalize(prop,snap,ctx,registry);
    const base=childScope(scope,'refute',0),groups=domain.map((a,i)=>({results:[],done:false,handle:createSearchHandle(ctx,state,{type:'refute'},session,services,
      {scope:domain.length===1?base:childScope(base,'alternative',i),assumptions:a.map(Composition.assumption),basicFirst:true})}));let turn=0;
    while(!session.stopped()&&!groups.every(g=>g.done)){
      const g=groups[turn++%groups.length];if(g.done)continue;
      const r=g.handle.advance();if(r.status==='candidate'&&r.candidate.status==='refuted')g.results.push(r.candidate);
      if(r.status==='done')g.done=true;if(groups.every(g=>g.results.length))break;
    }
    groups.forEach(g=>g.handle.close(g.results.length?'incumbent':'total-budget'));
    if(groups.some(g=>!g.results.length))return {status:'open',stats:session.stats()};
    let best;
    for(const combination of Cost.combinations(groups.map(g=>g.results))){
      if(!session.take(1))break;if(!combination)continue;
      const step=Composition.refute(State.nextId(state,'prop'),prop,combination.choices.map(c=>c.node)),
        node={scope,imports:[],assumptions:[],steps:[step],finish:{type:'goal'},direct:true};let replay;
      if(services.createReplayHandle){
        const checked=services.createReplayHandle(ctx,node,state,{type:'segment',target:{prop}},[]);
        while(!session.stopped()){const r=checked.advance(sliceFor(session),session);if(r.status==='done'){replay=r.result;break;}}
        checked.close('consumer-close');
      }else if(session.take(1,1))replay=services.replayNode(ctx,node,state,{type:'segment',target:{prop}},[]);
      if(replay?.status!=='proved')continue;
      const cost=Cost.fromTrace(ctx,replay.trace,options.costLedger);
      if(!best||cost.effort<best.effort)best={status:'proved',node,state:replay.state,trace:replay.trace,prop:clone(prop),arguments:cost.arguments,effort:cost.effort};
    }
    return best?{...best,stats:session.stats()}:{status:'open',stats:session.stats()};
  }
  /* Old public wire formats are adapters to the same atomic branch loop. No
     count-only replay or private propagation state lives in this module. */
  function proveOverlapCases(ctx,initial,target,smallGroups=false,excludedPivots=[],services={}){
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall)return null;
    const session=createSession({ms:750,work:120000,checks:8000,maxDepth:0,maxStates:256});
    const replay=services.replayLegacyBranch||services.replayNode;
    if(typeof replay!=='function')throw new Error('旧分类入口缺少独立回放服务');
    function* plans(){
      if(smallGroups==='single'){
        const sources=ctx.clues.map(clue=>Count.physicalClue(ctx,initial,clue.cell)).filter(Boolean),scores=new Map();
        const targetCells=new Set(sources.filter(s=>s.cells.includes(target.cell)).flatMap(s=>s.cells));
        for(const source of sources)if(!source.cells.includes(target.cell))for(const cell of source.cells)
          if(!targetCells.has(cell))scores.set(cell,(scores.get(cell)||0)+source.need/source.cells.length);
        const local=[...new Set([target.cell,...ctx.clues.flatMap(q=>ctx.adj[q.cell])])].filter(c=>initial[c]===UNK&&!excludedPivots.includes(c))
          .sort((a,b)=>Number(b===target.cell)-Number(a===target.cell)||(scores.get(b)||0)-(scores.get(a)||0)||a-b).slice(0,24);
        for(const pivot of local){if(!session.take())return;yield {info:{shared:[pivot],counts:[0,1]},base:{type:'cell-count-cases'}};}
      }else if(smallGroups){
        const seen=new Set();let candidates=0;
        for(const clue of ctx.clues){
          const source=Count.physicalClue(ctx,initial,clue.cell);if(!source||source.cells.length>8||!source.cells.includes(target.cell))continue;
          for(let size=2;size<=4;size++)for(let mask=1;mask<1<<source.cells.length;mask++){
            if(!session.take())return;
            const shared=source.cells.filter((_,i)=>mask&1<<i),key=shared.join(',');
            if(shared.length!==size||shared.includes(target.cell)||seen.has(key))continue;seen.add(key);
            const outside=source.cells.filter(c=>!shared.includes(c)),cap=Count.tripleCapacity(ctx,initial,outside,0,false),low=source.need-cap.value;
            if(low<1||shared.length-low<1||shared.length-low>2)continue;
            const premises=[...cap.steps,{kind:'bound',id:cap.steps.length+1,bound:{cells:shared,side:'min',value:low},
              rule:{type:'remainder',from:[{kind:'clue',cell:clue.cell,side:'min'},cap.ref]}}];
            const base={type:'group-count-cases',shared,premises,lower:{kind:'bound',id:premises.length},upper:{kind:'capacity',cells:shared}};
            const info=Count.groupCaseInfo(ctx,initial,base);if(info){yield {info,base};if(++candidates>=64){session.reasons.add('candidate-limit');return;}}
          }
        }
      }else for(let i=0;i<ctx.clues.length;i++)for(const b of ctx.clues.slice(i+1)){
        if(!session.take())return;
        const clues=[ctx.clues[i].cell,b.cell],info=Count.overlapInfo(ctx,initial,clues);
        if(info&&info.shared.includes(target.cell)&&info.counts.length>=2&&info.counts.length<=3)yield {info,clues};
      }
    }
    const searches=[];let best=null;
    function finishSearch(s){
      const {info,base,clues,handles}=s;
      if(handles.every(c=>c.done))s.done=true;
      if(handles.some(c=>!c.results.length))return null;
      for(const combination of Cost.combinations(handles.map(c=>c.results))){
      if(!session.take())break;if(!combination)continue;
      const results=combination.choices;if(results.every(c=>c.status==='refuted'))continue;
      const sig=JSON.stringify([...combination.arguments].sort());if(s.offered.has(sig))continue;s.offered.add(sig);
      const cases=handles.map((c,i)=>({count:c.count,steps:results[i].node.steps,...(results[i].status==='refuted'?{conflict:results[i].node.finish.conflict}:{}),
        search:{algorithm:'uniform-cost',scheduling:'bounded effort/progress/oldest lanes',expanded:session.records.find(r=>r.id===c.handle.recordId)?.expanded||0,
          complete:false,deductions:results[i].node.steps.length,cost:results[i].effort,initialCost:results[i].effort,improved:false,
          scope:'unified branch with v1 Count compatibility candidates',legacyCountCandidates:true,atomicCheckPreemption:false}}));
      const rule={...(base||{type:'clue-overlap-cases',clues}),shared:info.shared,cases,target};
      if(services.inspectOverlapCases&&!services.inspectOverlapCases(rule,ctx,initial))continue;
      const node={direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:[{cell:target.cell,val:target.value}]}]};
      const cost=Cost.fromNode(ctx,initial,node).effort;
      if(!best||cost<best.cost)best={node,cost};
      if(cost<=1)return node;
      }
      return null;
    }
    function dispatch(s){
      const pending=s.handles.filter(c=>!c.done);if(!pending.length){s.done=true;return finishSearch(s);}
      const c=pending[s.cursor++%pending.length],r=c.handle.advance();
      if(r.status==='candidate')c.results.push(r.candidate);
      else if(r.status==='done')c.done=true;
      return finishSearch(s);
    }
    const closeAll=reason=>searches.forEach(s=>s.handles.forEach(c=>c.handle.close(reason)));
    for(const {info,base,clues} of plans()){
      const entry=State.createState(ctx,initial,{version:1,scope:'root'}),handles=info.counts.map(count=>{
        const initialSteps=[];
        let nextBoundId=2;
        for(const q of ctx.clues){
          const source=Count.physicalClue(ctx,initial,q.cell);if(!source||!info.shared.every(c=>source.cells.includes(c)))continue;
          const cells=source.cells.filter(c=>!info.shared.includes(c)),value=source.need-count;
          if(cells.length&&value>=0&&value<=cells.length)initialSteps.push({kind:'bound',id:nextBoundId++,bound:{cells,side:'exact',value},
            rule:{type:'remainder',from:[{kind:'clue',cell:q.cell,side:'exact'},{kind:'bound',id:1}]}});
        }
        if(count===0||count===info.shared.length)initialSteps.push({kind:'derive',
          rule:{type:'case-count-unit',from:{kind:'bound',id:1}},conclusions:info.shared.map(cell=>({cell,val:count===0?0:1}))});
        return {count,handle:createSearchHandle(ctx,entry,{type:'goal',target},session,{replayNode:replay},
          {scope:'root',assumptions:[{kind:'count',cells:info.shared,value:count}],initialSteps,legacyCountCandidates:true}),results:[],done:false};
      });
      const s={info,base,clues,handles,done:false,cursor:0,offered:new Set()};searches.push(s);
      // Preserve split priority for cheap proofs, then resume unfinished splits
      // in the same shared frontier so an open pivot cannot monopolize it.
      const selfSplit=smallGroups==='single'&&info.shared[0]===target.cell;
      for(let dispatches=0;(selfSplit||dispatches<32)&&!s.done&&!session.stopped();dispatches++){
        const node=dispatch(s);if(node){closeAll('other-split');return node;}
      }
    }
    let cursor=0;
    while(!session.stopped()){
      const pending=searches.filter(s=>!s.done);
      if(!pending.length)break;
      const node=dispatch(pending[cursor++%pending.length]);
      if(node){closeAll('other-split');return node;}
    }
    closeAll(session.stopped()?'total-budget':'done');
    return best?.node||null;
  }
  return {createSession,validateSplit,assumptionsFor,childScope,effort,relatedCells,createSearchHandle,searchBranch,generateProof,generateBoundProof,generatePropProof,proveOverlapCases,proveRegisteredLayouts,cloneJSON,clueSignature};
});
