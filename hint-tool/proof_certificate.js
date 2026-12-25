/* Strict certificate readers and the single recursive proof replay. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./count_bounds_core.js'), require('./mine_rules.js'), require('./liar_counts.js'),
      require('./proof_core.js'), require('./proof_rules.js'), require('./wall_card_plan.js'),
      require('./proof_state.js'), require('./proof_operators.js'), require('./proof_cases.js'), require('./proof_composition.js'),require('./proof_wall_readable.js'),require('./proof_wall_enumeration_view.js'),require('./local_clue_rules.js'));
  } else {
    root.HintProofCertificate = factory(root.HintCountBoundsCore, root.HintMineRules,
      root.HintLiarCounts, root.HintProofCore, root.HintProofRules, root.HintWallCardPlan,
      root.HintProofState, root.HintProofOperators, root.HintProofCases, root.HintProofComposition,root.HintWallReadable,root.HintWallEnumerationView,root.HintLocalClueRules);
  }
})(typeof self !== 'undefined' ? self : this, function (Count, MineRules, Liar, Core, Rules, WallCardPlan, State, Operators, Cases, Composition, WallReadable,WallEnumeration,Local) {
  'use strict';
  for (const [name, api, method] of [['CountCore', Count, 'read'], ['MineRules', MineRules, 'inspect'],
    ['LiarCounts', Liar, 'inspectChain'], ['Core', Core, 'buildAdj'], ['Rules', Rules, 'verifyDerive'],
    ['WallCardPlan', WallCardPlan, 'plan'], ['State', State, 'claimCertificateCapability'],
    ['Operators', Operators, 'inspectOperator'], ['Cases', Cases, 'validateSplit']])
    if (typeof api?.[method] !== 'function') throw new Error('Missing proof certificate dependency: ' + name);
  const { UNK, cellName, buildAdj, parseRows, validRows, validTarget, clueEvidenceError, sameCells, sameCountConclusions } = Core;
  const bindCertificateInspector = State.claimCertificateCapability();
  if (!bindCertificateInspector) throw new Error('Proof certificate capability already claimed');
  const defaultRegistry = Local && Operators.localClueSourceOperator ? Object.freeze({
    theories: Composition.registry.theories,
    operators: Object.freeze({
      ...Composition.registry.operators,
      [Operators.LOCAL_OPERATOR]: Operators.localClueSourceOperator,
    }),
  }) : Composition.registry;
  function createRuntime(registry=defaultRegistry){
  const inspectOperator=registry===Composition.registry?Operators.inspectOperator:Operators.createInspector(registry);
  const checkAtomicConflict=(ctx,state,cf)=>Operators.checkConflict(ctx,state,cf,registry);
  const holdsTarget=(state,target)=>Composition.holds(Composition.asProp(target),State.snapshot(state),State.context(state),registry);

  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const copy = value => {
    if (value == null || typeof value !== 'object') return value;
    if (ArrayBuffer.isView(value)) return Array.from(value);
    if (Array.isArray(value)) return value.map(copy);
    if (value instanceof Map) return new Map([...value].map(([k, v]) => [k, copy(v)]));
    return Object.fromEntries(Object.entries(value).map(([k, v]) => [k, copy(v)]));
  };
  const legacyCases = new Set(['clue-overlap-cases', 'group-count-cases', 'cell-count-cases']);
  const refKey = ref => JSON.stringify([ref.kind, ref.scope, ref.id]);
  const childScope = (scope, kind, index) => scope + '/' + kind + ':' + index;
  const checkpoint = (type, scope, checks = 0, index) => ({ type, scope, work: 1, checks, ...(index === undefined ? {} : { index }) });
  function drainReplay(iterator) {
    let progress;
    do { progress = iterator.next(); } while (!progress.done);
    return progress.value;
  }

  function certificateVersion(proof) {
    if (!own(proof, 'version')) return 1;
    if (proof.version === 1 || proof.version === 2) return proof.version;
    throw new Error('不支持的证明版本');
  }

  function* inspectEncoding(root, version) {
    const pending = [root];
    let count = 0;
    while (pending.length) {
      yield checkpoint('encoding');
      const value = pending.pop();
      if (!value || typeof value !== 'object') continue;
      if (++count > 100000) return '证明超过校验资源限制';
      if (version === 1) {
        if (['imports', 'assumptions'].some(key => own(value, key)) ||
            own(value, 'scope') && (typeof value.kind === 'string' || Array.isArray(value.steps)) ||
            value.type === 'cases' || value.type === 'cases-refuted' ||
            value.kind === 'lemma' && own(value, 'proof') ||
            Array.isArray(value.steps) && own(value, 'finish') && !Array.isArray(value.finish))
          return 'v1 证明不可混入 v2 节点、引用或算子';
      } else if (value.kind === 'lemma' && own(value, 'subproof') ||
          value.type === 'case-count-unit') return 'v2 证明不可隐式解码 v1 子段或算子';
      if (version === 2 && value.kind === 'bound' && own(value, 'rule') &&
          (!value.bound || ['cells', 'side', 'value'].some(key => own(value, key))))
        return 'v2 计数步骤必须使用显式 bound 对象';
      if (own(value, 'version') && value.version !== version) return '证明子段版本不一致';
      for (const key of Object.keys(value)) {
        yield checkpoint('encoding-field');
        const item = value[key];
        if (item && typeof item === 'object') pending.push(item);
      }
    }
    return null;
  }
  function encodingError(root, version) { return drainReplay(inspectEncoding(root, version)); }

  // Copy incrementally before replay so a caller cannot change a checked prefix
  // while its handle is paused. State and mathematical checks remain atomic.
  function* copyReplayInput(value, active = new WeakSet(), budget = { left: 100000 }, depth = 0, phase = 'input') {
    if (value == null || typeof value !== 'object') return value;
    yield checkpoint(phase + '-copy');
    if (--budget.left < 0 || depth > 512 || active.has(value)) throw new Error('证明超过复制校验资源限制');
    active.add(value);
    const result = Array.isArray(value) || ArrayBuffer.isView(value) ? [] : {};
    for (const key of Object.keys(value)) {
      yield checkpoint(phase + '-field');
      const item = yield* copyReplayInput(value[key], active, budget, depth + 1, phase);
      Object.defineProperty(result, key, { value: item, enumerable: true, writable: true, configurable: true });
    }
    active.delete(value);
    return result;
  }

  function assumptionKey(assumption) {
    if (!assumption || typeof assumption !== 'object') return null;
    if(assumption.kind==='prop'&&Object.keys(assumption).every(k=>['kind','prop'].includes(k)))return Composition.stable(assumption);
    if (assumption.kind === 'cell' && Object.keys(assumption).every(k => ['kind', 'cell', 'val'].includes(k)))
      return JSON.stringify(['cell', assumption.cell, assumption.val]);
    if (assumption.kind === 'count' && Object.keys(assumption).every(k => ['kind', 'cells', 'value','side'].includes(k))&&
        (assumption.side===undefined||['min','max','exact'].includes(assumption.side)))
      return JSON.stringify(['count', assumption.cells, assumption.side||'exact',assumption.value]);
    return null;
  }

  function assumptionsMatch(actual, expected) {
    if (!Array.isArray(actual) || !Array.isArray(expected) || actual.length !== expected.length) return false;
    const a = actual.map(assumptionKey), b = expected.map(assumptionKey);
    return a.every(Boolean) && b.every(Boolean) && new Set(a).size === a.length &&
      a.slice().sort().every((key, i) => key === b.slice().sort()[i]);
  }

  // IDs and references belong to one fact family within one branch. Only the
  // cell assignments from a proved lemma cross back into its parent branch.
  const factTypes = new Map(Object.entries({
    'mine-fact': {
      field: 'fact',
      error: '候选雷组、蕴含关系或引用不成立',
    },
    'linear-bound': {
      field: 'bound',
      error: '不等式系数、界限或引用不成立',
    },
    'weighted-count': {
      field: 'count',
      error: '[M] 格组的加权等式或引用不成立',
    },
    'weighted-parity': {
      field: 'parity',
      error: '奇偶关系或引用不成立',
    },
    bound: {
      field: 'bound',
      error: '格组雷数界限或引用不成立',
    },
  }));

  const assignmentsOf = step => step.kind === 'operator'?Composition.claimAssignments(step.claims||[]):
    step.kind === 'lemma' ? [{ cell: step.cell, val: step.val }] : step.conclusions || [];
  const branchData = new WeakMap();
  function applyAssignments(st, step) {
    for (const { cell, val } of assignmentsOf(step)) st[cell] = val;
  }

  function createBranch(state) {
    const initial = State.snapshot(state);
    const st = initial ? Int8Array.from(initial.st) : state.slice(), facts = new Map(), numbers = new Map();
    const data = { base: st.slice(), steps: [], initial: initial ? state : null };
    const family = kind => {
      if (!facts.has(kind)) facts.set(kind, new Map());
      return facts.get(kind);
    };
    for (const fact of initial?.facts || []) if (fact.scope === initial.scope)
      family(fact.kind).set(fact.id, copy(fact.content || fact.bound));
    const branch = {
      st, family: kind => copy(family(kind)),
      number: (kind, id) => numbers.get(kind + ':' + id),
      apply(step, number) {
        if (!data.steps.length) data.base = st.slice();
        data.steps.push(copy(step));
        if (number != null && step.kind === 'bound' && step.rule.type === 'group-switch') number += 2;
        const type = factTypes.get(step.kind);
        if (type) {
          family(step.kind).set(step.id, copy(step[type.field]));
          if (number != null) {
            const index = step.kind === 'bound' && step.bound.side === 'exact' && step.presentation?.regions
              ? step.presentation.regions.findIndex(g => sameCells(g.cells, step.bound.cells) && g.value === step.bound.value) : -1;
            numbers.set(step.kind + ':' + step.id, index >= 0 ? `${number}${String.fromCharCode(97 + index)}` : number);
          }
        }
        applyAssignments(st, step);
      },
      // Each tactic emits a self-contained segment numbered from 1. Keep its
      // references intact when appending it to a branch with earlier facts.
      rebase(steps) {
        if (typeof Operators.rebaseStep !== 'function' || typeof Operators.describeStep !== 'function')
          throw new Error('Missing proof certificate dependency: Operators.rebaseStep/describeStep');
        return steps.map(step => {
          const structure = Operators.describeStep(step);
          if (!structure) throw new Error('步骤缺少已注册的重定位结构');
          const offsets = Object.fromEntries([...structure.refs, ...structure.defines].filter(item => item.family)
            .map(item => [item.family, facts.get(item.kind)?.size || 0]));
          const rebased = Operators.rebaseStep(step, offsets);
          if (!rebased) throw new Error('步骤重定位失败');
          return rebased;
        });
      },
    };
    branchData.set(branch, data);
    return branch;
  }

  // Plan arithmetic cards from branch-local dependencies, never tactic labels.
  // Sources and sums are bookkeeping; each remainder is a reasoning boundary.
  function planCountCards(steps, scope, protectedRefs = new Set()) {
    const plan = new Map(), byId = new Map(), uses = new Map();
    const idKey = (id, refScope = scope) => JSON.stringify([refScope || '', id]);
    const reusable = id => protectedRefs.has(refKey({ kind: 'bound', scope, id }));
    const scopes = new Set(['cases', 'premises', 'caps', 'layouts', 'excluded', 'cover']);
    const refs = (value, out = new Set()) => {
      if (!value || typeof value !== 'object') return out;
      if (value.kind === 'bound') out.add(idKey(value.id, value.scope || scope));
      else for (const [key, item] of Object.entries(value)) if (!scopes.has(key)) refs(item, out);
      return out;
    };
    steps.forEach((step, index) => {
      if (step.kind === 'bound') byId.set(idKey(step.id), index);
      for (const id of refs([step.rule,step.premises])) {
        if (!uses.has(id)) uses.set(id, new Set());
        uses.get(id).add(index);
      }
    });
    const barrier = step => step.kind !== 'bound' || assignmentsOf(step).length > 0 ||
      (step.bound.side !== 'min' && step.bound.value === 0) ||
      (step.bound.side !== 'max' && step.bound.value === step.bound.cells.length);
    for (let index = steps.length - 1; index >= 0; index--) {
      const root = steps[index];
      if (plan.has(root) || root.kind !== 'bound' || !['remainder', 'sum'].includes(root.rule.type)) continue;
      // Exact partitions already have a compound operator that owns their caps.
      const consumers = [...(uses.get(idKey(root.id)) || [])];
      if (root.rule.type === 'sum' && (!consumers.length || consumers.every(i => steps[i].rule?.type === 'partition-tight'))) continue;
      if (root.presentation?.hidden && consumers.length && consumers.every(i => steps[i].kind === 'bound' &&
          ['source', 'sum', 'remainder', 'partition-tight'].includes(steps[i].rule.type))) continue;
      const members = new Set([index]);
      const inline = (ref, parent) => {
        if (ref.kind !== 'bound') return;
        const key = idKey(ref.id, ref.scope || scope);
        const childIndex = byId.get(key), child = steps[childIndex], consumers = uses.get(key);
        if (childIndex == null || childIndex >= parent || plan.has(child) || barrier(child) || reusable(child.id) ||
            !['source', 'sum'].includes(child.rule.type) || consumers?.size !== 1 || !consumers.has(parent)) return;
        if (steps.slice(childIndex + 1, index).some(barrier)) return;
        members.add(childIndex);
        child.rule.from.forEach(ref => inline(ref, childIndex));
      };
      root.rule.from.forEach(ref => inline(ref, index));
      if (members.size < 2) continue;
      const segment = [...members].sort((a, b) => a - b).map(i => steps[i]);
      // Do not partially split an existing compound card: its hidden external
      // prerequisites have no standalone card number to cite. Its adapter owns
      // the whole derivation until that compound operator is migrated.
      if (segment.some(step => [...refs(step.rule)].some(id => {
        const otherIndex = byId.get(id), other = steps[otherIndex];
        return other?.presentation?.hidden && !members.has(otherIndex) && plan.get(other)?.hidden !== false;
      }))) continue;
      for (const step of segment) plan.set(step, { hidden: step !== root, steps: segment });
    }
    // One scalar count used solely by the immediately following triple is
    // a local implication, not a reusable intermediate conclusion card.
    for(let i=0;i<steps.length;i++) {
      const end=steps[i],r=end.rule;
      if(end.kind!=='derive'||r?.type!=='triple-group-exclusion'||r.from?.kind!=='bound'||r.links?.length!==1)continue;
      const j=byId.get(idKey(r.from.id,r.from.scope||scope)),count=steps[j];
      if(j!==i-1||count?.kind!=='bound'||count.rule.type!=='remainder'||count.conclusions?.length||
        count.bound.side!=='min'||count.bound.value!==1||count.bound.cells.length!==1||
        r.links[0].cell!==count.bound.cells[0]||uses.get(idKey(count.id))?.size!==1||reusable(count.id))continue;
      const segment=plan.get(count)?.steps||[count];
      if(segment.some(s=>s.conclusions?.length||reusable(s.id))||segment.filter(s=>s.rule.type==='remainder').length!==1)continue;
      if(count.rule.from[0]?.kind!=='clue'||segment.some(s=>!['source','sum','remainder'].includes(s.rule.type)))continue;
      const owned=new Set(segment.map(s=>idKey(s.id)));
      if(segment.some(s=>s.rule.from.some((ref,k)=>ref.kind==='bound'?!owned.has(idKey(ref.id,ref.scope||scope)):
        !(s===count&&k===0&&ref.kind==='clue')&&!['triple','capacity'].includes(ref.kind))))continue;
      for(const s of segment)plan.set(s,{hidden:true,steps:segment});
      plan.set(end,{hidden:false,type:'count-triple-relay',steps:segment});
    }
    for(let i=0;i<steps.length;i++){
      const end=steps[i];if(end.op!=='bool.cover')continue;
      let start=i;while(start>0&&steps[start-1].op==='bool.count-implication')start--;
      const segment=steps.slice(start,i+1),required=end.premises.slice(1),
        produced=segment.slice(0,-1).flatMap(s=>s.claims.map(c=>({kind:'prop',scope,id:c.id}))),
        key=r=>refKey({kind:r.kind||'prop',scope:r.scope??scope,id:r.id});
      if(start===i||required.length!==produced.length||required.some(r=>!produced.some(p=>key(p)===key(r)))||
        produced.some(p=>protectedRefs.has(key(p)))||steps.slice(i+1).some(s=>(Operators.describeStep(s)?.refs||[])
          .some(r=>produced.some(p=>key(p)===key(r)))))continue;
      for(const s of segment)plan.set(s,{hidden:s!==end,type:'implication-cover',steps:segment});
    }
    for(let i=1;i<steps.length;i++){
      const a=steps[i-1],b=steps[i],q=a.claims?.[0],legacy=a.kind==='bound',
        f=legacy?a.bound:q?.prop.body,fill=b.op==='count.fill'?b.premises:
          ['count-fill','case-count-unit'].includes(b.rule?.type)?[].concat(b.rule.from):[],r=fill[0];
      if(plan.has(b)||a.children?.length||a.presentation?.hidden||plan.get(a)?.hidden||
        (!legacy&&(q?.prop.theory!=='count'||a.claims.length!==1))||
        fill.length!==1||!r||(r.kind||'prop')!==(legacy?'bound':'prop')||
        r.id!==(legacy?a.id:q.id)||(r.scope??scope)!==scope||
        !(f.value===0&&f.side!=='min'||f.value===f.cells.length&&f.side!=='max'))continue;
      const segment=[...(plan.get(a)?.steps||[a]),b];for(const s of segment)plan.set(s,{hidden:s!==b,type:'determined-count',steps:segment});
    }
    return plan;
  }

  // Without replay context callers are comparing proof-search costs. The
  // display path passes the branch before this step to count actual pages.
  function cardCount(step, ctx, stateBefore, branch) {
    if (step.presentation?.type === 'count-remainder' && step.presentation.hidden) return 0;
    if (step.presentation?.type === 'deficit-cap' && step.presentation.hidden) return 0;
    if (step.presentation?.type === 'exact-partition' && step.presentation.hidden) return 0;
    if (step.kind === 'lemma') return 0;
    if (step.kind === 'bound' && step.rule.type === 'group-switch') return 3;
    if (ctx && branch && step.kind === 'mine-fact' && step.rule.type === 'resolve') {
      const n=stepBranches(ctx,branch,step);
      return n ? n+2 : 1;
    }
    if (step.kind !== 'derive') return 1;
    const rule = step.rule;
    if(rule.type==='triple-pivot-cases')return 3;
    if(rule.type==='triple-pair-cover')return 3;
    if (rule.type==='cell-count-cases')return rule.shared?.[0]===rule.target?.cell&&rule.cases?.filter(c=>c.conflict).length===1?1:3;
    if (rule.type==='total-triple-capacity')return 2;
    if (rule.type==='exact-group-cover')return rule.premises.length+1;
    if (rule.type==='triple-partition-pack')return 2;
    if (rule.type==='clue-layout-cases')return Count.layoutDecidesTarget(rule)?1:rule.layouts.filter(l=>!l.mirror).length+2;
    if (rule.type==='clue-exclusive-counts')return 1+rule.cases.filter(c=>c.conflict).length;
    if (['clue-overlap-cases','group-count-cases'].includes(rule.type)) return rule.cases.length + 2;
    if (rule.type === 'triple-local-relay') return Count.localRelayCards(rule.cover);
    if (rule.type === 'triple-deficit-cover') return 2;
    if (rule.type === 'wall-unit' && ctx && stateBefore)
      return WallReadable.inspect(ctx,stateBefore,step)?4:WallEnumeration.inspect(ctx,stateBefore,step)?2:
        WallCardPlan.plan(ctx,stateBefore,step)?.length || 1;
    if (rule.type === 'wall-chain') return rule.ops.length;
    if (rule.type === 'wall-overlap-fill' || rule.type === 'wall-run-transfer' || rule.type==='wall-group-cover') return 2;
    if (rule.type === 'wall-layout-cases' || rule.type === 'wall-flag-relay-cases' || rule.type==='wall-position-cases')
      return 2 + rule.cases.reduce((n,c)=>n+c.trail.length,0);
    if (rule.type === 'quad-diff-cover' || rule.type === 'quad-joint-quota') return 2;
    if (rule.type === 'liar-pair-quota') return 2 + multiCase(rule.cases.length);
    if (ctx && stateBefore && rule.type === 'liar-count-chain' && rule.ops.some(o=>o.kind==='project-count')) {
      const info=Liar.inspectChain(ctx,stateBefore,rule);
      if (info) return Liar.projectedCardSlots(info.log).at(-1).end;
    }
    if (ctx && rule.type === 'path-quota') return 4;
    if (ctx && rule.type === 'path-split' && rule.clues.length>1) return 2+rule.clues.length;
    if (rule.type === 'liar-count-chain') return rule.ops.length;
    if (rule.type === 'liar-overlap-bound') return 2 + Number(rule.close != null);
    return 1;
  }

  const multiCase = length => length > 1 ? length : 0;
  function stepBranches(ctx, branch, step) {
    const { kind, rule } = step;
    if (!ctx || !branch) return 0;
    if(kind==='derive'&&rule.type==='triple-pivot-cases')return 2;
    if (kind === 'bound' && rule.type === 'group-switch') return 2;
    if (kind==='derive'&&rule.type==='clue-layout-cases')return Count.layoutDecidesTarget(rule)?0:multiCase(rule.layouts.length);
    if (kind === 'derive' && ['clue-overlap-cases','group-count-cases','cell-count-cases'].includes(rule.type))
      return rule.type==='cell-count-cases'&&rule.shared?.[0]===rule.target?.cell?0:multiCase(rule.cases.length);
    if (kind === 'derive' && rule.type === 'liar-count-chain' && rule.ops.some(op => op.kind === 'project-count')) {
      const checked = Liar.inspectChain(ctx, branch.st, rule);
      return checked?.log.reduce((sum, entry) => sum +
        (entry.region ? multiCase(Liar.projectedCountCases(entry.region).length) : 0), 0) ?? 0;
    }
    if (kind === 'mine-fact' && rule.type === 'resolve') {
      const info = MineRules.inspect(step, ctx, branch.st, branch.family(kind));
      if (info && !MineRules.resolveRoutes(info.paths, step.fact, ctx.target.cell).compact) return multiCase(info.paths.length);
    }
    return 0;
  }

  function nodeComplexity(ctx, state, root, countInlineCases = false, display = false) {
    if (root?.scope !== undefined || root?.finish !== undefined) {
      if (ctx?.rows) {
        const verified = verifyProof({ ...ctx, version: 2, facts: Array.from(state || ctx.facts), root });
        if (!verified.ok) throw new Error(verified.errors.join('\n'));
        return traceComplexity(verified.trace, countInlineCases, display);
      }
      return traceComplexity(costTrace(root), countInlineCases, display);
    }
    let steps = 0, branches = 0;
    const pending = [[root, state]];
    while (pending.length) {
      const [node, before] = pending.pop();
      const branch = before && createBranch(before);
      const countCards = planCountCards(node.steps);
      if (node.assume && branch?.st[node.assume.cell] === UNK) branch.st[node.assume.cell] = node.assume.val;
      if (node.conflict) steps++;
      for (const step of node.steps) {
        if (step.kind === 'lemma') {
          branches++;
          if (countInlineCases) steps++;
          pending.push([step.subproof, branch?.st.slice()]);
        } else {
          const planned = countCards.get(step);
          steps += planned ? Number(!planned.hidden) : display ? cardCount(step,ctx,branch?.st,branch) : cardCount(step);
          if (step.rule?.type === 'liar-pair-quota') {
            branches += multiCase(step.rule.cases.length);
          } else if (step.rule?.type === 'wall-layout-cases' || step.rule?.type === 'wall-flag-relay-cases' || step.rule?.type==='wall-position-cases') {
            branches += step.rule.cases.length; // already charged once per displayed branch card
          } else {
            const extra = step.rule?.type === 'path-split' ? multiCase(step.rule.clues.length)
              : step.rule?.type === 'path-quota' ? 2 : stepBranches(ctx, branch, step);
            branches += extra;
            if (countInlineCases && !display) steps += extra;
          }
        }
        branch?.apply(step);
      }
    }
    return { steps, branches };
  }

  function proofComplexity(proof) {
    if (proof.version === 2) {
      const checked = verifyProof(proof);
      if (!checked.ok) throw new Error(checked.errors.join('\n'));
      return traceComplexity(checked.trace, false, true);
    }
    return proof.facts
      ? nodeComplexity({ ...proof, adj: buildAdj(proof.N) }, Int8Array.from(proof.facts), proof.root, false, true)
      : nodeComplexity(null, null, proof.root);
  }

  function planProofCards(trace) {
    const cards = [], protectedRefs = new Set();
    const protect = (ref, scope, external = false) => {
      const kind=ref?.kind||(ref?.id!==undefined?'prop':null);
      if (['bound','prop'].includes(kind) && (external || ref.scope !== scope))
        protectedRefs.add(refKey({ ...ref, kind, scope: ref.scope ?? scope }));
    };
    const scan = node => {
      (node.imports || []).forEach(ref => protect(ref, node.scope, true));
      for (const entry of node.steps) {
        (entry.refs || []).forEach(ref => protect(ref, node.scope));
        (entry.children || []).forEach(child => scan(child.trace));
      }
      const conflict = node.finish?.conflict;
      [conflict?.from, conflict?.ref, conflict?.lower, conflict?.upper, conflict?.kind === 'bound' ? conflict : null]
        .forEach(ref => protect(ref, node.scope, true));
      (node.children || []).forEach(child => scan(child.trace));
    };
    scan(trace);
    const visit = node => {
      if (node.assumptions?.length) cards.push({ type: 'case-assumption', scope: node.scope, before: copy(node.before), after: copy(node.assumed),
        assumptions: copy(node.assumptions), factRefs: node.assumptions.filter(a => a.kind === 'count')
          .map((_, index) => ({ kind: 'bound', scope: node.scope, id: index + 1 })) });
      const steps = node.steps.map(entry => entry.step), counts = planCountCards(steps, node.scope, protectedRefs);
      for (const entry of node.steps) {
        const planned = counts.get(entry.step), type = entry.step.kind === 'lemma' ? 'lemma' : entry.step.op||entry.step.rule?.type;
        if (type === 'lemma'||type==='count-refutation'||type==='refute') {
          cards.push({ type: 'lemma-start', scope: node.scope, index: entry.index, before: copy(entry.before) });
          entry.children.forEach(child => visit(child.trace));
          cards.push({ type: 'lemma-merge', scope: node.scope, index: entry.index, before: copy(entry.before), after: copy(entry.after),
            conclusions: assignmentsOf(entry.step),...(type==='count-refutation'?{bound:copy(entry.step.bound)}:{}) });
        } else if (entry.children?.length) {
          cards.push({ type: 'cases-start', scope: node.scope, index: entry.index, before: copy(entry.before), split: copy(entry.step.args?.split||entry.step.rule?.split) });
          entry.children.forEach(child => visit(child.trace));
          cards.push({ type: 'cases-merge', scope: node.scope, index: entry.index, before: copy(entry.before), after: copy(entry.after), conclusions: copy(entry.step.conclusions) });
        } else if (!planned?.hidden) {
          const segment = planned?.steps || [entry.step], members = node.steps.filter(item => segment.includes(item.step));
          cards.push({ type: 'step', scope: node.scope, index: entry.index, step: copy(entry.step), before: copy(members[0].before), after: copy(entry.after),
            premises: copy(entry.premises), segment: copy(segment), factRefs: members.flatMap(item => (item.facts || [])
              .map(fact => ({ kind: fact.kind, scope: fact.scope ?? node.scope, id: fact.id }))),
            count: node.version === 2 ? 1 : cardCount(entry.step) });
        }
      }
      if (node.finish.type === 'conflict') cards.push({ type: 'conflict', scope: node.scope, before: copy(node.after), conflict: copy(node.finish.conflict) });
      if (node.finish.type === 'cases-refuted') {
        cards.push({ type: 'cases-start', scope: node.scope, before: copy(node.after), split: copy(node.finish.split) });
        node.children.forEach(child => visit(child.trace));
        cards.push({ type: 'cases-refuted', scope: node.scope, before: copy(node.after), split: copy(node.finish.split) });
      }
    };
    visit(trace);
    return copy(cards.map((card, index) => ({ ...card, number: index + 1 })));
  }

  // Search compares already checked candidates without public board metadata.
  function costTrace(node) {
    const children = cases => (cases || []).map(item => ({ value: item.value, trace: costTrace(item.node), status: 'open' }));
    return { scope: node.scope, version: 2, before: [], assumed: [], after: [], assumptions: node.assumptions || [], finish: node.finish,
      children: children(node.finish?.cases), steps: (node.steps || []).map((step, index) => ({ step, index, before: [], after: [], premises: [],
        children: step.kind==='operator'?(step.children||[]).map(node=>({trace:costTrace(node),status:'open'})):
          step.kind === 'lemma'||step.rule?.type==='count-refutation' ? [{ trace: costTrace(step.proof||step.rule.proof), status: 'open' }] : children(step.rule?.type === 'cases' ? step.rule.cases : []) })) };
  }

  function traceComplexity(trace, countInlineCases = false, display = true) {
    let branches = 0, lemmas = 0;
    const visit = node => {
      for (const entry of node.steps) {
        if (entry.step.kind === 'lemma'||entry.step.rule?.type==='count-refutation'||entry.step.op==='refute') { branches+=entry.children.length; lemmas++; }
        else if (entry.step.rule?.type === 'cases'||entry.step.op==='cases') branches += multiCase(entry.children.length);
        // One card, but one distinct case for every possible mine position.
        else if(entry.step.op==='bool.one-mine-layouts')branches+=entry.premises?.[0]?.fact?.cells.length??2;
        entry.children.forEach(child => visit(child.trace));
      }
      if (node.finish.type === 'cases-refuted') {
        branches += multiCase(node.children.length); node.children.forEach(child => visit(child.trace));
      }
    };
    visit(trace);
    const steps = planProofCards(trace).reduce((sum, card) => sum + (card.count ?? 1), 0);
    return { steps: steps + (countInlineCases && !display ? lemmas : 0), branches };
  }

  // Slice only a flat, closed direct proof. The trace records both explicit
  // premises and board reads (a later clue may rely on an earlier assignment).
  function directGoalSteps(trace,target){
    const cells=new Set([target.cell]),refs=new Set(),used=[];
    const key=r=>JSON.stringify([r.kind||'prop',r.scope,r.id]);
    for(let i=trace.steps.length-1;i>=0;i--){
      const e=trace.steps[i];
      if(!e.facts.some(f=>refs.has(key(f)))&&![...cells].some(c=>e.before[c]!==e.after[c]))continue;
      used.push(e);
      for(const r of e.refs)if(r.id!==undefined)refs.add(key(r));
      for(const r of e.reads)if(r.val!==-1)cells.add(r.cell);
    }
    return used.reverse();
  }
  function pruneDirect(ctx,node){
    if(!node?.direct||node.finish?.type!=='goal'||node.steps.length<2||node.imports?.length||
      node.assumptions?.length||node.steps.some(s=>s.children?.length))return node;
    const proof={...ctx,version:2,mode:'direct',facts:Array.from(ctx.facts),root:node};
    const checked=verifyProof(proof);
    if(!checked.ok||checked.trace.steps.some(e=>e.children.length))return node;
    const used=directGoalSteps(checked.trace,ctx.target);
    if(used.length===node.steps.length)return node;
    const ids=new Map(),next=new Map(),scope=checked.trace.scope;
    const key=(kind,id)=>kind+':'+id;
    function rewrite(x){
      if(!x||typeof x!=='object')return x;
      if(Array.isArray(x))return x.map(rewrite);
      const out=Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rewrite(v)]));
      if((x.scope===undefined||x.scope===scope)&&ids.has(key(x.kind,x.id)))out.id=ids.get(key(x.kind,x.id));
      return out;
    }
    const steps=used.map(e=>{
      for(const f of e.facts){
        const n=(next.get(f.kind)||0)+1;next.set(f.kind,n);ids.set(key(f.kind,f.id),n);
      }
      const s=rewrite(e.step);
      for(const c of s.claims||[])c.id=ids.get(key('prop',c.id));
      return s;
    });
    const root={...node,steps};
    return verifyProof({...proof,root}).ok?root:node;
  }
  function verifyProof(proof) {
    const errors = [];
    let replay;
    try {
      if (!proof || !proof.root) return { ok: false, errors: ['证明为空'] };
      const version = certificateVersion(proof), formatError = encodingError(proof.root, version);
      if (formatError) return { ok: false, errors: [formatError] };
      const N = proof.N, n = N * N;
      const wall = proof.wall === true;
      const localProof = !!(Local && Local.isLocalProof(proof));
      if (!(localProof ? Local.validLocalRows(N,proof.rows) : validRows(N, proof.rows, wall)))
        return { ok: false, errors: ['证明的盘面行格式不正确'] };
      const facts = localProof ? Local.parseLocalRows(N,proof.rows) : parseRows(N, proof.rows, wall);
      if (!sameCells(proof.facts, facts)) return { ok: false, errors: ['证明事实与图示盘面不符'] };
      if (!validTarget(proof.target, n) || facts[proof.target.cell] !== UNK) return { ok: false, errors: ['目标格不是盘面中的未知格'] };
      let localMetadata = null;
      if (localProof) {
        if (wall) return { ok: false, errors: ['逐线索局部规则证明不能启用 [W]'] };
        if (version !== 2) return { ok: false, errors: ['逐线索局部规则证明必须使用 v2 证书'] };
        try {
          localMetadata = Local.compileLocalProofMetadata(proof);
        } catch (error) {
          return { ok: false, errors: [error.message || String(error)] };
        }
      }
      const clues = localProof ? [] : (proof.clues || []).map(c => ({ cell: c.cell, value: c.value,
        ...((proof.cross === true || c.cross === true) ? { cross: true, reach: c.reach || proof.reach || 2 } : {}) }));
      const conn = proof.conn === true;
      const outside = proof.outside === true;
      const quad = proof.quad === true, triple = proof.triple === true;
      const multi = proof.multi === true;
      const liar = proof.liar === true;
      const cancellation = proof.cancellation === true;
      const coloring = proof.coloring || 'checker';
      const cross = proof.cross === true;
      const crossReach = Number.isInteger(proof.reach) ? proof.reach : 2;
      const domino = localProof ? localMetadata.domino === true : proof.domino === true;
      const p = proof.p === true, e = proof.e === true, snake = proof.snake === true, balance = proof.balance === true;
      if((p||e||snake||balance)&&version!==2)return {ok:false,errors:['[P]、[E]、[S]、[B] 使用 v2 证明证书']};
      if ((p || e) && [p, e, multi, liar, wall, cancellation, cross].filter(Boolean).length !== 1)
        return { ok: false, errors: ['[P]、[E] 与其他数字读法不能同时解释线索'] };
      if (wall && (multi || liar)) return { ok: false, errors: ['[W] 不能与 [M] 或 [L] 同时解释线索'] };
      if (cancellation && (multi || liar || wall)) return { ok: false, errors: ['[N] 相消不能与 [M]、[L] 或 [W] 同时解释线索'] };
      if (cross && (multi || liar || wall || cancellation || domino)) return { ok: false, errors: ['[X] 十字线不能与 [M]、[L]、[W]、[N] 或 [D] 同时解释线索'] };
      const total = (proof.total == null) ? null : proof.total;
      if (total != null && (!Number.isInteger(total) || total < 0 || total > n)) return { ok: false, errors: ['证明的总雷数无效'] };
      const clueError = localProof ? null :
        clueEvidenceError(N, proof.rows, facts, clues, multi, liar, wall, cancellation, cross, {p, e});
      if (clueError) return { ok: false, errors: [clueError] };
      const adj = buildAdj(N);
      if (proof.mode != null && !['direct', 'refutation'].includes(proof.mode)) return { ok: false, errors: ['证明模式无效'] };
      const direct = proof.mode === 'direct' || version === 1 && proof.root.direct === true;
      if (version === 2 && proof.mode == null) return { ok: false, errors: ['v2 证明缺少显式模式'] };
      const ctx = { N, n, rows: proof.rows, clues, ...(localProof ? { localClues: localMetadata.clues } : {}),
        conn, outside, quad, triple, multi, liar, wall, cancellation, coloring, cross, reach: crossReach, total,
        domino, p, e, snake, balance, adj, facts, target: proof.target, version };
      const initial = State.createState(ctx, facts, { scope: 'root', version });
      const expected = direct ? [] : [{ kind: 'cell', cell: proof.target.cell, val: 1 - proof.target.value }];
      replay = drainReplay(replayNodeAt(ctx, proof.root, initial, direct ? { type: 'goal', target: proof.target } : { type: 'refute' }, expected, 'root', 0));
      if (replay.error || replay.status !== (direct ? 'proved' : 'refuted')) errors.push(replay.error || '根节点未完成证明');
    } catch (e) {
      errors.push('校验异常：' + ((e && e.message) || e));
    }
    if (errors.length) return { ok: false, errors };
    const trace = copy(replay.trace);
    return Object.defineProperties({ ok: true, errors }, {
      state: { value: replay.state }, trace: { get: () => copy(trace) },
    });
  }

  const visibleRef = fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id });
  const boundMap = state => new Map(State.listFacts(state).filter(f => f.kind === 'bound' && f.scope === State.snapshot(state).scope)
    .map(f => [f.id, copy(f.content || f.bound)]));
  const validCells = (cells, n) => Array.isArray(cells) && cells.length > 0 && cells.every((cell, i) =>
    Number.isInteger(cell) && cell >= 0 && cell < n && (!i || cells[i - 1] < cell));
  const validLiteral = (x, n) => x && Number.isInteger(x.cell) && x.cell >= 0 && x.cell < n && (x.val === 0 || x.val === 1);
  const stateAssumptions = expected => expected.map(a => a.kind === 'count'
    ? { kind: 'bound', id: 1, bound: { cells: a.cells, side: a.side||'exact', value: a.value } } : a);

  function decodeNode(node, version, objective, expected, scope, legacyCount) {
    if (!node || !Array.isArray(node.steps)) throw new Error(scope + ': 缺少步骤列表');
    if (version === 2) {
      if (node.scope !== scope) throw new Error(scope + ': 节点 scope 与证明树路径不符');
      if (!Array.isArray(node.imports) || !node.finish || typeof node.finish !== 'object' || Array.isArray(node.finish))
        throw new Error(scope + ': v2 节点缺少 imports 或 finish');
      const finishFields = { goal: ['type'], conflict: ['type', 'conflict'], 'cases-refuted': ['type', 'split', 'cases'] }[node.finish.type];
      if (!finishFields || Object.keys(node.finish).some(key => !finishFields.includes(key))) throw new Error(scope + ': v2 终端字段无效');
      if (own(node, 'assume') || own(node, 'conflict')) throw new Error(scope + ': v2 节点混入 v1 终端');
      if (!assumptionsMatch(node.assumptions, expected)) throw new Error(scope + ': 假设与调用方授权不匹配');
      return { imports: node.imports, assumptions: expected, finish: node.finish };
    }
    if (expected.length === 1 && expected[0].kind === 'cell') {
      if (!node.assume || !validLiteral(node.assume, Number.MAX_SAFE_INTEGER) ||
          !assumptionsMatch([{ kind: 'cell', ...node.assume }], expected))
        throw new Error(scope + ': 反设与目标结论不互补');
    } else if (node.assume || expected.length && !legacyCount) throw new Error(scope + ': 直接证明不应有根反设');
    return { imports: [], assumptions: expected, finish: node.conflict
      ? { type: 'conflict', conflict: node.conflict } : objective.type === 'goal' ? { type: 'goal' } : null };
  }

  function* importsError(initial, imports, scope) {
    const seen = new Set();
    for (const ref of imports) {
      yield checkpoint('import', scope);
      if (!ref || Object.keys(ref).some(k => !['kind', 'scope', 'id'].includes(k)) ||
          typeof ref.kind !== 'string' || typeof ref.scope !== 'string' || !Number.isSafeInteger(ref.id) || ref.id < 1 ||
          (ref.scope!==scope&&!scope.startsWith(ref.scope + '/')) || seen.has(refKey(ref)) || !State.readFact(initial, ref))
        return scope + ': import 不是入口可见的祖先事实或重复引用';
      seen.add(refKey(ref));
    }
    return null;
  }

  function checkConflict(ctx, conflict, state, entry, expected, steps, legacy) {
    const st = State.snapshot(state).st;
    if(conflict?.type==='outside-conflict')return checkAtomicConflict(ctx,state,conflict)?null:'[O] 连通矛盾不成立';
    if(conflict?.type==='prop-conflict')return checkAtomicConflict(ctx,state,conflict)?null:'命题矛盾或引用不成立';
    if (conflict?.type === 'assume-conflict') {
      const before = State.snapshot(entry).st;
      const v2 = State.snapshot(state).version === 2;
      return steps.length === 0 && expected.some(a => a.kind === 'cell' && a.cell === conflict.cell && a.val === conflict.val &&
        before[a.cell] !== UNK && before[a.cell] !== a.val && (v2
          ? conflict.expected === before[a.cell] && conflict.scope === State.snapshot(state).scope && checkAtomicConflict(ctx, state, conflict)
          : conflict.actual === before[a.cell]))
        ? null : '授权反设的直接矛盾不成立';
    }
    if (!legacy && State.snapshot(state).version === 2 &&
        ['clue-conflict', 'triple-conflict', 'bound-conflict', 'bound-pair-conflict'].includes(conflict?.type))
      return checkAtomicConflict(ctx, state, conflict) ? null : '原子矛盾或引用不成立';
    if (legacy && !own(conflict || {}, 'kind') &&
        ['clue-conflict', 'triple-conflict', 'bound-conflict', 'bound-pair-conflict'].includes(conflict?.type))
      return checkAtomicConflict(ctx, state, conflict) ? null : '分类原子矛盾或引用不成立';
    const ref = legacy && conflict?.kind ? conflict : conflict?.type === 'bound-conflict' ? conflict.ref || conflict.from : null;
    if (ref?.kind === 'bound') {
      const fact = legacy ? boundMap(state).get(ref.id) : State.readFact(state, ref)?.content;
      const projected = fact && State.projectKnown(fact, State.snapshot(state));
      return projected?.conflict ? null : '格组雷数矛盾不成立';
    }
    if (legacy && ref?.kind === 'triple') return Rules.verifyConflict(ctx, { type: 'triple-conflict', cells: ref.cells }, st, '分类');
    if (legacy && ref?.kind === 'clue') {
      const clue = ctx.clues.find(c => c.cell === ref.cell);
      if (!clue) return '冲突线索不在证据中';
      const region = ctx.cross ? Core.crossRegion(ctx.N, clue.cell, clue.reach || ctx.reach || 2) : ctx.adj[clue.cell];
      const mines = region.filter(c => st[c] === 1).length;
      return Rules.verifyConflict(ctx, { type: 'clue-conflict', clue, kind: mines > clue.value ? 'too-many' : 'too-few' }, st, '分类');
    }
    return Rules.verifyConflict(ctx, conflict, st, State.snapshot(state).scope);
  }

  function* replayCases(ctx, state, rule, target, scope, depth) {
    yield checkpoint('cases-domain', scope, 1);
    const domain = Cases.validateSplit(ctx, State.snapshot(state), rule.split);
    if (!domain || !Array.isArray(rule.cases) || rule.cases.length !== domain.length) throw new Error(scope + ': 分类未完整覆盖域');
    const seen = new Set(), results = [];
    for (const item of rule.cases) {
      yield checkpoint('case-entry', scope);
      if (!item || Object.keys(item).some(key => !['value', 'node'].includes(key))) throw new Error(scope + ': 分类节点字段无效');
      const key = JSON.stringify(item?.value), index = domain.findIndex(value => JSON.stringify(value) === key);
      if (index < 0 || seen.has(key) || !item?.node) throw new Error(scope + ': 分类值重复、缺失或非法');
      seen.add(key);
      const child = yield* replayNodeAt(ctx, item.node, state, target ? { type: 'goal', target } : { type: 'refute' },
        Cases.assumptionsFor(rule.split, item.value), childScope(scope, 'case', index), depth + 1);
      if (child.error || child.status === 'open') throw new Error(child.error || scope + ': 分类分支未完成');
      results.push({ value: copy(item.value), ...child });
    }
    return results;
  }

  function* replaySteps(ctx, steps, state, scope, depth) {
    const trace = [];
    if (!Array.isArray(steps)) throw new Error(scope + ': 缺少步骤列表');
    const flatten=(list,level=0)=>{
      if(level>128)throw new Error('组合嵌套过深');
      return list.flatMap(step=>{
        if(step?.kind!=='operator'||step.op!=='sequence')return [step];
        const spec=Composition.describe(step,State.snapshot(state),ctx,registry);
        if(!spec||spec.type!=='sequence')throw new Error('顺序组合字段无效');
        return flatten(spec.steps,level+1);
      });
    };
    steps=flatten(steps);
    for (let index = 0; index < steps.length; index++) {
      yield checkpoint('step-entry', scope, 0, index);
      const step = steps[index], where = scope + '·步骤' + (index + 1), snapshot = State.snapshot(state), before = snapshot.st;
      if (!step || typeof step.kind !== 'string' || own(step, 'scope')) throw new Error(where + ': 步骤格式无效');
      const version = snapshot.version;
      if (version === 2 && !['lemma','operator'].includes(step.kind) && (!step.rule || typeof step.rule !== 'object' || Array.isArray(step.rule)))
        throw new Error(where + ': v2 步骤必须使用显式 rule 对象');
      let children = [], info,composition;
      if(version===2&&(step.kind==='operator'||step.kind==='lemma'||step.rule?.type==='count-refutation'||step.rule?.type==='cases')){
        composition=Composition.describe(step,snapshot,ctx,registry,split=>{
          const values=Cases.validateSplit(ctx,snapshot,split);
          return values&&{values,domain:values.map(v=>Cases.assumptionsFor(split,v).map(Composition.asProp))};
        });
        if(!composition)throw new Error(where+': 未注册算子或组合契约无效');
        if(composition.type!=='atomic'){
          if(composition.children.length!==composition.domain.length)throw new Error(where+': 子证明未完整覆盖授权假设');
          const base=composition.type==='cases'?childScope(scope,'step',index):childScope(scope,composition.scopeKind,index);
          for(let i=0;i<composition.domain.length;i++){
            yield checkpoint('composition-child',scope,0,index);
            const childPath=composition.type==='cases'?childScope(base,'case',i):composition.domain.length===1?base:childScope(base,'alternative',i);
            const child=yield* replayNodeAt(ctx,composition.children[i],state,composition.type==='refute'?{type:'refute'}:
              {type:'goal',target:{prop:composition.claims[0].prop}},composition.domain[i].map(Composition.assumption),childPath,depth+1);
            if(child.error||child.status==='open'||composition.type==='refute'&&child.status!=='refuted')throw new Error(child.error||where+': 子证明未完成');
            children.push({...child,value:composition.values?.[i]??i});
          }
          if(composition.type==='cases'&&children.every(c=>c.status==='refuted'))throw new Error(where+': 公共结论分类不能排除全部分支');
        }
      } else if (step.kind === 'lemma') {
        if (version === 2 && own(step, 'conclusions')) throw new Error(where + ': v2 引理只能回传指定字面量');
        if (!validLiteral(step, ctx.n || ctx.N * ctx.N) || before[step.cell] !== UNK) throw new Error(where + ': 引理格无效或已被赋值');
        const node = version === 1 ? step.subproof : step.proof;
        if (!node) throw new Error(where + ': 引理缺少子证明');
        yield checkpoint('lemma-entry', scope, 0, index);
        const child = yield* replayNodeAt(ctx, node, state, { type: 'refute' },
          [{ kind: 'cell', cell: step.cell, val: 1 - step.val }], childScope(scope, 'lemma', index), depth + 1);
        if (child.error || child.status !== 'refuted') throw new Error(child.error || where + ': 引理子证明未真实反驳');
        children = [child];
      } else if (step.kind === 'derive' && version === 1 && legacyCases.has(step.rule?.type)) {
        info = yield* inspectLegacyCases(step.rule, ctx, state, childScope(scope, 'step', index), depth);
        if (!info || !sameCountConclusions(info.conclusions, step.conclusions)) throw new Error(where + ': 雷数分类或公共结论不成立');
        children = info.children;
      }
      const atomicStep = version === 1 && step.kind === 'bound' && Array.isArray(step.conclusions) && !step.conclusions.length
        ? Object.fromEntries(Object.entries(step).filter(([key]) => key !== 'conclusions')) : step;
      yield checkpoint('step-inspect', scope, 1, index);
      const effect = children.length ? bindCertificateInspector(() => ({ facts: step.kind==='operator'?
        composition.claims.map(c=>({kind:'prop',id:c.id,content:c.prop})):step.rule?.type==='count-refutation'?
        [{kind:'bound',id:step.id,content:step.bound}]:[], assignments: assignmentsOf(step),
        refs: [], reads: [], resolved: [], provider: 'certificate', variant: composition?.type|| (step.kind === 'lemma' ? 'lemma' : 'cases'), trust: 'atomic' }))(ctx, state, step)
        : inspectOperator(ctx, state, atomicStep);
      if (!effect) {
        let diagnostic = null;
        if (version === 1 && step.kind === 'derive') {
          yield checkpoint('step-diagnostic', scope, 1, index);
          diagnostic = Rules.verifyDerive(ctx, step, before, boundMap(state));
        }
        throw new Error(where + ': ' + (diagnostic || factTypes.get(step.kind)?.error || '推导、结论或引用不成立'));
      }
      yield checkpoint('step-commit', scope, 0, index);
      const next = State.commitChecked(state, effect);
      if (!next) throw new Error(where + ': 受检效果提交失败');
      state = next;
      yield checkpoint('step-trace', scope, 0, index);
      trace.push({ index, step, scope, version, before, after: State.snapshot(state).st,
        premises: effect.resolved || effect.premises || [], reads: effect.reads || [], refs: effect.refs || [],
        facts: effect.facts || [], provider: effect.provider, variant: effect.variant, trust: effect.trust,
        children: children.map(child => ({ value: child.value, trace: child.trace, status: child.status })) });
    }
    return { state, trace };
  }

  function* replayNodeAt(ctx, node, initial, objective, expectedAssumptions, scope, depth, legacyCount = false) {
    let state = initial, trace;
    try {
      yield checkpoint('node-entry', scope);
      if (depth > 128) throw new Error('证明超过递归校验资源限制');
      const entry = State.snapshot(initial);
      if (!entry || !objective || !['goal', 'refute'].includes(objective.type)) throw new Error('回放入口或目标无效');
      const decoded = decodeNode(node, entry.version, objective, expectedAssumptions, scope, legacyCount);
      const err = yield* importsError(initial, decoded.imports, scope);
      if (err) throw new Error(err);
      yield checkpoint('node-fork', scope);
      state = State.forkState(initial, stateAssumptions(decoded.assumptions), { scope, imports: decoded.imports });
      if (!state) throw new Error(scope + ': 无法创建授权分支');
      yield checkpoint('node-assumptions', scope);
      trace = { scope, version: entry.version, before: entry.st, imports: decoded.imports, assumptions: decoded.assumptions,
        assumed: State.snapshot(state).st, steps: [], finish: decoded.finish && { ...decoded.finish }, status: 'open',
        ...(objective.target?{target:copy(objective.target)}:{}) };
      const immediate = decoded.assumptions.some(a => a.kind === 'cell' && entry.st[a.cell] !== UNK && entry.st[a.cell] !== a.val);
      if (immediate && decoded.finish?.type !== 'conflict') throw new Error(scope + ': 反设与当前赋值直接矛盾，但未以 assume-conflict 结束');
      if (immediate && decoded.finish.conflict?.type !== 'assume-conflict') throw new Error(scope + ': 授权假设冲突必须显式结束');
      const replay = yield* replaySteps(ctx, node.steps, state, scope, depth);
      state = replay.state; trace.steps = replay.trace;
      yield checkpoint('node-terminal', scope, 1);
      let status;
      if (decoded.finish?.type === 'goal') {
        if (objective.type !== 'goal' || !objective.target || !holdsTarget(state,objective.target))
          throw new Error(scope + ': 直接证明结束时未推出目标结论');
        if (legacyCount && Operators.getConflict(ctx, state))
          throw new Error(scope + ': 分类分支存在真实矛盾，必须显式以矛盾结束');
        status = 'proved';
      } else if (decoded.finish?.type === 'conflict') {
        const conflictError = checkConflict(ctx, decoded.finish.conflict, state, initial, decoded.assumptions, node.steps, legacyCount);
        if (conflictError) throw new Error(scope + ': ' + conflictError);
        yield checkpoint('terminal-resolve', scope, 1);
        const resolved = checkAtomicConflict(ctx, state, decoded.finish.conflict);
        if (resolved) trace.finish.conflict = { ...decoded.finish.conflict, ...resolved };
        status = 'refuted';
      } else if (entry.version === 2 && decoded.finish?.type === 'cases-refuted') {
        const children = yield* replayCases(ctx, state, decoded.finish, null, scope, depth);
        yield checkpoint('cases-refuted', scope, 1);
        if (children.some(child => child.status !== 'refuted')) throw new Error(scope + ': 分类终端没有反驳所有分支');
        trace.children = children.map(child => ({ value: child.value, trace: child.trace, status: child.status }));
        status = 'refuted';
      } else throw new Error(scope + ': 证明节点未以合法终端结束');
      yield checkpoint('node-result', scope);
      trace.after = State.snapshot(state).st; trace.status = status;
      return { status, state, trace };
    } catch (error) {
      return { status: 'open', state, trace, error: error.message || String(error) };
    }
  }

  function* replayNodeIterator(ctx, node, initial, objective, expectedAssumptions) {
    yield checkpoint('replay-entry');
    const entry = State.snapshot(initial);
    const formatError = yield* inspectEncoding(node, entry?.version);
    if (formatError) return { status: 'open', state: initial, trace: null, error: formatError };
    yield checkpoint('replay-scope');
    const parent = entry?.scope;
    if (typeof node?.scope !== 'string' || node.scope !== parent && !node.scope.startsWith(parent + '/'))
      return { status: 'open', state: initial, trace: null, error: '内部回放节点不在入口树路径下' };
    return yield* replayNodeAt(ctx, node, initial, objective, expectedAssumptions, node.scope, 0);
  }
  function replayNode(ctx, node, initial, objective, expectedAssumptions) {
    const result = drainReplay(objective?.type==='segment'?replaySegmentIterator(ctx,node,initial,objective,expectedAssumptions):replayNodeIterator(ctx, node, initial, objective, expectedAssumptions));
    return { ...result, trace: copy(result.trace) };
  }
  function* replaySegmentIterator(ctx,node,initial,objective,expected){
    try{
      yield checkpoint('segment-entry');const snap=State.snapshot(initial);
      if(snap?.version!==2||node?.scope!==snap.scope||node.imports?.length!==0||node.assumptions?.length!==0||expected?.length!==0||
        !Array.isArray(node.steps)||node.finish?.type!=='goal'||Object.keys(node.finish).length!==1)throw new Error('顺序片段不能导入假设或改变入口作用域');
      const error=yield* inspectEncoding(node,2);if(error)throw new Error(error);
      const replay=yield* replaySteps(ctx,node.steps,initial,snap.scope,0);
      if(objective.target&&!holdsTarget(replay.state,objective.target))throw new Error('顺序片段未建立指定目标');
      return {status:'proved',state:replay.state,trace:{scope:snap.scope,version:2,before:snap.st,assumed:snap.st,after:State.snapshot(replay.state).st,
        assumptions:[],imports:[],steps:replay.trace,finish:{type:'goal'},target:copy(objective.target)}};
    }catch(error){return {status:'open',state:initial,trace:null,error:error.message||String(error)};}
  }

  function* replayHandleIterator(ctx, node, initial, objective, expectedAssumptions) {
    yield checkpoint('handle-version');
    if (State.snapshot(initial)?.version !== 2) return { status: 'open', state: initial, trace: null,
      error: '可恢复回放只接受 v2 状态；v1 使用同步兼容入口' };
    const ownedNode = yield* copyReplayInput(node);
    const ownedObjective = yield* copyReplayInput(objective);
    const ownedAssumptions = yield* copyReplayInput(expectedAssumptions);
    const result = yield* (ownedObjective?.type==='segment'?replaySegmentIterator(ctx,ownedNode,initial,ownedObjective,ownedAssumptions):
      replayNodeIterator(ctx, ownedNode, initial, ownedObjective, ownedAssumptions));
    if (result.trace) result.trace = yield* copyReplayInput(result.trace, new WeakSet(), { left: 100000 }, 0, 'trace');
    yield checkpoint('replay-publish');
    return result;
  }

  // Each checkpoint pays for the action immediately following it. A paused
  // iterator retains the next action, not an estimate of a future whole replay.
  function createReplayHandle(ctx, node, initial, objective, expectedAssumptions) {
    const iterator = replayHandleIterator(ctx, node, initial, objective, expectedAssumptions);
    const domain = { type: 'replay', version: 2, scope: node?.scope, atomicCheckPreemption: false };
    const counters = { work: 0, checks: 0, dispatches: 0, pauses: 0, maxDispatchWork: 0, atomicCheckPreemption: false };
    let pending, session, record, result, closed = false, reason = 'running';
    const stats = () => ({ ...counters, recordId: record?.id ?? null, exhausted: record?.exhausted === true,
      stopReason: reason, resultStatus: result?.status ?? null, checkpoint: pending?.value && { ...pending.value } });
    function finish(value, stopReason = 'done') {
      closed = true; pending = null; reason = stopReason;
      result = Object.freeze(value);
      if (record) { record.exhausted = stopReason === 'done'; record.stopReason = stopReason; }
      iterator.return();
      return { status: 'done', result };
    }
    function close(stopReason = 'consumer-close') {
      if (closed) return;
      if (typeof session?.reasons?.add === 'function') session.reasons.add(stopReason);
      finish({ status: 'open', state: initial, trace: null, error: '回放已停止：' + stopReason }, stopReason);
    }
    function pause() {
      counters.pauses++; reason = 'paused';
      if (record) record.stopReason = reason;
      return { status: 'paused' };
    }
    function stopReason(current) {
      return current.cancelled ? 'cancelled' : current.deadline !== undefined && Date.now() >= current.deadline ? 'deadline' : 'total-budget';
    }
    function take(current, slice, action) {
      if (typeof current.take === 'function') return current.take(action.work, action.checks, slice);
      if (current.workLeft !== undefined && current.workLeft < action.work ||
          current.checksLeft !== undefined && current.checksLeft < action.checks) return false;
      if (current.workLeft !== undefined) current.workLeft -= action.work;
      if (current.checksLeft !== undefined) current.checksLeft -= action.checks;
      slice.workLeft -= action.work; slice.checksLeft -= action.checks;
      return true;
    }
    return { get recordId() { return record?.id ?? null; }, domain: { ...domain }, stats, close,
      advance(slice, current = session || {}) {
        if (closed) return { status: 'done', result };
        if (!current || typeof current !== 'object' || Array.isArray(current) || session && session !== current)
          return finish({ status: 'open', state: initial, trace: null, error: '回放必须使用同一个共享 session' }, 'invalid-session');
        session = current;
        if (!record) {
          record = typeof current.register === 'function' ? current.register({ ...domain })
            : { id: null, domain: { ...domain }, exhausted: false, stopReason: 'running' };
          if (!record) return finish({ status: 'open', state: initial, trace: null, error: '回放记录注册失败' }, 'invalid-session');
          if (typeof current.register !== 'function') {
            if (!Array.isArray(current.records)) current.records = [];
            current.records.push(record);
          }
          Object.assign(record, counters);
        }
        if (slice === undefined) slice = { workLeft: current.quantum ?? 256, checksLeft: current.checkQuantum ?? 16 };
        if (!slice || typeof slice !== 'object' || Array.isArray(slice) ||
            !Number.isSafeInteger(slice.workLeft) || slice.workLeft < 0 || !Number.isSafeInteger(slice.checksLeft) || slice.checksLeft < 0)
          return finish({ status: 'open', state: initial, trace: null, error: '回放工作片格式无效' }, 'invalid-slice');
        counters.dispatches++;
        const startWork = counters.work;
        try {
          while (true) {
            if (current.cancelled || current.deadline !== undefined && Date.now() >= current.deadline) {
              close(stopReason(current)); return { status: 'done', result };
            }
            if (!pending) pending = iterator.next();
            if (pending.done) return finish(pending.value);
            const action = pending.value;
            if (current.workLeft !== undefined && current.workLeft < action.work ||
                current.checksLeft !== undefined && current.checksLeft < action.checks) {
              close('total-budget'); return { status: 'done', result };
            }
            if (slice.workLeft < action.work || slice.checksLeft < action.checks) return pause();
            if (!take(current, slice, action)) { close(stopReason(current)); return { status: 'done', result }; }
            counters.work += action.work; counters.checks += action.checks;
            reason = 'running'; record.stopReason = reason;
            pending = iterator.next();
          }
        } catch (error) {
          return finish({ status: 'open', state: initial, trace: null, error: error.message || String(error) }, 'error');
        } finally {
          counters.maxDispatchWork = Math.max(counters.maxDispatchWork, counters.work - startWork);
          Object.assign(record, counters);
          if (typeof current.maxDispatchWork === 'number') current.maxDispatchWork = Math.max(current.maxDispatchWork, counters.work - startWork);
        }
      },
    };
  }

  function replayLegacyBranch(ctx, node, initial, objective, expectedAssumptions) {
    try {
      if (State.snapshot(initial)?.version !== 1 || !assumptionsMatch(node?.assumptions, expectedAssumptions) ||
          !Array.isArray(node.imports) || node.imports.length || !node.finish ||
          own(node, 'version') && node.version !== 1) throw new Error('v1 内部回放包装无效');
      const parent = State.snapshot(initial).scope, scope = node.scope;
      if (typeof scope !== 'string' || scope !== parent && !scope.startsWith(parent + '/')) throw new Error('内部节点树路径无效');
      if (!['goal', 'conflict'].includes(node.finish.type)) throw new Error('v1 内部包装不能隐式承载嵌套分类终端');
      const count = expectedAssumptions.length === 1 && expectedAssumptions[0].kind === 'count';
      const decoded = { steps: node.steps, ...(expectedAssumptions[0]?.kind === 'cell'
        ? { assume: { cell: expectedAssumptions[0].cell, val: expectedAssumptions[0].val } } : {}),
        conflict: node.finish.type === 'conflict' ? node.finish.conflict : null };
      const formatError = encodingError(decoded, 1);
      if (formatError) throw new Error(formatError);
      const result = drainReplay(replayNodeAt(ctx, decoded, initial, objective, expectedAssumptions, scope, 0, count));
      return { ...result, trace: copy(result.trace) };
    } catch (error) { return { status: 'open', state: initial, trace: null, error: error.message || String(error) }; }
  }

  function verifySteps(ctx, steps, branch, path = '步骤') {
    try {
      const data = branchData.get(branch);
      if (!data) return path + ': 兼容分支格式无效';
      const formatError = encodingError({ steps }, State.snapshot(data.initial)?.version || 1);
      if (formatError) return path + ': ' + formatError;
      let state = data.initial || State.createState(ctx, data.steps.length ? data.base : branch.st, { scope: 'root', version: 1 });
      if (data.steps.length) state = drainReplay(replaySteps(ctx, data.steps, state, State.snapshot(state).scope, 0)).state;
      if (!sameCells(State.snapshot(state).st, branch.st)) return path + ': 分支赋值与步骤回放不一致';
      const result = drainReplay(replaySteps(ctx, steps, state, State.snapshot(state).scope, 0));
      for (const step of steps) branch.apply(step);
      branch.trace = copy(result.trace);
      return null;
    } catch (error) { return path + ': ' + (error.message || String(error)); }
  }

  function* inspectLegacyCases(rule, ctx, initial, scope, depth) {
    yield checkpoint('legacy-cases', scope, 1);
    const st = State.snapshot(initial).st, n = ctx.n || ctx.N * ctx.N;
    if (!legacyCases.has(rule?.type) || !ctx.triple || !rule.target || !validLiteral({ cell: rule.target.cell, val: rule.target.value }, n) ||
        st[rule.target.cell] !== UNK || ctx.multi || ctx.liar || ctx.wall || !validCells(rule.shared, n)) return null;
    let info;
    if (rule.type === 'cell-count-cases') {
      if (rule.shared.length !== 1 || st[rule.shared[0]] !== UNK) return null;
      info = { shared: rule.shared, counts: [0, 1], selfTarget: rule.shared[0] === rule.target.cell };
    } else if (rule.type === 'group-count-cases') {
      if (rule.shared.length < 2 || rule.shared.length > 4 || rule.shared.some(c => st[c] !== UNK) || !Array.isArray(rule.premises)) return null;
      if (rule.premises.some(s => s.kind !== 'bound' || s.conclusions !== undefined)) return null;
      const premiseState = State.createState(ctx, st, { scope, version: 1 });
      const checked = yield* replaySteps(ctx, rule.premises, premiseState, scope, depth), prior = boundMap(checked.state);
      const low = Count.read(rule.lower, ctx, st, prior), high = Count.read(rule.upper, ctx, st, prior);
      if (!low || !high || !['min', 'exact'].includes(low.side) || !['max', 'exact'].includes(high.side) ||
          !sameCells(low.cells, rule.shared) || !sameCells(high.cells, rule.shared) || high.value - low.value < 1 || high.value - low.value > 2) return null;
      info = { shared: rule.shared, counts: Array.from({ length: high.value - low.value + 1 }, (_, i) => low.value + i) };
    } else {
      if (!Array.isArray(rule.clues) || rule.clues.length !== 2 || rule.clues[0] === rule.clues[1]) return null;
      const sources = rule.clues.map(cell => Count.physicalClue(ctx, st, cell));
      if (sources.some(s => !s)) return null;
      const shared = sources[0].cells.filter(c => sources[1].cells.includes(c));
      if (!shared.length) return null;
      const exclusive = sources.map(s => s.cells.filter(c => !shared.includes(c)));
      const low = Math.max(0, ...sources.map((s, i) => s.need - exclusive[i].length));
      const high = Math.min(shared.length, ...sources.map(s => s.need));
      if (high < low || !sameCells(rule.shared, shared)) return null;
      info = { sources, shared, exclusive, counts: Array.from({ length: high - low + 1 }, (_, i) => low + i) };
    }
    if (!Array.isArray(rule.cases) || rule.cases.length !== info.counts.length) return null;
    const children = [];
    for (let index = 0; index < info.counts.length; index++) {
      yield checkpoint('legacy-case-entry', scope, 0, index);
      const item = rule.cases[index];
      if (item?.count !== info.counts[index] || !Array.isArray(item.steps) || item.steps.length > 100 ||
          ['assume', 'assumptions', 'imports', 'scope', 'finish'].some(key => own(item, key))) return null;
      const result = yield* replayNodeAt(ctx, { steps: item.steps, conflict: item.conflict }, initial, { type: 'goal', target: rule.target },
        [{ kind: 'count', cells: info.shared, value: item.count }], childScope(scope, 'case', index), depth + 1, true);
      if (result.error || result.status === 'open') return null;
      children.push({ value: item.count, ...result });
    }
    if (children.every(child => child.status === 'refuted')) return null;
    return { ...copy(info), conclusions: [{ cell: rule.target.cell, val: rule.target.value }], children };
  }

  function verifyOverlapBranch(ctx, initial, shared, count, steps, target, conflict = null) {
    try {
      if (!validCells(shared, initial.length) || !Number.isInteger(count) || count < 0 || count > shared.length ||
          !Array.isArray(steps) || steps.length > 100 || encodingError({ steps, conflict }, 1)) return null;
      const entry = State.createState(ctx, initial, { scope: 'root', version: 1 });
      const result = drainReplay(replayNodeAt(ctx, { steps, conflict }, entry, { type: 'goal', target },
        [{ kind: 'count', cells: shared, value: count }], 'root/case:0', 0, true));
      if (result.error || result.status === 'open') return null;
      const st = initial.slice(), values = State.snapshot(result.state).st;
      values.forEach((val, cell) => { st[cell] = val; });
      return { st, bounds: boundMap(result.state) };
    } catch (_) { return null; }
  }

  function inspectOverlapCases(rule, ctx, st) {
    try {
      if (encodingError(rule, 1)) return null;
      const result = drainReplay(inspectLegacyCases(rule, ctx, State.createState(ctx, st, { scope: 'root', version: 1 }), 'root/step:0', 0));
      if (!result) return null;
      const { children, ...info } = result;
      return copy(info);
    } catch (_) { return null; }
  }

  return { registry,inspectOperator,generateOperators:(ctx,state,objective,session)=>Operators.generateOperators(ctx,state,objective,session,registry),
    createConflictHandle:(ctx,state,session)=>Operators.createConflictHandle(ctx,state,session,registry),
    verifyProof, pruneDirect, directGoalSteps, replayNode, createReplayHandle, replayLegacyBranch, verifyOverlapBranch, inspectOverlapCases, createBranch, verifySteps, applyAssignments,
    cardCount, planCountCards, planProofCards, traceComplexity, nodeComplexity, proofComplexity,
    wallCardPlan:(ctx,before,step)=>WallReadable.inspect(ctx,before,step)||WallEnumeration.inspect(ctx,before,step)?null:WallCardPlan.plan(ctx,before,step) };
  }
  return {...createRuntime(),createRuntime};
});
