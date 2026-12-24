/* Attainable clue counts and forward bounds for small sets of cells. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintCountBoundsCore = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const UNK = -1, MINE = 1;
  const MAX_GROUP = 8, MAX_ROUNDS = 12, MAX_WORK = 60000;
  // Discovery budgets, independent of the number and size of full groups.
  const FULL_GROUP_FACT_WORK = 4096, FULL_GROUP_FACT_LIMIT = 160,
    FULL_GROUP_ROUTE_WORK = 4096, FULL_GROUP_PARTITION_WORK = 8192;

  // Reachable sums of a group of unknown cells. The same cell weighs the same
  // in both clues, so the shared group can be projected and intersected.
  const clueWeight = (ctx, cell) => E.mineWeight(Math.floor(cell / ctx.N), cell % ctx.N, ctx.multi);
  function groupSums(ctx, cells) {
    if (!ctx.multi) return Array.from({ length: cells.length + 1 }, (_, i) => i);
    let twos = 0;
    for (const cell of cells) if (clueWeight(ctx, cell) === 2) twos++;
    // A single 1-point cell fills the gaps between all adjacent even sums.
    return twos === cells.length ? Array.from({ length: twos + 1 }, (_, i) => 2 * i)
      : Array.from({ length: cells.length + twos + 1 }, (_, i) => i);
  }
  function numericClueInfo(ctx, st, clue) {
    let known = 0;
    const cells = [];
    for (const i of ctx.adj[clue.cell]) {
      if (st[i] === MINE) known += clueWeight(ctx, i);
      else if (st[i] === UNK) cells.push(i);
    }
    const allowed = ctx.liar ? [clue.value - 1, clue.value + 1].filter(v => v >= 0) : [clue.value];
    const sums = groupSums(ctx, cells);
    const need = sums.filter(v => E.clueMatches(clue.value, known + v, ctx.liar));
    return { cells, known, allowed, sums, need };
  }

  const bits = cells => cells.reduce((m, cell) => m | (1n << BigInt(cell)), 0n);
  const members = mask => {
    const cells = [];
    while (mask) {
      const bit = mask & -mask;
      cells.push(bit.toString(2).length - 1);
      mask ^= bit;
    }
    return cells;
  };
  const fits = (small, large) => (small & large) === small;
  const opposite = side => side === 'min' ? 'max' : 'min';
  const isSide = side => side === 'min' || side === 'max' || side === 'exact';
  const makeFact = (cells, side, value) => ({ cells, side, value });
  const disjointUnion = list => {
    let union = 0n;
    for (const p of list) {
      const s = bits(p.cells);
      if (union & s) return null;
      union |= s;
    }
    return union;
  };
  function validCells(cells, n) {
    if (!Array.isArray(cells) || !cells.length || cells.length > n) return false;
    for (let i = 0; i < cells.length; i++) {
      const c = cells[i];
      if (!Number.isInteger(c) || c < 0 || c >= n || (i && cells[i - 1] >= c)) return false;
    }
    return true;
  }
  function physicalClue(ctx, st, cell) {
    if (ctx.multi || ctx.liar || ctx.cancellation || ctx.cross) return null;
    const clue = ctx.clues.find(c => c.cell === cell);
    if (!clue || !Number.isInteger(clue.value) ||
        (ctx.wall ? !E.WALL_VALUES.includes(clue.value) : clue.value < 0 || clue.value > 8)) return null;
    const cells = ctx.adj[cell].filter(i => st[i] === UNK);
    const known = ctx.adj[cell].filter(i => st[i] === MINE).length;
    const count = ctx.wall ? E.wallCount(clue.value) : clue.value, need = count - known;
    return cells.length && need >= 0 && need <= cells.length ? { cells, need, known, count, clue } : null;
  }
  function squareCells(st, block) {
    return block && !block.some(i => st[i] === MINE) ? block.filter(i => st[i] === UNK) : [];
  }

  // Evidence refs are verified on the board. Other refs can only point to a
  // bound previously established in this proof node.
  function read(ref, ctx, st, established) {
    if (!ref) return null;
    if (ref.kind === 'bound') return established.get(ref.id) || null;
    if (ref.kind === 'clue' && isSide(ref.side)) {
      const source = physicalClue(ctx, st, ref.cell);
      if (source) return makeFact(source.cells, ref.side, source.need);
    }
    if (ref.kind === 'quad' && ctx.quad) {
      const cells = squareCells(st, E.quadBlock(ctx.N, ref.top));
      if (cells.length) return makeFact(cells, 'min', 1);
    }
    if (ref.kind === 'triple' && ctx.triple && Array.isArray(ref.cells)) {
      if(ref.cells.length!==3||new Set(ref.cells).size!==3||ref.cells.some(c=>!Number.isInteger(c)||c<0||c>=st.length))return null;
      if(!layoutBlocks.has(ctx))layoutBlocks.set(ctx,new Map(E.tripleBlocks(ctx.N).map(b=>[bits(b).toString(),b])));
      const block=layoutBlocks.get(ctx).get(bits(ref.cells).toString());
      if (!block) return null;
      const cells = block.filter(c => st[c] === UNK).sort((a, b) => a - b);
      const known = block.filter(c => st[c] === MINE).length;
      const value = Math.min(cells.length, 2 - known);
      return cells.length && value >= 0 ? makeFact(cells, 'max', value) : null;
    }
    if (ref.kind === 'domino-run' && ctx.domino && Array.isArray(ref.cells)) {
      if(ref.cells.length!==3||new Set(ref.cells).size!==3||ref.cells.some(c=>!Number.isInteger(c)||c<0||c>=st.length))return null;
      if(!dominoRunBlocksCache.has(ctx))dominoRunBlocksCache.set(ctx,new Map(E.dominoRunBlocks(ctx.N).map(b=>[bits(b).toString(),b])));
      const block=dominoRunBlocksCache.get(ctx).get(bits(ref.cells).toString());
      if (!block) return null;
      const cells = block.filter(c => st[c] === UNK).sort((a, b) => a - b);
      const known = block.filter(c => st[c] === MINE).length;
      // Three cells cannot all be mines under [D]: the center would have two
      // orthogonal mine partners. With known mines already on the block the
      // residual capacity is 2-known, capped by the unknown cell count.
      const value = Math.min(cells.length, 2 - known);
      return cells.length && value >= 0 ? makeFact(cells, 'max', value) : null;
    }
    if (ref.kind === 'total' && Number.isInteger(ctx.total)) {
      const cells = [];
      let remaining = ctx.total;
      for (let i = 0; i < st.length; i++) {
        if (st[i] === UNK) cells.push(i);
        else if (st[i] === MINE) remaining--;
      }
      if (cells.length && remaining >= 0 && remaining <= cells.length) return makeFact(cells, 'max', remaining);
    }
    if (ref.kind === 'capacity' && validCells(ref.cells, st.length)) {
      return makeFact(ref.cells, 'max', ref.cells.length);
    }
    return null;
  }

  // Check identities on sets, not the numerical claims of the search.
  function countComparison(comparison, ctx, st, established) {
    const lowerRefs = Array.isArray(comparison.lower) ? comparison.lower : [comparison.lower];
    const upperRefs = Array.isArray(comparison.upper) ? comparison.upper : [comparison.upper];
    const lower = lowerRefs.map(r=>read(r,ctx,st,established)), upper=upperRefs.map(r=>read(r,ctx,st,established));
    if (lower.some(p=>!p || !['min','exact'].includes(p.side)) || upper.some(p=>!p || !['max','exact'].includes(p.side)) ||
        lower.reduce((n,p)=>n+p.value,0)!==upper.reduce((n,p)=>n+p.value,0)) return null;
    const difference=new Map();
    upper.forEach(p=>p.cells.forEach(c=>difference.set(c,(difference.get(c)||0)+1)));
    lower.forEach(p=>p.cells.forEach(c=>difference.set(c,(difference.get(c)||0)-1)));
    const low=[...difference].filter(([,k])=>k>0), high=[...difference].filter(([,k])=>k<0);
    return low.length===1 && high.length===1 && low[0][1]===1 && high[0][1]===-1 ? {low:low[0][0],high:high[0][0]} : null;
  }

  function jointExclusion(ctx,st,cells,excluded=[]) {
    if(!ctx.triple || cells.length!==2 || cells.some(c=>st[c]!==UNK) || excluded.some(c=>!ctx.clues.some(q=>q.cell===c)))return null;
    const values=st.slice(),trace=[];cells.forEach(c=>values[c]=MINE);
    const triples=E.tripleBlocks(ctx.N);
    const refs=[...triples.filter(b=>b.some(c=>st[c]===MINE)&&b.some(c=>cells.includes(c))).map(cells=>({kind:'triple',cells})),
      ...ctx.clues.filter(c=>!excluded.includes(c.cell)).map(c=>({kind:'clue',cell:c.cell})),...triples.map(cells=>({kind:'triple',cells}))];
    for(let round=0;round<st.length;round++) {
      let changed=false;
      for(const ref of refs) {
        const group=ref.kind==='clue'?ctx.adj[ref.cell]:ref.cells,quota=ref.kind==='clue'?ctx.clues.find(c=>c.cell===ref.cell).value:2;
        const mines=group.filter(c=>values[c]===MINE).length,unknown=group.filter(c=>values[c]===UNK),remaining=quota-mines;
        if(remaining<0 || ref.kind==='clue'&&remaining>unknown.length) {
          const needed=new Set(group),used=[];
          for(const item of [...trace].reverse())if(item.cells.some(c=>needed.has(c))){used.push(item);(item.ref.kind==='clue'?ctx.adj[item.ref.cell]:item.ref.cells).forEach(c=>needed.add(c));}
          return {trace:used.reverse(),conflict:ref};
        }
        const val=remaining===0?0:ref.kind==='clue'&&remaining===unknown.length?1:UNK;
        if(val===UNK||!unknown.length)continue;
        trace.push({ref,cells:unknown,val,remaining});unknown.forEach(c=>values[c]=val);changed=true;
      }
      if(!changed)break;
    }
    return null;
  }

  function verify(step, ctx, st, established) {
    const { bound: b, rule } = step;
    if (ctx.multi || ctx.liar) return false;
    if (step.id !== established.size + 1 || !b || !rule || !isSide(b.side) ||
        !validCells(b.cells, st.length) || !Number.isInteger(b.value) || b.value < 0 || b.value > b.cells.length ||
        !Array.isArray(rule.from) || !rule.from.length || rule.from.length > st.length + 1) return false;
    if (ctx.wall && !(rule.type === 'remainder' && b.side === 'max' && b.value === 0 &&
        rule.from[0]?.kind === 'total' && rule.from.length > 1 &&
        rule.from.slice(1).every(ref => ref?.kind === 'clue' && ref.side === 'min'))) return false;
    const parents = Array.from(rule.from, ref => read(ref, ctx, st, established));
    if (parents.some(p => !p)) return false;
    const S = bits(b.cells);
    if (rule.type === 'source-cover') {
      if (b.side !== 'max' || parents.some(p => p.side !== 'max') || !Array.isArray(rule.replacements)) return false;
      const weights = new Map(), replaced = new Set();
      for (let i = 0; i < parents.length; i++) {
        const terms = new Map(parents[i].cells.map(c => [c, 1]));
        for (const r of rule.replacements.filter(r => r.index === i)) {
          if (replaced.has(i) || st[r.low] !== UNK || st[r.high] !== UNK || r.low === r.high || !terms.has(r.high)) return false;
          if (r.comparison) {
            const relation=countComparison(r.comparison,ctx,st,established);
            if (!relation || relation.low!==r.low || relation.high!==r.high) return false;
          } else {
            const trace = forwardRoute(ctx, st, r.low, r.high, established, MINE);
            if (!trace || JSON.stringify(trace) !== JSON.stringify(r.trace)) return false;
          }
          terms.delete(r.high); terms.set(r.low, (terms.get(r.low) || 0) + 1); replaced.add(i);
        }
        for (const [cell, weight] of terms) weights.set(cell, (weights.get(cell) || 0) + weight);
      }
      if (rule.replacements.some(r => !Number.isInteger(r.index) || r.index < 0 || r.index >= parents.length) || bits([...weights.keys()]) !== S) return false;
      let budget = parents.reduce((n, p) => n + p.value, 0), value = 0;
      for (const weight of [...weights.values()].sort((a, c) => a - c)) { if (budget < weight) break; budget -= weight; value++; }
      return value === b.value;
    }
    if (rule.type==='implication-cap') {
      return ctx.triple && b.side==='max' && b.value===1 && b.cells.length===2 &&
        st[rule.start]===UNK && st[rule.target]===UNK &&
        b.cells.includes(rule.start) && b.cells.includes(rule.target) && rule.start!==rule.target &&
        Array.isArray(rule.trace) && rule.trace.length && JSON.stringify(rule.trace)===JSON.stringify(forwardRoute(ctx,st,rule.start,rule.target,established));
    }
    if(rule.type==='joint-cap')return b.side==='max'&&b.value===1&&b.cells.length===2&&Array.isArray(rule.excluded)&&
      JSON.stringify(rule.exclusion)===JSON.stringify(jointExclusion(ctx,st,b.cells,rule.excluded))&&rule.exclusion!=null;
    if (rule.type === 'group-switch') {
      const [left, right] = parents;
      if (b.side !== 'max' || parents.length !== 2 || left.side !== 'max' || right.side !== 'max' ||
          left.value !== left.cells.length || (bits(left.cells) & bits(right.cells)) || (bits(left.cells) | bits(right.cells)) !== S ||
          b.value !== Math.max(left.value, left.value - 1 + right.value) || !Array.isArray(rule.routes) || rule.routes.length !== right.cells.length) return false;
      return rule.routes.every((r, i) => r.cell === right.cells[i] && JSON.stringify(r.trace) ===
        JSON.stringify(forwardRoute(ctx, st, left.cells, r.cell)) && Array.isArray(r.trace) && r.trace.length);
    }
    if (rule.type === 'tight') {
      return b.side === 'exact' && parents.length === 2 &&
        parents[0].side === 'min' && parents[1].side === 'max' &&
        parents.every(p => bits(p.cells) === S && p.value === b.value);
    }
    if (rule.type === 'reduce-known') {
      const [p] = parents;
      return parents.length === 1 && ['exact','min'].includes(p.side) && b.side === 'min' &&
        bits(p.cells.filter(c => st[c] === UNK)) === S &&
        b.value === p.value - p.cells.filter(c => st[c] === MINE).length;
    }
    if (rule.type === 'clique') {
      if (b.side !== 'max' || b.value !== 1 || b.cells.length < 2 ||
          parents.some(p => p.side !== 'max' || p.value > 1 || p.cells.length !== 2 || !fits(bits(p.cells), S))) return false;
      return b.cells.every((a, i) => b.cells.slice(i + 1).every(c => parents.some(p => p.cells.includes(a) && p.cells.includes(c))));
    }
    if (rule.type === 'source') {
      return parents.length === 1 && rule.from[0].kind === 'triple' && parents[0].side === b.side &&
        bits(parents[0].cells) === S && parents[0].value === b.value;
    }
    const sum = list => list.reduce((total, p) => total + p.value, 0);
    if (rule.type === 'sum') {
      return parents.every(p => p.side === b.side) && disjointUnion(parents) === S && b.value === sum(parents);
    }
    if (rule.type === 'partition-tight') {
      const [whole, ...caps] = parents;
      return b.side === 'exact' && whole.side === 'exact' && caps.length >= 2 &&
        caps.every(p => p.side === 'max') && disjointUnion(caps) === bits(whole.cells) &&
        sum(caps) === whole.value && caps.some(p => bits(p.cells) === S && p.value === b.value);
    }
    if (rule.type === 'remainder') {
      const [base, ...parts] = parents, whole = bits(base.cells), used = disjointUnion(parts);
      if (base.side !== b.side || parts.some(p => p.side !== 'exact' && p.side !== (b.side === 'exact' ? 'exact' : opposite(b.side))) || used === null ||
          (used & S) || !fits(used | S, whole)) return false;
      // For a lower bound all other cells must be paid for. For an upper
      // bound any uncounted cells can be dropped since mine counts are >= 0.
      if (b.side !== 'max' && (used | S) !== whole) return false;
      return b.value === base.value - sum(parts);
    }
    if (rule.type === 'intersection' && b.side === 'max' && parents.length >= 3) {
      const caps = parents.slice(0, -1), floor = parents.at(-1);
      if (rule.via !== 'exclusive' || !['min', 'exact'].includes(floor.side) || caps.some(p => p.side !== 'max')) return false;
      const masks = caps.map(p => bits(p.cells));
      if (new Set(masks).size !== masks.length) return false;
      const shared = masks.reduce((p, q) => p & q), union = masks.reduce((p, q) => p | q);
      // Each shared mine counts once per cap. A mine anywhere else in the
      // union counts at least once, even if it belongs to several caps.
      return shared === S && fits(bits(floor.cells), union ^ shared) &&
        b.value === Math.floor((sum(caps) - floor.value) / caps.length);
    }
    if (rule.type === 'intersection' && b.side === 'min' && parents.length === 3) {
      const [a, c, other] = parents, A = bits(a.cells), C = bits(c.cells);
      if (a.side !== 'min' || c.side !== 'min' || other.side !== 'max' || (A & C) !== S) return false;
      // m(A)+m(C)=m(A∪C)+m(A∩C)=m(A△C)+2m(A∩C).
      const difference = a.value + c.value - other.value, D = bits(other.cells);
      if (rule.via === 'union') return D === (A | C) && b.value === difference;
      if (rule.via === 'exclusive') return D === (A ^ C) && b.value === Math.ceil(difference / 2);
    }
    if(rule.type==='intersection'&&b.side==='min'&&parents.length>3&&rule.via==='exclusive') {
      const groups=parents.slice(0,-1),cap=parents.at(-1),masks=groups.map(p=>bits(p.cells));
      const shared=masks.reduce((a,c)=>a&c),union=masks.reduce((a,c)=>a|c);
      if(groups.some(p=>!['min','exact'].includes(p.side))||cap.side!=='max'||shared!==S||bits(cap.cells)!==(union^shared))return false;
      const seen=new Set();for(const p of groups)for(const c of p.cells.filter(c=>!b.cells.includes(c))){if(seen.has(c))return false;seen.add(c);}
      return b.value===Math.ceil((sum(groups)-cap.value)/groups.length);
    }
    return false;
  }

  function fill(ref, ctx, st, established) {
    const fact = read(ref, ctx, st, established);
    if (!fact) return null;
    const val = fact.side !== 'max' && fact.value === fact.cells.length ? MINE
      : fact.side !== 'min' && fact.value === 0 ? 0 : UNK;
    if (val === UNK || fact.cells.some(c => st[c] !== UNK && st[c] !== val)) return null;
    return fact.cells.filter(c => st[c] === UNK).map(cell => ({ cell, val }));
  }

  function proveBalancedCapacity(ctx,st,target) {
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall||target.value!==MINE)return null;
    let work=2000;const deadline=Date.now()+150;
    for(const clue of ctx.clues) {
      const q=physicalClue(ctx,st,clue.cell);if(!q?.cells.includes(target.cell))continue;
      const scope=q.cells.filter(c=>c!==target.cell);if(scope.length<3||scope.length>7)continue;
      const refs=[...ctx.clues.map(c=>({kind:'clue',cell:c.cell,side:'max'})),...E.tripleBlocks(ctx.N).map(cells=>({kind:'triple',cells}))];
      const sources=refs.map(ref=>({ref,p:read(ref,ctx,st)})).filter(s=>s.p&&s.p.value<s.p.cells.length&&s.p.cells.every(c=>scope.includes(c)));
      for(let a=0;a<sources.length;a++)for(let b=a+1;b<sources.length;b++)for(let c=b+1;c<sources.length;c++) {
        if(--work<0||Date.now()>deadline)return null;
        const selected=[sources[a],sources[b],sources[c]],weights=new Map();selected.forEach(s=>s.p.cells.forEach(cell=>weights.set(cell,(weights.get(cell)||0)+1)));
        if(weights.size!==scope.length)continue;
        const k=Math.max(...weights.values());if(k<2)continue;
        const extra=[...weights].flatMap(([cell,n])=>Array.from({length:k-n},()=>({kind:'capacity',cells:[cell]})));
        const budget=selected.reduce((n,s)=>n+s.p.value,0)+extra.length,value=Math.floor(budget/k);
        if(q.need-value!==1)continue;
        const steps=[{kind:'bound',id:1,bound:makeFact(scope,'max',value),rule:{type:'source-cover',from:[...selected.map(s=>s.ref),...extra],replacements:[]},presentation:{type:'balanced-capacity'}},
          {kind:'bound',id:2,bound:makeFact([target.cell],'min',1),rule:{type:'remainder',from:[{kind:'clue',cell:clue.cell,side:'min'},{kind:'bound',id:1}]},conclusions:[{cell:target.cell,val:1}]}];
        const prior=new Map();if(steps.every(s=>{const ok=verify(s,ctx,st,prior);if(ok)prior.set(s.id,s.bound);return ok;}))return {direct:true,assume:null,steps};
      }
    }
    return null;
  }

  function inspectTotalCapacity(rule,ctx,st) {
    if(rule?.type!=='total-triple-capacity'||!ctx.triple||ctx.multi||ctx.liar||ctx.wall||!Number.isInteger(ctx.total)||
      rule.target?.value!==1||st[rule.target.cell]!==UNK||!Array.isArray(rule.caps)||rule.caps.length>st.length)return null;
    const prior=new Map();
    for(const s of rule.caps){if(s.kind!=='bound'||s.conclusions!==undefined||!verify(s,ctx,st,prior))return null;prior.set(s.id,s.bound);}
    const cap=read(rule.from,ctx,st,prior),others=[];let known=0;
    for(let c=0;c<st.length;c++){if(st[c]===MINE)known++;else if(st[c]===UNK&&c!==rule.target.cell)others.push(c);}
    const remaining=ctx.total-known;
    return cap&&cap.side==='max'&&bits(cap.cells)===bits(others)&&remaining-cap.value===1?
      {cap,others,known,remaining,prior,conclusions:[{cell:rule.target.cell,val:1}]}:null;
  }
  function proveTotalCapacity(ctx,st,target) {
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall||!Number.isInteger(ctx.total)||target.value!==1)return null;
    const others=[];for(let c=0;c<st.length;c++)if(st[c]===UNK&&c!==target.cell)others.push(c);
    if(!others.length||others.length>MAX_GROUP)return null;
    const cap=tripleCapacity(ctx,st,others,0,true),rule={type:'total-triple-capacity',caps:cap.steps,from:cap.ref,target};
    const info=inspectTotalCapacity(rule,ctx,st);
    return info?{direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:info.conclusions}]}:null;
  }

  function prove(ctx, st, target) {
    const totalCapacity=proveTotalCapacity(ctx,st,target);if(totalCapacity)return totalCapacity;
    if (!ctx.clues.length || ctx.multi || ctx.liar || (ctx.wall && (ctx.total == null || target.value !== 0))) return null;
    const balanced=proveBalancedCapacity(ctx,st,target);if(balanced)return balanced;
    const exchange = proveCountComparisonCover(ctx, st, target) || proveCountExchange(ctx, st, target);
    if (exchange) return exchange;
    const saturated = !ctx.wall && proveSaturatedPartition(ctx, st, target);
    if (saturated) return saturated;
    const projected = proveProjectedCapacity(ctx,st,target);
    if(projected)return projected;
    const shared=proveSharedCapacity(ctx,st,target);if(shared)return shared;
    let work = MAX_WORK;
    const spend = () => --work >= 0;
    const make = (mask, side, value, ref, type, parents = [], via) => ({
      mask, side, value, ref, type, parents, via,
      cost: ref ? 0 : 1 + parents.reduce((s, p) => s + p.cost, 0),
    });
    // At the same proof cost prefer the argument that counts the whole union.
    const whole = t => t.type === 'intersection' && t.via === 'union';
    const better = (a, b) => !b || (a.value === b.value
      ? a.cost < b.cost || (a.cost === b.cost && whole(a) && !whole(b))
      : a.side === 'min' ? a.value > b.value : a.value < b.value);
    const lower = new Map(), seeds = [];
    const remember = (list, term) => {
      if (!better(term, list.get(term.mask))) return false;
      list.set(term.mask, term);
      return true;
    };
    let active = 0n;
    for (const clue of ctx.clues) {
      const source = physicalClue(ctx, st, clue.cell);
      if (!source) continue;
      const { cells: U, need } = source;
      const mask = bits(U);
      active |= mask;
      seeds.push({ U, cap: make(mask, 'max', need, { kind: 'clue', cell: clue.cell, side: 'max' }) });
      if (need) remember(lower, make(mask, 'min', need, { kind: 'clue', cell: clue.cell, side: 'min' }));
    }
    const targetBit = 1n << BigInt(target.cell);
    if (!ctx.wall && ctx.quad) for (const block of E.quadBlocks(ctx.N)) {
      const cells = squareCells(st, block), mask = bits(cells);
      if (mask & (active | targetBit)) remember(lower, make(mask, 'min', 1, { kind: 'quad', top: block[0] }));
    }
    const capacity = mask => {
      const cells = members(mask);
      return make(mask, 'max', cells.length, { kind: 'capacity', cells });
    };
    const emit = term => {
      const steps = [], seen = new Map();
      function ref(p) {
        if (p.ref) return p.ref;
        if (!seen.has(p)) {
          const from = p.parents.map(ref);
          const id = steps.length + 1;
          steps.push({
            kind: 'bound', id, bound: makeFact(members(p.mask), p.side, p.value),
            rule: { type: p.type, from, ...(p.via && { via: p.via }) },
          });
          seen.set(p, { kind: 'bound', id });
        }
        return seen.get(p);
      }
      const from = ref(term);
      const conclusions = members(term.mask).map(cell => ({ cell, val: target.value }));
      if (from.kind === 'bound') steps.at(-1).conclusions = conclusions;
      else steps.push({ kind: 'derive', rule: { type: 'count-fill', from }, conclusions });
      return { assume: null, direct: true, steps };
    };
    const choose = (terms, side) => {
      let best;
      for (const t of terms) {
        if (!(t.mask & targetBit) || (side === 'min' ? t.value !== members(t.mask).length : t.value !== 0)) continue;
        if (!best || t.cost < best.cost || (t.cost === best.cost && fits(best.mask, t.mask))) best = t;
      }
      return best;
    };

    const add = (index, key, term) => {
      if (!index.has(key)) index.set(key, []);
      index.get(key).push(term);
    };
    // Pack disjoint lower bounds within a mask. To exhaust a known budget
    // we can stop at the requested count; intersections need the best packing.
    function minPacker(terms, budget) {
      const byFirst = new Map(), cache = new Map();
      for (const p of terms) add(byFirst, p.mask & -p.mask, p);
      return function pack(mask, goal = Infinity) {
        if (cache.has(mask)) return cache.get(mask);
        let best;
        for (let left = mask; left && budget.left > 0; left &= left - 1n) {
          for (const p of byFirst.get(left & -left) || []) {
            if (--budget.left < 0) break;
            if (!fits(p.mask, mask)) continue;
            const rest = p.value < goal && p.mask !== mask && pack(mask ^ p.mask, goal - p.value);
            const term = rest ? make(p.mask | rest.mask, 'min', p.value + rest.value, null, 'sum', [p, rest]) : p;
            if (term.value >= goal) return term;
            if (better(term, best)) best = term;
          }
        }
        if (budget.left > 0) cache.set(mask, best);
        return best;
      };
    }
    const sumParts = p => p.type === 'sum' ? p.parents.flatMap(sumParts) : [p];
    const totalRef = { kind: 'total' };
    const remaining = target.value === 0 && read(totalRef, ctx, st);
    const totalCap = remaining?.value > 0 && make(bits(remaining.cells), 'max', remaining.value, totalRef);
    const overlapBudget = Math.floor(MAX_WORK / MAX_ROUNDS);
    const totalBudget = { left: overlapBudget };
    function totalRemainder(terms) {
      if (!totalCap || totalBudget.left <= 0) return null;
      const outside = totalCap.mask & ~targetBit;
      const candidates = terms.filter(p => fits(p.mask, outside));
      if (candidates.reduce((sum, p) => sum + p.value, 0) < totalCap.value) return null;
      const witness = minPacker(candidates, totalBudget)(outside, totalCap.value);
      return witness?.value === totalCap.value
        ? emit(make(totalCap.mask ^ witness.mask, 'max', 0, null, 'remainder', [totalCap, ...sumParts(witness)])) : null;
    }
    if (ctx.wall) return totalRemainder([...lower.values()]);
    const overlapUpper = new Map();
    if (ctx.triple) for (const { U } of seeds) for (const cap of tripleCliqueCaps(ctx, st, U)) {
      const parents = cap.rule.from.map(ref => {
        const p = read(ref, ctx, st);
        return make(bits(p.cells), 'max', p.value, ref);
      });
      remember(overlapUpper, make(bits(cap.bound.cells), 'max', 1, null, 'clique', parents));
    }
    if (ctx.triple) for (const cells of E.tripleBlocks(ctx.N)) {
      const ref = { kind: 'triple', cells };
      const bound = read(ref, ctx, st);
      if (!bound || bound.value === bound.cells.length || !(bits(bound.cells) & (active | targetBit))) continue;
      const source = make(bits(bound.cells), 'max', bound.value, ref);
      remember(overlapUpper, make(source.mask, 'max', source.value, null, 'source', [source]));
    }
    for (let round = 0; round < MAX_ROUNDS && work > 0; round++) {
      const snapshot = [...lower.values()];
      const directMine = target.value === MINE && choose(snapshot, 'min');
      if (directMine) return emit(directMine);
      const upper = new Map(overlapUpper);
      // Pack lower bounds in each clue's known complement. Only the <=8
      // neighbors of an actual clue are enumerated, never whole board subsets.
      for (const { U, cap } of seeds) {
        const cellBits = U.map(c => 1n << BigInt(c)), size = 1 << U.length;
        const global = Array(size).fill(0n), local = new Map();
        for (let m = 1; m < size; m++) {
          const bit = m & -m;
          global[m] = global[m ^ bit] | cellBits[31 - Math.clz32(bit)];
          local.set(global[m], m);
        }
        const groups = Array.from({ length: U.length }, () => []);
        for (const p of snapshot) {
          const m = local.get(p.mask);
          if (!m) continue;
          for (let i = 0; i < U.length; i++) if (m & (1 << i)) groups[i].push({ m, p });
        }
        const dp = [{ value: 0, cost: 0, parts: [] }];
        for (let m = 1; m < size; m++) {
          if (!spend()) return null;
          const bit = m & -m;
          let best = dp[m ^ bit];
          for (const { m: g, p } of groups[31 - Math.clz32(bit)]) {
            if ((m & g) !== g) continue;
            const rest = dp[m ^ g], value = p.value + rest.value, cost = 1 + p.cost + rest.cost;
            if (value > best.value || (value === best.value && cost < best.cost)) best = { value, cost, parts: [p, ...rest.parts] };
          }
          dp[m] = best;
        }
        for (let m = 1; m < size; m++) {
          const pack = dp[(size - 1) ^ m], value = cap.value - pack.value;
          if (value < 0 || value >= members(global[m]).length) continue;
          remember(upper, m === size - 1 ? cap : make(global[m], 'max', value, null, 'remainder', [cap, ...pack.parts]));
        }
      }
      const directSafe = target.value === 0 && choose(upper.values(), 'max');
      if (directSafe) return emit(directSafe);

      const remainder = totalRemainder(snapshot);
      if (remainder) return remainder;

      let changed = false;
      // Look at the target's groups first and keep other useful caps for
      // later deductions. Each arity has its own quota for groups and witnesses.
      const overlapWork = { left: overlapBudget };
      const outsideMin = minPacker(snapshot, overlapWork);
      const byBit = new Map();
      const aimed = p => target.value === 0 && (p.mask & targetBit) ? 1 : 0;
      const caps = [...upper.values()].sort((a, b) => aimed(b) - aimed(a) || a.value - b.value || a.cost - b.cost);
      let foundSafe = false;
      function tightenOverlap(groups, shared, union) {
        const limit = Math.min(...groups.map(p => p.value), members(shared).length);
        if (!limit) return;
        const witness = outsideMin(union ^ shared);
        if (!witness) return;
        const value = Math.floor((groups.reduce((total, p) => total + p.value, 0) - witness.value) / groups.length);
        if (value < 0 || value >= limit) return;
        const cap = make(shared, 'max', value, null, 'intersection', [...groups, witness], 'exclusive');
        if (remember(upper, cap) && remember(overlapUpper, cap)) {
          changed = true;
          if (value === 0 && aimed(cap)) foundSafe = true;
        }
      }
      for (const b of caps) {
        if (overlapWork.left <= 0 || (foundSafe && !aimed(b))) break;
        const peers = new Set();
        for (let mask = b.mask; mask; mask &= mask - 1n) {
          const bit = mask & -mask;
          for (const a of byBit.get(bit) || []) peers.add(a);
          add(byBit, bit, b);
        }
        for (const a of peers) {
          if (--overlapWork.left < 0) break;
          const shared = a.mask & b.mask;
          if (shared === a.mask || shared === b.mask) continue;
          tightenOverlap([a, b], shared, a.mask | b.mask);
        }
      }
      if (foundSafe) return emit(choose(upper.values(), 'max'));

      // Triples must share a cell. Visit each only at its target (if any) or
      // first common cell, without enumerating triples across the board.
      overlapWork.left = overlapBudget;
      const triplesByBit = new Map();
      const tripleCaps = caps.filter(p => p.value > 0).sort((a, b) => a.cost - b.cost || a.value - b.value);
      for (const p of tripleCaps) {
        for (let mask = p.mask; mask; mask &= mask - 1n) add(triplesByBit, mask & -mask, p);
      }
      const anchors = [...triplesByBit.keys()];
      if (target.value === 0 && triplesByBit.has(targetBit)) {
        anchors.splice(anchors.indexOf(targetBit), 1);
        anchors.unshift(targetBit);
      }
      for (const bit of anchors) {
if (overlapWork.left <= 0) break;
        const terms = triplesByBit.get(bit);
        for (let j = 2; j < terms.length && overlapWork.left > 0; j++) {
          const c = terms[j];
          for (let i = 1; i < j && overlapWork.left > 0; i++) {
            const b = terms[i], common = b.mask & c.mask, union = b.mask | c.mask;
            for (let k = 0; k < i && overlapWork.left > 0; k++) {
              overlapWork.left--;
              const a = terms[k], shared = common & a.mask;
              const anchor = target.value === 0 && (shared & targetBit) ? targetBit : shared & -shared;
              if (anchor === bit) tightenOverlap([a, b, c], shared, union | a.mask);
            }
          }
        }
        if (foundSafe) return emit(choose(upper.values(), 'max'));
      }

      // A query may cover cells from several clues. Combine bounds only on
      // disjoint parts; the unbounded remainder contributes its cell count.
      const ceilingCache = new Map();
      function ceiling(S) {
        if (ceilingCache.has(S)) return ceilingCache.get(S);
        let best = upper.get(S) || capacity(S);
        const relevant = S & active;
        if (best.value > 0 && relevant && members(S).length <= MAX_GROUP && work > 0) {
          for (let part = relevant === S ? (S - 1n) & S : relevant; part; part = (part - 1n) & relevant) {
            if (!spend()) break;
            const a = upper.get(part);
            if (!a || a.value > best.value) continue;
            const b = ceiling(S ^ part);
            if (a.value + b.value > best.value) continue;
            const t = make(S, 'max', a.value + b.value, null, 'sum', [a, b]);
            if (better(t, best)) best = t;
          }
        }
        ceilingCache.set(S, best);
        return best;
      }
      const tighten = t => {
        if (t.value > 0 && t.value <= members(t.mask).length && remember(lower, t)) changed = true;
      };
      // Project useful lower bounds to smaller sets with limited complements.
      for (const a of snapshot) for (let S = (a.mask - 1n) & a.mask; S; S = (S - 1n) & a.mask) {
        if (!spend()) break;
        const cap = ceiling(a.mask ^ S);
        const value = a.value - cap.value;
        if (value > 0) tighten(make(S, 'min', value, null, 'remainder', [a, cap]));
      }
      const byCell = new Map();
      for (let j = 0; j < snapshot.length && work > 0; j++) {
        const b = snapshot[j];
        const peers = new Set();
        for (const cell of members(b.mask)) {
          if (!byCell.has(cell)) byCell.set(cell, []);
          for (const a of byCell.get(cell)) peers.add(a);
          byCell.get(cell).push(b);
        }
        for (const a of peers) {
          if (!spend()) break;
          const shared = a.mask & b.mask;
          if (shared === a.mask || shared === b.mask) continue; // remainder already handles containment
          const total = a.value + b.value;
          const have = lower.get(shared);
          if (have && have.value === members(shared).length && have.cost === 0) continue;
          for (const [via, part] of [['union', a.mask | b.mask], ['exclusive', a.mask ^ b.mask]]) {
            const cap = ceiling(part);
            const value = via === 'union' ? total - cap.value : Math.ceil((total - cap.value) / 2);
            if (value > 0) tighten(make(shared, 'min', value, null, 'intersection', [a, b, cap], via));
          }
        }
      }
      const inferredMine = target.value === MINE && choose(lower.values(), 'min');
      if (inferredMine) return emit(inferredMine);
      if (!changed) break;
    }
    return ctx.wall ? null : proveLogicalCapacity(ctx, st, target);
  }

  // An existential mine group excludes a target when EVERY candidate shares
  // a forbidden triple with that target and a known mine. No candidate is
  // selected or assumed: the certificate verifies coverage of the whole group.
  function inspectTripleCover(rule, ctx, st, established) {
    if (!ctx.triple || rule?.type !== 'triple-group-exclusion' ||
        !Number.isInteger(rule.target) || st[rule.target] !== UNK) return null;
    const group = read(rule.from, ctx, st, established);
    if (!group || group.side !== 'min' || group.value < 1 || group.cells.includes(rule.target) ||
        !Array.isArray(rule.links) || rule.links.length !== group.cells.length) return null;
    const blocks = E.tripleBlocks(ctx.N);
    const covered = new Set();
    for (const link of rule.links) {
      if (!group.cells.includes(link.cell) || covered.has(link.cell) ||
          st[link.cell] !== UNK || st[link.anchor] !== MINE ||
          !Array.isArray(link.cells) || link.cells.length !== 3 ||
          !blocks.some(b => b.every(c => link.cells.includes(c))) ||
          !link.cells.includes(rule.target) || !link.cells.includes(link.cell) ||
          !link.cells.includes(link.anchor)) return null;
      covered.add(link.cell);
    }
    return { group, links: rule.links, conclusions: [{ cell: rule.target, val: 0 }] };
  }

  function proveTripleGeometry(ctx, initial, target) {
    if (ctx.triple && !ctx.multi && !ctx.liar && !ctx.wall && target.value === MINE && initial[target.cell] === UNK) {
      for (const clue of ctx.clues) {
        const source = physicalClue(ctx, initial, clue.cell);
        if (!source?.cells.includes(target.cell)) continue;
        const other = source.cells.filter(c => c !== target.cell), cap = tripleCapacity(ctx, initial, other, 0, true);
        if (source.need - cap.value !== 1 || !cap.steps.some(step => step.rule.type === 'clique')) continue;
        const id = cap.steps.length + 1;
        const step = { kind: 'bound', id, bound: makeFact([target.cell], 'min', 1),
          rule: { type: 'remainder', from: [{ kind: 'clue', cell: clue.cell, side: 'min' }, ...(other.length ? [cap.ref] : [])] },
          conclusions: [{ cell: target.cell, val: MINE }] };
        return { direct: true, assume: null, steps: [...cap.steps, step] };
      }
      return null;
    }
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value !== 0 || initial[target.cell] !== UNK) return null;
    const blocks = E.tripleBlocks(ctx.N).filter(b => b.includes(target.cell));
    if (!blocks.length) return null;
    const st = initial.slice(), steps = [], bounds = new Map();
    function append(plan) {
      const offset = bounds.size;
      const shift = ref => ref.kind === 'bound' ? { ...ref, id: ref.id + offset } : ref;
      for (const source of plan.steps) {
        const step = source.kind === 'bound'
          ? { ...source, id: source.id + offset, rule: { ...source.rule, from: source.rule.from.map(shift) } }
          : { ...source, rule: { ...source.rule, from: shift(source.rule.from) } };
        steps.push(step);
        if (step.kind === 'bound') bounds.set(step.id, step.bound);
        for (const x of step.conclusions || []) st[x.cell] = x.val;
      }
    }
    function finish() {
      const links = new Map();
      for (const cells of blocks) for (const anchor of cells) {
        if (st[anchor] !== MINE) continue;
        const cell = cells.find(c => c !== anchor && c !== target.cell);
        if (st[cell] === UNK && !links.has(cell)) links.set(cell, { cell, anchor, cells });
      }
      for (const clue of ctx.clues) {
        const source = physicalClue(ctx, st, clue.cell);
        if (!source) continue;
        const cells = source.cells.filter(c => links.has(c));
        const outside = source.cells.filter(c => !links.has(c));
        const partition = tripleCapacity(ctx, st, outside, bounds.size);
        const value = source.need - partition.value;
        if (!cells.length || cells.includes(target.cell) || value < 1 || value > cells.length) continue;
        const established = new Map(bounds);
        for (const step of partition.steps) {
          if (!verify(step, ctx, st, established)) return null;
          established.set(step.id, step.bound);
        }
        const id = established.size + 1;
        const group = { kind: 'bound', id, bound: makeFact(cells, 'min', value),
          rule: { type: 'remainder', from: [{ kind: 'clue', cell: clue.cell, side: 'min' },
            ...(outside.length ? [partition.ref] : [])] } };
        if (!verify(group, ctx, st, established)) continue;
        established.set(id, group.bound);
        const rule = { type: 'triple-group-exclusion', target: target.cell, from: { kind: 'bound', id },
          links: cells.map(c => links.get(c)) };
        const info = inspectTripleCover(rule, ctx, st, established);
        if (info) {
          const premise = [...partition.steps, group];
          if (partition.steps.length >= 2) premise.forEach(s => { s.presentation = { type: 'count-remainder', hidden: s !== group }; });
          return { direct: true, assume: null, steps: [...steps, ...premise, { kind: 'derive', rule, conclusions: info.conclusions }] };
        }
      }
      return null;
    }
    const exactCover=proveExactGroupCover(ctx,initial,target);
    if(exactCover)return exactCover;
    const ready = finish();
    if (ready) return ready;
    // A cover made only of pairs/singletons is already a short, readable
    // argument. Prefer it before proving extra anchors and repeating counts.
    const localCover = findTripleClique(ctx, initial, target);
    if (localCover && localCover.rule.edges.length && !localCover.rule.regions)
      return { direct: true, assume: null, steps: [localCover] };
    const partitionPack=provePartitionPack(ctx,initial,target);
    if(partitionPack)return partitionPack;
    const initialForward = findTripleForward(ctx, st, target, bounds);
    if (initialForward) return { direct: true, assume: null, steps: initialForward };
    // Discover only positively proved anchors near the evidence. Their proofs
    // may establish several mines at once; all are published before coverage.
    const nearClue = new Set(ctx.clues.flatMap(c => ctx.adj[c.cell]));
    const anchors = [...new Set(blocks.flat())].filter(c => c !== target.cell && st[c] === UNK && nearClue.has(c));
    for (const cell of anchors.slice(0, 24)) {
      if (st[cell] !== UNK) continue;
      const plan = prove(ctx, st, { cell, value: MINE });
      if (!plan) continue;
      append(plan);
      if (st[target.cell] !== UNK) return null;
      const result = finish();
      if (result) return result;
      const forward = findTripleForward(ctx, st, target, bounds);
      if (forward) return { direct: true, assume: null, steps: [...steps, ...forward] };
    }
    const initialPack = findTriplePack(ctx, initial, target, new Map());
    if (initialPack) return { direct: true, assume: null, steps: [initialPack] };
    const localRelay = proveLocalRelay(ctx, initial, target);
    if (localRelay) return localRelay;
    const deficit = proveDeficitCover(ctx, initial, target);
    if (deficit) return deficit;
    const packed = findTriplePack(ctx, st, target, bounds);
    if (packed) return { direct: true, assume: null, steps: [...steps, packed] };
    const clique = findTripleClique(ctx, initial, target);
    if (clique) return { direct: true, assume: null, steps: [clique] };
    const relay = steps.length && findTripleClique(ctx, st, target);
    return relay ? { direct: true, assume: null, steps: [...steps, relay] } : null;
  }

  // Tighten a complement by partitioning it into disjoint triple caps and
  // ordinary cell capacities. Local DP has at most 2^8 states for a clue.
  function tripleCapacity(ctx, st, cells, offset, allowClique = false, allowClues = false) {
    const ordinary = { value: cells.length, ref: { kind: 'capacity', cells }, steps: [] };
    if (!cells.length || cells.length > MAX_GROUP) return ordinary;
    const local = new Map(cells.map((c, i) => [c, 1 << i]));
    const caps = E.tripleBlocks(ctx.N).flatMap(block => {
      const ref = { kind: 'triple', cells: block }, b = read(ref, ctx, st);
      return b && b.value < b.cells.length && b.cells.every(c => local.has(c))
        ? [{ ref, bound: b, mask: b.cells.reduce((mask, c) => mask | local.get(c), 0) }] : [];
    });
    if (allowClique) for (const cap of tripleCliqueCaps(ctx, st, cells)) caps.push({ ...cap,
      mask: cap.bound.cells.reduce((mask, c) => mask | local.get(c), 0) });
    if (allowClues) for (const clue of ctx.clues) {
      const source = physicalClue(ctx, st, clue.cell);
      if (!source) continue;
      const group = cells.filter(c => source.cells.includes(c));
      if (!group.length || source.need >= group.length) continue;
      caps.push({ bound: makeFact(group, 'max', source.need),
        rule: { type: 'remainder', from: [{ kind: 'clue', cell: clue.cell, side: 'max' }] },
        mask: group.reduce((mask, c) => mask | local.get(c), 0) });
    }
    if (!caps.length) return ordinary;
    const cache = new Map([[0, { value: 0, parts: [] }]]);
    function pack(mask) {
      if (cache.has(mask)) return cache.get(mask);
      const bit = mask & -mask, c = cells[31 - Math.clz32(bit)], rest = pack(mask ^ bit);
      let best = { value: 1 + rest.value, parts: [{ ref: { kind: 'capacity', cells: [c] },
        bound: makeFact([c], 'max', 1) }, ...rest.parts] };
      for (const cap of caps) {
        if (!(cap.mask & bit) || (cap.mask & mask) !== cap.mask) continue;
        const other = pack(mask ^ cap.mask), value = cap.bound.value + other.value;
        if (value < best.value || (value === best.value && other.parts.length + 1 < best.parts.length))
          best = { value, parts: [cap, ...other.parts] };
      }
      cache.set(mask, best); return best;
    }
    const best = pack((1 << cells.length) - 1);
    if (best.value >= cells.length) return ordinary;
    const steps = [], refs = [];
    for (const part of best.parts) {
      if (part.rule) {
        const id = offset + steps.length + 1;
        steps.push({ kind: 'bound', id, bound: part.bound, rule: part.rule });
        refs.push({ kind: 'bound', id }); continue;
      }
      if (part.ref.kind === 'capacity') { refs.push(part.ref); continue; }
      const id = offset + steps.length + 1;
      steps.push({ kind: 'bound', id, bound: part.bound, rule: { type: 'source', from: [part.ref] } });
      refs.push({ kind: 'bound', id });
    }
    let ref = refs[0];
    if (refs.length > 1) {
      const id = offset + steps.length + 1;
      steps.push({ kind: 'bound', id, bound: makeFact(cells, 'max', best.value), rule: { type: 'sum', from: refs } });
      ref = { kind: 'bound', id };
    }
    return { value: best.value, ref, steps };
  }

  // Shared discovery primitive: clique caps are usable by general count
  // projection/intersection/relay, not only by a requested mine deduction.
  function tripleCliqueCaps(ctx, st, cells) {
    if (!ctx.triple || !cells.length || cells.length > MAX_GROUP) return [];
    const pairSources = new Map(), result = [];
    for (const block of E.tripleBlocks(ctx.N)) {
      const ref = { kind: 'triple', cells: block }, p = read(ref, ctx, st);
      if (p && p.cells.length === 2 && p.value <= 1 && p.cells.every(c => cells.includes(c)))
        pairSources.set(p.cells.join(','), ref);
    }
    for (let mask = 1; mask < (1 << cells.length); mask++) {
      const group = cells.filter((_, i) => mask & (1 << i));
      if (group.length < 3) continue;
      const refs = [];
      let valid = true;
      for (let i = 0; i < group.length; i++) for (const c of group.slice(i + 1)) {
        const ref = pairSources.get([group[i], c].sort((a, b) => a - b).join(','));
        if (!ref) valid = false; else refs.push(ref);
      }
      if (valid) result.push({ bound: makeFact(group, 'max', 1), rule: { type: 'clique', from: refs } });
    }
    return result;
  }

  // Partition a known mine budget into disjoint candidate full-mine groups.
  // Leaving one hole in every group has a checked total capacity. A larger
  // lower bound forces at least one full group, each excluding the same target.
  function inspectTriplePack(rule, ctx, st, established) {
    if (!ctx.triple || rule?.type !== 'triple-pack-exclusion' || !Number.isInteger(rule.target) ||
        st[rule.target] !== UNK || !Array.isArray(rule.groups) || !rule.groups.length) return null;
    const source = read(rule.from, ctx, st, established);
    if (!source || source.side !== 'min' || source.value < 1 || source.cells.includes(rule.target) ||
        source.cells.some(c => st[c] !== UNK)) return null;
    const blocks = E.tripleBlocks(ctx.N), used = new Set(), groups = [];
    for (const entry of rule.groups) {
      const block = Array.isArray(entry.cells) && entry.cells.length === 3 &&
        blocks.find(b => b.every(c => entry.cells.includes(c)));
      if (!block || !block.includes(rule.target)) return null;
      const other = block.filter(c => c !== rule.target);
      if (other.some(c => st[c] !== UNK && st[c] !== MINE)) return null;
      const cells = other.filter(c => st[c] === UNK).sort((a, b) => a - b);
      if (!cells.length || !Array.isArray(entry.group) || !validCells(entry.group, st.length) ||
          cells.length !== entry.group.length || cells.some((c, i) => c !== entry.group[i]) ||
          cells.some(c => !source.cells.includes(c) || used.has(c))) return null;
      cells.forEach(c => used.add(c));
      groups.push({ group: cells, cells: block, anchors: other.filter(c => st[c] === MINE) });
    }
    const outside = source.cells.filter(c => !used.has(c));
    const capacity = outside.length + groups.reduce((sum, g) => sum + g.group.length - 1, 0);
    return source.value > capacity ? { source, groups, outside, capacity,
      conclusions: [{ cell: rule.target, val: 0 }] } : null;
  }

  function inspectPartitionPack(rule,ctx,st) {
    if(rule?.type!=='triple-partition-pack'||!Array.isArray(rule.premises)||rule.premises.length>st.length)return null;
    const prior=new Map();
    for(const s of rule.premises){if(s.kind!=='bound'||s.conclusions!==undefined||!verify(s,ctx,st,prior))return null;prior.set(s.id,s.bound);}
    const info=inspectTriplePack(rule.cover,ctx,st,prior);
    return info?{...info,prior}:null;
  }
  function provePartitionPack(ctx,st,target) {
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall||target.value!==0)return null;
    const blocks=E.tripleBlocks(ctx.N).filter(b=>b.includes(target.cell));
    for(const clue of ctx.clues) {
      const source=physicalClue(ctx,st,clue.cell);if(!source||source.cells.includes(target.cell))continue;
      const candidates=blocks.flatMap(cells=>{
        const rest=cells.filter(c=>c!==target.cell),group=rest.filter(c=>st[c]===UNK).sort((a,b)=>a-b);
        return group.length&&rest.every(c=>st[c]===UNK||st[c]===MINE)&&group.every(c=>source.cells.includes(c))?[{group,cells}]:[];
      });
      function pick(start,selected,used) {
        if(selected.length>=2) {
          const cells=[...used].sort((a,b)=>a-b),outside=source.cells.filter(c=>!used.has(c)),cap=tripleCapacity(ctx,st,outside,0,true),value=source.need-cap.value;
          if(outside.length&&value>selected.reduce((n,g)=>n+g.group.length-1,0)&&value<=cells.length) {
            const premises=[...cap.steps,{kind:'bound',id:cap.steps.length+1,bound:makeFact(cells,'min',value),rule:{type:'remainder',from:[{kind:'clue',cell:clue.cell,side:'min'},cap.ref]}}];
            const rule={type:'triple-partition-pack',premises,cover:{type:'triple-pack-exclusion',target:target.cell,from:{kind:'bound',id:premises.length},groups:selected}};
            const info=inspectPartitionPack(rule,ctx,st);if(info)return {direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:info.conclusions}]};
          }
        }
        if(selected.length>=4)return null;
        for(let i=start;i<candidates.length;i++)if(!candidates[i].group.some(c=>used.has(c))) {
          const found=pick(i+1,[...selected,candidates[i]],new Set([...used,...candidates[i].group]));if(found)return found;
        }
        return null;
      }
      const found=pick(0,[],new Set());if(found)return found;
    }
    return null;
  }

  function findTriplePack(ctx, st, target, established) {
    const blocks = E.tripleBlocks(ctx.N).filter(b => b.includes(target.cell));
    const refs = [...ctx.clues.map(c => ({ kind: 'clue', cell: c.cell, side: 'min' })),
      ...[...established].filter(([, b]) => b.side === 'min').map(([id]) => ({ kind: 'bound', id }))];
    for (const from of refs) {
      const source = read(from, ctx, st, established);
      if (!source || source.side !== 'min' || source.cells.includes(target.cell)) continue;
      const candidates = blocks.flatMap(cells => {
        const rest = cells.filter(c => c !== target.cell);
        const group = rest.filter(c => st[c] === UNK).sort((a, b) => a - b);
        return group.length && rest.every(c => st[c] === UNK || st[c] === MINE) &&
          group.every(c => source.cells.includes(c)) ? [{ group, cells }] : [];
      });
      const need = source.cells.length - source.value + 1;
      if (need < 1 || candidates.length < need) continue;
      function pick(start, selected, used) {
        if (selected.length === need) {
          const rule = { type: 'triple-pack-exclusion', target: target.cell, from, groups: selected };
          const info = inspectTriplePack(rule, ctx, st, established);
          return info && { kind: 'derive', rule, conclusions: info.conclusions };
        }
        for (let i = start; i <= candidates.length - (need - selected.length); i++) {
          const entry = candidates[i];
          if (entry.group.some(c => used.has(c))) continue;
          const result = pick(i + 1, [...selected, entry], new Set([...used, ...entry.group]));
          if (result) return result;
        }
        return null;
      }
      const result = pick(0, [], new Set());
      if (result) return result;
    }
    return null;
  }

  function inspectTripleClique(rule, ctx, st, established) {
    if (!ctx.triple || rule?.type !== 'triple-clique-exclusion' || !Number.isInteger(rule.target) ||
        st[rule.target] !== UNK || !Array.isArray(rule.groups) || !rule.groups.length ||
        !Array.isArray(rule.cliques) || !Array.isArray(rule.edges)) return null;
    const source = read(rule.from, ctx, st, established);
    if (!source || source.side !== 'min' || source.cells.includes(rule.target) || source.cells.some(c => st[c] !== UNK)) return null;
    const blocks = E.tripleBlocks(ctx.N), groups = [], singles = new Set(), pairs = new Set(), keys = new Set();
    const key = cells => [...cells].sort((a, b) => a - b).join(',');
    for (const entry of rule.groups) {
      const block = Array.isArray(entry.cells) && entry.cells.length === 3 && blocks.find(b => b.every(c => entry.cells.includes(c)));
      if (!block || !block.includes(rule.target)) return null;
      const rest = block.filter(c => c !== rule.target);
      if (rest.some(c => st[c] !== UNK && st[c] !== MINE)) return null;
      const group = rest.filter(c => st[c] === UNK).sort((a, b) => a - b);
      if (!group.length || !Array.isArray(entry.group) || key(group) !== key(entry.group) ||
          group.length !== entry.group.length || group.some(c => !source.cells.includes(c)) || keys.has(key(group))) return null;
      keys.add(key(group));
      if (group.length === 1) singles.add(group[0]); else pairs.add(key(group));
      groups.push({ group, cells: block, anchors: rest.filter(c => st[c] === MINE) });
    }
    const native = new Set();
    for (const entry of rule.edges) {
      const block = Array.isArray(entry.cells) && entry.cells.length === 3 && blocks.find(b => b.every(c => entry.cells.includes(c)));
      if (!block || block.filter(c => st[c] === MINE).length !== 1) return null;
      const pair = block.filter(c => st[c] === UNK);
      if (pair.length !== 2 || pair.some(c => !source.cells.includes(c)) || native.has(key(pair))) return null;
      native.add(key(pair));
    }
    const used = new Set();
    let capacity = 0;
    const regionInfo = [];
    if (rule.regions) {
      if (!Array.isArray(rule.regions)) return null;
      for (const region of rule.regions) {
        let cells, cap;
        if (region.seed?.kind === 'triple') {
          const p = read(region.seed, ctx, st, established);
          if (!p || p.side !== 'max') return null;
          cells = [...p.cells]; cap = p.value;
        } else if (region.seed?.kind === 'clique') {
          cells = region.seed.cells; cap = 1;
          if (!validCells(cells, st.length)) return null;
          for (let i = 0; i < cells.length; i++) for (const c of cells.slice(i + 1))
            if (!pairs.has(key([cells[i], c])) && !native.has(key([cells[i], c]))) return null;
        } else return null;
        if (!Array.isArray(region.add) || cells.some(c => !source.cells.includes(c) || singles.has(c))) return null;
        const trace = [];
        for (const pivot of region.add) {
          if (!source.cells.includes(pivot) || singles.has(pivot) || cells.includes(pivot)) return null;
          const blocked = cells.filter(c => pairs.has(key([c, pivot])) || native.has(key([c, pivot])));
          if (blocked.length < cells.length - cap + 1) return null;
          trace.push({ pivot, blocked, rest: cells.filter(c => !blocked.includes(c)), cap });
          cells.push(pivot);
        }
        cells.sort((a, b) => a - b);
        if (key(cells) !== key(region.cells) || cells.length !== region.cells.length || cap !== region.cap || cells.some(c => used.has(c))) return null;
        cells.forEach(c => used.add(c)); capacity += cap;
        regionInfo.push({ ...region, trace, seedKnown: region.seed.kind === 'triple'
          ? region.seed.cells.filter(c => st[c] === MINE) : [] });
      }
    }
    for (const clique of rule.cliques) {
      if (!validCells(clique, st.length) || clique.some(c => !source.cells.includes(c) || singles.has(c) || used.has(c))) return null;
      for (let i = 0; i < clique.length; i++) for (let j = i + 1; j < clique.length; j++) {
        const pair = key([clique[i], clique[j]]);
        if (!pairs.has(pair) && !native.has(pair)) return null;
      }
      clique.forEach(c => used.add(c));
      capacity++;
    }
    if (source.cells.some(c => !singles.has(c) && !used.has(c)) || source.value <= capacity) return null;
    return { source, groups, cliques: rule.cliques, regions: regionInfo, edges: rule.edges, capacity,
      conclusions: [{ cell: rule.target, val: 0 }] };
  }

  function findTripleClique(ctx, st, target) {
    const blocks = E.tripleBlocks(ctx.N), key = cs => [...cs].sort((a, b) => a - b).join(',');
    for (const clue of ctx.clues) {
      const from = { kind: 'clue', cell: clue.cell, side: 'min' }, source = read(from, ctx, st);
      if (!source || source.cells.includes(target.cell) || source.cells.length > MAX_GROUP) continue;
      const groups = [], unique = new Set();
      for (const cells of blocks.filter(b => b.includes(target.cell))) {
        const rest = cells.filter(c => c !== target.cell), group = rest.filter(c => st[c] === UNK).sort((a, b) => a - b);
        if (!group.length || rest.some(c => st[c] !== UNK && st[c] !== MINE) || group.some(c => !source.cells.includes(c)) || unique.has(key(group))) continue;
        unique.add(key(group)); groups.push({ group, cells });
      }
      if (!groups.length) continue;
      const singles = new Set(groups.filter(g => g.group.length === 1).flatMap(g => g.group));
      const pairs = new Set(groups.filter(g => g.group.length === 2).map(g => key(g.group))), native = new Map();
      for (const cells of blocks) {
        const pair = cells.filter(c => st[c] === UNK);
        if (pair.length === 2 && cells.some(c => st[c] === MINE) && pair.every(c => source.cells.includes(c))) native.set(key(pair), { cells });
      }
      const cells = source.cells.filter(c => !singles.has(c)), n = cells.length, cache = new Map([[0, []]]);
      function partition(mask) {
        if (cache.has(mask)) return cache.get(mask);
        const first = mask & -mask; let best;
        for (let sub = mask; sub; sub = (sub - 1) & mask) {
          if (!(sub & first)) continue;
          const clique = cells.filter((_, i) => sub & (1 << i));
          if (clique.some((a, i) => clique.slice(i + 1).some(b => !pairs.has(key([a, b])) && !native.has(key([a, b]))))) continue;
          const rest = partition(mask ^ sub), result = [clique, ...rest];
          if (!best || result.length < best.length) best = result;
        }
        cache.set(mask, best); return best;
      }
      const cliques = partition((1 << n) - 1);
      let regions;
      if (source.value <= cliques.length) {
        const local = new Map(cells.map((c, i) => [c, 1 << i])), index = new Map();
        const remember = region => {
          const mask = region.cells.reduce((m, c) => m | local.get(c), 0), old = index.get(mask);
          if (!old || region.cap < old.cap || (region.cap === old.cap && region.add.length < old.add.length)) index.set(mask, region);
        };
        for (let mask = 1; mask < (1 << n); mask++) {
          const group = cells.filter((_, i) => mask & (1 << i));
          if (group.every((a, i) => group.slice(i + 1).every(b => pairs.has(key([a, b])) || native.has(key([a, b])))))
            remember({ cells: group, cap: 1, seed: { kind: 'clique', cells: group }, add: [] });
        }
        for (const block of blocks) {
          const seed = { kind: 'triple', cells: block }, p = read(seed, ctx, st);
          if (p && p.cells.every(c => local.has(c))) remember({ cells: p.cells, cap: p.value, seed, add: [] });
        }
        for (let round = 0; round < n; round++) for (const region of [...index.values()]) for (const pivot of cells) {
          if (region.cells.includes(pivot)) continue;
          const blocked = region.cells.filter(c => pairs.has(key([c, pivot])) || native.has(key([c, pivot]))).length;
          if (blocked >= region.cells.length - region.cap + 1)
            remember({ ...region, cells: [...region.cells, pivot].sort((a, b) => a - b), add: [...region.add, pivot] });
        }
        const memo = new Map([[0, { value: 0, regions: [] }]]);
        function cover(mask) {
          if (memo.has(mask)) return memo.get(mask);
          const bit = mask & -mask; let best;
          for (const [part, region] of index) if ((part & bit) && (part & mask) === part) {
            const rest = cover(mask ^ part), result = { value: region.cap + rest.value, regions: [region, ...rest.regions] };
            if (!best || result.value < best.value) best = result;
          }
          memo.set(mask, best); return best;
        }
        const result = cover((1 << n) - 1);
        if (!result || source.value <= result.value) continue;
        regions = result.regions;
      }
      const edges = new Map();
      for (const clique of cliques) for (let i = 0; i < clique.length; i++) for (const b of clique.slice(i + 1)) {
        const pair = key([clique[i], b]); if (!pairs.has(pair)) edges.set(pair, native.get(pair));
      }
      const rule = { type: 'triple-clique-exclusion', target: target.cell, from, groups, cliques, edges: [...edges.values()] };
      if (regions) {
        rule.cliques = [];
        rule.regions = regions;
        rule.edges = [...native.values()];
      }
      const info = inspectTripleClique(rule, ctx, st, new Map());
      if (info) return { kind: 'derive', rule, conclusions: info.conclusions };
    }
    return null;
  }

  // A mine trigger is the antecedent of an implication, never the negation
  // of the requested conclusion. Saturation only publishes positive bounds.
  // Close exact subset counts, then cover the demand by full groups whose
  // positive routes all conclude the target. No conflict counts as a route.
  function inspectExactGroupCover(rule,ctx,st) {
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall||rule?.type!=='exact-group-cover'||
        !Number.isInteger(rule.target)||st[rule.target]!==UNK||!Array.isArray(rule.premises)||
        !rule.premises.length||rule.premises.length>12||!Array.isArray(rule.groups)||rule.groups.length<2)return null;
    const prior=new Map();
    for(const s of rule.premises) {
      if(s.kind!=='bound'||s.conclusions!==undefined||s.bound?.side!=='exact'||
          !['sum','remainder'].includes(s.rule?.type)||!verify(s,ctx,st,prior))return null;
      prior.set(s.id,s.bound);
    }
    const fact=read(rule.from,ctx,st,prior),used=new Set();
    if(!fact||fact.side!=='exact'||fact.cells.includes(rule.target)||fact.cells.some(c=>st[c]!==UNK))return null;
    for(const g of rule.groups) {
      if(!validCells(g.cells,st.length)||g.cells.some(c=>used.has(c)||!fact.cells.includes(c)))return null;
      g.cells.forEach(c=>used.add(c));
      const trace=forwardRoute(ctx,st,g.cells,rule.target,prior,0,true);
      if(!trace||JSON.stringify(trace)!==JSON.stringify(g.trace))return null;
    }
    if(used.size!==fact.cells.length||fact.value<=fact.cells.length-rule.groups.length)return null;
    return {fact,prior,conclusions:[{cell:rule.target,val:0}]};
  }
  function proveExactGroupCover(ctx,st,target,exactSteps=[]) {
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall||ctx.cancellation||ctx.cross||
        target.value!==0||st[target.cell]!==UNK||!Array.isArray(exactSteps))return null;
    const facts=[],seen=new Set(),imported=new Map(),checked=new Map();
    let factWork=FULL_GROUP_FACT_WORK,routeWork=FULL_GROUP_ROUTE_WORK,
      partitionWork=FULL_GROUP_PARTITION_WORK;
    const add=p=>{
      const key=p.cells.join(',')+':'+p.value;
      if(seen.has(key)||facts.length>=FULL_GROUP_FACT_LIMIT)return;
      seen.add(key);facts.push({...p,mask:bits(p.cells)});
    };
    // Import complete, replayable exact-count steps from the current state.
    // Bare counts cannot supply the provenance required by the existing checker.
    for(const s of exactSteps) {
      if(s?.kind!=='bound'||s.conclusions!==undefined||s.scope!==undefined||
          s.bound?.side!=='exact'||!['sum','remainder'].includes(s.rule?.type)||
          !Array.isArray(s.rule.from)||s.rule.from.some(ref=>!ref||ref.scope!==undefined)||
          !verify(s,ctx,st,checked))return null;
      const parents=s.rule.from.map(ref=>ref.kind==='bound'?imported.get(ref.id):{ref});
      if(parents.some(p=>!p))return null;
      const p={cells:s.bound.cells,value:s.bound.value,parents,op:s.rule.type};
      imported.set(s.id,p);checked.set(s.id,s.bound);add(p);
    }
    for(const q of ctx.clues) {
      const p=physicalClue(ctx,st,q.cell);
      if(p)add({cells:p.cells,value:p.need,ref:{kind:'clue',cell:q.cell,side:'exact'}});
    }
    // Repeated subset cancellation shares the same exact facts with the finder.
    // Newly discovered facts are processed too, under a separate work budget.
    for(let i=0;i<facts.length&&factWork>0;i++)for(let j=0;j<i&&factWork>0;j++) {
      factWork--;
      for(const [a,b] of [[facts[i],facts[j]],[facts[j],facts[i]]])
        if(a.mask!==b.mask&&fits(b.mask,a.mask)&&a.value>=b.value) {
          const cells=members(a.mask^b.mask),value=a.value-b.value;
          if(value<=cells.length)add({cells,value,parents:[a,b],op:'remainder'});
        }
    }
    const blocks=E.tripleBlocks(ctx.N).filter(b=>b.includes(target.cell));
    for(const p of facts) {
      if(p.cells.length<2||p.value<1||p.cells.includes(target.cell)||
          p.cells.some(c=>st[c]!==UNK))continue;
      const premises=[],ids=new Map();
      const emit=q=>{
        if(q.ref)return q.ref;
        if(ids.has(q))return {kind:'bound',id:ids.get(q)};
        const from=q.parents.map(emit),id=premises.length+1;
        ids.set(q,id);premises.push({kind:'bound',id,bound:makeFact(q.cells,'exact',q.value),
          rule:{type:q.op,from}});
        return {kind:'bound',id};
      };
      let from=emit(p);
      // The legacy checker requires a nonempty internal premise list.
      // A one-source remainder publishes a direct clue without inventing a deduction.
      if(from.kind!=='bound') {
        premises.push({kind:'bound',id:1,bound:makeFact(p.cells,'exact',p.value),
          rule:{type:'remainder',from:[from]}});
        from={kind:'bound',id:1};
      }
      if(premises.length>12)continue; // Existing certificate schema limit.
      const prior=new Map(premises.map(s=>[s.id,s.bound])),candidates=[],tested=new Set();
      const offer=cells=>{
        cells=cells.slice().sort((a,b)=>a-b);
        if(!cells.length||cells.length===p.cells.length||cells.some(c=>!p.cells.includes(c)))return;
        const mask=bits(cells),key=mask.toString();
        if(tested.has(key)||routeWork<=0)return;
        tested.add(key);routeWork--;
        const trace=forwardRoute(ctx,st,cells,target.cell,prior,0,true);
        if(trace)candidates.push({cells,mask,trace});
      };
      const cover=()=>{
        // Fewer groups than this cannot force a full group, irrespective of shape.
        const least=Math.max(2,p.cells.length-p.value+1);
        for(let count=least;count<=p.cells.length&&partitionWork>0;count++) {
          const pick=(remaining,selected)=>{
            if(partitionWork--<=0)return null;
            if(!remaining)return selected.length===count?selected:null;
            if(selected.length>=count||selected.length+members(remaining).length<count)return null;
            const first=remaining&-remaining;
            for(const g of candidates)if((g.mask&first)&&fits(g.mask,remaining)) {
              const found=pick(remaining^g.mask,[...selected,g]);
              if(found)return found;
              if(partitionWork<=0)break;
            }
            return null;
          };
          const groups=pick(p.mask,[]);
          if(!groups)continue;
          const rule={type:'exact-group-cover',target:target.cell,premises,from,
            groups:groups.map(({cells,trace})=>({cells,trace}))};
          const info=inspectExactGroupCover(rule,ctx,st);
          if(info)return {direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:info.conclusions}]};
        }
        return null;
      };
      // Try the atomic triple triggers first, including one-cell groups with a flag.
      for(const block of blocks) {
        const rest=block.filter(c=>c!==target.cell);
        if(rest.every(c=>st[c]===UNK||st[c]===MINE))offer(rest.filter(c=>st[c]===UNK));
      }
      let result=cover();if(result)return result;
      // Other full groups may use several existing forward steps. Enumerate their
      // subsets without a fixed cell/group limit or 32-bit mask truncation.
      const subsets=(start,left,cells)=>{
        if(routeWork<=0)return;
        if(!left){offer(cells);return;}
        for(let i=start;i<=p.cells.length-left&&routeWork>0;i++)
          subsets(i+1,left-1,[...cells,p.cells[i]]);
      };
      for(let size=1;size<p.cells.length&&routeWork>0;size++)subsets(0,size,[]);
      result=cover();if(result)return result;
    }
    return null;
  }

  function forwardRoute(ctx, st, start, target, established = new Map(), desired = 0, tripleFirst = false) {
    const values = st.slice(), trace = [];
    if (start != null) for (const cell of Array.isArray(start) ? start : [start]) values[cell] = MINE;
    const sources = [...[...established].filter(([, b]) => b.side === 'exact').map(([id]) => ({ kind: 'bound', id })),
      ...ctx.clues.map(c => ({ kind: 'clue', cell: c.cell })),
      ...E.tripleBlocks(ctx.N).map(cells => ({ kind: 'triple', cells }))];
    if(tripleFirst)sources.sort((a,b)=>Number(b.kind==='triple')-Number(a.kind==='triple'));
    for (let round = 0; round < st.length; round++) {
      let changed = false;
      for (const ref of sources) {
        const fact = ref.kind === 'bound' && established.get(ref.id);
        const cells = fact ? fact.cells : ref.kind === 'clue' ? ctx.adj[ref.cell] : ref.cells;
        const quota = fact ? fact.value : ref.kind === 'clue' ? ctx.clues.find(c => c.cell === ref.cell).value : 2;
        const exact = ref.kind !== 'triple';
        const known = cells.filter(c => values[c] === MINE).length;
        const unknown = cells.filter(c => values[c] === UNK), remaining = quota - known;
        if (remaining < 0 || (exact && remaining > unknown.length)) return null;
        const val = remaining === 0 ? 0 : exact && remaining === unknown.length ? MINE : UNK;
        if (val === UNK || !unknown.length) continue;
        trace.push({ ref, cells: unknown, val, remaining });
        unknown.forEach(c => { values[c] = val; }); changed = true;
        if (values[target] === desired) {
          const needed = new Set([target]), used = [];
          for (const item of [...trace].reverse()) {
            if (!item.cells.some(c => needed.has(c))) continue;
            used.push(item);
            const support = item.ref.kind === 'bound' ? established.get(item.ref.id).cells
              : item.ref.kind === 'clue' ? ctx.adj[item.ref.cell] : item.ref.cells;
            support.forEach(c => needed.add(c));
          }
          return used.reverse();
        }
        if(tripleFirst)break;
      }
      if (!changed) break;
    }
    return null;
  }

  function inspectTripleForward(rule, ctx, st, established) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || rule?.type !== 'triple-forward-exclusion' ||
        !Number.isInteger(rule.target) || st[rule.target] !== UNK) return null;
    const group = read(rule.from, ctx, st, established);
    if (!group || !['min', 'exact'].includes(group.side) || group.value < 1 || group.cells.includes(rule.target) ||
        group.cells.some(c => st[c] !== UNK) || !Array.isArray(rule.routes) || rule.routes.length !== group.cells.length) return null;
    for (let i = 0; i < group.cells.length; i++) {
      const route = rule.routes[i], trace = forwardRoute(ctx, st, group.cells[i], rule.target, established);
      if (route?.start !== group.cells[i] || !trace || JSON.stringify(trace) !== JSON.stringify(route.trace)) return null;
    }
    return { group, routes: rule.routes, conclusions: [{ cell: rule.target, val: 0 }] };
  }

  function findTripleForward(ctx, st, target, established) {
    for (const clue of ctx.clues) {
      const source = physicalClue(ctx, st, clue.cell);
      if (!source || source.cells.includes(target.cell) || source.cells.length > MAX_GROUP) continue;
      let routes = source.cells.flatMap(start => {
        const trace = forwardRoute(ctx, st, start, target.cell, established);
        return trace ? [{ start, trace }] : [];
      });
      if (!routes.length) continue;
      const cells = routes.map(r => r.start), outside = source.cells.filter(c => !cells.includes(c));
      const cap = tripleCapacity(ctx, st, outside, established.size, true), value = source.need - cap.value;
      if (value < 1 || value > cells.length) continue;
      const id = established.size + cap.steps.length + 1;
      const group = { kind: 'bound', id, bound: makeFact(cells, 'min', value),
        rule: { type: 'remainder', from: [{ kind: 'clue', cell: clue.cell, side: 'min' }, ...(outside.length ? [cap.ref] : [])] } };
      const checked = new Map(established);
      for (const step of [...cap.steps, group]) {
        if (!verify(step, ctx, st, checked)) return null;
        checked.set(step.id, step.bound);
      }
      const plan = [...cap.steps, group];
      let groupId = id;
      const ownCap = tripleCapacity(ctx, st, cells, checked.size, true);
      if (ownCap.value === value) {
        for (const step of ownCap.steps) { if (!verify(step, ctx, st, checked)) return null; checked.set(step.id, step.bound); plan.push(step); }
        const split = ref => {
          const step = ref.kind === 'bound' && cap.steps.find(s => s.id === ref.id);
          return step?.rule?.type === 'sum' ? step.rule.from.flatMap(split) : [ref];
        };
        const refs = [ownCap.ref, ...(outside.length ? split(cap.ref) : [])];
        const exact = proveExactPartition(ctx, st, { kind: 'clue', cell: clue.cell, side: 'exact' }, refs, checked);
        if (!exact) continue;
        groupId = exact[0].id;
        exact.forEach(s => { checked.set(s.id, s.bound); plan.push(s); });
        const lines = [...new Map(plan.flatMap(s => s.rule.from.filter(r => r.kind === 'triple'))
          .map(r => [r.cells.join(','), r.cells])).values()];
        plan.forEach(s => { s.presentation = { ...exact.at(-1).presentation, lines, hidden: s !== exact.at(-1) }; });
        routes = cells.map(start => ({ start, trace: forwardRoute(ctx, st, start, target.cell, checked) }));
      }
      const rule = { type: 'triple-forward-exclusion', target: target.cell, from: { kind: 'bound', id: groupId }, routes };
      const info = inspectTripleForward(rule, ctx, st, checked);
      if (info) {
        return [...plan, { kind: 'derive', rule, conclusions: info.conclusions }];
      }
    }
    return null;
  }

  function logicalCapPlans(ctx, st, cells, classified = false) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || cells.length > MAX_GROUP) return [];
    const native = E.tripleBlocks(ctx.N).map(block => ({ ref: { kind: 'triple', cells: block }, p: read({ kind: 'triple', cells: block }, ctx, st) }))
      .filter(x => x.p && x.p.value < x.p.cells.length && x.p.cells.every(c => cells.includes(c)));
    const derived = [], seen = new Set(), traces = new Map();
    function cardinal(parents, replacements) {
      const weights = new Map();
      parents.forEach((p, i) => {
        const r = replacements.find(r => r.index === i);
        p.cells.forEach(c => { const cell = r && c === r.high ? r.low : c; weights.set(cell, (weights.get(cell) || 0) + 1); });
      });
      let budget = parents.reduce((n, p) => n + p.value, 0), value = 0;
      for (const weight of [...weights.values()].sort((a, b) => a - b)) { if (budget < weight) break; budget -= weight; value++; }
      return { cells: [...weights.keys()].sort((a, b) => a - b), value, weights };
    }
    for (const block of E.tripleBlocks(ctx.N)) {
      const ref = { kind: 'triple', cells: block }, p = read(ref, ctx, st);
      if (!p) continue;
      const outside = p.cells.filter(c => !cells.includes(c));
      if (outside.length !== 1) continue;
      const high = outside[0];
      for (const low of cells) {
        const key = low + ':' + high;
        if (!traces.has(key)) traces.set(key, forwardRoute(ctx, st, low, high, new Map(), MINE));
        const trace = traces.get(key); if (!trace) continue;
        const replacements = [{ index: 0, low, high, trace }], result = cardinal([p], replacements), name = result.cells.join(',') + ':' + result.value;
        if (result.value >= result.cells.length || seen.has(name)) continue;
        const step = { kind: 'bound', id: 1, bound: makeFact(result.cells, 'max', result.value), rule: { type: 'source-cover', from: [ref], replacements } };
        if (!verify(step, ctx, st, new Map())) continue;
        seen.add(name); derived.push({ p: step.bound, step });
      }
    }
    const plans = derived.map(d => ({ bound: d.p, steps: [d.step] }));
    if (classified) {
      for (const d of derived) {
        const right = d.p;
        const remaining = cells.filter(c => !right.cells.includes(c));
        for (let mask = 1; mask < 1 << remaining.length; mask++) {
          const left = remaining.filter((_, i) => mask & 1 << i);
          if (left.length < 2 || left.length > 3) continue;
          const routes = right.cells.map(cell => ({ cell, trace: forwardRoute(ctx, st, left, cell) }));
          if (routes.some(r => !r.trace)) continue;
          const bound = makeFact([...left, ...right.cells].sort((a, b) => a - b), 'max', Math.max(left.length, left.length - 1 + right.value));
          const step = { kind: 'bound', id: 2, bound, rule: { type: 'group-switch', from: [{ kind: 'capacity', cells: left }, { kind: 'bound', id: 1 }], routes } };
          if (bound.value < bound.cells.length && verify(step, ctx, st, new Map([[1, d.p]]))) plans.push({ bound, steps: [d.step, step] });
        }
      }
      return plans.filter(p => p.steps.some(s => s.rule.type === 'group-switch'));
    }
    const sources = [...native, ...derived.map(d => ({ p: d.p, derived: d.step }))];
    for (let i = 0; i < sources.length; i++) for (let j = i + 1; j < sources.length; j++) for (let k = j + 1; k < sources.length; k++) {
      const selected = [sources[i], sources[j], sources[k]];
      if (!selected.some(s => s.derived)) continue;
      const counts = new Map(); selected.forEach(s => s.p.cells.forEach(c => counts.set(c, (counts.get(c) || 0) + 1)));
      const extras = [...counts].filter(([, n]) => n === 1).map(([cell]) => ({ p: makeFact([cell], 'max', 1), ref: { kind: 'capacity', cells: [cell] } }));
      const parents = [...selected, ...extras], result = cardinal(parents.map(s => s.p), []);
      if (result.value >= result.cells.length || result.cells.length < 3) continue;
      const steps = [], from = [], established = new Map();
      for (const source of parents) {
        if (source.derived) {
          const step = { ...source.derived, id: steps.length + 1 }; steps.push(step); established.set(step.id, step.bound); from.push({ kind: 'bound', id: step.id });
        } else from.push(source.ref);
      }
      const step = { kind: 'bound', id: steps.length + 1, bound: makeFact(result.cells, 'max', result.value), rule: { type: 'source-cover', from, replacements: [] } };
      if (verify(step, ctx, st, established)) { steps.push(step); plans.push({ bound: step.bound, steps }); }
    }
    return plans;
  }

  // Exchange equal-budget groups by cancelling their common cells. This is
  // a comparison of counts, not propagation under a candidate assumption.
  function countComparisonPlans(ctx, st, lowerRef, sources, prior=new Map(), requiredRef=null) {
    const lower=read(lowerRef,ctx,st,prior); if(!lower)return [];
    const candidates=sources.filter(s=>s.p.cells.some(c=>lower.cells.includes(c)) && s.p.cells.filter(c=>!lower.cells.includes(c)).length<=1);
    const plans=[], seen=new Set(); let work=12000;
    function visit(selected,start) {
      if(--work<0)return;
      if(selected.length && (!requiredRef || selected.some(s=>s.ref.kind===requiredRef.kind && s.ref.id===requiredRef.id))) {
        const weights=new Map();selected.forEach(s=>s.p.cells.forEach(c=>weights.set(c,(weights.get(c)||0)+1)));
        const positive=[...weights].filter(([c,k])=>k-(lower.cells.includes(c)?1:0)>0);
        const missing=lower.cells.filter(c=>!weights.has(c)), budget=selected.reduce((n,s)=>n+s.p.value,0);
        if(positive.length===1 && positive[0][1]-(lower.cells.includes(positive[0][0])?1:0)===1 && budget+missing.length-1===lower.value) {
          for(const high of missing) {
            const extras=missing.filter(c=>c!==high), upper=[...selected.map(s=>s.ref),...(extras.length?[{kind:'capacity',cells:extras}]:[])];
            const comparison={lower:lowerRef,upper:upper.length===1 ? upper[0] : upper}, relation=countComparison(comparison,ctx,st,prior);
            if(!relation)continue;
            const key=relation.low+':'+relation.high;
            if(!seen.has(key)){seen.add(key);plans.push({comparison,relation});}
          }
        }
      }
      if(selected.length>=4)return;
      for(let i=start;i<candidates.length && work>=0;i++) {
        if(selected.reduce((n,s)=>n+s.p.value,0)+candidates[i].p.value>lower.value)continue;
        visit([...selected,candidates[i]],i+1);
      }
    }
    visit([],0);return plans;
  }

  function proveSharedCapacity(ctx,st,target) {
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall||target.value!==1)return null;
    const eligible=ctx.clues.filter(c=>physicalClue(ctx,st,c.cell)?.cells.includes(target.cell));if(eligible.length<2)return null;
    const primitive=cap=>{const byId=new Map(cap.steps.map(s=>[s.id,s]));const split=ref=>{const s=ref.kind==='bound'&&byId.get(ref.id);return s?.rule?.type==='sum'?s.rule.from.flatMap(split):s?.rule?.type==='source'?s.rule.from:[ref];};const refs=split(cap.ref);return refs.some(r=>r.kind==='bound')?null:refs;};
    const lower=[];
    for(const clue of eligible) {
      const source=physicalClue(ctx,st,clue.cell);if(!source?.cells.includes(target.cell))continue;
      for(let mask=1;mask<1<<source.cells.length;mask++) {
        const cells=source.cells.filter((_,i)=>mask&1<<i);if(!cells.includes(target.cell))continue;
        const outside=source.cells.filter(c=>!cells.includes(c)),cap=outside.length?tripleCapacity(ctx,st,outside,0,true):{steps:[],value:0};
        const refs=outside.length?primitive(cap):[];if(!refs)continue;
        const value=source.need-cap.value;if(value<=0||value>cells.length)continue;
        lower.push({clue:clue.cell,cells,value,from:[{kind:'clue',cell:clue.cell,side:'min'},...refs],direct:!outside.length});
      }
    }
    lower.sort((a,b)=>a.cells.length-b.cells.length||b.value-a.value);
    let work=6000,best=null;
    function inspect(groups) {
      if(--work<0)return;
      const masks=groups.map(g=>bits(g.cells)),shared=masks.reduce((a,b)=>a&b),union=masks.reduce((a,b)=>a|b),seen=new Set();
      for(const g of groups)for(const c of g.cells.filter(c=>!(shared&(1n<<BigInt(c))))){if(seen.has(c))return;seen.add(c);}
      const outside=members(union^shared);if(!outside.length)return;
      const cap=tripleCapacity(ctx,st,outside,0,true),refs=primitive(cap);if(!refs)return;
      const value=Math.ceil((groups.reduce((n,g)=>n+g.value,0)-cap.value)/groups.length),cells=members(shared);
      if(value!==cells.length||!cells.includes(target.cell))return;
      const steps=[],from=[];
      for(const g of groups) {
        if(g.direct)from.push(g.from[0]);
        else{const id=steps.length+1;steps.push({kind:'bound',id,bound:makeFact(g.cells,'min',g.value),rule:{type:'remainder',from:g.from},presentation:{type:'shared-demand'}});from.push({kind:'bound',id});}
      }
      const id=steps.length+1;steps.push({kind:'bound',id,bound:makeFact(outside,'max',cap.value),rule:{type:refs.length===1?'remainder':'sum',from:refs},presentation:{type:'shared-capacity-cover'}});from.push({kind:'bound',id});
      steps.push({kind:'bound',id:id+1,bound:makeFact(cells,'min',value),rule:{type:'intersection',via:'exclusive',from},conclusions:cells.map(cell=>({cell,val:1})),presentation:{type:'shared-demand-conclusion'}});
      const prior=new Map();if(!steps.every(s=>{const ok=verify(s,ctx,st,prior);if(ok)prior.set(s.id,s.bound);return ok;}))return;
      if(!best||steps.length<best.steps.length)best={direct:true,assume:null,steps};
    }
    function visit(groups,start) {
      if(work<0||best?.steps.length<=3)return;if(groups.length>=2)inspect(groups);if(groups.length>=4)return;
      for(let i=start;i<lower.length&&work>=0;i++)if(!groups.some(g=>g.clue===lower[i].clue))visit([...groups,lower[i]],i+1);
    }
    const direct=lower.filter(g=>g.direct);
    function directVisit(groups,start){if(groups.length>=2)inspect(groups);if(groups.length>=4)return;for(let i=start;i<direct.length;i++)directVisit([...groups,direct[i]],i+1);}
    directVisit([],0);if(best?.steps.length===2)return best;
    visit([],0);return best;
  }

  function proveProjectedCapacity(ctx,st,target) {
    if(!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value!==1)return null;
    const native=E.tripleBlocks(ctx.N).map(cells=>({ref:{kind:'triple',cells},p:read({kind:'triple',cells},ctx,st)})).filter(s=>s.p&&s.p.value<s.p.cells.length);
    const primitive=cap=>{const byId=new Map(cap.steps.map(s=>[s.id,s]));const split=ref=>{const s=ref.kind==='bound'&&byId.get(ref.id);return s?.rule?.type==='sum'?s.rule.from.flatMap(split):s?.rule?.type==='source'?s.rule.from:[ref];};const refs=split(cap.ref);return refs.some(r=>r.kind==='bound')?null:refs;};
    let work=6000;
    for(const quota of ctx.clues) {
      const q=physicalClue(ctx,st,quota.cell);if(!q?.cells.includes(target.cell))continue;
      const scope=q.cells.filter(c=>c!==target.cell),candidates=native.filter(s=>s.p.cells.some(c=>scope.includes(c)));
      function search(selected,start) {
        if(--work<0)return null;
        if(selected.length>=2) {
          const union=selected.flatMap(s=>s.p.cells),inside=union.filter(c=>scope.includes(c)).sort((a,b)=>a-b),outside=union.filter(c=>!scope.includes(c)).sort((a,b)=>a-b);
          if(inside.length&&outside.length&&union.length<=MAX_GROUP)for(const clue of ctx.clues) {
            const source=physicalClue(ctx,st,clue.cell);if(!source||!outside.every(c=>source.cells.includes(c)))continue;
            const cap=tripleCapacity(ctx,st,source.cells.filter(c=>!outside.includes(c)),0,true),parts=primitive(cap);if(!parts)continue;
            const floorValue=source.need-cap.value,budget=selected.reduce((n,s)=>n+s.p.value,0),value=budget-floorValue;
            if(floorValue<=0||value<0||value>=inside.length)continue;
            const rest=scope.filter(c=>!inside.includes(c)),restCap=tripleCapacity(ctx,st,rest,0,true),restRefs=rest.length?primitive(restCap):[];
            if(!restRefs||q.need-value-restCap.value!==1)continue;
            const steps=[{kind:'bound',id:1,bound:makeFact(outside,'min',floorValue),rule:{type:'remainder',from:[{kind:'clue',cell:clue.cell,side:'min'},...parts]}},
              {kind:'bound',id:2,bound:makeFact([...union].sort((a,b)=>a-b),'max',budget),rule:{type:'sum',from:selected.map(s=>s.ref)}},
              {kind:'bound',id:3,bound:makeFact(inside,'max',value),rule:{type:'remainder',from:[{kind:'bound',id:2},{kind:'bound',id:1}]}},
              {kind:'bound',id:4,bound:makeFact([target.cell],'min',1),rule:{type:'remainder',from:[{kind:'clue',cell:quota.cell,side:'min'},{kind:'bound',id:3},...restRefs]},conclusions:[{cell:target.cell,val:1}]}];
            const prior=new Map();if(steps.every(s=>{const ok=verify(s,ctx,st,prior);if(ok)prior.set(s.id,s.bound);return ok;}))return {direct:true,assume:null,steps};
          }
        }
        if(selected.length>=3)return null;
        for(let i=start;i<candidates.length&&work>=0;i++)if(selected.every(s=>!s.p.cells.some(c=>candidates[i].p.cells.includes(c)))) {
          const found=search([...selected,candidates[i]],i+1);if(found)return found;
        }
        return null;
      }
      const result=search([],0);if(result)return result;
      // A joint contradiction is a reusable cap, followed by the same clue
      // subtraction as a native cap. It is not confined to pivot-case search.
      for(let a=0;a<scope.length;a++)for(let b=a+1;b<scope.length;b++) {
        const pair=[scope[a],scope[b]],exclusion=jointExclusion(ctx,st,pair,[quota.cell]);
        if(!exclusion||exclusion.trace.length>4)continue;
        const rest=scope.filter(c=>!pair.includes(c)),cap=tripleCapacity(ctx,st,rest,0,true),refs=rest.length?primitive(cap):[];
        if(!refs||q.need-1-cap.value!==1)continue;
        const steps=[{kind:'bound',id:1,bound:makeFact(pair,'max',1),rule:{type:'joint-cap',from:[{kind:'capacity',cells:pair}],excluded:[quota.cell],exclusion}},
          {kind:'bound',id:2,bound:makeFact([target.cell],'min',1),rule:{type:'remainder',from:[{kind:'clue',cell:quota.cell,side:'min'},{kind:'bound',id:1},...refs]},conclusions:[{cell:target.cell,val:1}]}];
        const prior=new Map();if(steps.every(s=>{const ok=verify(s,ctx,st,prior);if(ok)prior.set(s.id,s.bound);return ok;}))return {direct:true,assume:null,steps};
      }
    }
    return null;
  }

  function inspectPivotCases(rule,ctx,st,established) {
    const group=read(rule.from,ctx,st,established);
    if(rule.type!=='triple-pivot-cases' || !ctx.triple || ctx.multi || ctx.liar || ctx.wall || !group || group.side!=='min' ||
      group.value!==group.cells.length-1 || group.cells.length<2 || !group.cells.includes(rule.pivot) || st[rule.pivot]!==UNK ||
      !rule.target || rule.target.value!==0 || st[rule.target.cell]!==UNK || group.cells.includes(rule.target.cell) || !Array.isArray(rule.cases) || rule.cases.length!==2)return null;
    for(let i=0;i<2;i++) {
      const item=rule.cases[i];if(item.value!==1-i || !Array.isArray(item.steps))return null;
      const before=st.slice(),prior=new Map(established);before[rule.pivot]=item.value;
      for(const step of item.steps) {
        if(step.kind!=='bound' || !verify(step,ctx,before,prior))return null;
        prior.set(step.id,step.bound);
        if(step.conclusions) {
          const forced=fill({kind:'bound',id:step.id},ctx,before,prior);
          if(JSON.stringify(forced)!==JSON.stringify(step.conclusions))return null;
          for(const x of step.conclusions)before[x.cell]=x.val;
        }
      }
      const trace=forwardRoute(ctx,before,null,rule.target.cell,prior);
      if(!trace || JSON.stringify(trace)!==JSON.stringify(item.finish))return null;
    }
    return {group,conclusions:[{cell:rule.target.cell,val:0}]};
  }

  function provePivotCases(ctx,st,target) {
    if(!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value!==0)return null;
    const blocks=E.tripleBlocks(ctx.N);
    for(const clue of ctx.clues) {
      const source=physicalClue(ctx,st,clue.cell);if(!source || source.cells.includes(target.cell))continue;
      for(let mask=1;mask<1<<source.cells.length;mask++) {
        const cells=source.cells.filter((_,i)=>mask&1<<i);if(cells.length<2 || cells.length>4)continue;
        const cap=tripleCapacity(ctx,st,source.cells.filter(c=>!cells.includes(c)),0,true),byId=new Map(cap.steps.map(s=>[s.id,s]));
        const split=ref=>{const s=ref.kind==='bound'&&byId.get(ref.id);return s?.rule?.type==='sum'?s.rule.from.flatMap(split):s?.rule?.type==='source'?s.rule.from:[ref];};
        const refs=split(cap.ref);if(refs.some(r=>r.kind==='bound') || source.need-cap.value!==cells.length-1)continue;
        const premise={kind:'bound',id:1,bound:makeFact(cells,'min',cells.length-1),rule:{type:'remainder',from:[{kind:'clue',cell:clue.cell,side:'min'},...refs]}};
        if(!verify(premise,ctx,st,new Map()))continue;
        const prior=new Map([[1,premise.bound]]);
        for(const pivot of cells) {
          const negative=st.slice();negative[pivot]=0;
          const remaining=cells.filter(c=>c!==pivot), negStep={kind:'bound',id:2,bound:makeFact(remaining,'min',remaining.length),
            rule:{type:'reduce-known',from:[{kind:'bound',id:1}]},conclusions:remaining.map(cell=>({cell,val:1}))};
          if(!verify(negStep,ctx,negative,prior))continue;
          remaining.forEach(c=>negative[c]=1);
          const negativeFinish=forwardRoute(ctx,negative,null,target.cell,new Map([...prior,[2,negStep.bound]]));
          if(!negativeFinish || negativeFinish.length>2)continue;
          const positive=st.slice();positive[pivot]=1;
          for(const block of blocks.filter(b=>b.includes(pivot)&&b.includes(target.cell))) {
            const partner=block.find(c=>c!==pivot&&c!==target.cell);if(positive[partner]!==UNK)continue;
            const counted=prove(ctx,positive,{cell:partner,value:1});
            if(counted&&counted.steps.length<=6&&counted.steps.every(s=>s.kind==='bound'&&['source','sum','remainder','joint-cap'].includes(s.rule.type))) {
              const offset=prior.size,steps=counted.steps.map(s=>({...s,id:s.id+offset,rule:{...s.rule,from:s.rule.from.map(r=>r.kind==='bound'?{...r,id:r.id+offset}:r)}})),checked=new Map(prior),after=positive.slice();
              const valid=steps.every(s=>{const ok=verify(s,ctx,after,checked);if(ok){checked.set(s.id,s.bound);for(const x of s.conclusions||[])after[x.cell]=x.val;}return ok;});
              const finish=valid&&forwardRoute(ctx,after,null,target.cell,checked);
              if(finish&&finish.length<=2){const rule={type:'triple-pivot-cases',pivot,from:{kind:'bound',id:1},target,cases:[{value:1,steps,finish},{value:0,steps:[negStep],finish:negativeFinish}]};const info=inspectPivotCases(rule,ctx,st,prior);if(info)return {direct:true,assume:null,steps:[premise,{kind:'derive',rule,conclusions:info.conclusions}]};}
            }
            for(const quota of ctx.clues) {
              const q=physicalClue(ctx,positive,quota.cell);if(!q?.cells.includes(partner))continue;
              const rest=q.cells.filter(c=>c!==partner), options=blocks.map(cells=>({ref:{kind:'triple',cells},p:read({kind:'triple',cells},ctx,positive)}))
                .filter(s=>s.p&&s.p.cells.every(c=>rest.includes(c)));
              rest.forEach(c=>options.push({ref:{kind:'capacity',cells:[c]},p:makeFact([c],'max',1)}));
              for(let a=0;a<rest.length;a++)for(let b=a+1;b<rest.length;b++) {
                const start=rest[a],end=rest[b],trace=forwardRoute(ctx,positive,start,end,prior);
                if(trace&&trace.length<=4)options.push({p:makeFact([start,end].sort((a,b)=>a-b),'max',1),start,target:end,trace});
                const pair=[start,end].sort((a,b)=>a-b),exclusion=jointExclusion(ctx,positive,pair,[quota.cell]);
                if(exclusion&&exclusion.trace.length<=4)options.push({p:makeFact(pair,'max',1),exclusion,excluded:[quota.cell]});
              }
              let best=null;
              function cover(left,selected,value) {
                if(value>q.need-1 || selected.filter(s=>s.trace||s.exclusion).length>1)return;
                if(!left.length){if(value===q.need-1&&(!best||selected.length<best.length))best=selected;return;}
                if(selected.length>=4)return;
                for(const option of options)if(option.p.cells.includes(left[0])&&option.p.cells.every(c=>left.includes(c)))cover(left.filter(c=>!option.p.cells.includes(c)),[...selected,option],value+option.p.value);
              }
              cover(rest,[],0);if(!best)continue;
              const steps=[],from=[{kind:'clue',cell:quota.cell,side:'min'}],checked=new Map(prior);
              for(const option of best) {
                if(option.ref){from.push(option.ref);continue;}
                const step={kind:'bound',id:checked.size+1,bound:option.p,rule:option.exclusion ? {type:'joint-cap',from:[{kind:'capacity',cells:option.p.cells}],excluded:option.excluded,exclusion:option.exclusion}
                  :{type:'implication-cap',from:[{kind:'capacity',cells:option.p.cells}],start:option.start,target:option.target,trace:option.trace}};
                if(!verify(step,ctx,positive,checked))break;steps.push(step);checked.set(step.id,step.bound);from.push({kind:'bound',id:step.id});
              }
              const fillStep={kind:'bound',id:checked.size+1,bound:makeFact([partner],'min',1),rule:{type:'remainder',from},conclusions:[{cell:partner,val:1}]};
              if(!verify(fillStep,ctx,positive,checked))continue;steps.push(fillStep);checked.set(fillStep.id,fillStep.bound);
              const after=positive.slice();after[partner]=1;const finish=forwardRoute(ctx,after,null,target.cell,checked);if(!finish||finish.length>2)continue;
              const rule={type:'triple-pivot-cases',pivot,from:{kind:'bound',id:1},target,cases:[{value:1,steps,finish},{value:0,steps:[negStep],finish:negativeFinish}]};
              const info=inspectPivotCases(rule,ctx,st,prior);
              if(info)return {direct:true,assume:null,steps:[premise,{kind:'derive',rule,conclusions:info.conclusions}]};
            }
          }
        }
      }
    }
    return null;
  }

  function proveCountComparisonCover(ctx, st, target) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value!==0) return null;
    const triples=E.tripleBlocks(ctx.N).map(cells=>({ref:{kind:'triple',cells},p:read({kind:'triple',cells},ctx,st)})).filter(s=>s.p);
    const replacementStep=(ref,relation,comparison,id,prior)=>{
      const p=read(ref,ctx,st,prior), weights=new Map();
      p.cells.forEach(c=>{ const cell=c===relation.high ? relation.low : c; weights.set(cell,(weights.get(cell)||0)+1); });
      let budget=p.value,value=0; for(const k of [...weights.values()].sort((a,b)=>a-b)){if(k>budget)break;budget-=k;value++;}
      const step={kind:'bound',id,bound:makeFact([...weights.keys()].sort((a,b)=>a-b),'max',value),rule:{type:'source-cover',from:[ref],
        replacements:[{index:0,...relation,comparison}]}};
      return verify(step,ctx,st,prior) ? step : null;
    };
    for(const clue of ctx.clues) for(const {comparison,relation} of countComparisonPlans(ctx,st,{kind:'clue',cell:clue.cell,side:'min'},triples)) {
      for(const origin of triples) {
        if(!origin.p.cells.includes(relation.high))continue;
        const first=replacementStep(origin.ref,relation,comparison,1,new Map());
        if(!first || first.bound.value>=first.bound.cells.length)continue;
        const prior=new Map([[1,first.bound]]);
        for(const whole of ctx.clues) {
          const source=physicalClue(ctx,st,whole.cell); if(!source || source.cells.includes(target.cell) || !first.bound.cells.every(c=>source.cells.includes(c)))continue;
          const available=[{ref:{kind:'bound',id:1},p:first.bound},...triples.filter(s=>s.p.cells.every(c=>source.cells.includes(c)))];
          for(const {comparison:comparison2,relation:relation2} of countComparisonPlans(ctx,st,{kind:'clue',cell:whole.cell,side:'min'},available,prior,{kind:'bound',id:1})) {
            for(const targetTriple of triples.filter(s=>s.p.cells.includes(target.cell)&&s.p.cells.includes(relation2.high))) {
              const next=replacementStep(targetTriple.ref,relation2,comparison2,2,prior);if(!next || !next.bound.cells.includes(target.cell))continue;
              const established=new Map([...prior,[2,next.bound]]);
              for(const other of triples.filter(s=>s.p.cells.includes(target.cell))) {
                const floorCells=[...new Set([...next.bound.cells,...other.p.cells])].filter(c=>c!==target.cell).sort((a,b)=>a-b);
                if(!floorCells.every(c=>source.cells.includes(c)))continue;
                const complement=source.cells.filter(c=>!floorCells.includes(c)), cap=tripleCapacity(ctx,st,complement,2,true);
                const byId=new Map(cap.steps.map(s=>[s.id,s]));
                const split=ref=>{const s=ref.kind==='bound'&&byId.get(ref.id);return s?.rule?.type==='sum'?s.rule.from.flatMap(split):s?.rule?.type==='source'?s.rule.from:[ref];};
                const refs=split(cap.ref);if(refs.some(r=>r.kind==='bound'))continue;
                const floor={kind:'bound',id:3,bound:makeFact(floorCells,'min',source.need-cap.value),rule:{type:'remainder',from:[{kind:'clue',cell:whole.cell,side:'min'},...refs]}};
                if(!verify(floor,ctx,st,established))continue;
                const budget=next.bound.value+other.p.value-floor.bound.value;
                if(budget<0 || Math.floor(budget/2)!==0)continue;
                established.set(3,floor.bound);
                const end={kind:'bound',id:4,bound:makeFact([target.cell],'max',0),rule:{type:'intersection',via:'exclusive',from:[{kind:'bound',id:2},other.ref,{kind:'bound',id:3}]},
                  conclusions:[{cell:target.cell,val:0}],presentation:{type:'shared-capacity'}};
                if(verify(end,ctx,st,established))return {direct:true,assume:null,steps:[first,next,floor,end]};
              }
            }
          }
        }
      }
    }
    return null;
  }

  function proveCountExchange(ctx, st, target) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value !== 0) return null;
    const triples = E.tripleBlocks(ctx.N).map(cells => ({ ref: { kind: 'triple', cells }, bound: read({ kind: 'triple', cells }, ctx, st) })).filter(p => p.bound);
    for (const clue of ctx.clues) {
      const lowerRef = { kind: 'clue', cell: clue.cell, side: 'exact' }, lower = read(lowerRef, ctx, st, new Map());
      if (!lower) continue;
      for (const upper of triples) {
        if (upper.bound.value !== lower.value) continue;
        const high = lower.cells.filter(c => !upper.bound.cells.includes(c)), low = upper.bound.cells.filter(c => !lower.cells.includes(c));
        if (high.length !== 1 || low.length !== 1) continue;
        for (const origin of triples) {
          if (!origin.bound.cells.includes(high[0]) || !origin.bound.cells.includes(low[0])) continue;
          const pair = origin.bound.cells.filter(c => c !== high[0]);
          if (pair.length !== 2 || origin.bound.value !== 2) continue;
          const first = { kind: 'bound', id: 1, bound: makeFact(pair, 'max', 1), rule: { type: 'source-cover', from: [origin.ref],
            replacements: [{ index: 0, low: low[0], high: high[0], comparison: { lower: lowerRef, upper: upper.ref } }] } };
          if (!verify(first, ctx, st, new Map())) continue;
          for (const whole of ctx.clues) {
            const source = physicalClue(ctx, st, whole.cell);
            if (!source || !pair.every(c => source.cells.includes(c)) || source.cells.includes(target.cell)) continue;
            const remainder = source.cells.filter(c => !pair.includes(c)), cap = tripleCapacity(ctx, st, remainder, 1, true);
            if (1 + cap.value !== source.need) continue;
            const byId = new Map(cap.steps.map(s => [s.id, s]));
            const split = ref => {
              const s = ref.kind === 'bound' && byId.get(ref.id);
              return s?.rule?.type === 'sum' ? s.rule.from.flatMap(split) : s?.rule?.type === 'source' ? s.rule.from : [ref];
            };
            const refs = [{ kind: 'bound', id: 1 }, ...split(cap.ref)];
            if (refs.some(r => r.kind === 'bound' && r.id !== 1)) continue;
            const established = new Map([[1, first.bound]]);
            const exact = proveExactPartition(ctx, st, { kind: 'clue', cell: whole.cell, side: 'exact' }, refs, established);
            if (!exact) continue;
            exact.forEach(s => established.set(s.id, s.bound));
            const bases = [first, ...exact];
            const single = exact.find(s => s.bound.cells.length === 1 && s.bound.value === 1);
            if (!single) continue;
            const caps = [];
            for (const t of triples) {
              if (!t.bound.cells.includes(single.bound.cells[0]) || t.bound.value < 1) continue;
              const cells = t.bound.cells.filter(c => !single.bound.cells.includes(c));
              if (cells.length !== 2) continue;
              caps.push({ kind: 'bound', bound: makeFact(cells, 'max', t.bound.value - 1), rule: { type: 'remainder',
                from: [t.ref, { kind: 'bound', id: single.id }] }, presentation: { type: 'exchange-subtract' } });
            }
            for (const small of caps) for (const lowerStep of exact) {
              const hi = lowerStep.bound.cells.filter(c => !small.bound.cells.includes(c)), lo = small.bound.cells.filter(c => !lowerStep.bound.cells.includes(c));
              if (hi.length !== 1 || lo.length !== 1 || lowerStep.bound.value !== small.bound.value) continue;
              for (const t of triples) {
                if (!t.bound.cells.includes(target.cell) || !t.bound.cells.includes(hi[0]) || !t.bound.cells.includes(lo[0])) continue;
                const steps = bases.map(s => ({ ...s })), prior = new Map(established), add = s => {
                  s = { ...s, id: steps.length + 1 }; if (!verify(s, ctx, st, prior)) return null;
                  steps.push(s); prior.set(s.id, s.bound); return { kind: 'bound', id: s.id };
                };
                const smallRef = add(small); if (!smallRef) continue;
                const replaced = t.bound.cells.filter(c => c !== hi[0]);
                const coverRef = add({ kind: 'bound', bound: makeFact(replaced, 'max', 1), rule: { type: 'source-cover', from: [t.ref], replacements: [{ index: 0,
                  low: lo[0], high: hi[0], comparison: { lower: { kind: 'bound', id: lowerStep.id }, upper: smallRef } }] } });
                if (!coverRef) continue;
                for (const other of caps.filter(s => s.bound.cells.includes(target.cell))) {
                  const floor = exact.find(s => s.bound.value === 1 && bits(s.bound.cells) === bits([...new Set([...replaced, ...other.bound.cells])].filter(c => c !== target.cell)));
                  if (!floor) continue;
                  const otherRef = add(other); if (!otherRef) continue;
                  const end = add({ kind: 'bound', bound: makeFact([target.cell], 'max', 0), rule: { type: 'intersection', via: 'exclusive', from: [coverRef, otherRef, { kind: 'bound', id: floor.id }] },
                    conclusions: [{ cell: target.cell, val: 0 }], presentation: { type: 'shared-capacity' } });
                  if (end) return { direct: true, assume: null, steps };
                }
              }
            }
          }
        }
      }
    }
    return null;
  }

  function proveLogicalCapacity(ctx, st, target, classified = false) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value !== MINE) return null;
    for (const clue of ctx.clues) {
      const source = physicalClue(ctx, st, clue.cell);
      if (!source?.cells.includes(target.cell)) continue;
      const other = source.cells.filter(c => c !== target.cell);
      const plans = logicalCapPlans(ctx, st, other, classified).sort((a, b) => a.bound.value - b.bound.value || a.steps.length - b.steps.length);
      for (const plan of plans) {
        const rest = other.filter(c => !plan.bound.cells.includes(c)), cap = tripleCapacity(ctx, st, rest, plan.steps.length, true);
        if (source.need - plan.bound.value - cap.value !== 1) continue;
        const steps = [...plan.steps, ...cap.steps], from = [{ kind: 'bound', id: plan.steps.at(-1).id }, ...(rest.length ? [cap.ref] : [])];
        const id = steps.length + 1;
        steps.push({ kind: 'bound', id, bound: makeFact([target.cell], 'min', 1), rule: { type: 'remainder',
          from: [{ kind: 'clue', cell: clue.cell, side: 'min' }, ...from] }, conclusions: [{ cell: target.cell, val: MINE }] });
        const established = new Map();
        if (steps.every(s => { const ok = verify(s, ctx, st, established); if (ok) established.set(s.id, s.bound); return ok; }))
          return { direct: true, assume: null, steps };
      }
    }
    return null;
  }

  // Enumerate exact local placements. Every discarded placement has a checked
  // unit-propagation conflict; every retained one proves the requested target.
  const layoutBlocks=new WeakMap();
  const dominoRunBlocksCache=new WeakMap();
  function layoutSource(ctx,st,ref) {
    if(ref?.kind==='layout-pack'&&ctx.triple&&Array.isArray(ref.lines)&&ref.lines.length>0&&ref.lines.length<=4){
      const q=physicalClue(ctx,st,ref.cell);if(!q)return null;
      const used=new Set(),parts=[];let capacity=0;
      for(const line of ref.lines){
        const b=layoutSource(ctx,st,{kind:'triple',cells:line});if(!b)return null;
        const cells=b.cells.filter(c=>st[c]===UNK),cap=2-b.cells.filter(c=>st[c]===MINE).length;
        if(cap<0||cap>=cells.length||cells.some(c=>used.has(c)||!q.cells.includes(c)))return null;
        cells.forEach(c=>used.add(c));parts.push({cells,cap,line});capacity+=cap;
      }
      const cells=q.cells.filter(c=>!used.has(c));
      return cells.length&&capacity+cells.length===q.need?{cells,quota:cells.length,exact:true,parts,need:q.need}:null;
    }
    if(ref?.kind==='total'&&Number.isInteger(ctx.total))return {cells:Array.from(st.keys()),quota:ctx.total,exact:true};
    // Project the no-checkerboard rule onto this face. A count outside
    // the face is only used through the places it still has available.
    if(ref?.kind==='layout-face'){
      const h=ref.top,n=ctx.N;
      if(!ctx.outside||!Number.isInteger(h)||h<0||h%n===n-1||h+n+1>=st.length||![0,1].includes(ref.val))return null;
      const face=[h,h+1,h+n,h+n+1],unknown=face.filter(c=>st[c]===UNK);
      const source=ref.from&&['clue','total'].includes(ref.from.kind)&&layoutSource(ctx,st,ref.from);
      if(ref.from&&!source)return null;
      const need=source?source.quota-source.cells.filter(c=>st[c]===1).length:0;
      const slots=source?source.cells.filter(c=>st[c]===UNK):[];
      const on=unknown.filter(c=>slots.includes(c)),off=slots.length-on.length,models=[];
      for(let mask=0;mask<1<<unknown.length;mask++){
        const bit=c=>(mask>>unknown.indexOf(c))&1;
        const [a,b,c,d]=face.map(k=>st[k]===UNK?bit(k):st[k]);
        if(a===d&&b===c&&a!==b)continue;
        const rest=need-on.reduce((s,k)=>s+bit(k),0);
        if(rest>=0&&rest<=off)models.push(mask);
      }
      if(!models.length)return {cells:[],quota:-1,exact:true};
      const cells=unknown.filter((c,i)=>models.every(m=>((m>>i)&1)===ref.val));
      return {cells,quota:ref.val*cells.length,exact:true};
    }
    if(ref?.kind==='clue') {
      const clue=ctx.clues.find(c=>c.cell===ref.cell);
      return clue?{cells:ctx.adj[ref.cell],quota:clue.value,exact:true}:null;
    }
    if(ref?.kind==='triple'&&ctx.triple&&validCells(ref.cells,st.length)) {
      if(!layoutBlocks.has(ctx))layoutBlocks.set(ctx,new Map(E.tripleBlocks(ctx.N).map(b=>[bits(b).toString(),b])));
      const block=layoutBlocks.get(ctx).get(bits(ref.cells).toString());
      return block?{cells:block,quota:2,exact:false}:null;
    }
    return null;
  }
  function layoutPlacements(cells,need) {
    const layouts=[];
    for(let mask=0;mask<1<<cells.length;mask++) {
      const mines=cells.filter((_,i)=>mask&1<<i);if(mines.length===need)layouts.push(mines);
    }
    return layouts;
  }
  function replayLayout(ctx,initial,cells,mines,trace,conflict=null,target=null) {
    if(!Array.isArray(mines)||mines.some((c,i)=>!cells.includes(c)||i&&mines[i-1]>=c)||!Array.isArray(trace)||trace.length>100)return null;
    const st=initial.slice();cells.forEach(c=>st[c]=mines.includes(c)?1:0);
    for(const t of trace) {
      if(!t)return null;
      const source=layoutSource(ctx,st,t.ref);if(!source||!validCells(t.cells,st.length)||![0,1].includes(t.val))return null;
      const unknown=source.cells.filter(c=>st[c]===UNK),remaining=source.quota-source.cells.filter(c=>st[c]===MINE).length;
      if(t.cells.some(c=>!unknown.includes(c))||!(t.val===0?remaining===0:source.exact&&remaining===unknown.length))return null;
      t.cells.forEach(c=>st[c]=t.val);
    }
    if(conflict) {
      const source=layoutSource(ctx,st,conflict);if(!source)return null;
      const remaining=source.quota-source.cells.filter(c=>st[c]===MINE).length,unknown=source.cells.filter(c=>st[c]===UNK).length;
      if(!(remaining<0||source.exact&&remaining>unknown))return null;
    } else if(!target||st[target.cell]!==target.value)return null;
    return st;
  }
  function layoutPackUnit(ctx,st,refs){
    for(const clue of ctx.clues){
      const q=physicalClue(ctx,st,clue.cell);if(!q||q.need<=0||q.need>=q.cells.length)continue;
      const candidates=[];
      for(const ref of refs)if(ref.kind==='triple'){
        const cells=ref.cells.filter(c=>st[c]===UNK),cap=2-ref.cells.filter(c=>st[c]===MINE).length;
        if(cap>=0&&cells.length>cap&&cells.every(c=>q.cells.includes(c)))candidates.push({cells,line:ref.cells,save:cells.length-cap});
      }
      function visit(i,used,left,lines){
        if(!left){
          const cells=q.cells.filter(c=>!used.has(c));
          return cells.length?{ref:{kind:'layout-pack',cell:clue.cell,lines},cells,val:MINE}:null;
        }
        for(let j=i;j<candidates.length;j++){
          const p=candidates[j];if(p.save>left||p.cells.some(c=>used.has(c)))continue;
          const t=visit(j+1,new Set([...used,...p.cells]),left-p.save,[...lines,p.line]);if(t)return t;
        }
        return null;
      }
      const unit=visit(0,new Set(),q.cells.length-q.need,[]);if(unit)return unit;
    }
    return null;
  }
  function closeLayout(ctx,initial,cells,mines,refs,target,deadline,smallPack=false,second=null) {
    const st=initial.slice(),trace=[];cells.forEach(c=>st[c]=mines.includes(c)?1:0);
    for(let round=0;round<st.length&&trace.length<100;round++) {
      if(Date.now()>deadline)return null;
      // Check all current contradictions before producing more consequences.
      // A layout which already assigns the target needs no target proof.
      for(const ref of refs) {
        const source=layoutSource(ctx,st,ref),unknown=source.cells.filter(c=>st[c]===UNK),remaining=source.quota-source.cells.filter(c=>st[c]===MINE).length;
        if(remaining<0||source.exact&&remaining>unknown.length)return {mines,trace,conflict:ref};
      }
      if(cells.includes(target.cell)&&st[target.cell]===target.value)return {mines,trace};
      let changed=false;
      for(const ref of refs) {
        const source=layoutSource(ctx,st,ref),unknown=source.cells.filter(c=>st[c]===UNK),remaining=source.quota-source.cells.filter(c=>st[c]===MINE).length;
        if(remaining<0||source.exact&&remaining>unknown.length)return {mines,trace,conflict:ref};
        const val=remaining===0?0:source.exact&&remaining===unknown.length?1:UNK;
        if(val===UNK||!unknown.length)continue;
        trace.push({ref,cells:unknown,val});unknown.forEach(c=>st[c]=val);changed=true;break;
      }
      if(smallPack&&st[target.cell]===target.value&&(!second||st[second.cell]===second.value))return {mines,trace};
      if(!changed&&smallPack){const t=layoutPackUnit(ctx,st,refs);if(t){trace.push(t);t.cells.forEach(c=>st[c]=t.val);changed=true;}}
      if(!changed&&ctx.outside&&!smallPack){
        const faces=E.quadBlocks(ctx.N);
        outer:for(const from of [null,...refs.filter(r=>r.kind==='clue'||r.kind==='total')])for(const face of faces){
          if(Date.now()>deadline)return null;
          if(from?.kind==='clue'&&!face.some(c=>st[c]===UNK&&ctx.adj[from.cell].includes(c)))continue;
          for(const val of [0,1]){
            const ref={kind:'layout-face',top:face[0],val,...(from?{from}:{})},q=layoutSource(ctx,st,ref);
            if(q.quota<0)return {mines,trace,conflict:ref};
            if(!q.cells.length)continue;
            trace.push({ref,cells:q.cells,val});q.cells.forEach(c=>st[c]=val);changed=true;break outer;
          }
        }
      }
      if(!changed)return st[target.cell]===target.value?{mines,trace}:null;
    }
    return null;
  }
  function layoutDecidesTarget(rule) {
    return rule?.type==='clue-layout-cases'&&Array.isArray(rule.cells)&&rule.cells.includes(rule.target?.cell)&&
      Array.isArray(rule.layouts)&&rule.layouts.length>0&&rule.layouts.every(item=>Array.isArray(item.mines)&&Number(item.mines.includes(rule.target.cell))===rule.target.value);
  }
  function trimLayoutConflict(ctx,initial,cells,item) {
    if(item.conflict.kind==='layout-face'||item.trace.some(t=>t.ref.kind==='layout-face'))return item.trace;
    const source=layoutSource(ctx,initial,item.conflict),needed=new Set(source.cells),kept=[];
    for(const t of [...item.trace].reverse()) {
      const relevant=t.cells.filter(c=>needed.has(c));if(!relevant.length)continue;
      kept.push({...t,cells:relevant});layoutSource(ctx,initial,t.ref).cells.forEach(c=>needed.add(c));
    }
    let trace=kept.reverse();
    if(!replayLayout(ctx,initial,cells,item.mines,trace,item.conflict))trace=item.trace;
    for(let i=trace.length-1;i>=0;i--) {
      const reduced=trace.filter((_,j)=>j!==i);
      if(replayLayout(ctx,initial,cells,item.mines,reduced,item.conflict))trace=reduced;
    }
    return trace;
  }
  function mirrorCell(n,c,axis,origin){
    const y=Math.floor(origin/n),x=origin%n,r=Math.floor(c/n)-y,k=c%n-x;
    const [dy,dx]=[[k,r],[-k,-r],[-r,k],[r,-k]][axis],rr=y+dy,cc=x+dx;
    return rr>=0&&cc>=0&&rr<n&&cc<n?rr*n+cc:-1;
  }
  function mirrorTrace(n,trace,axis,origin){
    const m=c=>mirrorCell(n,c,axis,origin),ms=c=>c.map(m).sort((a,b)=>a-b);
    return trace.map(t=>({ref:t.ref.kind==='layout-pack'?{kind:'layout-pack',cell:m(t.ref.cell),lines:t.ref.lines.map(ms)}:
      t.ref.kind==='triple'?{kind:'triple',cells:ms(t.ref.cells)}:{kind:'clue',cell:m(t.ref.cell)},cells:ms(t.cells),val:t.val}));
  }
  function foldSmallLayouts(rule,ctx,initial,refs,deadline){
    const {cells,target,layouts}=rule;
    for(let j=1;j<layouts.length;j++)for(let i=0;i<j;i++){
      const a=layouts[i],b=layouts[j];if(a.mirror||b.mirror||layouts.some(x=>x.mirror?.of===i))continue;
      for(let axis=0;axis<4;axis++){
        const m=c=>mirrorCell(ctx.N,c,axis,rule.clue);
        if(m(target.cell)<0||!cells.every(c=>cells.includes(m(c)))||bits(a.mines.map(m))!==bits(b.mines))continue;
        const second={cell:m(target.cell),value:target.value};
        const full=closeLayout(ctx,initial,cells,a.mines,refs,target,deadline,true,second);
        if(!full||full.conflict)continue;
        const valid=t=>replayLayout(ctx,initial,cells,a.mines,t,null,target)&&replayLayout(ctx,initial,cells,b.mines,mirrorTrace(ctx.N,t,axis,rule.clue),null,target);
        let t=full.trace;if(!valid(t))continue;
        for(let k=t.length-1;k>=0;k--){const cut=t.filter((_,z)=>k!==z);if(valid(cut))t=cut;}
        a.trace=t;b.trace=mirrorTrace(ctx.N,t,axis,rule.clue);b.mirror={of:i,axis};break;
      }
    }
  }
  function inspectLayoutCases(rule,ctx,initial) {
    if(rule?.type!=='clue-layout-cases'||ctx.multi||ctx.liar||ctx.wall||!rule.target||initial[rule.target.cell]!==UNK)return null;
    const source=physicalClue(ctx,initial,rule.clue);
    if(!source||source.cells.length>8||!validCells(rule.cells,initial.length)||bits(rule.cells)!==bits(source.cells)||
      rule.need!==source.need||!Array.isArray(rule.layouts)||!rule.layouts.length||!Array.isArray(rule.excluded))return null;
    const possible=layoutPlacements(source.cells,source.need),seen=new Set();
    for(const [discarded,list]of [[false,rule.layouts],[true,rule.excluded]])for(const item of list) {
      if(!item||!Array.isArray(item.mines)||item.mines.length!==source.need)return null;
      const key=item.mines.join(',');if(seen.has(key)||!possible.some(p=>p.join(',')===key)||discarded!==Boolean(item.conflict))return null;
      if(!replayLayout(ctx,initial,source.cells,item.mines,item.trace,item.conflict,rule.target))return null;
      seen.add(key);
    }
    for(const [j,b] of rule.layouts.entries())if(b.mirror!==undefined){
      const i=b.mirror?.of,axis=b.mirror?.axis;
      if(!Number.isInteger(i)||i<0||i>=j||rule.layouts[i].mirror||!Number.isInteger(axis)||axis<0||axis>3)return null;
      const m=c=>mirrorCell(ctx.N,c,axis,rule.clue),a=rule.layouts[i];
      if(!rule.cells.every(c=>rule.cells.includes(m(c)))||bits(a.mines.map(m))!==bits(b.mines)||
        JSON.stringify(mirrorTrace(ctx.N,a.trace,axis,rule.clue))!==JSON.stringify(b.trace))return null;
    }
    return seen.size===possible.length?{source,conclusions:[{cell:rule.target.cell,val:rule.target.value}]}:null;
  }
  function proveLayoutCases(ctx,initial,target,smallPack=false,maxRetained=4) {
    if(ctx.multi||ctx.liar||ctx.wall)return null;
    const deadline=Date.now()+400,refs=[...(!smallPack&&Number.isInteger(ctx.total)?[{kind:'total'}]:[]),...ctx.clues.map(c=>({kind:'clue',cell:c.cell})),...(ctx.triple?E.tripleBlocks(ctx.N).map(cells=>({kind:'triple',cells})):[])];
    for(const clue of ctx.clues) {
      const source=physicalClue(ctx,initial,clue.cell);if(!source||source.cells.length>8||source.need<1||source.need>=source.cells.length)continue;
      const layouts=[],excluded=[];let complete=true;
      if(smallPack&&(source.cells.includes(target.cell)||source.cells.length>4||source.need!==1&&source.need!==source.cells.length-1))continue;
      for(const mines of layoutPlacements(source.cells,source.need)) {
        const item=closeLayout(ctx,initial,source.cells,mines,refs,target,deadline,smallPack);
        if(!item){complete=false;break;}
        if(smallPack&&item.conflict){complete=false;break;}
        if(item.conflict)item.trace=trimLayoutConflict(ctx,initial,source.cells,item);
        else if(smallPack){
          for(let i=item.trace.length-1;i>=0;i--){
            const reduced=item.trace.filter((_,j)=>i!==j);
            if(replayLayout(ctx,initial,source.cells,mines,reduced,null,target))item.trace=reduced;
          }
        }
        else if(item.trace.some(t=>t.ref.kind==='layout-face')){
          for(let i=item.trace.length-1;i>=0;i--){
            const cut=item.trace.filter((_,j)=>j!==i);
            if(replayLayout(ctx,initial,source.cells,mines,cut,null,target))item.trace=cut;
          }
        }else {
          const needed=new Set([target.cell]),kept=[];
          for(const t of [...item.trace].reverse())if(t.cells.some(c=>needed.has(c))){kept.push(t);layoutSource(ctx,initial,t.ref).cells.forEach(c=>needed.add(c));}
          const trace=kept.reverse();if(replayLayout(ctx,initial,source.cells,mines,trace,null,target))item.trace=trace;
        }
        (item.conflict?excluded:layouts).push(item);if(layouts.length>maxRetained){complete=false;break;}
      }
      if(!complete||!layouts.length)continue;
      if(smallPack&&!layouts.some(l=>l.trace.some(t=>t.ref.kind==='layout-pack')))continue;
      const rule={type:'clue-layout-cases',clue:clue.cell,cells:source.cells,need:source.need,layouts,excluded,target};
      if(smallPack)foldSmallLayouts(rule,ctx,initial,refs,deadline);
      const info=inspectLayoutCases(rule,ctx,initial);if(info)return {direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:info.conclusions}]};
      if(Date.now()>deadline)break;
    }
    return null;
  }

  // Eliminate the common neighborhood and enumerate cardinalities of an
  // exclusive region, rather than exponentially many mine placements.
  function inspectDifferenceCapacity(rule,ctx,st) {
    if(rule?.type!=='clue-difference-capacity'||ctx.multi||ctx.liar||ctx.wall||(!ctx.triple&&!ctx.domino)||
      !Array.isArray(rule.clues)||rule.clues.length!==2||rule.clues[0]===rule.clues[1])return null;
    const capKind=rule.cap?.kind;
    if(capKind!=='triple'&&capKind!=='domino-run')return null;
    if(capKind==='triple'&&!ctx.triple)return null;
    if(capKind==='domino-run'&&!ctx.domino)return null;
    const sources=rule.clues.map(c=>physicalClue(ctx,st,c));if(sources.some(s=>!s))return null;
    const shared=sources[0].cells.filter(c=>sources[1].cells.includes(c));
    if(!shared.length)return null;
    const exclusive=sources.map(s=>s.cells.filter(c=>!shared.includes(c)));
    const cap=read(rule.cap,ctx,st,new Map()),delta=sources[1].need-sources[0].need;
    if(!cap||cap.side!=='max'||!exclusive[0].length||!exclusive[1].length||
      exclusive[1].some(c=>!cap.cells.includes(c))||cap.value!==delta)return null;
    // The read above only accepts a domino-run ref whose cells are a real
    // E.dominoRunBlocks block under ctx.domino; re-check the full rule block.
    if(capKind==='domino-run') {
      if(!Array.isArray(rule.cap.cells)||rule.cap.cells.length!==3||
        !E.dominoRunBlocks(ctx.N).some(b=>bits(b)===bits(rule.cap.cells)))return null;
    }
    return {sources,shared,exclusive,cap:{...cap,kind:capKind},delta,conclusions:exclusive[0].map(cell=>({cell,val:0}))};
  }
  function proveDifferenceCapacity(ctx,st,target) {
    if((!ctx.triple&&!ctx.domino)||ctx.multi||ctx.liar||ctx.wall||target.value!==0)return null;
    // The [T] triple path keeps its original block set and ordering. The [D]
    // path additionally enumerates center-plus-two-orthogonal-neighbour runs.
    const blockSets=[];
    if(ctx.triple)blockSets.push({kind:'triple',blocks:E.tripleBlocks(ctx.N)});
    if(ctx.domino)blockSets.push({kind:'domino-run',blocks:E.dominoRunBlocks(ctx.N)});
    for(const a of ctx.clues)for(const b of ctx.clues) {
      if(a.cell===b.cell)continue;
      const x=physicalClue(ctx,st,a.cell),y=physicalClue(ctx,st,b.cell);
      if(!x||!y||!x.cells.includes(target.cell)||y.cells.includes(target.cell))continue;
      const outside=y.cells.filter(c=>!x.cells.includes(c));
      for(const set of blockSets)for(const cells of set.blocks) {
        if(!outside.length||outside.some(c=>!cells.includes(c)))continue;
        const rule={type:'clue-difference-capacity',clues:[a.cell,b.cell],cap:{kind:set.kind,cells}};
        const info=inspectDifferenceCapacity(rule,ctx,st);
        if(info)return {direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:info.conclusions}]};
      }
    }
    return null;
  }
  function exclusiveCountInfo(ctx,st,clues,target) {
    if(ctx.multi||ctx.liar||ctx.wall||!Array.isArray(clues)||clues.length!==2||clues[0]===clues[1]||
        !target||!Number.isInteger(target.cell)||![0,1].includes(target.value)||st[target.cell]!==UNK)return null;
    const sources=clues.map(c=>physicalClue(ctx,st,c));if(sources.some(s=>!s))return null;
    const shared=sources[0].cells.filter(c=>sources[1].cells.includes(c));if(!shared.length)return null;
    const exclusive=sources.map(s=>s.cells.filter(c=>!shared.includes(c)));
    if(!exclusive[0].length||!sources[1].cells.includes(target.cell))return null;
    const targetShared=shared.includes(target.cell),resultCells=targetShared?shared:exclusive[1];
    const delta=sources[0].need-sources[1].need,counts=[];
    for(let count=0;count<=exclusive[0].length;count++) {
      const common=sources[0].need-count,other=count-delta;
      if(common>=0&&common<=shared.length&&other>=0&&other<=exclusive[1].length)counts.push(count);
    }
    if(counts.length<2)return null;
    const raw=clues.map((c,i)=>ctx.adj[c].filter(x=>!ctx.adj[clues[1-i]].includes(x)&&st[x]!==0));
    const known=raw.map(cells=>cells.filter(c=>st[c]===1));
    return {sources,shared,exclusive,delta,counts,raw,known,targetShared,resultCells};
  }
  function replayExclusiveCase(ctx,initial,cells,item) {
    if(!item||!Number.isInteger(item.count)||item.count<0||item.count>cells.length||
        !Array.isArray(item.premises)||item.premises.length>24||!Array.isArray(item.trace)||item.trace.length>100)return null;
    const bounds=new Map([[1,makeFact(cells,'exact',item.count)]]),st=initial.slice();
    for(const s of item.premises) {
      if(s.kind!=='bound'||s.bound?.side!=='exact'||s.conclusions!==undefined||!['sum','remainder'].includes(s.rule?.type)||!verify(s,ctx,initial,bounds))return null;
      bounds.set(s.id,s.bound);
    }
    const source=ref=>ref?.kind==='bound'&&bounds.has(ref.id)?{cells:bounds.get(ref.id).cells,quota:bounds.get(ref.id).value,exact:true}:layoutSource(ctx,st,ref);
    for(const t of item.trace) {
      const p=source(t?.ref);if(!p||!validCells(t.cells,st.length)||![0,1].includes(t.val))return null;
      const unknown=p.cells.filter(c=>st[c]===UNK),need=p.quota-p.cells.filter(c=>st[c]===1).length;
      if(t.cells.some(c=>!unknown.includes(c))||!(t.val===0?need===0:p.exact&&need===unknown.length))return null;
      t.cells.forEach(c=>st[c]=t.val);
    }
    if(!item.conflict)return null;
    const p=source(item.conflict);if(!p)return null;
    const need=p.quota-p.cells.filter(c=>st[c]===1).length,unknown=p.cells.filter(c=>st[c]===UNK).length;
    return need<0||p.exact&&need>unknown?{st,bounds}:null;
  }
  function inspectExclusiveCounts(rule,ctx,st) {
    if(rule?.type!=='clue-exclusive-counts')return null;
    const info=exclusiveCountInfo(ctx,st,rule.clues,rule.target);
    if(!info||!Array.isArray(rule.cases)||rule.cases.length!==info.counts.length)return null;
    const retained=[];
    for(let i=0;i<info.counts.length;i++) {
      const item=rule.cases[i];if(!item||item.count!==info.counts[i])return null;
      if(item.conflict) {if(!replayExclusiveCase(ctx,st,info.exclusive[0],item))return null;}
      else {
        if(!Array.isArray(item.premises)||item.premises.length||!Array.isArray(item.trace)||item.trace.length||
            (info.targetShared?info.sources[0].need-item.count:item.count-info.delta)!==(rule.target.value?info.resultCells.length:0))return null;
        retained.push(item.count);
      }
    }
    if(retained.length!==1)return null;
    return {...info,retained,conclusions:info.resultCells.map(cell=>({cell,val:rule.target.value}))};
  }
  function closeExclusiveCount(ctx,initial,cells,count,deadline) {
    const facts=[],seen=new Set(),hypothesis={cells,value:count,ref:{kind:'bound',id:1}};
    const add=p=>{const key=p.cells.join(',')+':'+p.value;if(seen.has(key)||facts.length>=160)return;seen.add(key);facts.push({...p,mask:bits(p.cells)});};
    add(hypothesis);
    for(const q of ctx.clues){const p=physicalClue(ctx,initial,q.cell);if(p)add({cells:p.cells,value:p.need,ref:{kind:'clue',cell:q.cell,side:'exact'}});}
    for(let round=0;round<3;round++) {
      const snapshot=facts.slice();
      for(const a of snapshot)for(const b of snapshot)if(a.mask!==b.mask&&fits(b.mask,a.mask)&&a.value>=b.value) {
        const rest=members(a.mask^b.mask),value=a.value-b.value;if(value<=rest.length)add({cells:rest,value,parents:[a,b]});
      }
      if(facts.length===snapshot.length||Date.now()>deadline)break;
    }
    const st=initial.slice(),trace=[],triples=ctx.triple?E.tripleBlocks(ctx.N).map(cells=>({kind:'triple',cells})):[];
    const primitive=[...triples,...ctx.clues.map(c=>({kind:'clue',cell:c.cell}))];
    let conflict=null;
    for(let round=0;round<st.length&&Date.now()<=deadline;round++) {
      for(const ref of primitive) {
        const p=layoutSource(ctx,st,ref),need=p.quota-p.cells.filter(c=>st[c]===1).length,unknown=p.cells.filter(c=>st[c]===UNK).length;
        if(need<0||p.exact&&need>unknown){conflict=ref;break;}
      }
      if(conflict)break;
      let next=null;
      for(const ref of triples) {
        const unknown=ref.cells.filter(c=>st[c]===UNK);
        if(unknown.length&&ref.cells.filter(c=>st[c]===1).length===2){next={ref,cells:unknown,val:0};break;}
      }
      if(!next)for(const fact of facts) {
        const unknown=fact.cells.filter(c=>st[c]===UNK),need=fact.value-fact.cells.filter(c=>st[c]===1).length;
        if(need<0||need>unknown.length){conflict={fact};break;}
        const val=need===0?0:need===unknown.length?1:UNK;
        if(unknown.length&&val!==UNK){next={fact,cells:unknown,val};break;}
      }
      if(conflict||!next)break;
      trace.push(next);next.cells.forEach(c=>st[c]=next.val);
    }
    if(!conflict)return null;
    const premises=[],ids=new Map(),emit=fact=>{
      if(fact.ref)return fact.ref;if(ids.has(fact))return {kind:'bound',id:ids.get(fact)};
      const from=fact.parents.map(emit),id=premises.length+2;ids.set(fact,id);
      premises.push({kind:'bound',id,bound:makeFact(fact.cells,'exact',fact.value),rule:{type:'remainder',from}});return {kind:'bound',id};
    };
    const converted=trace.map(t=>({ref:t.ref||emit(t.fact),cells:t.cells,val:t.val})),end=conflict.fact?emit(conflict.fact):conflict;
    const item={count,premises,trace:converted,conflict:end};
    if(!replayExclusiveCase(ctx,initial,cells,item))return null;
    for(let i=item.trace.length-1;i>=0;i--) {
      const reduced={...item,trace:item.trace.filter((_,j)=>j!==i)};
      if(replayExclusiveCase(ctx,initial,cells,reduced))item.trace=reduced.trace;
    }
    return item;
  }
  function proveExclusiveCounts(ctx,st,target) {
    if(ctx.multi||ctx.liar||ctx.wall)return null;
    const deadline=Date.now()+500;
    for(const a of ctx.clues)for(const b of ctx.clues) {
      const clues=[a.cell,b.cell],info=exclusiveCountInfo(ctx,st,clues,target);if(!info)continue;
      const cases=[];let complete=true;
      for(const count of info.counts) {
        if((info.targetShared?info.sources[0].need-count:count-info.delta)===(target.value?info.resultCells.length:0))cases.push({count,premises:[],trace:[]});
        else {const item=closeExclusiveCount(ctx,st,info.exclusive[0],count,deadline);if(!item){complete=false;break;}cases.push(item);}
      }
      if(!complete)continue;
      const rule={type:'clue-exclusive-counts',clues,cases,target},info2=inspectExclusiveCounts(rule,ctx,st);
      if(info2)return {direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:info2.conclusions}]};
      if(Date.now()>deadline)return null;
    }
    return null;
  }

  // Deterministic case domains only; branch replay belongs to Certificate.
  function overlapInfo(ctx, st, cells) {
    if (ctx.multi || ctx.liar || ctx.wall || !Array.isArray(cells) || cells.length !== 2 || cells[0] === cells[1]) return null;
    const sources = cells.map(cell => physicalClue(ctx, st, cell));
    if (sources.some(s => !s)) return null;
    const shared = sources[0].cells.filter(c => sources[1].cells.includes(c));
    if (!shared.length) return null;
    const exclusive = sources.map(s => s.cells.filter(c => !shared.includes(c)));
    const low = Math.max(0, ...sources.map((s, i) => s.need - exclusive[i].length));
    const high = Math.min(shared.length, ...sources.map(s => s.need));
    return high >= low ? { sources, shared, exclusive, counts: Array.from({ length: high - low + 1 }, (_, i) => low + i) } : null;
  }

  function groupCaseInfo(ctx,st,rule) {
    if(!validCells(rule.shared,st.length)||rule.shared.length<2||rule.shared.length>4||rule.shared.some(c=>st[c]!==UNK)||!Array.isArray(rule.premises))return null;
    const prior=new Map();
    for(const s of rule.premises){if(s.kind!=='bound'||s.conclusions!==undefined||!verify(s,ctx,st,prior))return null;prior.set(s.id,s.bound);}
    const low=read(rule.lower,ctx,st,prior),high=read(rule.upper,ctx,st,prior);
    if(!low||!high||!['min','exact'].includes(low.side)||!['max','exact'].includes(high.side)||bits(low.cells)!==bits(rule.shared)||bits(high.cells)!==bits(rule.shared)||high.value-low.value<1||high.value-low.value>2)return null;
    return {shared:rule.shared,counts:Array.from({length:high.value-low.value+1},(_,i)=>low.value+i)};
  }

  function inspectCountConflict(cf, ctx, st) {
    if (ctx.multi || ctx.liar || ctx.wall || cf?.type !== 'count-capacity-conflict' ||
        !Array.isArray(cf.caps) || cf.caps.length > st.length) return null;
    const source = physicalClue(ctx, st, cf.clue?.cell);
    if (!source || source.clue.value !== cf.clue.value) return null;
    const established = new Map();
    for (const s of cf.caps) {
      if (s.kind !== 'bound' || s.conclusions !== undefined || !verify(s, ctx, st, established)) return null;
      established.set(s.id, s.bound);
    }
    const cap = read(cf.from, ctx, st, established);
    return cap && cap.side === 'max' && bits(cap.cells) === bits(source.cells) && cap.value < source.need
      ? { source, cap, established } : null;
  }

  function findCountConflict(ctx, st) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall) return null;
    for (const clue of ctx.clues) {
      const source = physicalClue(ctx, st, clue.cell);
      if (!source || source.need < 1) continue;
      const cap = tripleCapacity(ctx, st, source.cells, 0, true, true);
      if (cap.value >= source.need) continue;
      const cf = { type: 'count-capacity-conflict', clue: { ...clue }, caps: cap.steps, from: cap.ref };
      if (inspectCountConflict(cf, ctx, st)) return cf;
    }
    return null;
  }

  function inspectTripleBatch(rule, ctx, st) {
    if (!ctx.triple || rule?.type !== 'triple-batch' || !Array.isArray(rule.links) || !rule.links.length || rule.links.length > st.length) return null;
    const blocks = E.tripleBlocks(ctx.N), seen = new Set();
    for (const link of rule.links) {
      if (!Number.isInteger(link.cell) || st[link.cell] !== UNK || seen.has(link.cell) ||
          !Array.isArray(link.cells) || link.cells.length !== 3 || !blocks.some(b => bits(b) === bits(link.cells)) ||
          !link.cells.includes(link.cell) || link.cells.some(c => c !== link.cell && st[c] !== MINE)) return null;
      seen.add(link.cell);
    }
    return { conclusions: [...seen].sort((a, b) => a - b).map(cell => ({ cell, val: 0 })) };
  }

  // Forward closure under a positive mine antecedent. A contradictory
  // antecedent is discarded; it can never serve as an ex-falso proof.
  function localUnits(ctx, st, start) {
    const values = st.slice(), trace = [];
    values[start] = MINE;
    const sources = [...ctx.clues.map(c => ({ kind: 'clue', cell: c.cell })),
      ...E.tripleBlocks(ctx.N).map(cells => ({ kind: 'triple', cells }))];
    for (let round = 0; round < st.length; round++) {
      let changed = false;
      for (const ref of sources) {
        const cells = ref.kind === 'clue' ? ctx.adj[ref.cell] : ref.cells;
        const quota = ref.kind === 'clue' ? ctx.clues.find(c => c.cell === ref.cell).value : 2;
        const known = cells.filter(c => values[c] === MINE).length;
        const unknown = cells.filter(c => values[c] === UNK), remaining = quota - known;
        if (remaining < 0 || ref.kind === 'clue' && remaining > unknown.length) return null;
        const val = remaining === 0 ? 0 : ref.kind === 'clue' && remaining === unknown.length ? MINE : UNK;
        if (val === UNK || !unknown.length) continue;
        trace.push({ ref, cells: unknown, remaining, val });
        unknown.forEach(c => { values[c] = val; }); changed = true;
      }
      if (!changed) return { values, trace };
    }
    return null;
  }

  function inspectLocalRelayNode(node, ctx, st, target, depth = 0) {
    if (depth > 2 || !node || !Array.isArray(node.caps) || node.caps.length > st.length ||
        !Array.isArray(node.routes)) return null;
    const established = new Map();
    for (const step of node.caps) {
      if (step.kind !== 'bound' || step.conclusions !== undefined || !verify(step, ctx, st, established)) return null;
      established.set(step.id, step.bound);
    }
    const group = node.group;
    if (group?.kind !== 'bound' || group.conclusions !== undefined || group.rule?.type !== 'remainder' ||
        group.rule.from[0]?.kind !== 'clue' || group.bound?.side !== 'min' || group.bound.value < 1 ||
        !verify(group, ctx, st, established) || group.bound.cells.includes(target) ||
        node.routes.length !== group.bound.cells.length) return null;
    const source = physicalClue(ctx, st, group.rule.from[0].cell);
    if (!source) return null;
    const routes = [];
    for (let i = 0; i < group.bound.cells.length; i++) {
      const route = node.routes[i], start = group.bound.cells[i];
      if (route?.start !== start || st[start] !== UNK) return null;
      if (route.trace) {
        const expected = forwardRoute(ctx, st, start, target);
        if (!expected || JSON.stringify(expected) !== JSON.stringify(route.trace) || route.cover || route.units) return null;
        routes.push({ ...route });
      } else {
        const closure = localUnits(ctx, st, start);
        if (!closure || closure.values[target] !== UNK || JSON.stringify(closure.trace) !== JSON.stringify(route.units)) return null;
        const cover = inspectLocalRelayNode(route.cover, ctx, closure.values, target, depth + 1);
        if (!cover) return null;
        routes.push({ ...route, detail: cover, after: closure.values });
      }
    }
    return { source, group: group.bound, capRefs: group.rule.from.slice(1), caps: node.caps, established, routes, before: st };
  }

  function inspectLocalRelay(rule, ctx, st) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || rule?.type !== 'triple-local-relay' ||
        !Number.isInteger(rule.target) || st[rule.target] !== UNK) return null;
    const node = inspectLocalRelayNode(rule.cover, ctx, st, rule.target);
    return node ? { ...node, conclusions: [{ cell: rule.target, val: 0 }] } : null;
  }

  function localRelayCards(node) {
    return 2 + node.routes.reduce((n, r) => n + (r.cover ? Number(r.units.length > 0) + localRelayCards(r.cover) : 0), 0);
  }

  function inspectPairCover(rule, ctx, st) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || rule?.type !== 'triple-pair-cover' ||
        !Number.isInteger(rule.target) || st[rule.target] !== UNK || !Array.isArray(rule.premises) ||
        !Array.isArray(rule.groups) || rule.groups.length !== 2 || rule.groups.some(r=>r.kind!=='bound') || rule.groups[0].id===rule.groups[1].id) return null;
    const prior = new Map();
    for (const step of rule.premises) {
      if (step.kind !== 'bound' || step.conclusions !== undefined || !verify(step,ctx,st,prior)) return null;
      if(!rule.groups.some(r=>r.id===step.id)&&!['source','sum'].includes(step.rule.type))return null;
      prior.set(step.id,step.bound);
    }
    if(rule.premises.at(-1)?.id!==rule.groups[1].id || !rule.premises.some(s=>s.id===rule.groups[0].id&&s.rule.type==='remainder') || rule.premises.at(-1).rule.type!=='remainder')return null;
    const groups=rule.groups.map(ref=>read(ref,ctx,st,prior));
    if (groups.some(g=>!g || g.side==='max' || g.value!==1 || g.cells.length!==2 || g.cells.some(c=>st[c]!==UNK || c===rule.target))) return null;
    const common=groups[0].cells.filter(c=>groups[1].cells.includes(c));
    if(common.length!==1)return null;
    const unique=groups.map(g=>g.cells.find(c=>c!==common[0])),blocks=E.tripleBlocks(ctx.N);
    const line=blocks.find(b=>bits(b)===bits([...unique,rule.target]));
    const sharedLine=blocks.find(b=>b.includes(common[0])&&b.includes(rule.target)&&b.some(c=>st[c]===MINE));
    return line&&sharedLine?{groups,prior,common:common[0],unique,line,sharedLine,
      conclusions:[{cell:rule.target,val:0}]}:null;
  }

  // Hoist only counts valid before either positive antecedent is assumed.
  function liftPairCover(cover,ctx,st,target) {
    for(const route of cover.routes) {
      if(!route.cover)continue;
      const premises=[...cover.caps,cover.group],offset=premises.length;
      const shift=ref=>ref.kind==='bound'?{...ref,id:ref.id+offset}:ref;
      const child=route.cover;
      premises.push(...[...child.caps,child.group].map(s=>({...s,id:s.id+offset,rule:{...s.rule,from:s.rule.from.map(shift)}})));
      const rule={type:'triple-pair-cover',target,premises,groups:[{kind:'bound',id:cover.group.id},shift({kind:'bound',id:child.group.id})]};
      const info=inspectPairCover(rule,ctx,st);
      if(info)return {direct:true,assume:null,steps:[{kind:'derive',rule,conclusions:info.conclusions}]};
    }
    return null;
  }

  function proveLocalRelay(ctx, st, target) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value !== 0) return null;
    let work = 100, candidatesLeft=2500;
    const deadline=Date.now()+500;
    const cache = new Map();
    function find(values, depth) {
      if (--work < 0||Date.now()>deadline) return null;
      const key = depth + ':' + Array.from(values).join(',');
      if (cache.has(key)) return cache.get(key);
      cache.set(key, null);
      let best = null;
      for (const clue of ctx.clues) {
        const source = physicalClue(ctx, values, clue.cell);
        if (!source || source.cells.length > MAX_GROUP) continue;
        const candidates=source.cells.filter(c=>c!==target.cell);
        const direct = new Map(candidates.map(c => [c, forwardRoute(ctx, values, c, target.cell)]).filter(([, trace]) => trace));
        const extra = candidates.filter(c => !direct.has(c));
        const choices = [[]];
        if (depth > 0) {
          extra.forEach(c => choices.push([c]));
          for (let i = 0; i < extra.length; i++) for (const c of extra.slice(i + 1)) choices.push([extra[i], c]);
        }
        const bases=[[...direct.keys()]];
        for(const c of direct.keys())bases.push([c]);
        const dc=[...direct.keys()];for(let i=0;i<dc.length;i++)for(const c of dc.slice(i+1))bases.push([dc[i],c]);
        const visited=new Set();
        for (const selected of choices) for(const base of bases) {
          if(--candidatesLeft<0||Date.now()>deadline){cache.set(key,best);return best;}
          const cells = [...base, ...selected].sort((a, b) => a - b),signature=cells.join(',');
          if(visited.has(signature))continue;visited.add(signature);
          if (!cells.length || cells.length > MAX_GROUP) continue;
          const outside = source.cells.filter(c => !cells.includes(c));
          const cap = tripleCapacity(ctx, values, outside, 0, true), value = source.need - cap.value;
          if (value < 1 || value > cells.length) continue;
          const routes = [];
          for (const start of cells) {
            if (direct.has(start)) { routes.push({ start, trace: direct.get(start) }); continue; }
            const closure = localUnits(ctx, values, start);
            const cover = closure && closure.values[target.cell] === UNK && find(closure.values, depth - 1);
            if (!cover) break;
            routes.push({ start, units: closure.trace, cover });
          }
          if (routes.length !== cells.length) continue;
          const group = { kind: 'bound', id: cap.steps.length + 1, bound: makeFact(cells, 'min', value),
            rule: { type: 'remainder', from: [{ kind: 'clue', cell: clue.cell, side: 'min' }, ...(outside.length ? [cap.ref] : [])] } };
          const node = { caps: cap.steps, group, routes };
          const effort=n=>localRelayCards(n)*100+n.group.bound.cells.length*10+n.routes.reduce((v,r)=>v+(r.trace?.length||r.units?.length||0)+(r.cover?effort(r.cover):0),0);
          if (!best || effort(node) < effort(best)) best = node;
        }
      }
      cache.set(key, best); return best;
    }
    const cover = find(st, 2);
    if (!cover || !cover.routes.some(r => r.cover)) return null;
    const paired=liftPairCover(cover,ctx,st,target.cell);
    if(paired)return paired;
    const rule = { type: 'triple-local-relay', target: target.cell, cover };
    const info = inspectLocalRelay(rule, ctx, st);
    return info ? { direct: true, assume: null, steps: [{ kind: 'derive', rule, conclusions: info.conclusions }] } : null;
  }

  // Exact source demand equals an upper bound on S. Its nonnegative deficit
  // is exactly the mine count of the complement R. Thus S is saturated or
  // R contains a mine. Both antecedents are checked by forward propagation.
  function inspectDeficitCover(rule, ctx, st, established = new Map()) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || rule?.type !== 'triple-deficit-cover' ||
        !Number.isInteger(rule.target) || st[rule.target] !== UNK || !Array.isArray(rule.parts) || rule.parts.length < 2) return null;
    const source = read(rule.from, ctx, st, established);
    if (!source || source.side !== 'exact' || source.value < 1 || source.cells.includes(rule.target)) return null;
    const parts = rule.parts.map(ref => read(ref, ctx, st, established));
    if (parts.some(p => !p || p.side !== 'max')) return null;
    const used = new Set();
    for (const p of parts) for (const c of p.cells) {
      if (st[c] !== UNK || !source.cells.includes(c) || used.has(c)) return null;
      used.add(c);
    }
    if (parts.reduce((s, p) => s + p.value, 0) !== source.value) return null;
    const outside = source.cells.filter(c => !used.has(c));
    if (!outside.length || !Array.isArray(rule.routes) || rule.routes.length !== outside.length) return null;
    const conditional = new Map(parts.map((p, i) => [i + 1, { ...p, side: 'exact' }]));
    if (!Array.isArray(rule.lines) || rule.lines.some(cells => {
      const p = read({ kind: 'triple', cells }, ctx, st, established);
      return !p || p.cells.some(c => !used.has(c));
    })) return null;
    const trace = forwardRoute(ctx, st, null, rule.target, conditional);
    if (!trace || JSON.stringify(trace) !== JSON.stringify(rule.saturation)) return null;
    for (let i = 0; i < outside.length; i++) {
      const route = rule.routes[i], expected = forwardRoute(ctx, st, outside[i], rule.target);
      if (route?.start !== outside[i] || !expected || JSON.stringify(expected) !== JSON.stringify(route.trace)) return null;
    }
    return { source, sourceCell: rule.from.cell, lines: rule.lines, parts, cells: [...used].sort((a, b) => a - b), outside, saturation: trace, routes: rule.routes,
      conclusions: [{ cell: rule.target, val: 0 }] };
  }

  function proveDeficitCover(ctx, st, target) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall || target.value !== 0) return null;
    for (const clue of ctx.clues) {
      const source = physicalClue(ctx, st, clue.cell);
      if (!source || source.cells.includes(target.cell) || source.cells.length > MAX_GROUP) continue;
      const routes = new Map(source.cells.map(c => [c, forwardRoute(ctx, st, c, target.cell)]));
      const candidates = source.cells.filter(c => routes.get(c));
      if (!candidates.length) continue;
      // The complement must be covered by positive mine implications. All
      // subsets are local to one clue (at most eight cells).
      for (let mask = 1; mask < 1 << candidates.length; mask++) {
        const outside = candidates.filter((_, i) => mask & 1 << i), cells = source.cells.filter(c => !outside.includes(c));
        if (cells.length < source.need || cells.length === 0) continue;
        const cap = tripleCapacity(ctx, st, cells, 0, true);
        if (cap.value !== source.need) continue;
        const byId = new Map(cap.steps.map(s => [s.id, s]));
        const split = ref => {
          const s = ref.kind === 'bound' && byId.get(ref.id);
          return s?.rule?.type === 'sum' ? s.rule.from.flatMap(split) : [ref];
        };
        const parts = split(cap.ref);
        if (parts.length < 2) continue;
        const established = new Map(cap.steps.map(s => [s.id, s.bound]));
        const conditional = new Map(parts.map((ref, i) => [i + 1, { ...read(ref, ctx, st, established), side: 'exact' }]));
        const saturation = forwardRoute(ctx, st, null, target.cell, conditional);
        if (!saturation) continue;
        const rule = { type: 'triple-deficit-cover', target: target.cell,
          from: { kind: 'clue', cell: clue.cell, side: 'exact' }, parts, saturation,
          lines: cap.steps.flatMap(s => s.rule.from.filter(r => r.kind === 'triple').map(r => r.cells)),
          routes: outside.map(start => ({ start, trace: routes.get(start) })) };
        const info = inspectDeficitCover(rule, ctx, st, established);
        if (!info) continue;
        const steps = cap.steps.map(s => ({ ...s, presentation: { type: 'deficit-cap', hidden: true } }));
        return { direct: true, assume: null, steps: [...steps, { kind: 'derive', rule, conclusions: info.conclusions }] };
      }
    }
    return null;
  }

  function proveSimpleRemainder(ctx,st,target) {
    if(!ctx.triple||ctx.multi||ctx.liar||ctx.wall||target.value!==1)return null;
    for(const clue of ctx.clues) {
      const source=physicalClue(ctx,st,clue.cell);
      if(!source?.cells.includes(target.cell))continue;
      const other=source.cells.filter(c=>c!==target.cell),cap=tripleCapacity(ctx,st,other,0,true);
      if(!other.length||source.need-cap.value!==1)continue;
      const steps=[...cap.steps,{kind:'bound',id:cap.steps.length+1,bound:makeFact([target.cell],'min',1),
        rule:{type:'remainder',from:[{kind:'clue',cell:clue.cell,side:'min'},cap.ref]},conclusions:[{cell:target.cell,val:1}]}];
      const prior=new Map();
      if(!steps.every(s=>{const ok=verify(s,ctx,st,prior);if(ok)prior.set(s.id,s.bound);return ok;}))continue;
      steps.forEach(s=>s.presentation={type:'count-remainder',simple:true,hidden:s!==steps.at(-1)});
      return {direct:true,assume:null,steps};
    }
    return null;
  }

  function proveSaturatedPartition(ctx, st, target) {
    if (!ctx.triple || ctx.multi || ctx.liar || ctx.wall) return null;
    for (const clue of ctx.clues) {
      const source = physicalClue(ctx, st, clue.cell);
      if (!source?.cells.includes(target.cell)) continue;
      const separateTarget = target.value === 1;
      const cap = tripleCapacity(ctx, st, separateTarget ? source.cells.filter(c => c !== target.cell) : source.cells, 0, true);
      if (cap.value + Number(separateTarget) !== source.need) continue;
      const byId = new Map(cap.steps.map(s => [s.id, s]));
      const split = ref => {
        const step = ref.kind === 'bound' && byId.get(ref.id);
        return step?.rule?.type === 'sum' ? step.rule.from.flatMap(split) : [ref];
      };
      const refs = [...split(cap.ref), ...(separateTarget ? [{ kind: 'capacity', cells: [target.cell] }] : [])];
      if (refs.length < 3) continue;
      const established = new Map(cap.steps.map(s => [s.id, s.bound]));
      const match = refs.findIndex(ref => {
        const b = read(ref, ctx, st, established);
        return b?.cells.includes(target.cell) && (target.value === 1 ? b.value === b.cells.length : b.value === 0);
      });
      if (match < 0) continue;
      refs.push(...refs.splice(match, 1));
      const exact = proveExactPartition(ctx, st, { kind: 'clue', cell: clue.cell, side: 'exact' }, refs, established);
      if (!exact) continue;
      exact.at(-1).conclusions = exact.at(-1).bound.cells.map(cell => ({ cell, val: target.value }));
      const steps = [...cap.steps, ...exact];
      const lines = [...new Map(steps.flatMap(s => s.rule.from.filter(r => r.kind === 'triple')).map(r => [r.cells.join(','), r.cells])).values()];
      steps.forEach(s => { s.presentation = { ...exact.at(-1).presentation, lines, hidden: s !== exact.at(-1) }; });
      return { direct: true, assume: null, steps };
    }
    return null;
  }

  function proveExactPartition(ctx, st, from, caps, established = new Map()) {
    const parents = caps.map(ref => read(ref, ctx, st, established));
    if (parents.some(p => !p)) return null;
    const steps = [], checked = new Map(established);
    for (const p of parents) {
      const step = { kind: 'bound', id: checked.size + 1, bound: makeFact(p.cells, 'exact', p.value),
        rule: { type: 'partition-tight', from: [from, ...caps] } };
      if (!verify(step, ctx, st, checked)) return null;
      checked.set(step.id, step.bound); steps.push(step);
    }
    const lines = new Map(), visit = ref => {
      if (ref.kind === 'triple') { lines.set(ref.cells.join(','), ref.cells); return; }
    };
    caps.forEach(visit);
    steps.forEach(s => { s.presentation = { type: 'exact-partition', hidden: s !== steps.at(-1),
      regions: parents.map(p => ({ cells: p.cells, value: p.value })), lines: [...lines.values()] }; });
    return steps;
  }

  return { inspectDifferenceCapacity, proveDifferenceCapacity, inspectPairCover, proveExclusiveCounts, inspectExclusiveCounts, replayExclusiveCase, layoutDecidesTarget, proveSimpleRemainder, proveExactGroupCover, inspectExactGroupCover, provePartitionPack, inspectPartitionPack, proveTotalCapacity, inspectTotalCapacity, proveLayoutCases, inspectLayoutCases, replayLayout, proveSharedCapacity, provePivotCases, inspectPivotCases, proveCountComparisonCover, proveCountExchange, proveLogicalCapacity, findCountConflict, inspectCountConflict, inspectTripleBatch, proveLocalRelay, inspectLocalRelay, localRelayCards, proveDeficitCover, inspectDeficitCover, proveExactPartition, read, verify, fill, prove, proveTripleGeometry, inspectTripleForward, inspectTripleCover, inspectTriplePack, inspectTripleClique, clueWeight, groupSums, numericClueInfo, physicalClue, bits, members, fits, validCells, makeFact, disjointUnion, tripleCapacity, tripleCliqueCaps, layoutSource, overlapInfo, groupCaseInfo };
});
