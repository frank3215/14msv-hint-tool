/* Atomic count mathematics, independent inspection and resumable discovery. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_state.js'), require('./count_bounds_core.js'), require('./engine.js'),
      require('./proof_rules.js'), require('./weighted_counts.js'), require('./linear_bounds.js'), require('./mine_rules.js'), require('./proof_composition.js'),require('./outside_rules.js'),require('./proof_quad_group_cover.js'),require('./proof_cancellation_zero_fill.js'),require('./proof_x_overlap_tight_source.js'),require('./proof_domino_partner_exclusion_recipes.js'),require('./proof_balance_equal_line_floor_recipes.js'),require('./proof_connected_region_bounds.js'),require('./local_clue_rules.js'));
  else root.HintProofOperators = factory(root.HintProofState, root.HintCountBoundsCore, root.HintEngine,
    root.HintProofRules, root.HintWeightedCounts, root.HintLinearBounds, root.HintMineRules, root.HintProofComposition,root.HintOutside,root.HintQuadGroupCover,root.HintProofCancellationZeroFill,root.HintProofXOverlapTightSource,root.HintProofDominoPartnerExclusionRecipes,root.HintProofBalanceEqualLineFloorRecipes,root.HintProofConnectedRegionBounds,root.HintLocalClueRules);
})(typeof self !== 'undefined' ? self : this, function (State, Count, E, Rules, Weighted, Linear, MineRules, Composition,Outside,QuadGroupCover,CancellationZeroFill,XOverlapTightSource,DominoPartnerExclusionRecipes,BalanceEqualLineFloorRecipes,ConnectedRegionBounds,Local) {
  'use strict';
  const {isCount,body:countContent}=Composition;
  const MAX_GROUP = 8, LOWER_INTERSECTION_WORK = 2048, CONN_SEPARATOR_WORK = 512,
    CAPACITY_REMAINDER_WORK = 1024, CONN_SEPARATOR_CANDIDATES = 8,
    CAPACITY_REMAINDER_CANDIDATES = 4, UPPER_COMPOSITION_WORK = 256,
    LIAR_COMPOSITION_WORK = 768, LIAR_IMPLICATION_WORK = 512,
    LIAR_COVER_WORK = 256, WORK = Symbol('work');
  const LOCAL_OPERATOR = 'local.clue-source';
  const bounds = ['source', 'source-cover', 'project', 'sum', 'remainder', 'reduce-known', 'tight',
    'partition-tight', 'intersection', 'conn-separator', 'clique'];
  const derivations = ['count-fill', 'case-count-unit', 'clue-unit', 'triple-unit', 'triple-batch'];
  const legacyBounds = ['implication-cap', 'joint-cap', 'group-switch'];
  const cellsOK = (cells, n) => Array.isArray(cells) && cells.length > 0 && cells.length <= n &&
    cells.every((c, i) => Number.isInteger(c) && c >= 0 && c < n && (!i || cells[i - 1] < c));
  const factOK = (b, n) => b && cellsOK(b.cells, n) && ['min', 'max', 'exact'].includes(b.side) &&
    Number.isInteger(b.value) && b.value >= 0 && b.value <= b.cells.length;
  const mask = Count.bits;
  const subset = Count.fits;
  const same = (a, b) => a.length === b.length && a.every((c, i) => c === b[i]);
  const sum = facts => facts.reduce((n, f) => n + f.value, 0);
  const lower = b => b && (b.side === 'min' || b.side === 'exact');
  const upper = b => b && (b.side === 'max' || b.side === 'exact');
  const equal = b => b && b.side === 'exact';
  const mathematicalKey = b => JSON.stringify([b.cells, b.side, b.value]);
  const refKey = r => JSON.stringify([r.kind, r.scope, r.id]);
  const ordinary = ctx => !ctx.wall && !ctx.multi && !ctx.liar && !ctx.p && !ctx.e;
  const ruleOf = step => typeof step?.rule === 'string' ? { ...step, type: step.rule } : step?.rule;
  function countComplement(b){
    if(!b||!Array.isArray(b.cells)||!b.cells.length||b.cells.length>MAX_GROUP||!Number.isInteger(b.value))return null;
    const lower=b.side==='min'||b.side==='exact'&&b.value===b.cells.length,
      upper=b.side==='max'||b.side==='exact'&&b.value===0;
    const value=lower?b.value-1:upper?b.value+1:null;
    return value!==null&&value>=0&&value<=b.cells.length?{kind:'count',cells:b.cells.slice(),side:lower?'max':'min',value}:null;
  }
  function boundHolds(state,b){
    const snap=State.snapshot(state);if(!snap||!factOK(b,snap.st.length))return false;
    const mines=b.cells.filter(c=>snap.st[c]===1).length,unknown=b.cells.filter(c=>snap.st[c]===-1);
    let low=mines,high=mines+unknown.length;
    for(const f of snap.facts.filter(isCount)){
      const p=State.projectKnown(countContent(f),snap);if(!p||p.conflict||!same(p.cells,unknown))continue;
      if(lower(p))low=Math.max(low,mines+p.value);if(upper(p))high=Math.min(high,mines+p.value);
    }
    return b.side==='min'?low>=b.value:b.side==='max'?high<=b.value:low>=b.value&&high<=b.value;
  }
  const boundOf = step => step.bound;
  const refsOf = r => [...(Array.isArray(r?.from) ? r.from : r?.from ? [r.from] : []),
    ...(r?.replacements || []).flatMap(x => x.comparison
      ? [...[].concat(x.comparison.lower || []), ...[].concat(x.comparison.upper || [])] : [])];
  const blocksCache = new Map(),blocksByCellCache=new Map();
  function blocks(ctx) {
    if (!Number.isInteger(ctx.N) || ctx.N < 1) return [];
    if (!blocksCache.has(ctx.N)) blocksCache.set(ctx.N, E.tripleBlocks(ctx.N));
    return blocksCache.get(ctx.N);
  }
  function localBlocks(ctx,cells){
    if(!blocksByCellCache.has(ctx.N)){
      const index=new Map();
      for(const block of blocks(ctx))for(const cell of block){if(!index.has(cell))index.set(cell,[]);index.get(cell).push(block);}
      blocksByCellCache.set(ctx.N,index);
    }
    const index=blocksByCellCache.get(ctx.N);
    return [...new Set(cells.flatMap(cell=>index.get(cell)||[]))];
  }
  function triple(ctx, st, cells) {
    if (!ctx.triple || !Array.isArray(cells) || cells.length !== 3 ||
        new Set(cells).size !== 3 || cells.some(c => !Number.isInteger(c) || c < 0 || c >= st.length)) return null;
    const sorted = cells.slice().sort((a, b) => a - b);
    return blocks(ctx).find(b => same(b.slice().sort((a, c) => a - c), sorted)) || null;
  }
  function clueInfo(ctx, st, ref) {
    if (!ordinary(ctx) || ctx.cancellation || ctx.cross || !ref || !Number.isInteger(ref.cell)) return null;
    const c = ctx.clues?.find(q => q.cell === ref.cell && (ref.value === undefined || q.value === ref.value));
    const all = ctx.adj?.[ref.cell];
    if (!c || !Number.isInteger(c.value) || c.value < 0 || c.value > 8 ||
        !Array.isArray(all) || new Set(all).size !== all.length ||
        all.some(i => !Number.isInteger(i) || i < 0 || i >= st.length)) return null;
    const cells = all.filter(i => st[i] === -1).sort((a, b) => a - b);
    const known = all.filter(i => st[i] === 1).length;
    return { cells, side: 'exact', value: c.value - known, known, clue: { cell: c.cell, value: c.value }, all };
  }
  function read(ref, ctx, snap) {
    if (!ref || typeof ref !== 'object') return null;
    if (ref.kind === 'bound' || ref.kind === 'prop' || ref.kind === undefined && ref.id !== undefined) {
      if (!Number.isSafeInteger(ref.id) || ref.id < 1 ||
          (snap.version === 2 ? ref.scope === undefined : ref.scope !== undefined)) return null;
      const scope = snap.version === 1 ? snap.scope : ref.scope;
      const f = snap.facts.find(f => f.kind === (ref.kind||'prop') && f.scope === scope && f.id === ref.id);
      return isCount(f) ? countContent(f) : null;
    }
    if (ref.scope !== undefined || ref.id !== undefined) return null;
    if (snap.version === 1) return Count.read(ref, ctx, snap.st, new Map());
    // Flags, totals and group sizes count actual mines under every clue rule.
    // Raw numeric clues still pass through clueInfo's semantic guard below.
    if (ref.kind === 'flag') {
      if (ref.side !== undefined || !Number.isInteger(ref.cell) || ref.cell < 0 || ref.cell >= snap.st.length ||
          snap.st[ref.cell] !== 1) return null;
      return { cells: [ref.cell], side: 'min', value: 1 };
    }
    if (ref.kind === 'total') {
      if (ref.side !== undefined && ref.side !== 'exact' || !Number.isInteger(ctx.total) ||
          ref.value !== undefined && ref.value !== ctx.total) return null;
      const cells = snap.st.flatMap((v, c) => v === -1 ? [c] : []);
      const value = ctx.total - snap.st.filter(v => v === 1).length;
      return cells.length && value >= 0 && value <= cells.length ? { cells, side: 'exact', value } : null;
    }
    if (ref.kind === 'clue') {
      if (ref.side !== undefined && ref.side !== 'exact') return null;
      const f = clueInfo(ctx, snap.st, ref);
      return f && factOK(f, snap.st.length) ? { cells: f.cells, side: 'exact', value: f.value } : null;
    }
    if (ref.kind === 'quad') {
      if (!ctx.quad || ref.side !== undefined && ref.side !== 'min') return null;
      const block = E.quadBlock(ctx.N, ref.top);
      if (!block || block.some(c => snap.st[c] === 1)) return null;
      const cells = block.filter(c => snap.st[c] === -1);
      return cells.length ? { cells, side: 'min', value: 1 } : null;
    }
    if (ref.kind === 'triple') {
      if (ref.side !== undefined && ref.side !== 'max') return null;
      const b = triple(ctx, snap.st, ref.cells);
      if (!b) return null;
      const cells = b.filter(c => snap.st[c] === -1).sort((a, c) => a - c);
      const value = Math.min(cells.length, 2 - b.filter(c => snap.st[c] === 1).length);
      return cells.length && value >= 0 ? { cells, side: 'max', value } : null;
    }
    if (ref.kind === 'capacity' && (ref.side === undefined || ref.side === 'max') &&
        cellsOK(ref.cells, snap.st.length) && ref.cells.every(c => snap.st[c] === -1))
      return { cells: ref.cells.slice(), side: 'max', value: ref.cells.length };
    return null;
  }
  const unionDisjoint = Count.disjointUnion;
  function comparison(c, ctx, snap) {
    if (!c || !c.lower || !c.upper) return null;
    const lows = [].concat(c.lower).map(r => read(r, ctx, snap));
    const highs = [].concat(c.upper).map(r => read(r, ctx, snap));
    if (!lows.every(lower) || !highs.every(upper) || sum(lows) !== sum(highs)) return null;
    const weights = new Map();
    for (const [facts, sign] of [[highs, 1], [lows, -1]])
      for (const f of facts) for (const cell of f.cells) weights.set(cell, (weights.get(cell) || 0) + sign);
    const low = [...weights].filter(([, v]) => v > 0), high = [...weights].filter(([, v]) => v < 0);
    return low.length === 1 && high.length === 1 && low[0][1] === 1 && high[0][1] === -1
      ? { low: low[0][0], high: high[0][0] } : null;
  }
  function verifyV2Bound(ctx, snap, step, r, b) {
    if (!factOK(b, snap.st.length) || !Array.isArray(r.from) ||
        !r.from.length || r.from.length > snap.st.length + 1) return false;
    const p = r.from.map(ref => read(ref, ctx, snap));
    if (p.some(f => !f)) return false;
    const S = mask(b.cells);
    if (r.type === 'source') return p.length === 1 &&
      ['clue', 'quad', 'triple', 'capacity', 'total'].includes(r.from[0].kind) &&
      same(p[0].cells, b.cells) && p[0].side === b.side && p[0].value === b.value;
    if (r.type === 'reduce-known') {
      if (p.length !== 1 || !['bound','prop'].includes(r.from[0].kind)) return false;
      const projected = State.projectKnown(p[0], snap);
      return projected && !projected.conflict && same(projected.cells, b.cells) &&
        projected.side === b.side && projected.value === b.value &&
        mathematicalKey(p[0]) !== mathematicalKey(b);
    }
    if(r.type==='project')return p.length===1&&subset(S,mask(p[0].cells))&&
      (b.side==='max'?upper(p[0])&&b.value===Math.min(b.cells.length,p[0].value):
        b.side==='min'&&lower(p[0])&&b.value===Math.max(0,p[0].value-p[0].cells.length+b.cells.length));
    if (r.type === 'sum') {
      const role = b.side === 'min' ? lower : b.side === 'max' ? upper : equal;
      return p.every(role) && unionDisjoint(p) === S && b.value === sum(p);
    }
    if (r.type === 'remainder') {
      const [base, ...parts] = p, used = unionDisjoint(parts);
      const baseRole = b.side === 'min' ? lower : b.side === 'max' ? upper : equal;
      const partRole = b.side === 'min' ? upper : b.side === 'max' ? lower : equal;
      return baseRole(base) && parts.every(partRole) && used !== null && !(used & S) &&
        (b.side === 'min' ? subset(mask(base.cells),used | S) && subset(S,mask(base.cells)) :
          subset(used | S,mask(base.cells)) && (b.side === 'max' || (used | S) === mask(base.cells))) &&
        b.value === base.value - sum(parts);
    }
    if (r.type === 'tight') return b.side === 'exact' && p.length === 2 && lower(p[0]) && upper(p[1]) &&
      p.every(f => same(f.cells, b.cells) && f.value === b.value) &&
      !snap.facts.some(f => isCount(f) && mathematicalKey(countContent(f)) === mathematicalKey(b));
    if (r.type === 'partition-tight') {
      const [whole, ...caps] = p;
      return b.side === 'exact' && equal(whole) && caps.length >= 2 && caps.every(upper) &&
        unionDisjoint(caps) === mask(whole.cells) && sum(caps) === whole.value &&
        caps.some(f => same(f.cells, b.cells) && f.value === b.value);
    }
    if (r.type === 'clique') return b.side === 'max' && b.value === 1 && b.cells.length >= 2 &&
      p.every(f => upper(f) && f.cells.length === 2 && f.value <= 1 && subset(mask(f.cells), S)) &&
      b.cells.every((a, i) => b.cells.slice(i + 1).every(c => p.some(f => f.cells.includes(a) && f.cells.includes(c))));
    if (r.type === 'intersection') {
      if(b.side==='min'){
        const groups=p.slice(0,-1),cap=p.at(-1),masks=groups.map(f=>mask(f.cells));
        if(groups.length<2||!groups.every(lower)||!upper(cap))return false;
        const shared=masks.reduce((a,c)=>a&c),union=masks.reduce((a,c)=>a|c),D=mask(cap.cells);
        if(shared!==S)return false;
        if(groups.length===2&&r.via==='union')return D===union&&b.value===sum(groups)-cap.value;
        if(r.via!=='exclusive'||D!==(union^shared))return false;
        const outside=new Set();
        for(const f of groups)for(const c of f.cells)if(!(shared&1n<<BigInt(c))){if(outside.has(c))return false;outside.add(c);}
        return b.value===Math.ceil((sum(groups)-cap.value)/groups.length);
      }
      if (b.side !== 'max' || r.via !== 'exclusive' || p.length < 3 || p.length > 4) return false;
      const caps = p.slice(0, -1), floor = p.at(-1), masks = caps.map(f => mask(f.cells));
      const shared = masks.reduce((a, c) => a & c), union = masks.reduce((a, c) => a | c);
      return caps.every(upper) && lower(floor) && new Set(masks).size === masks.length && shared === S &&
        subset(mask(floor.cells), union ^ shared) && b.value === Math.floor((sum(caps) - floor.value) / caps.length);
    }
    if (r.type === 'source-cover') {
      if (b.side !== 'max' || !p.every(upper) || !Array.isArray(r.replacements)) return false;
      const weights = new Map(), replaced = new Set();
      if (r.replacements.some(x => !Number.isInteger(x.index) || x.index < 0 || x.index >= p.length || !x.comparison)) return false;
      for (let i = 0; i < p.length; i++) {
        const terms = new Map(p[i].cells.map(c => [c, 1]));
        for (const x of r.replacements.filter(x => x.index === i)) {
          if (replaced.has(i) || snap.st[x.low] !== -1 || snap.st[x.high] !== -1 ||
              x.low === x.high || !terms.has(x.high)) return false;
          const relation = comparison(x.comparison, ctx, snap);
          if (!relation || relation.low !== x.low || relation.high !== x.high) return false;
          terms.delete(x.high); terms.set(x.low, (terms.get(x.low) || 0) + 1); replaced.add(i);
        }
        for (const [cell, weight] of terms) weights.set(cell, (weights.get(cell) || 0) + weight);
      }
      if (mask([...weights.keys()]) !== S) return false;
      let budget = sum(p), value = 0;
      for (const weight of [...weights.values()].sort((a, c) => a - c)) {
        if (budget < weight) break; budget -= weight; value++;
      }
      return b.value === value;
    }
    return false;
  }
  function legacyBound(ctx, snap, step, r) {
    const prior = new Map(), ids = new Map();
    for (const f of snap.facts.filter(f => f.kind === 'bound')) {
      ids.set(f.id, prior.size + 1); prior.set(prior.size + 1, f.content || f.bound);
    }
    const relocate = ref => {
      if (ref?.kind !== 'bound') return ref;
      if (ref.scope !== undefined || !ids.has(ref.id)) throw new Error('Invalid v1 ref');
      return { kind: 'bound', id: ids.get(ref.id) };
    };
    const rule = { ...r, from: r.from.map(relocate) };
    if (r.replacements) rule.replacements = r.replacements.map(x => ({ ...x,
      ...(x.comparison ? { comparison: { lower: [].concat(x.comparison.lower).map(relocate),
        upper: [].concat(x.comparison.upper).map(relocate) } } : {}) }));
    return Count.verify({ ...step, id: prior.size + 1, rule }, ctx, snap.st, prior);
  }
  function assignments(ctx, snap, r) {
    if (r.type === 'count-fill' || r.type === 'case-count-unit') {
      const ref = Array.isArray(r.from) ? r.from.length === 1 && r.from[0] : r.from;
      const b = read(ref, ctx, snap);
      if (!b) return null;
      if (r.type === 'case-count-unit' && !equal(b)) return null;
      if (snap.version === 1 && r.type !== 'case-count-unit') {
        const val = lower(b) && b.value === b.cells.length ? 1 : upper(b) && b.value === 0 ? 0 : -1;
        return val !== -1 && b.cells.every(c => snap.st[c] === -1 || snap.st[c] === val)
          ? b.cells.filter(c => snap.st[c] === -1).map(cell => ({ cell, val })) : null;
      }
      const p = State.projectKnown(b, snap);
      if (!p || p.conflict || !p.cells.length) return null;
      const val = lower(p) && p.value === p.cells.length ? 1 : upper(p) && p.value === 0 ? 0 : -1;
      return val !== -1 ? p.cells.map(cell => ({ cell, val })) : null;
    }
    if (r.type === 'clue-unit') {
      const q = clueInfo(ctx, snap.st, r.clue || { cell: r.cell, value: r.value });
      if (!q || !q.cells.length) return null;
      const val = q.value === 0 ? 0 : q.value === q.cells.length ? 1 : -1;
      if (val === -1 || r.mode !== undefined && r.mode !== (val ? 'all-mine' : 'all-safe')) return null;
      return q.cells.map(cell => ({ cell, val }));
    }
    if (r.type === 'triple-unit') {
      const b = triple(ctx, snap.st, r.cells);
      if (!b || b.filter(c => snap.st[c] === 1).length !== 2) return null;
      return b.filter(c => snap.st[c] === -1).map(cell => ({ cell, val: 0 }));
    }
    if (r.type === 'triple-batch') {
      if (!Array.isArray(r.links) || !r.links.length || r.links.length > snap.st.length) return null;
      const out = [], seen = new Set();
      for (const link of r.links) {
        const b = triple(ctx, snap.st, link.cells);
        if (!b || !b.includes(link.cell) || snap.st[link.cell] !== -1 || seen.has(link.cell) ||
            b.some(c => c !== link.cell && snap.st[c] !== 1)) return null;
        seen.add(link.cell); out.push({ cell: link.cell, val: 0 });
      }
      return out.sort((a, b) => a.cell - b.cell);
    }
    return null;
  }
  function declaredAssignments(step, r, expected) {
    const declared = step.conclusions;
    if (!Array.isArray(declared) || !declared.length || !expected?.length ||
        (r.partial !== undefined && typeof r.partial !== 'boolean') ||
        (step.partial !== undefined && typeof step.partial !== 'boolean')) return null;
    const partial = r.partial === true || step.partial === true, seen = new Set();
    for (const a of declared) {
      if (!a || seen.has(a.cell) || !expected.some(e => e.cell === a.cell && e.val === a.val)) return null;
      seen.add(a.cell);
    }
    return partial || declared.length === expected.length ? declared.map(a => ({ cell: a.cell, val: a.val })) : null;
  }
  const families = Object.freeze({
    'weighted-count': { field: 'count', allowed: c => c.multi && !c.liar,
      check: (...args) => Weighted.inspect(...args), fill: (s, c) => Weighted.fill(c, s.count) },
    'weighted-parity': { field: 'parity', allowed: c => c.multi || c.liar,
      check: (...args) => Weighted.inspectParity(...args), fill: (s, c, info) => info.conclusions },
    'linear-bound': { field: 'bound', allowed: c => !c.liar && !c.wall,
      check: (...args) => Linear.inspect(...args), fill: s => Linear.fill(s.bound) },
    'mine-fact': { field: 'fact', allowed: () => true,
      check: (...args) => MineRules.inspect(...args), fill: s => MineRules.fill(s.fact) },
  });
  function inspectLegacyFamily(ctx, snap, step, r) {
    const family = families[step.kind];
    if (!family || snap.version !== 1 || !family.allowed(ctx)) return null;
    const facts = snap.facts.filter(f => f.kind === step.kind && f.scope === snap.scope), prior = new Map();
    if (step.id !== facts.reduce((n, f) => Math.max(n, f.id), 0) + 1) return null;
    for (const f of facts) prior.set(f.id, f.content);
    const refs = [];
    if (step.kind === 'linear-bound') refs.push(...(r.from || []).filter(x => x.kind === 'linear').map(x => ({ kind: step.kind, id: x.id })));
    if (step.kind === 'weighted-count') refs.push(...(r.subtract || []).map(id => ({ kind: step.kind, id })));
    if (step.kind === 'weighted-parity' && r.type === 'parity-transfer') refs.push({ kind: step.kind, id: r.from });
    if (step.kind === 'mine-fact') {
      for (const x of [].concat(r.from || [], r.groups || [])) if (x.kind === 'fact') refs.push({ kind: step.kind, id: x.id });
      if (r.type === 'resolve') for (const id of [r.group, ...(r.via || [])]) refs.push({ kind: step.kind, id });
    }
    if (refs.some(x => !prior.has(x.id))) return null;
    const visible = [...[].concat(r.from || []), ...[].concat(r.groups || [])];
    if (visible.some(x => x && typeof x === 'object' && x.scope !== undefined)) return null;
    const info = family.check(step, ctx, snap.st, prior); if (!info) return null;
    let out = [];
    if (step.conclusions !== undefined) {
      out = declaredAssignments(step, r, family.fill(step, ctx, info));
      if (!out) return null;
    }
    return { facts: [{ kind: step.kind, scope: snap.scope, id: step.id, content: step[family.field] }], assignments: out,
      refs: refs.map(x => ({ ...x, scope: snap.scope })), reads: snap.st.map((val, cell) => ({ cell, val })),
      resolved: info, trust: 'legacy', variant: r.type, provider: step.kind };
  }
  function inspectMath(ctx, snap, step) {
    if (!step || !snap || step.scope !== undefined) return null;
    const r = ruleOf(step);
    if (!r || typeof r.type !== 'string') return null;
    if (step.kind === 'weighted-overlap') {
      if (snap.version !== 1 || ctx.multi !== true || ctx.liar) return null;
      const info = Weighted.inspectOverlap(step, ctx, snap.st);
      if (!info) return null;
      const out = declaredAssignments(step, r, info.conclusions);
      if (!out) return null;
      const refs = [info.source, info.clue].map(c => ({ kind: 'clue', cell: c.cell, value: c.value }));
      const reads = [...new Set(refs.flatMap(ref => ctx.adj[ref.cell]))].sort((a, b) => a - b)
        .map(cell => ({ cell, val: snap.st[cell] }));
      return { facts: [], assignments: out, refs, reads, resolved: info,
        trust: 'legacy', variant: r.type, provider: 'weighted-overlap' };
    }
    if (families[step.kind]) return inspectLegacyFamily(ctx, snap, step, r);
    if (snap.version === 1 && step.kind === 'derive' && !derivations.includes(r.type)) {
      if (!Array.isArray(step.conclusions) || !step.conclusions.length ||
          refsOf(r).some(ref => ref?.scope !== undefined) ||
          Rules.verifyDerive(ctx, step, snap.st, new Map(snap.facts.filter(f => f.kind === 'bound' && f.scope === snap.scope)
            .map(f => [f.id, f.content || f.bound]))) !== null) return null;
      return { facts: [], assignments: step.conclusions, refs: refsOf(r), reads: snap.st.map((val, cell) => ({ cell, val })),
        trust: 'legacy', variant: r.type, provider: 'legacy-rules' };
    }
    const refs = refsOf(r), resolved = refs.map(ref => ({ ref, fact: read(ref, ctx, snap),
      ...(ref.kind === 'clue' ? { source: clueInfo(ctx, snap.st, ref) } : {}) }));
    if (resolved.some(x => !x.fact)) return null;
    const reads = [...new Set(resolved.flatMap(x => x.fact.cells))].sort((a, b) => a - b)
      .map(cell => ({ cell, val: snap.st[cell] }));
    for (const ref of refs) {
      const support = ref.kind === 'clue' ? ctx.adj?.[ref.cell] || [] : ref.kind === 'triple' ? ref.cells :
        ref.kind === 'quad' ? E.quadBlock(ctx.N, ref.top) || [] :
        ref.kind === 'total' ? snap.st.map((_, c) => c) : [];
      for (const cell of support) if (!reads.some(x => x.cell === cell)) reads.push({ cell, val: snap.st[cell] });
    }
    if (step.kind === 'bound') {
      if (!(bounds.includes(r.type) || snap.version === 1 && legacyBounds.includes(r.type)) || step.id !== (snap.facts.filter(f => f.kind === 'bound' && f.scope === snap.scope)
        .reduce((n, f) => Math.max(n, f.id), 0) + 1)) return null;
      const b = boundOf(step, snap.version);
      if (!factOK(b, snap.st.length)) return null;
      if (snap.version === 2 && (step.cells !== undefined || step.side !== undefined || step.value !== undefined || r.type === 'source-cover' &&
          r.replacements?.some(x => !x.comparison))) return null;
      const valid = snap.version === 2 ? verifyV2Bound(ctx, snap, step, r, b) : legacyBound(ctx, snap, step, r);
      if (!valid) return null;
      let out = [];
      if (step.conclusions !== undefined) {
        const expected = assignments(ctx, snap, { type: 'count-fill', from: snap.version === 2
          ? { kind: 'bound', scope: snap.scope, id: step.id } : { kind: 'bound', id: step.id } });
        // A bound definition can only fill from its own checked mathematical output.
        const temp = { ...snap, facts: [...snap.facts, { kind: 'bound', scope: snap.scope, id: step.id, content: b }] };
        out = declaredAssignments(step, r, expected || assignments(ctx, temp, { type: 'count-fill',
          from: snap.version === 2 ? { kind: 'bound', scope: snap.scope, id: step.id } : { kind: 'bound', id: step.id } }));
        if (!out) return null;
      }
      return { facts: [{ kind: 'bound', id: step.id, scope: snap.scope, content: b }], assignments: out,
        refs, reads, resolved, trust: legacyBounds.includes(r.type) ||
          r.type === 'source-cover' && r.replacements.some(x => !x.comparison) ? 'legacy' : 'atomic', variant: r.type, provider: 'count' };
    }
    if (step.kind !== 'derive' || !derivations.includes(r.type) ||
        snap.version === 2 && r.type === 'case-count-unit' ||
        snap.version === 1 && !ordinary(ctx) && ['count-fill', 'case-count-unit'].includes(r.type)) return null;
    const out = declaredAssignments(step, r, assignments(ctx, snap, r));
    if (!out) return null;
    const support = r.type === 'clue-unit' ? ctx.adj?.[r.clue?.cell ?? r.cell] || []
      : r.type === 'triple-unit' ? r.cells : r.type === 'triple-batch' ? r.links.flatMap(x => x.cells) : [];
    for (const cell of support) if (!reads.some(x => x.cell === cell)) reads.push({ cell, val: snap.st[cell] });
    return { facts: [], assignments: out, refs, reads, resolved, trust: 'atomic', variant: r.type, provider: 'count' };
  }
  const bindInspector = State.claimOperatorCapability();
  if (!bindInspector) throw new Error('Proof operator capability already claimed');
  function inspectComposition(ctx,snap,step,registry){
    const spec=Composition.describe(step,snap,ctx,registry);
    if(snap.version!==2||!spec||spec.type!=='atomic')return null;
    const claims=spec.claims,baseRefs=step.premises.map(r=>r.kind===undefined?{kind:'prop',...r}:r),
      refs=baseRefs.concat(refsOf({replacements:step.args?.replacements}));
    const resolved=refs.map(ref=>{
      const f=snap.facts.find(f=>f.kind===ref.kind&&f.scope===ref.scope&&f.id===ref.id);
      const p=f?.kind==='prop'?f.content:f?.kind==='bound'?Composition.count(f.content):null;
      const fact=p?.theory==='count'?p.body:read(ref,ctx,snap);
      return {ref,prop:p,fact};
    });
    if(resolved.some(x=>!x.prop&&!x.fact))return null;
    let checked;
    if(spec.operator.bridge){
      const aliases=new Map(),facts=snap.facts.filter(f=>!isCount(f));let id=0;
      for(const f of snap.facts.filter(isCount)){
        const alias={kind:'bound',scope:snap.scope,id:++id};aliases.set(refKey(f),alias);
        facts.push({...alias,content:countContent(f)});
      }
      const relocate=r=>r?.id!==undefined?aliases.get(refKey({kind:r.kind||'prop',scope:r.scope,id:r.id}))||r:r;
      const r={...(step.args||{}),type:spec.operator.bridge,from:baseRefs.map(relocate)};
      if(r.replacements)r.replacements=r.replacements.map(x=>({...x,comparison:x.comparison&&
        {lower:[].concat(x.comparison.lower).map(relocate),upper:[].concat(x.comparison.upper).map(relocate)}}));
      const countClaim=claims.length===1&&claims[0].prop.theory==='count';
      const legacy=countClaim?{kind:'bound',id:id+1,bound:claims[0].prop.body,rule:r}:
        {kind:'derive',rule:{...r,...(r.type==='count-fill'?{from:r.from.length===1?r.from[0]:null}:{})},conclusions:Composition.claimAssignments(claims)};
      if(!countClaim&&claims.some(c=>c.prop.theory!=='bool'))return null;
      checked=inspectMath(ctx,{...snap,facts},legacy);if(!checked)return null;
    }else{
      checked=spec.operator.check(ctx,snap,{step,claims,premises:resolved});if(!checked)return null;
      if(checked===true)checked={};
    }
    return {facts:claims.map(c=>({kind:'prop',id:c.id,scope:snap.scope,content:c.prop})),
      assignments:Composition.claimAssignments(claims).filter(a=>snap.st[a.cell]===-1),refs,reads:checked.reads||[],resolved,
      provider:'composition',variant:spec.operator.bridge||step.op,trust:'atomic'};
  }
  const createInspector=(registry=Composition.registry)=>bindInspector((ctx,snap,step)=>step?.kind==='operator'?
    inspectComposition(ctx,snap,step,registry):inspectMath(ctx,snap,step));
  const inspectOperator = createInspector();

  function conflictInfo(ctx, snap, cf,registry=Composition.registry) {
    if (!cf || !snap || typeof cf.type !== 'string') return null;
    if(cf.type==='prop-conflict'){
      const get=r=>r&&snap.facts.find(f=>f.kind===(r.kind||'prop')&&f.scope===r.scope&&f.id===r.id)?.content;
      const p=get(cf.from),q=get(cf.against);
      return Composition.incompatible(p,q,snap,ctx,registry)?{type:cf.type,from:cf.from,against:cf.against}:null;
    }
    if (cf.type === 'assume-conflict') return snap.assumeConflicts?.find(c =>
      c.cell === cf.cell && c.val === cf.val && c.expected === cf.expected && c.scope === cf.scope) || null;
    if(cf.type==='outside-conflict')return Outside.checkConflict(ctx,snap.st,cf)?
      {type:cf.type,kind:cf.kind,region:cf.region,reads:Outside.cut(ctx,snap.st,cf.kind,cf.region).reads}:null;
    if (cf.type === 'clue-conflict') {
      const q = clueInfo(ctx, snap.st, cf.clue);
      return q && (q.value < 0 || q.value > q.cells.length)
        ? { type: cf.type, clue: q.clue, cells: q.cells, remaining: q.value, known: q.known } : null;
    }
    if (cf.type === 'triple-conflict') {
      const b = triple(ctx, snap.st, cf.cells);
      return b && b.every(c => snap.st[c] === 1) ? { type: cf.type, cells: b.slice().sort((a, c) => a - c) } : null;
    }
    if (cf.type === 'bound-conflict') {
      const b = read(cf.from, ctx, snap), p = b && State.projectKnown(b, snap);
      return ['bound','prop'].includes(cf.from?.kind) && p?.conflict
        ? { type: cf.type, from: { ...cf.from }, cells: p.cells, side: b.side, remaining: p.remaining } : null;
    }
    if (cf.type === 'bound-pair-conflict') {
      const a = read(cf.lower, ctx, snap), b = read(cf.upper, ctx, snap);
      if (!lower(a) || !upper(b)) return null;
      const low = State.projectKnown(a, snap), high = State.projectKnown(b, snap);
      return low && high && !low.conflict && !high.conflict && subset(mask(low.cells), mask(high.cells)) && low.value > high.value
        ? { type: cf.type, lower: { ...cf.lower }, upper: { ...cf.upper }, low: low.value, high: high.value } : null;
    }
    return null;
  }
  function checkedConflictInfo(ctx, snap, conflict,registry=Composition.registry) {
    try {
      const info = conflictInfo(ctx, snap, conflict,registry);
      if (!info) return null;
      if (conflict.cells !== undefined && (!Array.isArray(conflict.cells) || !Array.isArray(info.cells) ||
          !same(conflict.cells, info.cells))) return null;
      for (const k of ['remaining', 'known', 'low', 'high', 'side'])
        if (conflict[k] !== undefined && conflict[k] !== info[k]) return null;
      return info;
    } catch (_) { return null; }
  }
  function checkConflict(ctx, state, conflict,registry=Composition.registry) {
    if (!State.matchesContext(ctx, state)) return null;
    return checkedConflictInfo(State.context(state), State.snapshot(state), conflict,registry);
  }
  function* conflictCandidates(ctx, snap, lane='all',registry=Composition.registry) {
    const props=snap.facts.filter(f=>f.kind==='prop'&&!['bool','count'].includes(f.content.theory));
    for(let i=0;i<props.length;i++)for(const b of props.slice(i+1)){
      const a=props[i];yield Composition.incompatible(a.content,b.content,snap,ctx,registry)?
        {type:'prop-conflict',from:refOf(a,2),against:refOf(b,2)}:WORK;
    }
    if(lane!=='pairs'){
    for (const cf of snap.assumeConflicts || []) yield cf;
    if(ctx.outside)for(const w of Outside.cuts(ctx,snap.st))yield w.conflict?
      {type:'outside-conflict',kind:w.kind,region:w.region}:WORK;
    for (const clue of ctx.clues || []) yield { type: 'clue-conflict', clue };
    if (ctx.triple) for (const cells of lane==='basic'?localBlocks(ctx,snap.st.flatMap((v,c)=>v===1?[c]:[])):blocks(ctx))
      yield cells.every(c=>snap.st[c]===1)?{ type: 'triple-conflict', cells }:WORK;
    for (const fact of snap.facts) {
      if (!isCount(fact)) { yield WORK; continue; }
      const from = refOf(fact, snap.version);
      yield { type: 'bound-conflict', from };
    }
    if(lane==='basic'){
      const facts=snap.facts.filter(isCount);
      if(snap.version===2&&Number.isInteger(ctx.total))for(const f of facts) {
        yield {type:'bound-pair-conflict',lower:{kind:'total'},upper:refOf(f,snap.version)};
      }
      for(let i=0;i<facts.length;i++)for(const b of facts.slice(i+1)){
        const a=facts[i],p=State.projectKnown(countContent(a),snap),q=State.projectKnown(countContent(b),snap);
        if(!p||!q||p.conflict||q.conflict||!same(p.cells,q.cells)){yield WORK;continue;}
        const low=lower(p)&&upper(q)&&p.value>q.value?a:lower(q)&&upper(p)&&q.value>p.value?b:null;
        yield low?{type:'bound-pair-conflict',lower:refOf(low,snap.version),upper:refOf(low===a?b:a,snap.version)}:WORK;
      }
      return;
    }
    }
    const all = snap.facts.filter(isCount).map(f=>refOf(f,snap.version));
    if (ordinary(ctx)) for (const q of ctx.clues || []) {
      all.push({ kind: 'clue', cell: q.cell, value: q.value, ...(snap.version === 1 ? { side: 'exact' } : {}) });
      yield WORK;
    }
    if (snap.version === 2 && ordinary(ctx) && Number.isInteger(ctx.total)) all.push({ kind: 'total' });
    const projected=new Map();
    for(const ref of all){
      yield WORK;
      const b=read(ref,ctx,snap),p=b&&State.projectKnown(b,snap);
      projected.set(ref,{bound:b,projection:p});
    }
    for (const low of all) for (const high of all){
      const a=projected.get(low),b=projected.get(high),l=a.projection,h=b.projection;
      yield lower(a.bound)&&upper(b.bound)&&l&&h&&!l.conflict&&!h.conflict&&
        l.value>h.value&&subset(mask(l.cells),mask(h.cells))?
        {type:'bound-pair-conflict',lower:low,upper:high}:WORK;
    }
  }
  function getConflict(ctx, state) {
    if (!State.matchesContext(ctx, state)) return null;
    const c = State.context(state), snap = State.snapshot(state);
    for (const cf of conflictCandidates(c, snap)) {
      if (cf === WORK) continue;
      const info = checkedConflictInfo(c, snap, cf);
      if (info) return structureCopy(info);
    }
    return null;
  }
  function createConflictHandle(ctx, state, session = {},registry=Composition.registry) {
    const valid = State.matchesContext(ctx, state), c = valid ? State.context(state) : null;
    const snap = valid ? State.snapshot(state) : null;
    const domain = { type: 'conflict', scope: snap?.scope, version: snap?.version,
      lane:session.conflictLane||'all',
      variants: ['assume-conflict', 'clue-conflict', 'triple-conflict', 'bound-conflict', 'bound-pair-conflict',
        ...(c?.outside?['outside-conflict']:[])], legacy: false };
    const record = typeof session.register === 'function' ? session.register(domain)
      : { id: ++nextRecord, domain, exhausted: false, stopReason: 'running' };
    if (typeof session.register !== 'function') {
      if (!Array.isArray(session.records)) session.records = [];
      session.records.push(record);
    }
    const iterator = valid ? conflictCandidates(c, snap, session.conflictLane||'all',registry) : [][Symbol.iterator]();
    let closed = false, pending = null;
    record.work = 0; record.checks = 0; record.candidates = 0;
    function close(reason = 'consumer-close') {
      if (closed) return;
      closed = true; pending = null;
      record.exhausted = false; record.stopReason = reason;
      if (typeof iterator.return === 'function') iterator.return();
    }
    function pause(reason = 'paused') { record.stopReason = reason; return { status: 'paused' }; }
    function take(slice, checks) {
      if (slice.workLeft < 1 || slice.checksLeft < checks) return false;
      if (typeof session.take === 'function') {
        if (!session.take(1, checks)) return false;
      } else {
        if (session.workLeft !== undefined && session.workLeft < 1 ||
            session.checksLeft !== undefined && session.checksLeft < checks) return false;
        if (session.workLeft !== undefined) session.workLeft--;
        if (session.checksLeft !== undefined) session.checksLeft -= checks;
      }
      slice.workLeft--; slice.checksLeft -= checks;
      record.work++; record.checks += checks;
      return true;
    }
    return { recordId: record.id, domain, close,
      advance(slice) {
        if (closed) return { status: 'done' };
        if (!valid) { close('invalid-state'); return { status: 'done' }; }
        if (!slice || typeof slice === 'number') slice = { workLeft: typeof slice === 'number' ? slice : 256, checksLeft: 16 };
        if (typeof slice !== 'object' || Array.isArray(slice)) { close('invalid-slice'); return { status: 'done' }; }
        if (slice.workLeft === undefined) slice.workLeft = slice.work ?? 256;
        if (slice.checksLeft === undefined) slice.checksLeft = slice.checks ?? 16;
        if (!Number.isSafeInteger(slice.workLeft) || slice.workLeft < 0 ||
            !Number.isSafeInteger(slice.checksLeft) || slice.checksLeft < 0) {
          close('invalid-slice'); return { status: 'done' };
        }
        try {
          while (true) {
            if (session.cancelled || session.deadline !== undefined && Date.now() >= session.deadline) {
              close(session.cancelled ? 'cancelled' : 'deadline'); return { status: 'done' };
            }
            if (slice.workLeft < 1) return pause();
            // Keep the next item until both budgets admit its independent check.
            const next = pending || iterator.next(); pending = next;
            if (next.done) {
              closed = true; pending = null; record.exhausted = true; record.stopReason = 'done';
              return { status: 'done' };
            }
            const checks = next.value === WORK ? 0 : 1;
            if (!take(slice, checks)) return pause(slice.checksLeft < checks ? 'paused' : 'total-budget');
            pending = null; record.stopReason = 'running';
            if (next.value === WORK) continue;
            const info = checkedConflictInfo(c, snap, next.value,registry);
            if (!info) continue;
            record.candidates++;
            return { status: 'candidate', candidate: structureCopy(info) };
          }
        } catch (error) {
          close('error'); record.error = String(error.message || error); return { status: 'done' };
        }
      } };
  }

  function refOf(f, version) {
    return version === 2 ? { kind: f.kind||'bound', scope: f.scope, id: f.id } : { kind: 'bound', id: f.id };
  }
  function boundStep(snap, id, b, r) {
    return { kind: 'bound', id, bound: { cells: b.cells.slice(), side: b.side, value: b.value }, rule: r };
  }
  function builder(snap) {
    const steps = [], known = new Map();
    let id = snap.facts.filter(f => f.kind === 'bound' && f.scope === snap.scope)
      .reduce((n, f) => Math.max(n, f.id), 0) + 1;
    for (const f of snap.facts.filter(isCount)) known.set(mathematicalKey(countContent(f)), refOf(f, snap.version));
    function hasFact(b) {
      if (known.has(mathematicalKey(b))) return true;
      if (snap.version !== 2 || b.side === 'exact') return false;
      for (let value = b.side === 'max' ? 0 : b.value; value <= (b.side === 'max' ? b.value : b.cells.length); value++)
        if (known.has(mathematicalKey({ ...b, value })) || known.has(mathematicalKey({ ...b, side: 'exact', value }))) return true;
      return false;
    }
    function add(b, r) {
      const key = mathematicalKey(b);
      if (known.has(key)) return known.get(key);
      const exact = mathematicalKey({ ...b, side: 'exact' });
      if (snap.version === 2 && b.side !== 'exact' && known.has(exact)) return known.get(exact);
      const current = id++, ref = refOf({ scope: snap.scope, id: current }, snap.version);
      steps.push(boundStep(snap, current, b, r)); known.set(key, ref); return ref;
    }
    function materialize(entry) {
      if (entry.ref) return entry.ref;
      if (entry.parent) return add(entry.fact, { type: 'reduce-known', from: [materialize(entry.parent)] });
      if (entry.parents) return add(entry.fact, { ...entry.rule, from: entry.parents.map(p =>
        p.origin || materialize(p)) });
      return add(entry.fact, { type: snap.version === 1 && entry.origin.kind !== 'triple' ? 'sum' : 'source', from: [entry.origin] });
    }
    return { steps, add, materialize, known, hasFact };
  }
  function* catalog(ctx, snap, local=false) {
    const entries = new Map();
    const put = entry => { const k = mathematicalKey(entry.fact); if (!entries.has(k)) entries.set(k, entry); };
    for (const f of snap.facts) {
      yield WORK;
      if (!isCount(f)) continue;
      const b = countContent(f), entry = { fact: b, ref: refOf(f, snap.version) };
      put(entry);
      const p = State.projectKnown(b, snap);
      if (p && !p.conflict && p.cells.length && (mathematicalKey(p) !== mathematicalKey(b) || snap.version === 1 && b.side === 'exact')) {
        const projected = { cells: p.cells, side: snap.version === 1 ? 'min' : p.side,
          value: snap.version === 1 ? p.remaining : p.value };
        if (factOK(projected, snap.st.length) && (snap.version === 2 || lower(b))) put({ fact: projected, parent: entry });
      }
    }
    for (const q of ctx.clues || []) {
      yield WORK;
      const origin = { kind: 'clue', cell: q.cell, value: q.value, ...(snap.version === 1 ? { side: 'exact' } : {}) };
      const fact = read(origin, ctx, snap);
      if (fact) put({ fact, origin });
      if (snap.version === 1) for (const side of ['min', 'max']) {
        yield WORK;
        const ref = { ...origin, side }, f = read(ref, ctx, snap);
        if (f) put({ fact: f, origin: ref });
      }
    }
    if (snap.version === 2 && Number.isInteger(ctx.total)) {
      yield WORK;
      const origin = { kind: 'total' }, fact = read(origin, ctx, snap);
      if (fact) put({ fact, origin });
    }
    const relevant=local?(Number.isInteger(ctx.total) ? snap.st.flatMap((v,c)=>v===-1?[c]:[]) :
      [...new Set([...(ctx.clues||[]).flatMap(q=>ctx.adj[q.cell]),
        ...snap.facts.filter(isCount).flatMap(f=>countContent(f).cells)])]):null;
    if (ctx.quad) for (const block of E.quadBlocks(ctx.N)) {
      yield WORK;
      const origin = { kind: 'quad', top: block[0] }, fact = read(origin, ctx, snap);
      if (fact) put({ fact, origin });
    }
    if (ctx.triple) for (const cells of local?localBlocks(ctx,relevant):blocks(ctx)) {
      yield WORK;
      const origin = { kind: 'triple', cells: cells.slice() }, fact = read(origin, ctx, snap);
      if (fact) put({ fact, origin });
    }
    return [...entries.values()];
  }
  function candidate(steps, variant, extra = {}) {
    return { steps, provider: 'count', trust: 'atomic', variant, discoveryEffort: steps.length, ...extra };
  }
  function* localLayoutCandidates(ctx,snap){
    if(!ctx.triple||snap.version!==2)return;
    const entries=snap.facts.filter(isCount).map(f=>({fact:countContent(f),ref:refOf(f,2)}));
    for(const a of ctx.clues||[])for(const b of ctx.clues||[]){
      yield WORK;if(a.cell===b.cell)continue;
      const refs=[a,b].map(c=>({kind:'clue',cell:c.cell})),[whole,cap]=refs.map(r=>read(r,ctx,snap));
      if(!whole||!cap||!whole.cells.some(c=>cap.cells.includes(c)))continue;
      entries.push({fact:{cells:whole.cells.filter(c=>!cap.cells.includes(c)),side:'min',value:whole.value-cap.value},refs});
    }
    for(const entry of entries){
      yield WORK;const {cells,value}=entry.fact;
      if(!lower(entry.fact)||!cells.length||cells.length>MAX_GROUP||value<=0||value>cells.length||
        cells.some(c=>snap.st[c]!==-1))continue;
      const lines=localBlocks(ctx,cells).map(cells=>({kind:'triple',cells})).filter(r=>{
        const f=read(r,ctx,snap);return f&&f.value<f.cells.length&&f.cells.every(c=>cells.includes(c));
      });
      if(!lines.length)continue;
      const layouts=Composition.localLayouts(cells,[entry.fact,...lines.map(r=>read(r,ctx,snap))]);
      if(layouts?.length!==1)continue;
      const build=builder(snap),from=entry.ref||build.add(entry.fact,{type:'remainder',from:entry.refs}),
        id=snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).reduce((n,f)=>Math.max(n,f.id),0)+1;
      yield candidate([...build.steps,{kind:'operator',op:'count.local-layout',premises:[from,...lines],args:{cells},
        claims:layouts[0].map((a,i)=>({id:id+i,prop:Composition.bool(a.cell,a.val)})),children:[]}],'count.local-layout');
    }
  }
  function proveLocalLayout(ctx,st,target){
    if(!ordinary(ctx)||!ctx.triple||st[target.cell]!==-1)return null;
    const initial=State.createState(ctx,st),snap=State.snapshot(initial);
    for(const proposal of localLayoutCandidates(ctx,snap)){
      if(proposal===WORK)continue;
      const steps=proposal.steps;
      let state=initial;
      for(const step of steps){const effect=inspectOperator(ctx,state,step);if(!effect){state=null;break;}state=State.commitChecked(state,effect);}
      if(!state)continue;
      const after=State.snapshot(state).st;
      if(after[target.cell]!==target.value){
        const line=localBlocks(ctx,[target.cell]).find(cells=>cells.includes(target.cell)&&target.value===0&&
          cells.filter(c=>after[c]===1).length===2);
        if(!line)continue;
        steps.push({kind:'derive',rule:{type:'triple-unit',cells:line},conclusions:[{cell:target.cell,val:0}]});
      }
      return {scope:snap.scope,imports:[],assumptions:[],steps,finish:{type:'goal'},direct:true};
    }
    return null;
  }
  function countSources(ctx,snap){
    const entries=snap.facts.filter(isCount).map(f=>({fact:countContent(f),ref:refOf(f,snap.version)}));
    for(const clue of ctx.clues||[]){const origin={kind:'clue',cell:clue.cell},fact=read(origin,ctx,snap);if(fact)entries.push({fact,origin});}
    if(ctx.triple)for(const cells of blocks(ctx)){const origin={kind:'triple',cells},fact=read(origin,ctx,snap);if(fact)entries.push({fact,origin});}
    return entries;
  }
  // Compose an existing upper count with a published group parity. The only
  // proposed steps are existing count.project/source/sum operators; neither
  // an expected group nor a shape is an input. The checker of each proposed
  // step remains in Composition.registry, with no size cap here.
  function* upperCompositions(ctx,snap,registry){
    if(ctx?.liar!==true||!registry?.operators?.['group-parity.tight']||snap.version!==2)return;
    const counts=snap.facts.filter(f=>f.kind==='prop'&&f.content?.theory==='count'&&
      countContent(f).side!=='min'&&countContent(f).cells.every(c=>snap.st[c]===-1));
    if(!counts.length)return;
    const seen=new Set();
    let work=UPPER_COMPOSITION_WORK;
    for(const parity of snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope&&
      f.content?.theory==='group-parity')){
      const cells=parity.content.body?.cells;
      if(!Array.isArray(cells)||!cells.length||cells.some(c=>snap.st[c]!==-1))continue;
      for(const source of counts){
        if(work--<=0)return;
        yield WORK;
        const b=countContent(source),inside=cells.filter(c=>b.cells.includes(c)),
          outside=cells.filter(c=>!b.cells.includes(c));
        if(!inside.length)continue;
        const upper=Math.min(inside.length,b.value)+outside.length;
        if(upper>=cells.length)continue;
        const wanted=Composition.count({cells,side:'max',value:upper});
        const key=Composition.stable(wanted);
        if(seen.has(key)||snap.facts.some(f=>f.kind==='prop'&&Composition.stable(f.content)===key))continue;
        seen.add(key);
        const steps=[];
        let id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
        function add(op,premises,prop){
          const ref={kind:'prop',scope:snap.scope,id};
          steps.push({kind:'operator',op,args:{},premises,
            claims:[{id:id++,prop}],children:[]});
          return ref;
        }
        const part=add('count.project',[refOf(source,snap.version)],
          Composition.count({cells:inside,side:'max',value:Math.min(inside.length,b.value)}));
        if(outside.length){
          const rest=add('count.source',[{kind:'capacity',cells:outside}],
            Composition.count({cells:outside,side:'max',value:outside.length}));
          add('count.sum',[part,rest],wanted);
        }
        yield candidate(steps,'count.project-sum');
      }
    }
  }
  // Rebase a proposal made from a frozen snapshot onto the growing checked
  // state. This is the same article of evidence, never a replacement checker:
  // every committed step still goes through the selected public registry.
  function adoptComposed(ctx,state,proposal,registry){
    const inspect=registry===Composition.registry?inspectOperator:createInspector(registry);
    let next=state;
    const refs=new Map(),steps=[];
    for(const original of proposal?.steps||[]){
      if(!original||original.kind!=='operator'||
          ['refute','cases','sequence'].includes(original.op))return null;
      const snap=State.snapshot(next),step=structureCopy(original);
      step.premises=(step.premises||[]).map(r=>{
        if(!r||r.scope===undefined||r.id===undefined)return r;
        return refs.get(refKey({kind:r.kind||'prop',scope:r.scope,id:r.id}))||r;
      });
      const first=State.nextId(next,'prop'),claims=[];
      for(const claim of step.claims||[]){
        const old={kind:'prop',scope:snap.scope,id:claim.id};
        const known=snap.facts.find(f=>f.kind==='prop'&&
          Composition.stable(f.content)===Composition.stable(claim.prop));
        const ref=known?refOf(known,snap.version):
          {kind:'prop',scope:snap.scope,id:first+claims.length};
        refs.set(refKey(old),ref);
        if(!known)claims.push({...claim,id:ref.id});
      }
      if(!claims.length)continue;
      step.claims=claims;
      let effect;
      try{ effect=inspect(ctx,next,step); }catch(_){ return null; }
      if(!effect)return null;
      next=State.commitChecked(next,effect);
      if(!next)return null;
      steps.push(step);
    }
    return {state:next,steps};
  }
  function* countImplicationProposals(ctx,snap,target,derivedOnly){
    if(!target||snap.st[target.cell]!==-1)return;
    const facts=snap.facts.filter(f=>f.kind==='prop'&&f.content?.theory==='count')
      .sort((a,b)=>Number(b.step?.op==='group-parity.tight')-Number(a.step?.op==='group-parity.tight'));
    let work=LIAR_IMPLICATION_WORK;
    for(const fact of facts){
      const derived=fact.step?.op==='group-parity.tight';
      if(derivedOnly!==undefined&&derived!==derivedOnly)continue;
      const b=countContent(fact);
      const usable=target.value===0?b.side!=='min'&&b.value<=1:
        b.side!=='max'&&b.value>=b.cells.length-1;
      if(!usable||!b.cells.includes(target.cell)||b.cells.some(c=>snap.st[c]!==-1))continue;
      const props=[];
      for(const cell of b.cells){
        if(work--<=0)return;
        if(cell===target.cell)continue;
        props.push(Composition.implies(
          {cell,val:target.value===0?1:0},
          {cell:target.cell,val:target.value}));
      }
      if(!props.length)continue;
      yield {steps:[{kind:'operator',op:'bool.count-implication',args:{},
        premises:[refOf(fact,snap.version)],
        claims:props.map((prop,i)=>({id:1+i,prop})),children:[]}]};
    }
  }
  function* transitiveProposals(snap){
    const facts=snap.facts.filter(f=>f.kind==='prop'&&f.content?.theory==='implication');
    const known=new Set(facts.map(f=>Composition.stable(f.content))),seen=new Set();
    let work=LIAR_IMPLICATION_WORK;
    for(const a of facts)for(const b of facts){
      if(work--<=0)return;
      const x=a.content.body,y=b.content.body;
      if(!x||!y||Composition.stable(x.then)!==Composition.stable(y.when)||
          x.when.cell===y.then.cell)continue;
      const prop=Composition.implies(x.when,y.then),key=Composition.stable(prop);
      if(known.has(key)||seen.has(key))continue;
      seen.add(key);
      yield {steps:[{kind:'operator',op:'bool.transitive',args:{},
        premises:[refOf(a,snap.version),refOf(b,snap.version)],
        claims:[{id:1,prop}],children:[]}]};
    }
  }
  function* liarCoverProposals(ctx,snap,target){
    if(!target||target.value!==0||snap.st[target.cell]!==-1)return;
    const routes=new Map();
    for(const fact of snap.facts)if(fact.kind==='prop'&&fact.content?.theory==='implication'){
      const b=fact.content.body;
      if(b?.when?.val===1&&b?.then?.cell===target.cell&&b.then.val===0&&
          !routes.has(b.when.cell))routes.set(b.when.cell,fact);
    }
    if(!routes.size)return;
    let work=LIAR_COVER_WORK;
    for(const source of snap.facts.filter(f=>f.kind==='prop'&&f.content?.theory==='count')){
      if(work--<=0)return;
      const b=countContent(source);
      if(b.side==='max'||b.value<=0||b.cells.some(c=>snap.st[c]!==-1))continue;
      const inside=b.cells.filter(c=>routes.has(c)),
        outside=b.cells.filter(c=>!routes.has(c)),
        value=b.value-outside.length;
      if(!inside.length||value<=0)continue;
      const steps=[];
      let id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
      function add(op,premises,prop){
        const ref={kind:'prop',scope:snap.scope,id};
        steps.push({kind:'operator',op,args:{},premises,
          claims:[{id:id++,prop}],children:[]});
        return ref;
      }
      let floor=refOf(source,snap.version);
      if(outside.length){
        const rest=add('count.source',[{kind:'capacity',cells:outside}],
          Composition.count({cells:outside,side:'max',value:outside.length}));
        floor=add('count.remainder',[floor,rest],
          Composition.count({cells:inside,side:'min',value}));
      }
      add('bool.cover',[floor,...inside.map(c=>refOf(routes.get(c),snap.version))],
        Composition.bool(target.cell,0));
      yield {steps};
    }
  }
  // One bounded forward closure made only of registered/existing atomic
  // certificates. It is a search proposal, not a new operator: Cases and the
  // public verifier independently replay every emitted step.
  function* liarCompositionCandidates(ctx,state,objective,registry){
    const names=['l.count-source','group-parity.combine','group-parity.tight',
      'count.compare','bool.difference-implication'];
    if(ctx?.liar!==true||!objective?.target||
        state===undefined||names.some(name=>typeof registry?.operators?.[name]?.generate!=='function'))return;
    const target=objective.target;
    let next=state,steps=[],work=LIAR_COMPOSITION_WORK;
    const hitGoal=()=>State.snapshot(next).st[target.cell]===target.value;
    const commit=proposal=>{
      const adopted=adoptComposed(ctx,next,proposal,registry);
      if(!adopted?.steps.length)return false;
      next=adopted.state;steps.push(...adopted.steps);return true;
    };
    const stages=[
      (c,s)=>registry.operators[names[0]].generate(c,s),
      (c,s)=>registry.operators[names[1]].generate(c,s),
      (c,s)=>upperCompositions(c,s,registry),
      (c,s)=>registry.operators[names[2]].generate(c,s),
      (c,s)=>registry.operators[names[3]].generate(c,s),
      (c,s)=>registry.operators[names[4]].generate(c,s)
    ];
    for(let pass=0;pass<3&&!hitGoal();pass++){
      let changed=false;
      for(const stage of stages){
        if(work--<=0)return;
        yield WORK;
        for(const proposal of stage(ctx,State.snapshot(next))){
          if(proposal===WORK){yield WORK;continue;}
          if(work--<=0)return;
          changed=commit(proposal)||changed;
        }
      }
      if(!changed)break;
    }
    function* publishRoutes(derivedOnly){
      for(const proposal of countImplicationProposals(
        ctx,State.snapshot(next),target,derivedOnly)){
        if(work--<=0)return;
        yield WORK;
        commit(proposal);
      }
      for(let pass=0;pass<3&&!hitGoal();pass++){
        let changed=false;
        for(const proposal of transitiveProposals(State.snapshot(next))){
          if(work--<=0)return;
          yield WORK;
          changed=commit(proposal)||changed;
        }
        if(!changed)break;
      }
      for(const proposal of liarCoverProposals(ctx,State.snapshot(next),target)){
        if(work--<=0)return;
        yield WORK;
        commit(proposal);
        if(hitGoal())break;
      }
    }
    yield* publishRoutes(true);
    if(!hitGoal())yield* publishRoutes(false);
    if(steps.length)yield {steps,provider:'composition',
      variant:hitGoal()?'liar-count-composition':'liar-forward'};
  }
  function* implicationFacts(ctx,snap,objective){
    if(!ordinary(ctx)||snap.version!==2)return;
    const facts=snap.facts.filter(f=>f.kind==='prop'&&f.content.theory==='implication'),
      id=snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).reduce((n,f)=>Math.max(n,f.id),0)+1,
      known=new Set(facts.map(f=>Composition.stable(f.content))),
      emit=(op,premises,prop)=>({kind:'operator',op,premises,args:{},claims:[{id,prop}],children:[]});
    for(const f of facts){
      yield WORK;const {when,then}=f.content.body;
      if(snap.st[when.cell]===when.val&&snap.st[then.cell]===-1)yield candidate([emit('bool.apply',[refOf(f,2)],Composition.bool(then.cell,then.val))],'bool.apply');
      for(const g of facts){
        yield WORK;if(Composition.stable(then)!==Composition.stable(g.content.body.when))continue;
        const p=Composition.implies(when,g.content.body.then);
        if(!known.has(Composition.stable(p))&&when.cell!==g.content.body.then.cell)
          yield candidate([emit('bool.transitive',[refOf(f,2),refOf(g,2)],p)],'bool.transitive');
      }
    }
    const targets=new Map(facts.map(f=>[Composition.stable(f.content.body.then),f.content.body.then]));
    for(const floor of snap.facts.filter(isCount))for(const then of targets.values())for(const v of [1,0]){
      yield WORK;const f=countContent(floor),need=v?f.value:f.cells.length-f.value;
      if(f.side===(v?'max':'min')||need<=0||snap.st[then.cell]!==-1)continue;
      const routes=facts.filter(g=>g.content.body.when.val===v&&f.cells.includes(g.content.body.when.cell)&&
        Composition.stable(g.content.body.then)===Composition.stable(then));
      if(f.cells.filter(c=>!routes.some(g=>g.content.body.when.cell===c)).length<need)
        yield candidate([emit('bool.cover',[refOf(floor,2),...routes.map(g=>refOf(g,2))],Composition.bool(then.cell,then.val))],'bool.cover');
    }
  }
  function* implicationCoverCandidates(ctx,snap,target){
    if(!ordinary(ctx)||snap.version!==2||target?.value!==0||snap.st[target.cell]!==-1)return;
    const sources=countSources(ctx,snap),routes=new Map();
    for(const entry of sources){
      const f=entry.fact;if(!upper(f)||f.value!==1||!f.cells.includes(target.cell))continue;yield WORK;
      for(const cell of f.cells)if(cell!==target.cell&&snap.st[cell]===-1&&!routes.has(cell))routes.set(cell,entry);
    }
    if(!routes.size)return;
    for(const floor of sources){
      const f=floor.fact;if(!lower(f)||f.value<1||f.cells.length>MAX_GROUP||f.cells.some(c=>snap.st[c]!==-1))continue;yield WORK;
      const cells=f.cells.filter(c=>routes.has(c)),outside=f.cells.filter(c=>!routes.has(c));if(!cells.length)continue;
      const caps=new Map();
      for(const source of sources){
        if(!upper(source.fact))continue;
        const part=source.fact.cells.filter(c=>outside.includes(c)),value=Math.min(part.length,source.fact.value);
        if(!part.length||value===part.length)continue;
        const fact={cells:part,side:'max',value},project=!same(part,source.fact.cells),key=mathematicalKey(fact);
        if(!caps.has(key)||caps.get(key).project&&!project)caps.set(key,{source,fact,project});
      }
      const choices=[...caps.values()];let best=null,work=0;
      function cover(at,used,chosen,budget){
        if(++work>512)return;
        const rest=outside.filter(c=>!used.has(c)),value=f.value-budget-rest.length,
          cost=chosen.reduce((n,c)=>n+Number(c.project),0)+chosen.length;
        if(value>0&&value<=cells.length&&(!best||cost<best.cost))best={chosen,rest,value,cost};
        if(chosen.length===4)return;
        for(let i=at;i<choices.length;i++)if(choices[i].fact.cells.every(c=>!used.has(c)))
          cover(i+1,new Set([...used,...choices[i].fact.cells]),[...chosen,choices[i]],budget+choices[i].fact.value);
      }
      cover(0,new Set(),[],0);if(!best)continue;
      const build=builder(snap),parts=best.chosen.map(c=>c.project?
        build.add(c.fact,{type:'project',from:[c.source.ref||c.source.origin]}):c.source.ref||c.source.origin);
      if(best.rest.length)parts.push({kind:'capacity',cells:best.rest});
      const from=outside.length?build.add({cells,side:'min',value:best.value},{type:'remainder',from:[floor.ref||floor.origin,...parts]}):floor.ref||floor.origin;
      let id=snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).reduce((n,f)=>Math.max(n,f.id),0)+1;
      const steps=build.steps,implications=[];
      for(const cell of cells){
        const premise=routes.get(cell),ref={kind:'prop',scope:snap.scope,id};implications.push(ref);
        steps.push({kind:'operator',op:'bool.count-implication',premises:[premise.ref||premise.origin],args:{},
          claims:[{id:id++,prop:Composition.implies({cell,val:1},{cell:target.cell,val:0})}],children:[]});
      }
      steps.push({kind:'operator',op:'bool.cover',premises:[from,...implications],args:{},
        claims:[{id,prop:Composition.bool(target.cell,0)}],children:[]});
      yield candidate(steps,'bool.cover');
    }
  }
  // A recipe may overgenerate. Skip unrelated proposals cheaply; the claim
  // is only a filter, never evidence. Each attempt starts at the same root.
  function checkedRecipeGoal(ctx,initial,target,proposals){
    const goal=a=>a?.cell===target.cell&&a.val===target.value;
    for(const proposal of proposals){
      if(!Array.isArray(proposal?.steps)||!proposal.steps.some(s=>
        Array.isArray(s?.conclusions)&&s.conclusions.some(goal)||Array.isArray(s?.claims)&&s.claims.some(c=>c?.prop?.theory==='bool'&&goal(c.prop.body))))continue;
      let state=initial;
      for(const step of proposal.steps){const effect=inspectOperator(ctx,state,step);state=effect&&State.commitChecked(state,effect);if(!state)break;}
      if(state){const after=State.snapshot(state);if(after.st[target.cell]===target.value)
        return {scope:after.scope,imports:[],assumptions:[],steps:proposal.steps,finish:{type:'goal'},direct:true};}
    }
    return null;
  }
  function proveImplicationCover(ctx,st,target){
    const initial=State.createState(ctx,st);
    return checkedRecipeGoal(ctx,initial,target,implicationCoverCandidates(ctx,State.snapshot(initial),target));
  }
  function* partitions(ctx, snap, entries, basic=false) {
    if (snap.version === 1 && !ordinary(ctx)) return;
    const wholes = entries.filter(e => equal(e.fact) && e.fact.cells.length <= MAX_GROUP && e.fact.cells.every(c => snap.st[c] === -1));
    const emitted = new Set();
    for (const whole of wholes) {
      yield WORK;
      const W = mask(whole.fact.cells), caps = new Map();
      for (const entry of entries) {
        yield WORK;
        const f = entry.fact;
        if ((snap.version === 1 ? f.side === 'max' : upper(f)) && f.cells.every(c => snap.st[c] === -1) && subset(mask(f.cells), W))
          caps.set(mathematicalKey(f), entry);
      }
      for (let bits = 1; bits < 1 << whole.fact.cells.length; bits++) {
        yield WORK;
        if(basic&&(bits&(bits-1)))continue;
        const cells = whole.fact.cells.filter((_, i) => bits & 1 << i);
        const fact = { cells, side: 'max', value: cells.length }, key = mathematicalKey(fact);
        if (!caps.has(key)) caps.set(key, { fact, origin: { kind: 'capacity', cells } });
      }
      const byCell = new Map(whole.fact.cells.map(c => [c, []]));
      for (const entry of caps.values()) {
        yield WORK;
        entry.mask = mask(entry.fact.cells);
        for (const c of entry.fact.cells) byCell.get(c).push(entry);
      }
      function* cover(used, value, parts) {
        yield WORK;
        if (used === W) {
          if (parts.length < 2 || value !== whole.fact.value) return;
          const signature = JSON.stringify([mathematicalKey(whole.fact), parts.map(p => mathematicalKey(p.fact)).sort()]);
          if (emitted.has(signature)) return;
          emitted.add(signature);
          const b = builder(snap), from = [b.materialize(whole), ...parts.map(p => b.materialize(p))];
          const before = b.steps.length;
          for (const part of parts) b.add({ ...part.fact, side: 'exact' }, { type: 'partition-tight', from });
          if (b.steps.length > before) yield candidate(b.steps, 'partition-tight',
            { whole: whole.fact.cells.slice(), parts: parts.map(p => ({ cells: p.fact.cells.slice(), value: p.fact.value })) });
          return;
        }
        const pivot = whole.fact.cells.find(c => !(used & 1n << BigInt(c)));
        for (const part of byCell.get(pivot)) {
          yield WORK;
          if (used & part.mask || value + part.fact.value > whole.fact.value) continue;
          yield* cover(used | part.mask, value + part.fact.value, [...parts, part]);
        }
      }
      yield* cover(0n, 0, []);
    }
  }
  function emitBound(snap, b, r, parents) {
    if (!factOK(b, snap.st.length)) return null;
    if (b.side === 'min' && b.value === 0 || b.side === 'max' && b.value === b.cells.length) return null;
    const build = builder(snap);
    if (build.hasFact(b)) return null;
    const from = parents.map(p => build.materialize(p));
    if (build.hasFact(b)) return null;
    build.add(b, { ...r, from });
    return candidate(build.steps, r.type);
  }
  // Local overlapping caps compose by addition; their actual multiplicities
  // give the integer upper bound without padding or enumerating mine layouts.
  // Discovery is bounded; the source-cover checker remains the authority.
  function* countedCovers(snap, caps) {
    const queue=caps.map((_,i)=>[i]),seen=new Set(queue.map(x=>x.join(',')));
    let work=0;
    for(let at=0;at<queue.length&&work<4096;at++) {
      yield WORK;
      const indices=queue[at],parts=indices.map(i=>caps[i]),weights=new Map();
      for(const p of parts)for(const c of p.fact.cells)weights.set(c,(weights.get(c)||0)+1);
      const cells=[...weights.keys()].sort((a,b)=>a-b),U=mask(cells);
      if(indices.length>=2) {
        let budget=sum(parts.map(p=>p.fact)),value=0;
        for(const w of [...weights.values()].sort((a,b)=>a-b)){if(budget<w)break;budget-=w;value++;}
        if(value<cells.length)yield {fact:{cells,side:'max',value},parents:parts,rule:{type:'source-cover',replacements:[]}};
      }
      if(indices.length===4)continue;
      for(let i=0;i<caps.length&&work<4096;i++) {
        work++;yield WORK;
        const M=mask(caps[i].fact.cells);
        if(indices.includes(i)||!(U&M)||Epop(U|M)>MAX_GROUP)continue;
        const next=[...indices,i].sort((a,b)=>a-b),key=next.join(',');
        if(!seen.has(key)){seen.add(key);queue.push(next);}
      }
    }
  }
  // Pack small caps against a whole count; uncovered cells use their physical
  // capacity. Global support does not enlarge the local arithmetic domain.
  function* capacityPacks(ctx,snap,entries) {
    if(snap.version!==2)return;
    const wholes=entries.filter(e=>equal(e.fact)&&e.fact.cells.every(c=>snap.st[c]===-1));
    if(!wholes.length)return;
    const caps=entries.filter(e=>upper(e.fact)&&e.fact.cells.length<=MAX_GROUP&&
      e.fact.value<e.fact.cells.length&&e.fact.cells.every(c=>snap.st[c]===-1));
    const best=new Map(caps.map(e=>[mask(e.fact.cells).toString(),e]));
    for(const e of countedCovers(snap,caps)) {
      if(e===WORK){yield WORK;continue;}
      const key=mask(e.fact.cells).toString(),old=best.get(key);
      if(!old||old.fact.value>e.fact.value)best.set(key,e);
    }
    for(const whole of wholes) {
      yield WORK;
      const W=mask(whole.fact.cells),deficit=whole.fact.cells.length-whole.fact.value;
      const parts=[...best.values()].filter(e=>subset(mask(e.fact.cells),W))
        .sort((a,b)=>(b.fact.cells.length-b.fact.value)-(a.fact.cells.length-a.fact.value)||a.fact.cells.length-b.fact.cells.length);
      let work=0;
      function* pack(at,used,saved,chosen) {
        if(work++>=4096)return;yield WORK;
        if(saved>deficit) {
          const rest=whole.fact.cells.filter(c=>!(used&1n<<BigInt(c))),all=rest.length?
            [...chosen,{fact:{cells:rest,side:'max',value:rest.length},origin:{kind:'capacity',cells:rest}}]:chosen;
          const build=builder(snap),from=all.map(p=>p.origin||build.materialize(p));
          const bound={cells:whole.fact.cells,side:'max',value:whole.fact.cells.length-saved};
          if(build.hasFact(bound)){if(build.steps.length)yield candidate(build.steps,'source-cover');return;}
          build.add(bound,{type:'sum',from});
          yield candidate(build.steps,'sum');return;
        }
        for(let i=at;i<parts.length&&work<4096;i++) {
          work++;yield WORK;
          const p=parts[i],M=mask(p.fact.cells);if(used&M)continue;
          yield* pack(i+1,used|M,saved+p.fact.cells.length-p.fact.value,[...chosen,p]);
        }
      }
      yield* pack(0,0n,0,[]);
    }
  }
  function* arithmetic(ctx, snap, entries, target) {
    const usable = entries.filter(e => e.fact.cells.length <= MAX_GROUP && e.fact.cells.every(c => snap.st[c] === -1));
    const primary = usable.filter(e => e.ref || e.parent || e.origin?.kind === 'clue');
    // An exact whole can be larger than the local arithmetic domain: every
    // subtracted exact part is still a small group, and the remainder is the
    // only new count. Keep these bases out of sums/intersections/capacity
    // enumeration, where the domain cap bounds exponential work.
    const largeWholeBases = entries.filter(e => equal(e.fact) &&
      e.fact.cells.length > MAX_GROUP && e.fact.cells.every(c => snap.st[c] === -1));
    const emitted = new Set(), tasks = [];
    let lowerIntersectionWork = 0;
    function output(b, r, parents) {
      if(ctx.conn&&Number.isInteger(target?.cell)&&snap.st[target.cell]===-1&&
          !b.cells.includes(target.cell)&&
          !(b.side==='min'&&b.cells.some(c=>(ctx.adj?.[target.cell]||[]).includes(c))))return null;
      const key = JSON.stringify([mathematicalKey(b), r.type, r.via, parents.map(p => mathematicalKey(p.fact))]);
      if (emitted.has(key)) return null;
      emitted.add(key); return emitBound(snap, b, r, parents);
    }
    // A capacity bound on any proper subset of a lower count gives the
    // complementary remainder directly, without fixing the subset size.
    function* capacityRemainders(){
      let work=0,produced=0,targetCell=target?.cell;
      const bases=primary.filter(e=>lower(e.fact)).slice().sort((a,b)=>
        Number(b.fact.cells.includes(targetCell))-Number(a.fact.cells.includes(targetCell))||
        a.fact.cells.length-b.fact.cells.length||mathematicalKey(a.fact).localeCompare(mathematicalKey(b.fact)))
        .filter(base=>!usable.some(e=>e!==base&&upper(e.fact)&&
          (mask(e.fact.cells)&mask(base.fact.cells))!==0n&&base.fact.value-e.fact.value>0));
      for(const base of bases){
        const cells=base.fact.cells,L=cells.length;
        if(L<2)continue;
        const choices=[],seenChoices=new Set();
        let order=0;
        const addChoice=(cap,rest,value,focused=false)=>{
          if(!(value>0&&value<=rest.length))return;
          cap=[...new Set(cap)].sort((a,b)=>a-b);
          rest=[...new Set(rest)].sort((a,b)=>a-b);
          const key=mathematicalKey({cells:rest,side:'min',value});
          if(seenChoices.has(key))return;
          seenChoices.add(key);
          choices.push({cap,rest,value,focused,order:order++});
        };
        // Under [C], removing the target may split the remaining cells of a
        // count into variable connected parts. Each proper bipartition gives
        // two complementary remainders that both contain the target.
        const gate=target?.value===1&&Number.isInteger(targetCell)&&
          snap.st[targetCell]===-1&&cells.includes(targetCell)?targetCell:null;
        if(gate!==null&&ctx.conn&&Array.isArray(ctx.adj)&&
            ordinary(ctx)&&!ctx.cancellation&&!ctx.cross){
          const inBase=new Set(cells),visited=new Set(),buckets=[];
          for(const start of cells){
            if(start===gate||visited.has(start))continue;
            const queue=[start],part=[];
            visited.add(start);
            for(let at=0;at<queue.length;at++){
              const cell=queue[at];if(inBase.has(cell))part.push(cell);
              for(const next of ctx.adj[cell]||[]){
                if(next===gate||visited.has(next)||snap.st[next]===0)continue;
                visited.add(next);queue.push(next);
              }
            }
            if(part.length)buckets.push(part.sort((a,b)=>a-b));
          }
          buckets.sort((a,b)=>a[0]-b[0]);
          if(buckets.length>=2){
            // usable restricts every base to MAX_GROUP (8) cells, so the
            // component count is at most 8 and this bitset stays below 2^8.
            const full=1<<buckets.length;
            for(let bits=1;bits<full-1;bits++){
              if(!(bits&1))continue;
              if(work++>=CAPACITY_REMAINDER_WORK)return;
              yield WORK;
              const cap=[],other=[];
              for(let i=0;i<buckets.length;i++)(bits&(1<<i)?cap:other).push(...buckets[i]);
              if(!(base.fact.value>cap.length&&base.fact.value>other.length))continue;
              addChoice(cap,[gate,...other],base.fact.value-cap.length,true);
              addChoice(other,[gate,...cap],base.fact.value-other.length,true);
            }
          }
        }
        for(let bits=1;bits<(1<<L)-1;bits++){
          if(work++>=CAPACITY_REMAINDER_WORK)return;
          yield WORK;
          const cap=cells.filter((_,i)=>bits&(1<<i)),rest=cells.filter((_,i)=>!(bits&(1<<i)));
          const value=base.fact.value-cap.length;
          addChoice(cap,rest,value);
        }
        choices.sort((a,b)=>Number(b.focused)-Number(a.focused)||
          (a.focused&&b.focused?a.order-b.order:0)||
          Number(b.rest.includes(targetCell))-Number(a.rest.includes(targetCell))||
          a.rest.length-b.rest.length||a.value-b.value||a.rest.join(',').localeCompare(b.rest.join(',')));
        const before=builder(snap);
        const focusedReady=choices.some(choice=>choice.focused&&
          !before.hasFact({cells:choice.rest,side:'min',value:choice.value}));
        if(!focusedReady&&choices.some(choice=>before.hasFact({cells:choice.rest,side:'min',value:choice.value})))continue;
        for(const choice of choices){
          const fact={cells:choice.rest,side:'min',value:choice.value},build=builder(snap);
          if(build.hasFact(fact))continue;
          build.add(fact,{type:'remainder',from:[build.materialize(base),{kind:'capacity',cells:choice.cap}]});
          yield candidate(build.steps,'remainder-capacity',
            choice.focused?{connPartition:true}:{});
          if(++produced>=CAPACITY_REMAINDER_CANDIDATES)return;
          if(!choice.focused)break;
        }
      }
    }
    tasks.push(capacityRemainders());
    // Enumerate disjoint supports, including multi-part subtraction and sums.
    for (const side of ['min', 'max', 'exact']) {
      const role = snap.version === 1 ? f => f.side === side : side === 'min' ? lower : side === 'max' ? upper : equal;
      const sources = primary.filter(e => role(e.fact));
      function* sums(start, chosen, used) {
        for (let i = start; i < sources.length; i++) {
          yield WORK;
          const e = sources[i], m = mask(e.fact.cells);
          if (used & m) continue;
          const cells = [...chosen.flatMap(p => p.fact.cells), ...e.fact.cells].sort((a, b) => a - b);
          if (cells.length > MAX_GROUP) continue;
          const parts = [...chosen, e];
          if (parts.length >= 2) {
            const result = output({ cells, side, value: sum(parts.map(p => p.fact)) }, { type: 'sum' }, parts);
            if (result) yield result;
          }
          yield* sums(i + 1, parts, used | m);
        }
      }
      tasks.push(sums(0, [], 0n));
      const bases = (side === 'exact' ? [...primary, ...largeWholeBases] : primary)
        .filter(e => snap.version === 1 ? e.fact.side === side : role(e.fact));
      for (const base of bases) {
        yield WORK;
        const partRole = snap.version === 1 ? f => f.side === 'exact' || f.side === (side === 'min' ? 'max' : side === 'max' ? 'min' : 'exact')
          : side === 'min' ? upper : side === 'max' ? lower : equal;
        const B = mask(base.fact.cells), parts = usable.filter(e => e !== base && partRole(e.fact) &&
          (side === 'min' ? (mask(e.fact.cells) & B) !== 0n : subset(mask(e.fact.cells), B)))
          .sort((a, b) => (b.fact.cells.length - b.fact.value) - (a.fact.cells.length - a.fact.value) ||
            b.fact.cells.length - a.fact.cells.length || mathematicalKey(a.fact).localeCompare(mathematicalKey(b.fact)));
        function* subtract(start, chosen, used) {
          for (let i = start; i < parts.length; i++) {
            yield WORK;
            const e = parts[i], m = mask(e.fact.cells); if (m & used) continue;
            const next = [...chosen, e], total = used | m;
            const remainder = base.fact.cells.filter(c => !(total & 1n << BigInt(c)));
            const value = base.fact.value - sum(next.map(p => p.fact));
            if (remainder.length) {
              if (side === 'min' && value > 0 && value <= remainder.length) for (const other of primary) {
                yield WORK;
                if (!(snap.version === 1 ? other.fact.side === 'max' : upper(other.fact)) ||
                    !subset(mask(remainder), mask(other.fact.cells))) continue;
                const cells = other.fact.cells.filter(c => !remainder.includes(c)), max = other.fact.value - value;
                if (!cells.length || max < 0 || max >= cells.length) continue;
                const build = builder(snap), first = build.materialize(base), paid = next.map(p => build.materialize(p));
                const second = build.materialize(other), floor = build.add({ cells: remainder, side: 'min', value },
                  { type: 'remainder', from: [first, ...paid] });
                const b = { cells, side: 'max', value: max };
                if (build.hasFact(b)) continue;
                build.add(b, { type: 'remainder', from: [second, floor] });
                yield candidate(build.steps, 'remainder-relay');
              }
              const outputs = side === 'max' ? (1 << remainder.length) - 1 : 1;
              for (let bits = 1; bits <= outputs; bits++) {
                yield WORK;
                const cells = side === 'max' ? remainder.filter((_, j) => bits & 1 << j) : remainder;
                const result = output({ cells, side, value }, { type: 'remainder' }, [base, ...next]);
                if (result) yield result;
              }
              yield* subtract(i + 1, next, total);
            }
          }
        }
        tasks.push(subtract(0, [], 0n));
      }
    }
    function* tight() { for (const a of primary) for (const b of primary) {
      yield WORK;
      if (a === b || !same(a.fact.cells, b.fact.cells) || a.fact.value !== b.fact.value ||
          !(snap.version === 1 ? a.fact.side === 'min' && b.fact.side === 'max' : lower(a.fact) && upper(b.fact))) continue;
      const result = output({ ...a.fact, side: 'exact' }, { type: 'tight' }, [a, b]); if (result) yield result;
    } }
    tasks.push(tight());
    const comparisonCaps = usable.filter(e => snap.version === 1 ? e.fact.side === 'max' : upper(e.fact));
    const caps = comparisonCaps.filter(e =>
      (e.ref || e.parent || e.origin?.kind !== 'triple' || primary.some(p => subset(mask(e.fact.cells), mask(p.fact.cells)))));
    const floors = primary.filter(e => lower(e.fact));
    function* sourceCovers(start, selected, union) {
      for (let i = start; i < caps.length; i++) {
        yield WORK;
        const e = caps[i], U = union | mask(e.fact.cells);
        if (Epop(U) > MAX_GROUP) continue;
        const next = [...selected, e];
        if (next.length >= 2) {
          const weights = new Map();
          for (const p of next) for (const c of p.fact.cells) weights.set(c, (weights.get(c) || 0) + 1);
          let budget = sum(next.map(p => p.fact)), value = 0;
          for (const w of [...weights.values()].sort((a, b) => a - b)) { if (budget < w) break; budget -= w; value++; }
          const result = output({ cells: [...weights.keys()].sort((a, b) => a - b), side: 'max', value },
            { type: 'source-cover', replacements: [] }, next);
          if (result) yield result;
        }
        if (next.length < snap.st.length + 1) yield* sourceCovers(i + 1, next, U);
      }
    }
    function* intersections(start, selected, union, shared) {
      for (let i = start; i < caps.length; i++) {
        yield WORK;
        const e = caps[i], m = mask(e.fact.cells), U = union | m;
        if (Epop(U) > MAX_GROUP || selected.some(p => mask(p.fact.cells) === m)) continue;
        const S = selected.length ? shared & m : m, next = [...selected, e];
        if (next.length >= 2 && S) for (const floor of floors) {
          yield WORK;
          if (!subset(mask(floor.fact.cells), U ^ S)) continue;
          const cells = e.fact.cells.filter(c => S & 1n << BigInt(c));
          const value = Math.floor((sum(next.map(p => p.fact)) - floor.fact.value) / next.length);
          const result = output({ cells, side: 'max', value }, { type: 'intersection', via: 'exclusive' }, [...next, floor]);
          if (result) yield result;
        }
        if (next.length < 3) yield* intersections(i + 1, next, U, S);
      }
    }
    tasks.push(intersections(0, [], 0n, 0n));
    function* lowerIntersections(start,selected,union,shared){
      function takeWork(){return ++lowerIntersectionWork<=LOWER_INTERSECTION_WORK;}
      for(let i=start;i<floors.length;i++){
        if(!takeWork())return;yield WORK;
        const e=floors[i],m=mask(e.fact.cells),U=union|m,S=selected.length?shared&m:m;
        if(Epop(U)>MAX_GROUP||!S||selected.some(p=>mask(p.fact.cells)===m))continue;
        const next=[...selected,e];
        if(next.length>=2)for(const cap of caps){
          if(!takeWork())return;yield WORK;
          const D=mask(cap.fact.cells),via=next.length===2&&D===U?'union':D===(U^S)?'exclusive':null;
          if(!via)continue;
          if(via==='exclusive'){
            const seen=new Set();let disjoint=true;
            for(const p of next)for(const c of p.fact.cells)if(!(S&1n<<BigInt(c))){if(seen.has(c))disjoint=false;seen.add(c);}
            if(!disjoint)continue;
          }
          const value=via==='union'?sum(next.map(p=>p.fact))-cap.fact.value:
            Math.ceil((sum(next.map(p=>p.fact))-cap.fact.value)/next.length);
          const result=output({cells:e.fact.cells.filter(c=>S&1n<<BigInt(c)),side:'min',value},
            {type:'intersection',via},[...next,cap]);if(result)yield result;
        }
        if(i+1<floors.length)yield* lowerIntersections(i+1,next,U,S);
      }
    }
    tasks.push(lowerIntersections(0,[],0n,0n));
    const pairCaps = caps.filter(e => e.fact.cells.length === 2 && e.fact.value <= 1);
    const vertices = [...new Set(pairCaps.flatMap(e => e.fact.cells))].sort((a, b) => a - b);
    function* cliques(start, cells, parents) {
      for (let i = start; i < vertices.length; i++) {
        yield WORK;
        const v = vertices[i], added = cells.map(c => pairCaps.find(e => e.fact.cells.includes(c) && e.fact.cells.includes(v)));
        if (added.some(e => !e)) continue;
        const next = [...cells, v], from = [...parents, ...added];
        if (next.length >= 3) {
          const result = output({ cells: next, side: 'max', value: 1 }, { type: 'clique' }, from); if (result) yield result;
        }
        if (next.length < MAX_GROUP) yield* cliques(i + 1, next, from);
      }
    }
    tasks.push(cliques(0, [], []));
    // Deterministic count-cover comparison, never a discovered implication path.
    function* comparisons(){yield* comparisonBounds(ctx,snap,usable,floors,comparisonCaps);}
    tasks.push(comparisons(), sourceCovers(0, [], 0n));
    while (tasks.length) {
      const task = tasks.shift(), result = task.next();
      if (!result.done) { tasks.push(task); yield result.value; }
      else yield WORK;
    }
  }
  function* comparisonBounds(ctx,snap,usable,floors=usable.filter(e=>lower(e.fact)),comparisonCaps=usable.filter(e=>upper(e.fact)),basic=false){
    const index=new Map();
    if(basic){
      floors=floors.filter(e=>e.fact.value===2&&e.fact.cells.length===3);
      for(const cap of comparisonCaps){yield WORK;if(cap.fact.value!==2||cap.fact.cells.length!==3)continue;
        for(const c of cap.fact.cells){if(!index.has(c))index.set(c,[]);index.get(c).push(cap);}}
    }
    for (const low of floors) for (const high of comparisonCaps) {
      yield WORK;
      if (low.fact.value !== high.fact.value || Epop(mask(low.fact.cells) | mask(high.fact.cells)) > MAX_GROUP) continue;
      const l = high.fact.cells.filter(c => !low.fact.cells.includes(c)), h = low.fact.cells.filter(c => !high.fact.cells.includes(c));
      if (l.length !== 1 || h.length !== 1) continue;
      for (const cap of basic?(index.get(h[0])||[]).filter(e=>e.fact.cells.includes(l[0])):comparisonCaps) {
        yield WORK;
        if (!cap.fact.cells.includes(h[0]) || Epop(mask(cap.fact.cells) | mask(low.fact.cells) | mask(high.fact.cells)) > MAX_GROUP) continue;
        if(basic&&(cap.fact.value!==2||cap.fact.cells.length!==3||!cap.fact.cells.includes(l[0])))continue;
        const build = builder(snap), from = build.materialize(cap), a = build.materialize(low), b = build.materialize(high);
        const weights = new Map(cap.fact.cells.map(c => [c, 1]));
        weights.delete(h[0]); weights.set(l[0], (weights.get(l[0]) || 0) + 1);
        let budget = cap.fact.value, value = 0;
        for (const w of [...weights.values()].sort((a, b) => a - b)) { if (budget < w) break; budget -= w; value++; }
        const fact = { cells: [...weights.keys()].sort((a, b) => a - b), side: 'max', value };
        if (!factOK(fact, snap.st.length) || build.known.has(mathematicalKey(fact))) continue;
        build.add(fact, { type: 'source-cover', from: [from], replacements: [{ index: 0, low: l[0], high: h[0],
          comparison: { lower: [a], upper: [b] } }] });
        yield candidate(build.steps, 'source-cover-comparison');
      }
    }
  }
  function Epop(value) { let n = 0; while (value) { value &= value - 1n; n++; } return n; }
  function filledCandidate(ctx, snap, result) {
    if (!result.steps.length || result.steps.some(s => s.kind !== 'bound')) return null;
    const last = result.steps.at(-1), fact = boundOf(last, snap.version);
    const temp = { ...snap, facts: [...snap.facts, ...result.steps.map(s =>
      ({ kind: 'bound', scope: snap.scope, id: s.id, content: boundOf(s, snap.version) }))] };
    const r = { type: snap.version === 1 && equal(fact) ? 'case-count-unit' : 'count-fill',
      from: refOf({ scope: snap.scope, id: last.id }, snap.version) };
    const out = assignments(ctx, temp, r);
    return out?.length ? candidate([...result.steps.slice(0,-1),{...last,conclusions:out}],result.variant+'-fill') : null;
  }
  // Try complete deductions from two disjoint caps before expanding all their
  // weaker intermediate bounds. Every scan still yields to the shared slice.
  function* directRemainders(ctx,snap){
    if(!ctx.triple)return;
    for(const clue of ctx.clues||[]){
      yield WORK;
      const source=clueInfo(ctx,snap.st,clue);if(!source||source.value<2)continue;
      const caps=[],whole=mask(source.cells);
      for(const cells of localBlocks(ctx,source.cells)){
        yield WORK;
        const origin={kind:'triple',cells},fact=read(origin,ctx,snap);
        if(fact&&fact.value<fact.cells.length&&subset(mask(fact.cells),whole))caps.push({origin,fact});
      }
      for(let i=0;i<caps.length;i++)for(let j=i+1;j<caps.length;j++){
        yield WORK;
        const a=caps[i],b=caps[j],A=mask(a.fact.cells),B=mask(b.fact.cells);if(A&B)continue;
        const cells=source.cells.filter(c=>!((A|B)&1n<<BigInt(c))),value=source.value-a.fact.value-b.fact.value;
        if(cells.length<2||value!==cells.length)continue;
        const side=snap.version===1?'min':'exact';
        const build=builder(snap),first=build.materialize({fact:{cells:source.cells,side,value:source.value},
          origin:{kind:'clue',cell:clue.cell,side}}),from=[first,build.materialize(a),build.materialize(b)];
        const bound={cells,side:'min',value};if(build.hasFact(bound))continue;
        build.add(bound,{type:'remainder',from});
        const last=build.steps.at(-1);last.conclusions=cells.map(cell=>({cell,val:1}));
        yield candidate(build.steps,'remainder-fill');
      }
    }
  }
  function* connSeparatorCandidates(ctx,snap,target){
    if(!(ctx.conn||ctx.snake)||snap.version!==2||!ordinary(ctx)||!Array.isArray(ctx.adj))return;
    // Share the existing four-neighbour geometry with the checker for [S].
    // The clue/source catalog continues to use the untouched eight-neighbour ctx.adj.
    const adj=ctx.snake?Outside.geometry(ctx.N).adj:ctx.adj;
    const sources=[],sourceSeen=new Set();
    function add(ref,cells,primitive=false){
      cells=[...new Set(cells)].sort((a,b)=>a-b);
      if(!cells.length)return;
      const key=JSON.stringify([ref,cells]);
      if(sourceSeen.has(key))return;sourceSeen.add(key);sources.push({ref,cells,primitive});
    }
    for(const f of snap.facts.filter(isCount)){
      const origin=f.step?.rule?.type||f.step?.op;
      const b=countContent(f);
      if(!lower(b)||b.value<1)continue;
      const p=State.projectKnown(b,snap);
      if(!p||p.conflict)continue;
      add(refOf(f,2),b.cells.filter(c=>snap.st[c]!==0),origin==='source'||origin==='count.source');
    }
    for(const clue of ctx.clues||[]){
      const ref={kind:'clue',cell:clue.cell},b=read(ref,ctx,snap);
      if(b&&lower(b)&&b.value>0)add(ref,b.cells,true);
    }
    for(let cell=0;cell<snap.st.length;cell++)if(snap.st[cell]===1)
      add({kind:'flag',cell},[cell]);
    // Known flags actually subtracted by this round's authorized clues. When
    // a cut side is represented by a flag, prefer one the clues already read.
    const clueFlags=new Set();
    for(const clue of ctx.clues||[])for(const cell of ctx.adj?.[clue.cell]||[])
      if(snap.st[cell]===1)clueFlags.add(cell);
    // Keep derived sources ahead of flags and primitive clue counts.
    const rank=s=>s.primitive?2:s.ref.kind==='flag'?1:0;
    sources.sort((a,b)=>rank(a)-rank(b)||a.cells.length-b.cells.length||
      JSON.stringify(a.ref).localeCompare(JSON.stringify(b.ref)));
    if(sources.length<2)return;
    const goal=Number.isInteger(target?.cell)&&target.cell>=0&&target.cell<snap.st.length&&
      snap.st[target.cell]===-1?target.cell:null;
    // Mine goals need a cut containing the target; safe goals need a cut
    // outside it, which an existing count remainder can leave empty.
    const safe=target?.value===0,seed=safe?null:goal;
    // A cut is most useful to the existing exclusive-intersection rule when
    // its target-free part can be paid for by one current upper count. This
    // only focuses discovery; the checker accepts every valid separator.
    const upperSupports=[],capSeen=new Set();
    function addSupport(cells,value){
      cells=[...new Set(cells)].sort((a,b)=>a-b);
      if(!cells.length||value>=cells.length||seed!==null&&cells.includes(seed))return;
      const key=cells.join(',');if(!capSeen.has(key)){capSeen.add(key);upperSupports.push(new Set(cells));}
    }
    for(const f of snap.facts.filter(isCount)){
      const b=countContent(f);if(!upper(b))continue;
      const p=State.projectKnown(b,snap);
      if(p&&!p.conflict)addSupport(p.cells,p.value);
    }
    for(const clue of ctx.clues||[]){
      const b=read({kind:'clue',cell:clue.cell},ctx,snap);
      if(b)addSupport(b.cells,b.value);
    }
    const focused=cut=>safe&&goal!==null?!cut.includes(goal)&&
      upperSupports.some(s=>s.has(goal)&&cut.every(c=>s.has(c))):seed===null||!cut.includes(seed)||cut.length===1||
      upperSupports.some(s=>cut.every(c=>c===seed||s.has(c)));
    // Remove the cut and read the known flags on each side of the resulting
    // non-safe graph. The checker only needs two positive sources separated by
    // the cut, so two flags on opposite sides are the shortest certificate.
    function sideFlags(cells,cut){
      const removed=new Set(cut),seen=new Set(),queue=[];
      for(const c of cells)if(!removed.has(c)&&snap.st[c]!==0&&!seen.has(c)){seen.add(c);queue.push(c);}
      for(let at=0;at<queue.length;at++){
        const c=queue[at];
        for(const n of adj[c]||[])if(!removed.has(n)&&snap.st[n]!==0&&!seen.has(n)){
          seen.add(n);queue.push(n);
        }
      }
      return queue.filter(c=>snap.st[c]===1);
    }
    function flagSource(side,flags){
      if(side.ref.kind==='flag'&&flags.includes(side.ref.cell))return side.ref;
      const preferred=flags.filter(c=>clueFlags.has(c)),pool=preferred.length?preferred:flags;
      return {kind:'flag',cell:pool[0]};
    }
    const nextId=Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id))+1;
    const known=builder(snap),emitted=new Set();
    let work=0;
    for(let i=0;i<sources.length;i++)for(let j=i+1;j<sources.length;j++){
      if(work>=CONN_SEPARATOR_WORK)return;
      let left=sources[i],right=sources[j];
      // Start next to the goal's source group, rather than cutting off a
      // distant flag first and spending the cut budget far from its clue.
      if(safe&&goal!==null&&!left.cells.includes(goal)&&right.cells.includes(goal))
        [left,right]=[right,left];
      const blocked=new Set(seed===null?[]:[seed]),pairEmitted=new Set();
      if(left.ref.kind==='flag'&&right.ref.kind==='flag')continue;
      if(!left.cells.some(c=>!blocked.has(c))||!right.cells.some(c=>!blocked.has(c)))continue;
      function shortest(){
        const goals=new Set(right.cells.filter(c=>!blocked.has(c)));
        if(!goals.size)return null;
        const queue=[],prev=new Map();
        for(const c of left.cells)if(!blocked.has(c)){prev.set(c,null);queue.push(c);}
        for(let at=0;at<queue.length;at++){
          const c=queue[at];
          if(goals.has(c)){
            const path=[];for(let x=c;x!==null;x=prev.get(x))path.push(x);
            return path.reverse();
          }
          for(const n of adj[c]||[]){
            if(blocked.has(n)||snap.st[n]===0||prev.has(n))continue;
            prev.set(n,c);queue.push(n);
          }
        }
        return null;
      }
      function isCut(cells){
        const old=[...blocked];blocked.clear();cells.forEach(c=>blocked.add(c));
        const cut=shortest()===null;
        blocked.clear();old.forEach(c=>blocked.add(c));return cut;
      }
      function* walk(){
        if(work>=CONN_SEPARATOR_WORK||emitted.size>=CONN_SEPARATOR_CANDIDATES)return;
        work++;yield WORK;
        const path=shortest();
        if(!path){
          let cut=[...blocked].sort((a,b)=>a-b);
          for(let at=cut.length-1;at>=0;at--){
            if(cut[at]===seed)continue;
            const trial=cut.filter((_,index)=>index!==at);
            if(isCut(trial))cut=trial;
          }
          if(!cut.length||seed!==null&&(!cut.includes(seed)||isCut(cut.filter(c=>c!==seed))))return;
          if(!left.cells.some(c=>!cut.includes(c))||!right.cells.some(c=>!cut.includes(c)))return;
          const key=cut.join(',');
          if(pairEmitted.has(key)||emitted.has(key)||!focused(cut))return;
          const fact={cells:cut,side:'min',value:1};
          if(known.hasFact(fact))return;
          pairEmitted.add(key);emitted.add(key);
          const leftFlags=sideFlags(left.cells,cut),rightFlags=sideFlags(right.cells,cut);
          const bothFlags=leftFlags.length>0&&rightFlags.length>0;
          const leftPremise=bothFlags?flagSource(left,leftFlags):left;
          const rightPremise=bothFlags?flagSource(right,rightFlags):right;
          function proposal(){
            const build=builder(snap),source=s=>s&&s.ref?
              (s.ref.kind==='clue'?build.materialize({fact:read(s.ref,ctx,snap),origin:s.ref}):s.ref):s;
            const premises=[source(leftPremise),source(rightPremise)];
            return {build,step:{kind:'operator',op:'count.conn-separator',premises,args:{},
              claims:[{id:nextId,prop:Composition.count(fact)}],children:[]}};
          }
          // Compose the existing remainder while this cut is in hand. The
          // cut contains a mine, so a containing group with at most one mine
          // leaves every other cell empty. Each step is still replayed alone.
          if(safe&&goal!==null)for(const e of projectedEntries(ctx,snap)){
            if(work++>=CONN_SEPARATOR_WORK)return;
            yield WORK;
            const b=e.f;
            if(!upper(b)||b.value!==1||!b.cells.includes(goal)||!cut.every(c=>b.cells.includes(c)))continue;
            const rest=b.cells.filter(c=>!cut.includes(c)),out={cells:rest,side:'max',value:0},p=proposal();
            if(p.build.hasFact(out))continue;
            const from=p.build.known.get(mathematicalKey(b))||p.build.materialize(
              mathematicalKey(e.raw)===mathematicalKey(b)?{fact:b,ref:e.ref}:
                {fact:b,parent:{fact:e.raw,ref:e.ref}});
            const prefix=p.build.steps.length;
            p.build.add(out,{type:'remainder',from:[from,{kind:'prop',scope:snap.scope,id:nextId}]});
            p.build.steps.at(-1).conclusions=rest.map(cell=>({cell,val:0}));
            yield candidate([...p.build.steps.slice(0,prefix),p.step,...p.build.steps.slice(prefix)],'conn-separator-remainder');
            // This continuation already settles the goal. Publishing the
            // same cut alone would reopen it through other fill operators.
            return;
          }
          const p=proposal();
          yield candidate([...p.build.steps,p.step],'conn-separator');
          return;
        }
        for(const v of path){
          if(blocked.has(v)||snap.st[v]!==-1)continue;
          const trial=[...blocked,v];
          if(!left.cells.some(c=>!trial.includes(c))||!right.cells.some(c=>!trial.includes(c)))continue;
          blocked.add(v);yield* walk();blocked.delete(v);
          if(work>=CONN_SEPARATOR_WORK)return;
        }
      }
      yield* walk();
    }
  }
  function* discover(ctx, snap, objective, onlyPartitions) {
    if (snap.version === 1 && !ordinary(ctx)) return;
    if (!onlyPartitions) {
      for (const clue of ctx.clues || []) {
        yield WORK;
        const r = { type: 'clue-unit', clue: { cell: clue.cell, value: clue.value } }, out = assignments(ctx, snap, r);
        if (out?.length) yield candidate([{ kind: 'derive', rule: r, conclusions: out }], 'clue-unit');
      }
      yield* directRemainders(ctx,snap);
      yield* localLayoutCandidates(ctx,snap);
      yield* implicationFacts(ctx,snap,objective);
      yield* implicationCoverCandidates(ctx,snap,objective?.target);
      const links = [], units = [], seen = new Set();
      if (ctx.triple) for (const cells of blocks(ctx)) {
        yield WORK;
        const r = { type: 'triple-unit', cells }, out = assignments(ctx, snap, r);
        if (!out?.length) continue;
        units.push(candidate([{ kind: 'derive', rule: r, conclusions: out }], 'triple-unit'));
        for (const x of out) if (!seen.has(x.cell)) { seen.add(x.cell); links.push({ cell: x.cell, cells }); }
      }
      if (links.length > 1) yield candidate([{ kind: 'derive', rule: { type: 'triple-batch', links },
        conclusions: links.map(x => ({ cell: x.cell, val: 0 })).sort((a, b) => a.cell - b.cell) }], 'triple-batch');
      for (const unit of units) { yield WORK; yield unit; }
      for (const f of snap.facts.filter(isCount)) {
        yield WORK;
        const r = { type: snap.version === 1 && equal(countContent(f)) ? 'case-count-unit' : 'count-fill',
          from: refOf(f, snap.version) }, out = assignments(ctx, snap, r);
        if (out?.length) yield candidate([{ kind: 'derive', rule: r, conclusions: out }], 'count-fill');
      }
    }
    const entries = yield* catalog(ctx, snap);
    if (onlyPartitions) { yield* partitions(ctx, snap, entries); return; }
    function* sources() { for (const entry of entries) {
      yield WORK;
      if (entry.ref || entry.origin?.kind === 'triple') continue;
      const build = builder(snap), from = build.materialize(entry);
      if (build.steps.length) yield candidate(build.steps, entry.parent ? 'reduce-known' : 'source');
      const temp = { ...snap, facts: [...snap.facts, ...build.steps.map(s =>
        ({ kind: 'bound', scope: snap.scope, id: s.id, content: boundOf(s, snap.version) }))] };
      const r = { type: snap.version === 1 && equal(entry.fact) ? 'case-count-unit' : 'count-fill', from }, out = assignments(ctx, temp, r);
      if (out?.length) yield candidate([...build.steps, { kind: 'derive', rule: r, conclusions: out }], 'count-fill');
    } }
    const providers = [capacityPacks(ctx,snap,entries),partitions(ctx, snap, entries),
      combinationCandidates(ctx,snap,objective?.target,entries),sources(), arithmetic(ctx, snap, entries,objective?.target),
      connSeparatorCandidates(ctx,snap,objective?.target)];
    while (providers.length) {
      const provider = providers.shift();
      let done = false;
      for (let work = 0; work < 32; work++) {
        const result = provider.next();
        if (result.done) { done = true; yield WORK; break; }
        yield result.value;
        if (result.value === WORK) continue;
        yield WORK;
        const fill = filledCandidate(ctx, snap, result.value); if (fill) yield fill;
        break;
      }
      if (!done) providers.push(provider);
    }
  }
  // Goal recipes only propose existing certificate steps. Register each new
  // [O] recipe once. Prefer a pure cut to a path that adds a numerical quota.
  // mineEdgeCandidates and outsideCandidates have separate intermediate modes.
  const outsideGoalRecipes={
    early:[['outside-neighbor-cover',neighborCoverCandidates]],
    afterEdges:[['outside-path-quota',pathQuotaCandidates]],
    late:[['outside-quota-exit',quotaExitCandidates],['same-state-fill',sameStateCandidates],['outside-corner-majority',cornerMajorityCandidates],['outside-split-face',splitFaceCandidates],['outside-placement',(c,s,t)=>splitFaceCandidates(c,s,t,true)],['outside-corner-cover',cornerCoverCandidates],['outside-detour',detourCandidates],['outside-residual-exits',residualExitCandidates],['side-coverage',sideCoverageCandidates],['mixed-corner-cover',mixedCornerCover]],
  };
  // Exercise a registered recipe in isolation, irrespective of which other
  // proof the UI would rank first. Same generator and checker as production.
  function proveGoalRecipe(name,ctx,st,target){
    const recipe=Object.values(outsideGoalRecipes).flat().find(([id])=>id===name);
    if(!recipe)throw new Error('未知目标范式：'+name);
    if(!ctx.outside)return null;
    const initial=State.createState(ctx,st);
    return checkedRecipeGoal(ctx,initial,target,recipe[1](ctx,State.snapshot(initial),target));
  }
  // Discovery for the existing total-triple-capacity certificate.  Pack
  // disjoint authorized triple/capacity upper bounds over every unknown cell
  // except the target; when the total still needs exactly one more mine than
  // that upper bound, the target is a mine.  This only composes the existing
  // triple, capacity and source/sum atoms; the public checker remains the
  // authority and the bounded packing work is independent of board shape.
  const TOTAL_CAPACITY_PACK_WORK = 20000;
  function proveTotalTripleCapacity(ctx, st, target) {
    if (!ctx || ctx.triple !== true || ctx.multi || ctx.liar || ctx.wall ||
        ctx.cancellation || ctx.cross || ctx.p || ctx.e ||
        !Number.isInteger(ctx.N) || ctx.N < 1 || !Number.isInteger(ctx.total) ||
        !target || target.value !== 1 || !st || st.length !== ctx.N * ctx.N ||
        !Number.isInteger(target.cell) || target.cell < 0 || target.cell >= st.length ||
        st[target.cell] !== -1) return null;
    const targetCell = target.cell, others = [];
    let known = 0;
    for (let cell = 0; cell < st.length; cell++) {
      if (st[cell] === 1) known++;
      else if (st[cell] === -1 && cell !== targetCell) others.push(cell);
    }
    const remaining = ctx.total - known;
    if (!others.length || remaining <= 0 || remaining > others.length + 1) return null;
    const inOthers = new Set(others), capByCells = new Map();
    for (const block of blocks(ctx)) {
      const ref = { kind: 'triple', cells: block.slice() };
      const bound = Count.read(ref, ctx, st, new Map());
      if (!bound || !bound.cells.length || bound.value >= bound.cells.length ||
          !bound.cells.every(cell => inOthers.has(cell))) continue;
      const cells = bound.cells.slice().sort((a, b) => a - b), key = cells.join(',');
      const previous = capByCells.get(key), blockKey = block.join(',');
      if (!previous || bound.value < previous.value ||
          bound.value === previous.value && blockKey < previous.blockKey)
        capByCells.set(key, { cells, value: bound.value, block: block.slice(), blockKey });
    }
    const caps = [...capByCells.values()].sort((a, b) =>
      a.cells[0] - b.cells[0] || a.cells.length - b.cells.length ||
      a.cells.join(',').localeCompare(b.cells.join(',')));
    const bitOf = cell => 1n << BigInt(cell);
    for (const cap of caps) cap.mask = cap.cells.reduce((mask, cell) => mask | bitOf(cell), 0n);
    const fullMask = others.reduce((mask, cell) => mask | bitOf(cell), 0n);
    const bitToCell = new Map(others.map(cell => [bitOf(cell), cell]));
    const capsByCell = new Map();
    for (const cap of caps) for (const cell of cap.cells) {
      if (!capsByCell.has(cell)) capsByCell.set(cell, []);
      capsByCell.get(cell).push(cap);
    }
    const memo = new Map();
    let work = TOTAL_CAPACITY_PACK_WORK, aborted = false;
    const better = (a, b) => {
      if (!b) return true;
      if (a.value !== b.value) return a.value < b.value;
      const pa = a.caps.length + (a.uncovered.length ? 1 : 0);
      const pb = b.caps.length + (b.uncovered.length ? 1 : 0);
      if (pa !== pb) return pa < pb;
      const ka = a.caps.map(cap => cap.cells.join(',')).join('|');
      const kb = b.caps.map(cap => cap.cells.join(',')).join('|');
      return ka !== kb ? ka < kb : a.uncovered.join(',') < b.uncovered.join(',');
    };
    function solve(mask) {
      if (!mask) return { value: 0, caps: [], uncovered: [] };
      const key = mask.toString();
      if (memo.has(key)) return memo.get(key);
      if (--work < 0) { aborted = true; return null; }
      const bit = mask & -mask, cell = bitToCell.get(bit);
      let best = null;
      const rest = solve(mask ^ bit);
      if (aborted) return null;
      if (rest) best = { value: 1 + rest.value, caps: rest.caps,
        uncovered: [cell, ...rest.uncovered] };
      for (const cap of capsByCell.get(cell) || []) {
        if ((cap.mask & mask) !== cap.mask) continue;
        const tail = solve(mask ^ cap.mask);
        if (aborted) return null;
        if (!tail) continue;
        const option = { value: cap.value + tail.value, caps: [cap, ...tail.caps],
          uncovered: tail.uncovered };
        if (better(option, best)) best = option;
      }
      memo.set(key, best);
      return best;
    }
    const packed = solve(fullMask);
    if (!packed || aborted || remaining - packed.value !== 1) return null;
    const steps = [], prior = new Map(), refs = [];
    const selected = packed.caps.slice().sort((a, b) =>
      a.cells[0] - b.cells[0] || a.cells.length - b.cells.length ||
      a.cells.join(',').localeCompare(b.cells.join(',')));
    for (const cap of selected) {
      const step = {
        kind: 'bound', id: steps.length + 1,
        bound: { cells: cap.cells.slice(), side: 'max', value: cap.value },
        rule: { type: 'source', from: [{ kind: 'triple', cells: cap.block.slice() }] },
      };
      if (!Count.verify(step, ctx, st, prior)) return null;
      prior.set(step.id, step.bound);
      steps.push(step);
      refs.push({ kind: 'bound', id: step.id });
    }
    const uncovered = packed.uncovered.slice().sort((a, b) => a - b);
    if (uncovered.length) {
      if (!uncovered.every(cell => st[cell] === -1)) return null;
      refs.push({ kind: 'capacity', cells: uncovered });
    }
    if (!refs.length) return null;
    let from = refs.length === 1 && refs[0].kind === 'capacity'
      ? { kind: 'capacity', cells: refs[0].cells.slice() } : refs[0];
    if (refs.length > 1) {
      const sumStep = {
        kind: 'bound', id: steps.length + 1,
        bound: { cells: others.slice(), side: 'max', value: packed.value },
        rule: { type: 'sum', from: refs.map(ref => ref.kind === 'bound'
          ? { kind: 'bound', id: ref.id } : { kind: 'capacity', cells: ref.cells.slice() }) },
      };
      if (!Count.verify(sumStep, ctx, st, prior)) return null;
      prior.set(sumStep.id, sumStep.bound);
      steps.push(sumStep);
      from = { kind: 'bound', id: sumStep.id };
    }
    const rule = { type: 'total-triple-capacity', caps: steps, from,
      target: { cell: targetCell, value: 1 } };
    if (!Count.inspectTotalCapacity(rule, ctx, st)) return null;
    return { direct: true, assume: null, steps: [{
      kind: 'derive', rule, conclusions: [{ cell: targetCell, val: 1 }],
    }] };
  }
  let nextRecord = 0;
  function generation(ctx, state, objective, session = {}, onlyPartitions = false,registry=Composition.registry) {
    const snap = State.snapshot(state), c = State.context(state);
    const domain = { type: 'atomic', maxGroup: MAX_GROUP, intersectionGroups: 'variable',
      budgets: { lowerIntersections: LOWER_INTERSECTION_WORK, connSeparators: CONN_SEPARATOR_WORK,
        capacityRemainders: CAPACITY_REMAINDER_WORK },
      version: snap?.version, variants: onlyPartitions ? ['partition-tight'] : [...bounds, ...derivations,'bool.count-combination','bool.unique-intersection',
        'bool.implication-cap','bool.anchored-cover',...(c?.outside?['bool.outside-neighbor-cover','bool.outside-mine-edge-cut','bool.outside-mine-gate','implication.outside-mine-gate','implication.outside-safe-gate','bool.outside-corner-cover','bool.outside-path-quota','bool.outside-detour','bool.outside-exit-quota','bool.outside-corner-quota','bool.outside-corner','implication.outside-corner','implication.outside-split-face','count.outside-split-face','count.outside-safe-cut','count.outside-mine-cut']:[])],
      ...(!onlyPartitions&&c?.outside?{outsideCuts:{adjacency:4,maxGroup:c.N*c.N}}:{}),
      ...(!onlyPartitions?{clueCombinations:{maxClues:8,maxSets:256,work:30000}}:{}),legacy: false };
    const record = typeof session.register === 'function' ? session.register(domain)
      : { id: ++nextRecord, domain, exhausted: false, stopReason: 'running' };
    if (typeof session.register !== 'function') {
      if (!Array.isArray(session.records)) session.records = [];
      session.records.push(record);
    }
    function* proposals(){
      const open=([,recipe])=>recipe(c,snap,objective?.target);
      const iterators=[...(!onlyPartitions&&c?.liar?[liarCompositionCandidates(ctx,state,objective,registry),
        upperCompositions(c,snap,registry)]:[]),...(!onlyPartitions&&c?.quad?
        [QuadGroupCover.propose(c,snap,objective?.target)]:[]),...(!onlyPartitions&&c?.cancellation?
        [CancellationZeroFill.propose(c,snap,objective?.target)]:[]),...(!onlyPartitions&&c?.cross&&XOverlapTightSource?
        [XOverlapTightSource.propose(c,snap,objective)]:[]),discover(c,snap,objective,onlyPartitions),...(!onlyPartitions&&c.outside?[
        ...outsideGoalRecipes.early.map(open),mineEdgeCandidates(c,snap,objective?.target,true),...outsideGoalRecipes.afterEdges.map(open),...outsideGoalRecipes.late.map(open)
      ]:[]),...(!onlyPartitions&&!c.outside&&ordinary(c)?[sameStateCandidates(c,snap,objective?.target)]:[]),
        ...(!onlyPartitions&&c.balance&&BalanceEqualLineFloorRecipes?[BalanceEqualLineFloorRecipes.generate(ctx,snap,objective,{state,registry,inspect:registry===Composition.registry?inspectOperator:createInspector(registry)})]:[]),
        ...(!onlyPartitions&&c.domino&&DominoPartnerExclusionRecipes?[DominoPartnerExclusionRecipes.generate(ctx,snap,objective,{state,registry,inspect:registry===Composition.registry?inspectOperator:createInspector(registry)})]:[]),
        ...(!onlyPartitions&&c.snake&&ConnectedRegionBounds?[ConnectedRegionBounds.generate(ctx,snap,objective,{state,registry,inspect:registry===Composition.registry?inspectOperator:createInspector(registry)})]:[]),
        ...(!onlyPartitions&&(c.domino||c.snake)?[dominoCapacityCandidates(c,snap,objective?.target)]:[]),
        ...(!onlyPartitions?[uniqueCandidates(c,snap)]:[]),...(!onlyPartitions&&ordinary(c)&&c.clues.length>=3?
        [clueCombinations(c,snap,objective?.target)]:[]),...(!onlyPartitions&&(c.outside||snap.facts.some(f=>f.content?.theory==='implication'))?[outsideCandidates(c,snap,true)]:[]),...Object.entries(registry.operators).filter(([,op])=>op.generate&&!onlyPartitions&&(!op.liarOnly||c?.liar))
        .map(([name,op])=>op.generate(c,snap,objective))];let cursor=0;
      while(iterators.length){const i=cursor++%iterators.length,r=iterators[i].next();
        if(r.done){iterators.splice(i,1);yield WORK;}else yield r.value===WORK||r.value?.steps?r.value:{steps:[r.value],provider:'composition'};}
    }
    const iterator = snap && State.matchesContext(ctx, state) ? proposals() : [][Symbol.iterator]();
    let closed = false, pending = null, candidates = 0;
    function close(reason = 'consumer-close') {
      if (closed) return;
      closed = true; record.exhausted = false; record.stopReason = reason;
      if (typeof iterator.return === 'function') iterator.return();
    }
    function take(slice, work, checks) {
      if (slice.workLeft < work || slice.checksLeft < checks) return false;
      if (typeof session.take === 'function') {
        if (!session.take(work, checks)) return false;
        slice.workLeft -= work; slice.checksLeft -= checks; return true;
      }
      if (session.cancelled || session.deadline !== undefined && Date.now() >= session.deadline ||
          session.workLeft !== undefined && session.workLeft < work || session.checksLeft !== undefined && session.checksLeft < checks) return false;
      slice.workLeft -= work; slice.checksLeft -= checks;
      if (session.workLeft !== undefined) session.workLeft -= work;
      if (session.checksLeft !== undefined) session.checksLeft -= checks;
      return true;
    }
    return { recordId: record.id, close, domain,
      advance(slice) {
        if (closed) return { status: 'done' };
        if (!slice || typeof slice === 'number') slice = { workLeft: typeof slice === 'number' ? slice : 256, checksLeft: 16 };
        if (slice.workLeft === undefined) slice.workLeft = slice.work ?? 256;
        if (slice.checksLeft === undefined) slice.checksLeft = slice.checks ?? 16;
        if (session.cancelled || session.deadline !== undefined && Date.now() >= session.deadline ||
            session.workLeft === 0 || session.checksLeft === 0) {
          close(session.cancelled ? 'cancelled' : session.deadline !== undefined && Date.now() >= session.deadline ? 'deadline' : 'total-budget');
          return { status: 'done' };
        }
        try {
          while (pending || take(slice, 1, 0)) {
            const result = pending || iterator.next(); pending = null;
            if (result.done) { closed = true; record.exhausted = true; record.stopReason = 'done'; return { status: 'done' }; }
            if (result.value === WORK) continue;
            if (!take(slice, 1, 0)) { pending = result; break; }
            if (session.maxCandidates !== undefined && candidates >= session.maxCandidates) {
              close('candidate-limit'); return { status: 'done' };
            }
            candidates++; record.candidates = candidates; record.stopReason = 'running';
            return { status: 'candidate', candidate: result.value };
          }
          record.stopReason = 'paused'; return { status: 'paused' };
        } catch (e) { close('error'); record.error = String(e.message || e); return { status: 'done' }; }
      } };
  }
  function* uniqueCandidates(ctx,snap){
    if(snap.version!==2)return;
    const refs=[...(Number.isInteger(ctx.total)?[{kind:'total'}]:[]),...(ctx.clues||[]).map(q=>({kind:'clue',cell:q.cell})),...snap.facts.filter(isCount).map(f=>refOf(f,2))];
    const entries=refs.flatMap(ref=>{const f=read(ref,ctx,snap),p=f&&State.projectKnown(f,snap);return p&&!p.conflict&&p.cells.length?[{ref,f:p}]:[];});
    const id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    for(const base of entries)for(const val of [0,1]){
      if(base.f.side!=='exact'||base.f.value!==(val?1:base.f.cells.length-1))continue;
      let common=base.f.cells,parts=[];
      for(const e of entries){
        yield WORK;
        if(e===base||!Composition.uniqueIntersection([base.f,e.f],val))continue;
        const cut=common.filter(c=>e.f.cells.includes(c));if(cut.length===common.length)continue;
        common=cut;parts.push(e);if(common.length<=1)break;
      }
      if(!common.length||!parts.length)continue;
      const result=Composition.uniqueIntersection([base.f,...parts.map(e=>e.f)],val);
      yield candidate([{kind:'operator',op:'bool.unique-intersection',args:{val},premises:[base,...parts].map(e=>e.ref),
        claims:result.items.map((a,i)=>({id:id+i,prop:Composition.bool(a.cell,a.val)})),children:[]}],'unique-intersection');
    }
  }
  // Per-clue local V/X source: one exact ordinary mine count over the clue's
  // currently unknown cells. The authorized clue metadata is compared in
  // full (rule/source/evidence identity); geometry and current flags are
  // recomputed from ctx.localClues and the replay state, never from a global
  // [X]/[M]/[L] switch and never from ordinary ctx.clues.
  const localClueSourceOperator = Object.freeze({
    check(ctx, snap, { step, claims, premises }) {
      if (!Local || snap?.version !== 2 || !Array.isArray(ctx?.localClues) || !ctx.localClues.length) return false;
      if (!Array.isArray(premises) || premises.length) return false;
      const args = step?.args;
      if (!args || Object.keys(args).length !== 1 || !Object.prototype.hasOwnProperty.call(args, 'clue')) return false;
      const clue = Local.authorizedLocalClue(ctx.localClues, args.clue);
      if (!clue) return false;
      const derived = Local.deriveSourceFact(ctx.N, snap.st, clue);
      if (!derived) return false;
      if (!Array.isArray(claims) || claims.length !== 1) return false;
      const prop = claims[0]?.prop;
      if (!prop || prop.theory !== 'count' || !prop.body) return false;
      const body = prop.body;
      if (body.side !== 'exact' || body.value !== derived.value ||
          !Array.isArray(body.cells) || body.cells.length !== derived.cells.length ||
          body.cells.some((cell, i) => cell !== derived.cells[i])) return false;
      return { reads: derived.region.map(cell => ({ cell, val: snap.st[cell] })) };
    },
    *generate(ctx, snap) {
      if (!Local || snap?.version !== 2 || !Array.isArray(ctx?.localClues) || !ctx.localClues.length) return;
      const maxId = Math.max(0, ...snap.facts
        .filter(f => f.kind === 'prop' && f.scope === snap.scope)
        .map(f => f.id));
      const existing = new Set(snap.facts
        .filter(f => f.kind === 'prop' && f.scope === snap.scope)
        .map(f => Local.stableKey(f.content)));
      for (const clue of ctx.localClues) {
        const derived = Local.deriveSourceFact(ctx.N, snap.st, clue);
        if (!derived) continue;
        const prop = Composition.count({
          cells: derived.cells.slice(),
          side: 'exact',
          value: derived.value,
        });
        if (existing.has(Local.stableKey(prop))) continue;
        yield {
          steps: [{
            kind: 'operator', op: LOCAL_OPERATOR, premises: [],
            args: { clue: JSON.parse(JSON.stringify(clue)) },
            claims: [{ id: maxId + 1, prop }],
            children: [],
          }],
          provider: LOCAL_OPERATOR,
        };
      }
    },
  });
  function proveUniqueIntersection(ctx,st,target){
    if(ctx.target&&ctx.target.cell!==target.cell)return null;
    for(const p of uniqueCandidates(ctx,{version:2,st:Array.from(st),scope:'root',facts:[]}))if(p!==WORK&&
      Composition.claimAssignments(p.steps[0].claims).some(a=>a.cell===target.cell&&a.val===target.value))
      return {scope:'root',imports:[],assumptions:[],direct:true,steps:p.steps,finish:{type:'goal'}};
    return null;
  }
  function* clueCombinations(ctx,snap,target){
    if(snap.version!==2)return;
    if(!Number.isInteger(target?.cell))target=null;
    const id=Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id))+1;
    for(const step of Linear.clueCombinationCandidates(ctx,snap.st,target)){
      if(!step){yield WORK;continue;}
      yield candidate([{kind:'operator',op:'bool.count-combination',
        premises:step.rule.from.map(r=>({kind:'clue',cell:r.cell})),args:{signs:step.rule.from.map(r=>r.side==='min'?1:-1)},
        claims:step.conclusions.map((a,i)=>({id:id+i,prop:Composition.bool(a.cell,a.val)})),children:[]}],'bool.count-combination');
    }
  }
  // Self-contained direct proof planning for local signed count combinations.
  // It uses the existing comparison generator for intermediate caps, then
  // chains combination claims until the requested target is concluded.
  function* combinationCandidates(ctx,snap,target,entriesArg){
    if(snap.version!==2||!ordinary(ctx)||!ctx.triple||ctx.outside||ctx.quad||ctx.conn||ctx.domino||ctx.cross||ctx.cancellation||
      (snap.assumptions||[]).length||!target||!Number.isInteger(target.cell)||snap.st[target.cell]!==-1)return;
    const ti=target.cell,tv=target.value===1?1:0;
    const entries=entriesArg||(yield* catalog(ctx,snap));
    const usable=entries.filter(e=>e.fact.cells.length<=MAX_GROUP&&e.fact.cells.every(c=>snap.st[c]===-1));
    const baseBound=Math.max(0,...snap.facts.filter(f=>f.kind==='bound'&&f.scope===snap.scope).map(f=>f.id))+1;
    const maxProp=Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    const virtual=[];
    for(const out of comparisonBounds(ctx,snap,usable)){
      if(out===WORK||!out?.steps?.length)continue;
      const last=out.steps.at(-1),b=last?.bound;
      if(last?.kind!=='bound'||!b||!b.cells.length)continue;
      if(snap.facts.some(f=>f.kind==='bound'&&f.scope===snap.scope&&mathematicalKey(countContent(f))===mathematicalKey(b)))continue;
      if(virtual.some(v=>mathematicalKey(v.body)===mathematicalKey(b)))continue;
      virtual.push({body:b,steps:out.steps,tempId:baseBound+virtual.length});
      if(virtual.length>=12)break;
    }
    const cloneFact=f=>JSON.parse(JSON.stringify(f));
    const tempSnap={...snap,st:snap.st.slice(),facts:snap.facts.map(cloneFact)};
    for(const v of virtual)tempSnap.facts.push({kind:'bound',scope:snap.scope,id:v.tempId,content:v.body,bound:v.body,virtual:true});
    const universesOf=s=>{
      const map=new Map();
      const add=cells=>{
        const u=[...new Set(cells)].sort((a,b)=>a-b);
        if(!u.length||u.length>MAX_GROUP||u.some(c=>s.st[c]!==-1))return;
        map.set(u.join(','),u);
      };
      for(const q of ctx.clues||[]){
        const f=read({kind:'clue',cell:q.cell},ctx,s);if(!f||!f.cells.length)continue;
        add(f.cells);if(!f.cells.includes(ti))add([...f.cells,ti]);
      }
      for(const f of s.facts.filter(isCount)){
        if(f.virtual)continue;
        const p=State.projectKnown(countContent(f),s);if(!p||p.conflict||!p.cells.length)continue;
        add(p.cells);if(!p.cells.includes(ti))add([...p.cells,ti]);
      }
      return [...map.values()];
    };
    const poolsFor=s=>{
      const out=[];
      for(const u of universesOf(s)){
        const pool=[],seen=new Set();
        const add=(ref,raw)=>{
          if(!raw||!raw.cells.length)return;
          const cells=raw.cells.filter(c=>s.st[c]===-1);
          const value=raw.value-raw.cells.filter(c=>s.st[c]===1).length;
          if(!cells.length||value<0||value>cells.length||cells.some(c=>!u.includes(c)))return;
          const key=JSON.stringify([cells,raw.side,value]);if(seen.has(key))return;seen.add(key);
          pool.push({ref,fact:raw,eff:{cells,value}});
        };
        for(const q of ctx.clues||[]){
          const ref={kind:'clue',cell:q.cell},f=read(ref,ctx,s);if(f)add(ref,f);
        }
        for(const block of localBlocks(ctx,u)){
          const ref={kind:'triple',cells:block.slice()},f=read(ref,ctx,s);
          if(!f)continue;
          const useRef=f.side==='max'&&f.value===f.cells.length?{kind:'capacity',cells:f.cells.slice()}:ref;
          add(useRef,f);
        }
        for(const f of s.facts.filter(isCount)){
          const ref=refOf(f,2),raw=read(ref,ctx,s);if(raw)add(ref,raw);
        }
        if(pool.length<3||pool.length>30)continue;
        const choices=pool.map(p=>{
          const side=p.fact.side,list=[];
          if(side!=='min')list.push(-1,-2,-3);
          if(side!=='max')list.push(1,2,3);
          return list;
        });
        out.push({u,pool,choices});
      }
      return out;
    };
    const keyOf=st=>st.entries.map(e=>e.i+':'+e.k).sort().join(',');
    const solveFor=(s,spec,pools=poolsFor(s),nodeLimit=16000)=>{
      let best=null;
      for(const {pool,choices} of pools){
        const make=(entries,terms,min)=>{
          for(const [c,k] of terms)if(!k)terms.delete(c);
          return {entries,terms,min,used:new Set(entries.map(e=>e.i))};
        };
        const extend=(st,j,k)=>{
          const ef=pool[j].eff,terms=new Map(st.terms);
          for(const c of ef.cells)terms.set(c,(terms.get(c)||0)+k);
          return make([...st.entries,{i:j,k}],terms,st.min+k*ef.value);
        };
        const check=st=>{
          const info=Composition.combineCounts(st.entries.map(e=>pool[e.i].fact),st.entries.map(e=>e.k),s);
          if(!info)return null;
          const item=info.items.find(a=>s.st[a.cell]===-1&&(spec.any||(a.cell===spec.cell&&a.val===spec.value)));
          return item?{info,item}:null;
        };
        const visited=new Set();
        let nodes=0,solutions=[],perfect=false;
        const NODE_LIMIT=nodeLimit;
        const residual=st=>{
          const target=spec.any?st.item?.cell:spec.cell;
          let n=0;for(const [c,v] of st.terms)if(c!==target&&v)n+=Math.abs(v);
          return n;
        };
        const dfs=st=>{
          if(perfect||solutions.length>=12||nodes++>NODE_LIMIT)return;
          const ok=st.entries.length>1&&check(st);
          if(ok){
            let rem=0;for(const [c,v] of st.terms)if(c!==ok.item.cell&&v)rem+=Math.abs(v);
            if(!spec.perfect||rem===0){
              solutions.push({...st,info:ok.info,item:ok.item});
              if(rem===0){perfect=true;return;}
              if(solutions.length>=12)return;
            }
          }
          if(st.entries.length>=6)return;
          let bestOpts=null;
          for(const [c,k] of st.terms){
            if(!k||(!spec.any&&c===spec.cell))continue;
            const opts=[];
            for(let j=0;j<pool.length;j++){
              if(st.used.has(j)||!pool[j].eff.cells.includes(c))continue;
              for(const sg of choices[j]){
                if(sg*k>=0)continue;
                const nk=k+sg;
                if(Math.abs(nk)>Math.abs(k)+1)continue;
                opts.push({j,sg,sc:Math.abs(nk)*10+Math.abs(sg)});
              }
            }
            if(bestOpts===null||opts.length<bestOpts.length)bestOpts=opts;
            if(bestOpts&&bestOpts.length<=1)break;
          }
          if(!bestOpts||!bestOpts.length)return;
          bestOpts.sort((a,b)=>a.sc-b.sc);
          for(const {j,sg} of bestOpts){
            const ns=extend(st,j,sg);
            let ok2=true;for(const [,v] of ns.terms)if(Math.abs(v)>4){ok2=false;break;}
            if(!ok2)continue;
            const key=keyOf(ns);if(visited.has(key))continue;visited.add(key);
            dfs(ns);
            if(perfect||solutions.length>=12||nodes>NODE_LIMIT)return;
          }
        };
        const seeds=[];
        for(let i=0;i<pool.length;i++)if(pool[i].eff.cells.includes(spec.any?ti:spec.cell)||spec.any)seeds.push(i);
        for(const i of seeds){
          for(const sg of choices[i]){
            const st=extend(make([],[],0),i,sg),key=keyOf(st);
            if(visited.has(key))continue;visited.add(key);dfs(st);
            if(perfect||solutions.length>=12||nodes>NODE_LIMIT)break;
          }
          if(perfect||solutions.length>=12||nodes>NODE_LIMIT)break;
        }
        if(solutions.length){
          solutions.sort((a,b)=>residual(a)-residual(b)||a.entries.length-b.entries.length);
          const sol=solutions[0];
          const cand={pool,entries:sol.entries,item:sol.item};
          const cr=residual(sol);
          if(!best||cand.entries.length<best.entries.length||
            (cand.entries.length===best.entries.length&&cr<best.residual))best={...cand,residual:cr};
        }
      }
      return best;
    };
    const usedVirtual=new Set(),comboSteps=[];
    let nextProp=maxProp+1,solved=false;
    for(let iter=0;iter<5&&!solved;iter++){
      const pools=poolsFor(tempSnap);
      let found=solveFor(tempSnap,{cell:ti,value:tv},pools);
      if(!found){
        const cells=[];
        for(const u of universesOf(tempSnap))for(const c of u)
          if(tempSnap.st[c]===-1&&!cells.includes(c))cells.push(c);
        const near=new Set(ctx.adj?.[ti]||[]);
        cells.sort((a,b)=>Number(near.has(b))-Number(near.has(a))||a-b);
        let best=null,probes=0;
        for(const c of cells){
          if(c===ti)continue;
          for(const val of [1,0]){
            if(probes>=20)break;
            probes++;
            const f=solveFor(tempSnap,{cell:c,value:val},pools,2000);
            if(f&&(!best||f.residual<best.residual||(f.residual===best.residual&&f.entries.length<best.entries.length)))best=f;
          }
          if(probes>=20||(best&&best.residual===0))break;
        }
        found=best;
      }
      if(!found)break;
      const item=found.item;
      if(item.cell===ti&&item.val!==tv)break;
      const refs=found.entries.map(e=>found.pool[e.i].ref);
      for(const ref of refs)if(ref.kind==='bound'&&ref.id>=baseBound)usedVirtual.add(ref.id-baseBound);
      comboSteps.push({premises:refs,signs:found.entries.map(e=>e.k),cell:item.cell,val:item.val,id:nextProp});
      tempSnap.facts.push({kind:'prop',scope:snap.scope,id:nextProp,content:{theory:'bool',body:{cell:item.cell,val:item.val}}});
      tempSnap.st[item.cell]=item.val;
      nextProp++;
      if(item.cell===ti&&item.val===tv)solved=true;
    }
    if(!solved)return;
    const usedIdx=[...usedVirtual].filter(i=>i>=0&&i<virtual.length).sort((a,b)=>a-b);
    let nextId=baseBound;
    const remap=new Map(),prefix=[],factIds=new Map();
    for(const f of snap.facts.filter(isCount))if(f.kind==='bound'&&f.scope===snap.scope)
      factIds.set(mathematicalKey(countContent(f)),{kind:'bound',scope:snap.scope,id:f.id});
    const mapRef=ref=>{
      if(ref?.kind==='bound'&&Number.isInteger(ref.id)&&ref.id>=baseBound){
        const idx=ref.id-baseBound;
        if(remap.has(idx))return {...remap.get(idx)};
      }
      return ref;
    };
    for(const idx of usedIdx){
      const orig=virtual[idx].steps;
      const lastOrig=orig.filter(s=>s.kind==='bound').at(-1);
      const candidateSteps=JSON.parse(JSON.stringify(orig));
      const local=new Map();
      const rewrite=ref=>{
        if(ref?.kind==='bound'&&local.has(ref.id))return {...local.get(ref.id)};
        return ref;
      };
      for(const step of candidateSteps){
        if(step.kind!=='bound')continue;
        const oldId=step.id;
        // Elementary clue/triple/capacity restatements are inlined into their
        // consumers instead of becoming standalone cards.
        if(step.rule?.type==='source'&&step.rule.from?.length===1&&
          ['clue','triple','capacity','total'].includes(step.rule.from[0].kind)){
          local.set(oldId,step.rule.from[0]);continue;
        }
        const key=mathematicalKey(step.bound);
        if(factIds.has(key)){local.set(oldId,factIds.get(key));continue;}
        const newRef={kind:'bound',scope:snap.scope,id:nextId++};
        if(step.rule?.from)step.rule.from=step.rule.from.map(rewrite);
        if(step.rule?.replacements)for(const rep of step.rule.replacements){
          if(!rep.comparison)continue;
          for(const k of ['lower','upper']){
            const vals=[].concat(rep.comparison[k]||[]);
            rep.comparison[k]=vals.map(rewrite);
          }
        }
        step.id=newRef.id;local.set(oldId,newRef);factIds.set(key,newRef);prefix.push(step);
      }
      if(lastOrig&&local.has(lastOrig.id))remap.set(idx,local.get(lastOrig.id));
    }
    const steps=[...prefix];
    for(const combo of comboSteps){
      steps.push({kind:'operator',op:'bool.count-combination',
        premises:combo.premises.map(mapRef),args:{signs:combo.signs},
        claims:[{id:combo.id,prop:Composition.bool(combo.cell,combo.val)}],children:[]});
    }
    yield candidate(steps,'bool.count-combination');
  }
  function oneMineProof(ctx,st,target){
    if(!ctx.outside||!ordinary(ctx)||ctx.target&&ctx.target.cell!==target.cell)return null;
    for(const clue of ctx.clues){
      const f=clueInfo(ctx,st,clue),r=Composition.oneMineLayouts(ctx,st,f);
      if(r?.items.some(a=>a.cell===target.cell&&a.val===target.value))return {scope:'root',direct:true,assumptions:[],imports:[],
        steps:[{kind:'operator',op:'bool.one-mine-layouts',args:{},premises:[{kind:'clue',cell:clue.cell}],children:[],
          claims:r.items.map((a,i)=>({id:i+1,prop:Composition.bool(a.cell,a.val)}))}],finish:{type:'goal'}};
    }
    return null;
  }
  function* outsideCandidates(ctx,snap,publishGateLinks=false){
    if(snap.version!==2)return;
    const pending=[],entries=projectedEntries(ctx,snap),publishedGroupCuts=new Set();
    const id=Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id))+1;
    // Around each unit face two alternate colours cannot cross. Group only
    // the implications used by the same capacity argument on its card.
    if(ctx.outside){
      const fresh=[];
      for(const block of E.quadBlocks(ctx.N))for(const [a,b,h,k] of
        [[block[0],block[3],block[1],block[2]],[block[1],block[2],block[0],block[3]]]){
        const v=snap.st[h];if(v<0||v!==snap.st[k]||snap.st[a]!==-1||snap.st[b]!==-1)continue;
        const f={cells:[a,b],side:v?'min':'max',value:1};
        if(!entries.some(e=>mathematicalKey(e.f)===mathematicalKey(f)))fresh.push({f});
      }
      const step=parts=>({kind:'operator',op:'count.outside-corner',args:{},premises:[],
        claims:parts.map(({f},i)=>({id:id+i,prop:Composition.count(f)})),children:[]});
      // Search small exact regions by occupied mask. Sources are interchangeable:
      // a clue, imported count and newly discovered corner all have the same role.
      if(ordinary(ctx))for(const w of entries.filter(e=>equal(e.f)&&e.f.cells.length<=MAX_GROUP)){
        for(const val of [0,1]){
          const quota=val?w.f.value:w.f.cells.length-w.f.value;if(!quota)continue;
          const states=new Map([[0,{need:0,parts:[]}]]);
          for(const e of [...entries,...fresh]){
            if(e===w||!(val?lower(e.f):upper(e.f))||!e.f.cells.every(c=>w.f.cells.includes(c)))continue;
            const n=val?e.f.value:e.f.cells.length-e.f.value;if(!n)continue;
            const m=e.f.cells.reduce((s,c)=>s|1<<w.f.cells.indexOf(c),0);
            for(const [used,state] of [...states]){
              if(used&m)continue;
              const need=state.need+n,parts=[...state.parts,e],next=used|m;
              if(need>quota||(states.get(next)?.need??-1)>=need)continue;
              states.set(next,{need,parts});
              if(parts.length<2||need!==quota||next===(1<<w.f.cells.length)-1)continue;
              const added=parts.filter(p=>!p.ref),refs=parts.map(p=>p.ref||{kind:'prop',scope:snap.scope,id:id+added.indexOf(p)});
              const signs=[val?-1:1,...parts.map(()=>val?1:-1)];
              const info=Composition.combineCounts([w,...parts].map(({f:{cells,side,value}})=>({cells,side,value})),signs,snap);
              if(info?.items.length)yield candidate([...(added.length?[step(added)]:[]),{kind:'operator',op:'bool.count-combination',
                args:{signs},premises:[w.ref,...refs],claims:info.items.map((a,i)=>({id:id+added.length+i,prop:Composition.bool(a.cell,a.val)})),children:[]}],'quota-fill');
            }
          }
        }
      }
      for(const e of fresh)pending.push(candidate([step([e])],'count.outside-corner'));
    }
    const links=[],units=new Map();
    if(ctx.outside&&ordinary(ctx))for(const block of E.quadBlocks(ctx.N))for(const [a,b,h,k] of
      [[block[0],block[3],block[1],block[2]],[block[1],block[2],block[0],block[3]]]){
      const val=snap.st[h];if(val===-1||snap.st[k]!==val||snap.st[a]!==-1||snap.st[b]!==-1)continue;
      for(const src of countPremises(entries,snap.scope,id)){
        if(src===WORK){yield WORK;continue;}
        const {ref,f}=src;
        if(!equal(f)||!f.cells.includes(a)||!f.cells.includes(b)||(val?f.value:f.cells.length-f.value)!==1)continue;
        const rest=f.cells.filter(c=>c!==a&&c!==b);if(!rest.length)continue;
        yield candidate([...src.prefix,{kind:'operator',op:'bool.outside-corner-quota',args:{pair:[a,b],val},premises:[ref],
          claims:rest.map((c,i)=>({id:src.nextId+i,prop:Composition.bool(c,1-val)})),children:[]}],'outside-corner-quota');
      }
    }

    if(ctx.outside&&ordinary(ctx))for(const block of E.quadBlocks(ctx.N)){
      for(const [hi,ki,ai,bi] of [[0,1,2,3],[1,3,0,2],[3,2,1,0],[2,0,3,1]])
        for(const [h,k,a,b] of [[block[hi],block[ki],block[ai],block[bi]],[block[ki],block[hi],block[bi],block[ai]]]){
          const val=snap.st[h];
          if(![0,1].includes(val)||snap.st[k]!==1-val||snap.st[a]!==-1||snap.st[b]!==-1)continue;
          for(const src of countPremises(entries,snap.scope,id)){
            if(src===WORK){yield WORK;continue;}
            const {ref,f}=src;
            if(!equal(f)||!f.cells.includes(a)||!f.cells.includes(b))continue;
            const free=f.cells.filter(c=>snap.st[c]===-1);
            const remaining=f.value-f.cells.filter(c=>snap.st[c]===1).length;
            if((val?remaining:free.length-remaining)!==1)continue;
            yield candidate([...src.prefix,{kind:'operator',op:'bool.outside-corner-quota',args:{pair:[a,b],edge:[h,k],val},premises:[ref],
              claims:[{id:src.nextId,prop:Composition.bool(b,1-val)}],children:[]}],'outside-corner-quota');
          }
        }
    }
    for(const block of ctx.outside?E.quadBlocks(ctx.N):[])for(let i=0;i<4;i++){
      const h=block[i],a=block[3-i],v=snap.st[h];
      if(v===-1||snap.st[a]!==-1)continue;
      const [b,d]=block.filter(c=>c!==h&&c!==a);
      if(snap.st[b]===1-v&&snap.st[d]===1-v&&!units.has(a))units.set(a,{h,a,v:1-v});
      for(const [end,blocked] of [[b,d],[d,b]])if(snap.st[end]===-1&&snap.st[blocked]===1-v)
        links.push({h,a,end,v});
    }
    if(units.size){const forced=[...units.values()];yield candidate([{kind:'operator',op:'bool.outside-corner',
      args:{anchors:forced.map(l=>l.h)},premises:[],claims:forced.map((l,i)=>({id:id+i,prop:Composition.bool(l.a,l.v)})),children:[]}],'outside-corner-unit');}
    const linkClaims=(ls,start)=>ls.map((l,i)=>({id:start+i,prop:Composition.implies({cell:l.a,val:l.v},{cell:l.end,val:l.v})}));
    const makeCorner=(ls,start=id)=>({kind:'operator',op:'implication.outside-corner',args:{anchors:ls.map(l=>l.h)},premises:[],
      claims:linkClaims(ls,start),children:[]});
    const inherited=snap.facts.filter(f=>f.kind==='prop'&&f.content.theory==='implication').map(f=>{
      const {when,then}=f.content.body;return when.val===then.val?{a:when.cell,end:then.cell,v:when.val,ref:refOf(f,2)}:null;
    }).filter(Boolean);
    const allLinks=[...inherited,...links];
    if(ctx.outside){
      const {graph,parents}=minePathNetwork(ctx,snap,entries);
      const key=l=>l.v+':'+l.a+':'+l.end,seen=new Set(allLinks.map(key));
      for(const {region,gate} of Outside.mineGateRegions(graph,snap.st,undefined,true)){
        yield WORK;
        const origins=region.filter(a=>snap.st[a]===-1&&!seen.has(key({a,end:gate,v:1})));
        if(!origins.length)continue;
        const w=Outside.mineEdgeBoundary(graph,snap.st,region,gate,origins);
        if(!w)continue;
        const make=(ls,start)=>({kind:'operator',op:'implication.outside-mine-gate',args:{region},
          premises:w.used.map(i=>parents[i].ref),claims:linkClaims(ls,start),children:[]});
        const routes=origins.map(a=>({a,end:gate,v:1,make}));
        for(const route of routes){seen.add(key(route));allLinks.push(route);}
        if(publishGateLinks)pending.push(candidate([make(routes,id)],'implication.outside-mine-gate'));
      }
    }
    if(ctx.outside){
      const g=Outside.geometry(ctx.N);
      for(let gate=0;gate<g.n;gate++)if(snap.st[gate]===-1){
        yield WORK;
        for(const region of Outside.components(g,c=>c!==gate&&snap.st[c]!==1)){
          if(!Outside.safeGate(ctx,snap.st,region,gate))continue;
          const make=(ls,start)=>({kind:'operator',op:'implication.outside-safe-gate',args:{region},premises:[],claims:linkClaims(ls,start),children:[]});
          const routes=region.map(a=>({a,end:gate,v:0,make}));allLinks.push(...routes);
          if(publishGateLinks)pending.push(candidate([make(routes,id)],'implication.outside-safe-gate'));
        }
      }
    }
    const finishLinks=(op,ref,chosen,items,src)=>{
      // One card per geometric witness, even when a count needs several origins.
      const groups=new Map(),refs=new Map(),prefix=src?src.prefix.slice():[];let next=src?.nextId??id;
      for(const l of chosen)if(!l.ref){
        const make=l.make||makeCorner;if(!groups.has(make))groups.set(make,[]);groups.get(make).push(l);
      }
      for(const [make,ls] of groups){
        prefix.push(make(ls,next));for(const l of ls)refs.set(l,{kind:'prop',scope:snap.scope,id:next++});
      }
      return candidate([...prefix,{kind:'operator',op:'bool.'+op,args:{},premises:[ref,...chosen.map(l=>l.ref||refs.get(l))],
        claims:items.map((a,i)=>({id:next+i,prop:Composition.bool(a.cell,a.val)})),children:[]}],op);
    };
    function* caps(){
      for(const e of entries)if(upper(e.f))yield {...e,nextId:id,prefix:[]};
      const endpoints=new Set(allLinks.filter(l=>l.v===1).map(l=>l.end));
      if(endpoints.size)yield* overlapCaps(entries,snap.scope,id,cells=>cells.some(c=>endpoints.has(c)));
    }
    for(const src of caps()){
      if(src===WORK){yield WORK;continue;}
      const {f,ref}=src,room=f.value;
      if(room<1)continue;
      const groups=new Map();
      for(const l of allLinks)if(l.v===1&&snap.st[l.a]===-1&&snap.st[l.end]===-1&&f.cells.includes(l.end)&&l.end!==l.a){
        if(!groups.has(l.a))groups.set(l.a,new Map());
        if(!groups.get(l.a).has(l.end))groups.get(l.a).set(l.end,l);
      }
      const chosen=[],items=[];
      for(const [a,ends] of groups){
        const need=room+1-Number(f.cells.includes(a));if(ends.size<need)continue;
        chosen.push(...[...ends.values()].slice(0,need));items.push(a);
      }
      if(!items.length)continue;
      yield finishLinks('implication-cap',ref,chosen,items.map(cell=>({cell,val:0})),src);
    }
    // Group by conclusion. Prefer existing implications over fresh geometry
    // and keep only the distinct premises needed to force a witness.
    const incoming=[new Map(),new Map()];
    for(const l of allLinks){
      if(l.a===l.end||snap.st[l.a]!==-1||snap.st[l.end]!==-1)continue;
      const ends=incoming[l.v];if(!ends.has(l.end))ends.set(l.end,new Map());
      const from=ends.get(l.end);if(!from.has(l.a))from.set(l.a,l);
    }
    for(const val of [1,0])if(incoming[val].size)for(const src of countPremises(entries,snap.scope,id)){
      if(src===WORK){yield WORK;continue;}
      const ref=src.ref,area=Composition.witnessRegion(src.f,snap.st,val);if(!area)continue;
      const required=area.cells.length-area.need; // one extra witness is the target itself
      if(!required)continue; // the count alone fills the region
      const domain=new Set(area.cells);
      for(const cell of area.cells){
        const from=incoming[val].get(cell);if(!from||from.size<required)continue;
        yield WORK;
        const routes=[...from.values()].filter(l=>domain.has(l.a)).slice(0,required);
        if(routes.length===required)yield finishLinks('anchored-cover',ref,routes,[{cell,val}],src);
      }
    }
    for(const l of links)pending.push(candidate([makeCorner([l])],'outside-corner'));
    if(ctx.outside&&ordinary(ctx)){
      for(const src of countPremises(entries,snap.scope,id)){
        if(src===WORK){yield WORK;continue;}
        const {ref:source,f:q,nextId}=src;
        const offer=(bound,ref,prefix)=>{
          if(!equal(q)||q.cells.length===q.value||!q.value)return;
          // The exits consume the count region's only remaining safe cell.
          if(q.cells.length-q.value===1){
            if(bound.side!=='max'||bound.value!==bound.cells.length-1||!bound.cells.every(c=>q.cells.includes(c)))return;
            const signs=[1,-1],info=Composition.combineCounts([q,bound],signs,snap);
            if(info?.items.length)return candidate([...prefix,{kind:'operator',op:'bool.count-combination',args:{signs},premises:[source,ref],
              claims:info.items.map((a,i)=>({id:id+prefix.length+i,prop:Composition.bool(a.cell,a.val)})),children:[]}],'outside-count');
            return;
          }
          const forced=q.cells.filter(c=>Outside.exitQuota(ctx,snap.st,q,bound,c));
          if(forced.length)return candidate([...prefix,{kind:'operator',op:'bool.outside-exit-quota',args:{},premises:[source,ref],
            claims:forced.map((c,i)=>({id:id+prefix.length+i,prop:Composition.bool(c,1)})),children:[]}],'outside-exit-quota');
        };
        for(const f of snap.facts.filter(isCount)){
          const out=offer(countContent(f),refOf(f,2),src.prefix);if(out)yield out;
        }
        // Remove the count region's unknown cells as a separator, never as a
        // branch assignment. Validate each proposed region on the untouched board.
        for(const cut of groupExitCounts(ctx,snap,q.cells)){
          if(cut===WORK){yield WORK;continue;}
          const make=id=>({kind:'operator',op:cut.op,args:cut.args,premises:[],claims:[{id,prop:Composition.count(cut.f)}],children:[]});
          if(cut.f.side==='max'){
            const out=offer(cut.f,{kind:'prop',id:nextId,scope:snap.scope},[...src.prefix,make(nextId)]);if(out)yield out;
          }
          const key=mathematicalKey(cut.f);
          if(!entries.some(e=>mathematicalKey(e.f)===key)&&!publishedGroupCuts.has(key)){
            publishedGroupCuts.add(key);pending.push(candidate([make(id)],cut.op));
          }
        }
      }
    }
    for(const w of Outside.cuts(ctx,snap.st)){
      yield WORK;if(w.conflict)continue;
      const existing=snap.facts.find(f=>isCount(f)&&mathematicalKey(countContent(f))===mathematicalKey(w.bound)),
        step={kind:'operator',op:'count.outside-'+w.kind+'-cut',premises:[],args:{region:w.region},
        claims:[{id,prop:Composition.count(w.bound)}],children:[]},ref=existing?refOf(existing,2):{kind:'prop',scope:snap.scope,id},prefix=existing?[]:[step];
      // The cut bound remains an ordinary reusable count proposition.
      // Prefer a short arithmetic continuation whenever a clue consumes it.
      if(ordinary(ctx))for(const clue of ctx.clues){
        const q=clueInfo(ctx,snap.st,clue);if(!q||!q.cells.length)continue;
        const signs=w.kind==='safe'?[1,-1]:[-1,1],info=Composition.combineCounts([{cells:q.cells,side:q.side,value:q.value},w.bound],signs,snap);
        if(info?.items.length)yield candidate([...prefix,{kind:'operator',op:'bool.count-combination',
          premises:[{kind:'clue',cell:clue.cell},ref],args:{signs},
          claims:info.items.map((a,i)=>({id:id+1+i,prop:Composition.bool(a.cell,a.val)})),children:[]}],'outside-count');
      }
      if(w.bound.value===0||w.bound.value===w.bound.cells.length)yield candidate([...prefix,{kind:'operator',op:'count.fill',
        premises:[ref],args:{},claims:w.bound.cells.map((cell,i)=>({id:id+1+i,prop:Composition.bool(cell,w.kind==='mine'?1:0)})),children:[]}],'outside-fill');
      if(!existing)pending.push(candidate([step],step.op));
    }
    yield* pending;
  }
  function countRefs(ctx,snap){
    return [...(ctx.clues||[]).map(q=>({kind:'clue',cell:q.cell})),...(Number.isInteger(ctx.total)?[{kind:'total'}]:[]),
      ...snap.facts.filter(isCount).map(f=>refOf(f,2))];
  }
  function projectedEntries(ctx,snap){
    return countRefs(ctx,snap).flatMap(ref=>{
      const raw=read(ref,ctx,snap),f=raw&&State.projectKnown(raw,snap);
      return f&&!f.conflict&&f.cells.length?[{raw,f,ref}]:[];
    });
  }
  // Producers own their proof prefix and the next free claim ID. Prefer an
  // already available fact to the same fact reached by an additional step.
  function* countPremises(entries,scope,id){
    for(const e of entries)yield {...e,prefix:[],nextId:id};
    const exact=entries.filter(e=>equal(e.f)&&e.raw.cells.length===e.f.cells.length);
    for(const whole of exact)for(const part of exact){
      yield WORK;
      if(part.f.cells.length>=whole.f.cells.length||!part.f.cells.every(c=>whole.f.cells.includes(c)))continue;
      const f={cells:whole.f.cells.filter(c=>!part.f.cells.includes(c)),side:'exact',value:whole.f.value-part.f.value};
      if(f.value<=0||f.value>=f.cells.length)continue;
      yield {f,ref:{kind:'prop',scope,id},nextId:id+1,prefix:[{kind:'operator',op:'count.remainder',args:{},
        premises:[whole.ref,part.ref],claims:[{id,prop:Composition.count(f)}],children:[]}]};
    }
  }
  function fillAfterSafe(e,cells,ref=e.ref){
    return {kind:'derive',rule:ref.kind==='clue'?{type:'clue-unit',clue:ref}:{type:'count-fill',from:ref},
      conclusions:cells.map(cell=>({cell,val:1}))};
  }
  function safeGoalTails(entries,st,target){
    if(!target)return new Map(st.flatMap((v,c)=>v===-1?[[c,[]]]:[]));
    if(st[target.cell]!==-1)return new Map();
    if(target.value===0)return new Map([[target.cell,[]]]);
    const tails=new Map();
    for(const e of entries){
      const {f}=e;if(!lower(f)||!f.cells.includes(target.cell)||f.value!==f.cells.length-1)continue;
      for(const gate of f.cells)if(gate!==target.cell&&!tails.has(gate))
        tails.set(gate,[fillAfterSafe(e,f.cells.filter(c=>c!==gate))]);
    }
    return tails;
  }
  function* splitFaceCandidates(ctx,snap,target,placement=false){
    if(!ctx.outside||!ordinary(ctx)||snap.version!==2)return;
    const entries=projectedEntries(ctx,snap),id=1+Math.max(0,...snap.facts.filter(f=>f.scope===snap.scope&&f.kind==='prop').map(f=>f.id));
    const pair=p=>equal(p.f)&&p.f.value===1&&p.f.cells.length===2;
    const published=new Set(entries.filter(e=>upper(e.f)&&e.f.value===1&&e.f.cells.length===2).map(e=>e.f.cells.join(',')));
    for(const src of countPremises(entries,snap.scope,id)){
      if(src===WORK){yield WORK;continue;}if(!pair(src))continue;
      const faces=E.quadBlocks(ctx.N).filter(b=>b.some(c=>src.f.cells.includes(c)));
      function* use(sources,blocks){
        const last=sources[sources.length-1],prefix=sources.flatMap(p=>p.prefix),start=last.nextId,groups=new Map();
        for(const block of blocks){
          yield WORK;const top=Math.min(...block);
          for(const l of Outside.splitFace(ctx,snap.st,top,sources.map(p=>p.f.cells))){
            const key=l.then.cell*2+l.then.val;
            if(!groups.has(key))groups.set(key,new Map());
            groups.get(key).set(l.when.cell*2+l.when.val,{l,top});
          }
        }
        const caps=[];
        for(const routes of groups.values())for(const {l,top} of routes.values()){
          if(l.when.val!==1||l.then.val!==0)continue;
          const cells=[l.when.cell,l.then.cell].sort((a,b)=>a-b),key=cells.join(',');
          if(!published.has(key)){published.add(key);caps.push({cells,top});}
        }
        const capStep=cs=>({kind:'operator',op:'count.outside-split-face',args:{tops:cs.map(c=>c.top)},
          premises:sources.map(p=>p.ref),claims:cs.map(({cells},i)=>({id:start+i,prop:Composition.count({cells,side:'max',value:1})})),children:[]});
        if(placement){
          for(const slot of sources)for(const b of slot.f.cells){
            const a=slot.f.cells.find(c=>c!==b);
            if(target&&(target.value?target.cell!==a:target.cell!==b))continue;
            for(const floor of entries){
              yield WORK;if(!lower(floor.f)||floor.f.value<1||floor.f.cells.includes(b))continue;
              const needed=floor.f.cells.length-floor.f.value+1,rs=new Map();
              for(const e of [...entries.filter(e=>upper(e.f)&&e.f.value===1&&e.f.cells.length===2).map(e=>({cells:e.f.cells,ref:e.ref})),...caps]){
                if(!e.cells.includes(b))continue;
                const c=e.cells.find(k=>k!==b);if(floor.f.cells.includes(c)&&!rs.has(c))rs.set(c,e);
              }
              if(rs.size<needed)continue;
              const used=[...rs.values()].slice(0,needed),fresh=used.filter(e=>!e.ref),next=start+fresh.length;
              const premises=[floor.ref,...used.map(e=>e.ref||{kind:'prop',scope:snap.scope,id:start+fresh.indexOf(e)})];
              const exclude={kind:'operator',op:'bool.count-combination',args:{signs:[1,...used.map(()=>-1)]},premises,
                claims:[{id:next,prop:Composition.bool(b,0)}],children:[]};
              const fill={kind:'operator',op:'count.fill',args:{},premises:[slot.ref],claims:[{id:next+1,prop:Composition.bool(a,1)}],children:[]};
              yield candidate([...prefix,...(fresh.length?[capStep(fresh)]:[]),exclude,...(target?.value===0?[]:[fill])],'outside-placement');
            }
          }
          return;
        }
        if(caps.length)yield candidate([...prefix,capStep(caps)],'count.outside-split-face');
        for(const routes of groups.values()){
          const items=[...routes.values()],then=items[0].l.then;
          const step=rs=>({kind:'operator',op:'implication.outside-split-face',args:{tops:rs.map(r=>r.top)},
            premises:sources.map(p=>p.ref),claims:rs.map(({l},i)=>({id:start+i,prop:Composition.implies(l.when,l.then)})),children:[]});
          if(!target||target.cell===then.cell&&target.value===then.val)for(const e of entries){
            if(!lower(e.raw)||e.raw.value<1)continue;
            const rs=items.filter(({l})=>l.when.val===1&&e.raw.cells.includes(l.when.cell));
            if(!rs.length||e.raw.cells.length-rs.length>=e.raw.value)continue;
            yield candidate([...prefix,step(rs),{kind:'operator',op:'bool.cover',args:{},premises:[e.ref,...rs.map((_,i)=>({kind:'prop',scope:snap.scope,id:start+i}))],
              claims:[{id:start+rs.length,prop:Composition.bool(then.cell,then.val)}],children:[]}],'outside-split-cover');
          }
          yield candidate([...prefix,step(items)],'implication.outside-split-face');
        }
      }
      yield* use([src],faces);
      for(const b of faces.filter(b=>src.f.cells.every(c=>b.includes(c)))){
        const other=b.filter(c=>!src.f.cells.includes(c));
        if(other.some(c=>snap.st[c]!==-1)||src.f.cells[0]>Math.min(...other))continue;
        for(const p of countPremises(entries,snap.scope,src.nextId)){
          if(p===WORK){yield WORK;continue;}
          if(pair(p)&&other.every(c=>p.f.cells.includes(c)))yield* use([src,p],[b]);
        }
      }
    }
  }
  function* overlapCaps(entries,scope,id,relevant,val=1,reservations=entries){
    // A lower bound spends part of an upper bound wherever they overlap.
    // Repeat on the remainder; every spent cell is thereby removed.
    let budget=512;
    const slots=f=>val?f.value:f.cells.length-f.value,side=val?'max':'min',opposite=val?'min':'max';
    const floors=reservations.filter(e=>(val?lower:upper)(e.f)&&slots(e.f)>0);
    for(const base of entries.filter(e=>(val?upper:lower)(e.f))){
      const queue=[{...base,prefix:[],nextId:id}],seen=new Set();
      for(let k=0;k<queue.length;k++)for(const floor of floors){
        yield WORK;if(--budget<0)return;
        const src=queue[k],shared=floor.f.cells.filter(c=>src.f.cells.includes(c)),
          spent=slots(floor.f)-floor.f.cells.length+shared.length,
          cells=src.f.cells.filter(c=>!shared.includes(c)),room=slots(src.f)-spent;
        if(spent<=0||room<0||cells.length<=room||
          !relevant(cells))continue;
        const f={cells,side,value:val?room:cells.length-room},key=mathematicalKey(f);if(seen.has(key))continue;seen.add(key);
        const prefix=src.prefix.slice();let nextId=src.nextId;
        const add=(op,premises,bound,args={})=>{
          const claim=nextId++;prefix.push({kind:'operator',op,premises,args,claims:[{id:claim,prop:Composition.count(bound)}],children:[]});
          return {kind:'prop',scope,id:claim};
        };
        const reduced=e=>e.raw&&e.raw.cells.length!==e.f.cells.length?add('count.reduce-known',[e.ref],e.f):e.ref;
        const whole=reduced(src);let part=floor.cut?add(floor.cut,[],floor.f,{region:floor.region}):reduced(floor);
        if(shared.length!==floor.f.cells.length)part=add('count.project',[part],{cells:shared,side:opposite,value:val?spent:shared.length-spent});
        const ref=add('count.remainder',[whole,part],f),result={ref,f,prefix,nextId};
        yield result;queue.push(result);
      }
    }
  }
  // Prefix steps are shared by descendants; preserve dependency order and
  // include only the parents selected by the cover or boundary witness.
  function edgeWitness(sources,scope,id){
    const prefix=[],ids=new Map(),refs=[];
    for(const src of sources){
      const local=new Map(),remap=r=>r.kind==='prop'&&r.scope===scope&&local.has(r.id)?{...r,id:local.get(r.id)}:r;
      for(const step of src.prefix||[]){
        if(!ids.has(step)){
          ids.set(step,id++);
          prefix.push({...step,premises:step.premises.map(remap),claims:[{...step.claims[0],id:ids.get(step)}]});
        }
        local.set(step.claims[0].id,ids.get(step));
      }
      refs.push(remap(src.ref));
    }
    return {prefix,refs,next:id};
  }
  // Try existing bounds first. Only build a second network when a derived
  // unit cap can block an edge between two still-unknown neighbours.
  function* edgeCapPhases(ctx,snap,entries,id){
    yield {sources:entries};
    const g=Outside.geometry(ctx.N),extra=[],seen=new Set(entries.filter(e=>upper(e.f)&&e.f.value===1).map(e=>e.f.cells.join(',')));
    for(const e of overlapCaps(entries,snap.scope,id,cells=>cells.some(c=>g.adj[c].some(u=>cells.includes(u))))){
      if(e===WORK){yield WORK;continue;}
      const key=e.f.cells.join(',');if(e.f.value!==1||seen.has(key))continue;
      seen.add(key);extra.push({...e,raw:e.f});
    }
    if(extra.length)yield {sources:[...entries,...extra],extended:true};
  }
  function* sideCoverageCandidates(ctx,snap,target){
    if(ctx.excludeMisc||!ctx.outside||snap.version!==2||!ordinary(ctx))return;
    const entries=projectedEntries(ctx,snap),start=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    const ref=id=>({kind:'prop',scope:snap.scope,id}),op=(name,args,premises,id,prop)=>({kind:'operator',op:name,args,premises,claims:[{id,prop}],children:[]});
    const seen=new Set(entries.map(e=>mathematicalKey(e.f)));
    function* sources(){
      yield* countPremises(entries,snap.scope,start);
      for(const v of target?[target.value]:[0,1])
        yield* overlapCaps(entries,snap.scope,start,()=>true,1-v);
    }
    for(const e of sources()){
      if(e===WORK){yield WORK;continue;}
      for(const h of ctx.adj[e.f.cells[0]]){
        yield WORK;
        const w=Outside.sideCoverage(ctx,snap.st,h,e.raw||e.f);
        if(!w)continue;
        for(const b of Outside.sideBounds(w,snap.st)){
          const key=mathematicalKey(b);if(seen.has(key))continue;seen.add(key);
          const id=e.nextId,head=[...e.prefix,op('count.side-coverage',{center:h},[e.ref],id,Composition.count(b))];
          for(const t of target?[target]:b.cells.map(cell=>({cell,value:w.v}))){
            if(t.value!==w.v||!b.cells.includes(t.cell))continue;
            let steps=head,next=id+1,from=ref(id);
            if(b.value!==(w.v?b.cells.length:0)){
              const rest=b.cells.filter(c=>c!==t.cell);
              const part=entries.find(p=>(w.v?upper(p.raw):lower(p.raw))&&same(p.raw.cells,rest)&&b.value-p.raw.value===w.v);
              if(!part)continue;
              steps=[...head,op('count.remainder',{},[from,part.ref],next,Composition.count({cells:[t.cell],side:b.side,value:w.v}))];
              from=ref(next++);
            }
            yield candidate([...steps,op('count.fill',{},[from],next,Composition.bool(t.cell,w.v))],'side-coverage');
          }
          yield candidate(head,'count.side-coverage');
        }
      }
    }
  }
  function* neighborCoverCandidates(ctx,snap,target){
    if(!ctx.outside||snap.version!==2)return;
    const entries=projectedEntries(ctx,snap),g=Outside.geometry(ctx.N),
      id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    for(const phase of edgeCapPhases(ctx,snap,entries,id)){
      if(phase===WORK){yield WORK;continue;}
      for(const [cell,tail] of safeGoalTails(entries,snap.st,target)){
        yield WORK;if(g.edge(cell)||snap.st[cell]!==-1)continue;
        const exits=g.adj[cell].filter(u=>snap.st[u]!==0);if(exits.some(u=>snap.st[u]===1))continue;
        // Four exits: find the smallest set of existing count references covering them.
        const best=new Map([[0,[]]]),all=(1<<exits.length)-1;
        for(const e of phase.sources){
          const {f}=e;
          if(!upper(f)||f.value!==1||!f.cells.includes(cell))continue;
          const m=exits.reduce((v,u,i)=>v|(Number(f.cells.includes(u))<<i),0);if(!m)continue;
          for(const [mask,refs] of [...best]){
            const old=best.get(mask|m);if(!old||old.length>refs.length+1)best.set(mask|m,[...refs,e]);
          }
        }
        const used=best.get(all);if(!used)continue;
        const {prefix,refs,next}=edgeWitness(used,snap.scope,id);if(phase.extended&&!prefix.length)continue;
        yield candidate([...prefix,{kind:'operator',op:'bool.outside-neighbor-cover',args:{},premises:refs,
          claims:[{id:next,prop:Composition.bool(cell,0)}],children:[]},...tail],'outside-neighbor-cover');
      }
    }
  }
  function minePathNetwork(ctx,snap,entries){
    const parents=entries.filter(e=>upper(e.f)&&e.f.value<=1)
      .map(e=>({ref:e.ref,fact:e.raw,prefix:e.prefix}));
    if(ctx.triple&&ordinary(ctx))for(const cells of blocks(ctx)){
      const ref={kind:'triple',cells},f=read(ref,ctx,snap);
      if(f&&f.value<=1)parents.push({ref,fact:f});
    }
    for(const p of snap.facts)if(p.kind==='prop'&&p.content.theory==='implication')
      parents.push({ref:refOf(p,2),prop:p.content});
    return {parents,graph:Outside.mineEdgeGraph(ctx,snap.st,parents)};
  }
  function* mineEdgeCandidates(ctx,snap,target,intermediates=false){
    if(!ctx.outside||snap.version!==2)return;
    const entries=projectedEntries(ctx,snap),
      id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    for(const phase of edgeCapPhases(ctx,snap,entries,id)){
      if(phase===WORK){yield WORK;continue;}
      const {parents,graph}=minePathNetwork(ctx,snap,phase.sources);
      // The direct shortcut must finish the requested goal. The compositional
      // queue can also use a forced mine as a premise for a different goal.
      if(intermediates||!target||target.value===1)for(const {gate,region} of Outside.mineGateRegions(graph,snap.st,intermediates?undefined:target?.cell)){
        yield WORK;
        const w=Outside.mineEdgeBoundary(graph,snap.st,region,gate);
        if(!w)continue;
        const used=w.used.map(i=>parents[i]),{prefix,refs,next}=edgeWitness(used,snap.scope,id);if(phase.extended&&!prefix.length)continue;
        yield candidate([...prefix,{kind:'operator',op:'bool.outside-mine-gate',args:{region},premises:refs,
          claims:[{id:next,prop:Composition.bool(gate,1)}],children:[]}],'outside-mine-gate');
      }
      for(const region of Outside.mineEdgeRegions(graph,snap.st)){
        yield WORK;
        const tail=[];
        if(target&&!(target.value===0&&region.includes(target.cell))){
          if(target.value!==1||region.includes(target.cell))continue;
          const part=new Set(region),e=entries.find(e=>lower(e.f)&&e.f.cells.includes(target.cell)&&
            e.f.cells.some(c=>part.has(c))&&e.f.value===e.f.cells.filter(c=>!part.has(c)).length);
          if(!e)continue;
          tail.push(fillAfterSafe(e,e.f.cells.filter(c=>!part.has(c))));
        }
        const w=Outside.mineEdgeBoundary(graph,snap.st,region);
        if(!w)continue;
        const used=w.used.map(i=>parents[i]),{prefix,refs,next}=edgeWitness(used,snap.scope,id);if(phase.extended&&!prefix.length)continue;
        yield candidate([...prefix,{kind:'operator',op:'bool.outside-mine-edge-cut',args:{},premises:refs,
          claims:region.map((c,i)=>({id:next+i,prop:Composition.bool(c,0)})),children:[]},...tail],'outside-mine-edge-cut');
      }
    }
  }
  // The group proposes a separator; only the boundary checked on the
  // unchanged board is evidence. Its source and numerical quota are irrelevant.
  function* sameStateCandidates(ctx,snap,target){
    if(snap.version!==2)return;
    const entries=projectedEntries(ctx,snap),edges=Composition.stateEdges(entries.map(e=>e.f)),seen=new Set(),
      start=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    for(const a of target?[target.cell]:new Set(edges.flatMap(e=>[e.a,e.b]))){
      if(seen.has(a))continue;
      const g=Composition.stateGroup(edges,a);if(!g||g.cells.length<2)continue;
      g.cells.forEach(c=>seen.add(c));
      function* sources(){yield* entries;if(ctx.outside)yield* groupExitCounts(ctx,snap,g.cells);}
      for(const w of sources()){
        if(w===WORK){yield WORK;continue;}
        if(!w.f.cells.every(c=>g.cells.includes(c)))continue;
        for(const val of target?[target.value]:[0,1]){
          if(!(val?lower(w.f)&&w.f.value>0:upper(w.f)&&w.f.value<w.f.cells.length))continue;
          const indices=new Set();for(const c of g.cells)for(let n=c;g.parents.has(n);){
            const {a,e}=g.parents.get(n);e.refs.forEach(i=>indices.add(i));n=a;
          }
          const steps=[],cache=new Map();let id=start;
          function source(e){
            if(cache.has(e))return cache.get(e);
            if(e.ref&&e.raw.cells.length===e.f.cells.length)return e.ref;
            const ref={kind:'prop',scope:snap.scope,id:id++};
            steps.push({kind:'operator',op:e.op||'count.reduce-known',args:e.args||{},premises:e.ref?[e.ref]:[],
              claims:[{id:ref.id,prop:Composition.count(e.f)}],children:[]});cache.set(e,ref);return ref;
          }
          const refs=[...[...indices].map(i=>source(entries[i])),source(w)];
          yield candidate([...steps,{kind:'operator',op:'bool.same-state-fill',premises:refs,args:{},
            claims:g.cells.map(cell=>({id:id++,prop:Composition.bool(cell,val)})),children:[]}],'same-state-fill');
        }
      }
    }
  }
  // Reuse the existing local proposals. [S] shares only no-partner-safe;
  // the other proposals retain their [D] guards and independent checkers.
  function* dominoCapacityCandidates(ctx,snap,target){
    if(!(ctx.domino||ctx.snake) || snap.version!==2) return;
    let steps;
    try { steps = Rules.createLocalRules(ctx).capacityCandidates(snap.st); }
    catch(_) { return; }
    let id = 1 + Math.max(0, ...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    for(const step of steps){
      const c = step.conclusions?.[0];
      if(!c) continue;
      if(target && (c.cell!==target.cell || c.val!==target.value)) continue;
      if(step.rule?.type==='domino-no-partner-safe')
        yield candidate([{kind:'operator',op:'bool.domino-no-partner-safe',premises:[],
          args:step.rule,claims:[{id:id++,prop:Composition.bool(c.cell,c.val)}],children:[]}],
          'domino-no-partner-safe');
      else if(step.rule?.type==='domino-quota-overflow')
        yield candidate([{kind:'operator',op:'bool.domino-quota-overflow',premises:[],
          args:step.rule,claims:[{id:id++,prop:Composition.bool(c.cell,c.val)}],children:[]}],
          'domino-quota-overflow');
      else if(step.rule?.type==='domino-shared-partner-safe'&&c.val===0&&snap.st[c.cell]===-1)
        yield candidate([{kind:'operator',op:'bool.domino-shared-partner-safe',premises:[],args:{},
          claims:[{id:id++,prop:Composition.bool(c.cell,c.val)}],children:[]}],
          'domino-shared-partner-safe');
      // capacityCandidates 也会产出 domino-reverse-shared-partner-safe；当前公共
      // 算子表没有对应的 bool 反向共享搭档原子，按“不新增专形算子”的要求不在此
      // 转换。默认 proveHint 的本地直接搜索会直接产出该规则并通过公共校验。
    }
  }
  function* groupExitCounts(ctx,snap,cells){
    const removed=new Set(cells),g=Outside.geometry(ctx.N);
    for(const kind of ['safe','mine']){
      yield WORK;
      const blocked=kind==='safe'?1:0;
      for(const region of Outside.components(g,c=>snap.st[c]!==blocked&&!removed.has(c))){
        const w=Outside.cut(ctx,snap.st,kind,region);if(w&&!w.conflict)
          yield {f:w.bound,op:'count.outside-'+kind+'-cut',args:{region}};
      }
    }
  }
  // In the L opposite a known anchor, two cells of the opposite colour
  // must occupy the bend. Reserve minority cells outside the L first.
  function* cornerMajorityCandidates(ctx,snap,target){
    if(!ctx.outside||snap.version!==2)return;
    const entries=projectedEntries(ctx,snap),parts=entries.slice(),blocks=E.quadBlocks(ctx.N),
      start=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    for(const b of blocks)for(const i of [0,1]){
      const h=b[i],k=b[3-i],v=snap.st[h],cells=b.filter(c=>c!==h&&c!==k);
      if(v>=0&&v===snap.st[k]&&cells.every(c=>snap.st[c]===-1))
        parts.push({f:{cells,side:v?'min':'max',value:1}});
    }
    const seen=new Set(parts.map(e=>mathematicalKey(e.f)));
    for(const e of entries)for(const cut of groupExitCounts(ctx,snap,e.f.cells)){
      if(cut===WORK){yield WORK;continue;}
      const key=mathematicalKey(cut.f);if(!seen.has(key)){seen.add(key);parts.push(cut);}
    }
    let budget=1024;
    for(const b of blocks)for(const [i,h] of b.entries()){
      const a=b[3-i],v=1-snap.st[h],trio=b.filter(c=>c!==h);
      if(v>1||!trio.every(c=>snap.st[c]===-1)||target&&(target.cell!==a||target.value!==v))continue;
      for(const base of entries){
        if(!(v?lower:upper)(base.f)||!trio.every(c=>base.f.cells.includes(c)))continue;
        const options=parts.filter(e=>(v?upper:lower)(e.f)&&e.f.cells.every(c=>!trio.includes(c)&&base.f.cells.includes(c))&&
          (v?e.f.cells.length-e.f.value:e.f.value)>0);
        const side=v?'min':'max';
        function* visit(j,left,selected){
          yield WORK;if(--budget<0)return;
          const value=base.f.value-selected.reduce((n,e)=>n+e.f.value,0),
            bound=v?value-left.length+3:value;
          if(v?bound>=2:bound<=1){
            let id=start;const steps=[];
            function add(op,f,refs,args={}){
              const ref={kind:'prop',scope:snap.scope,id:id++};
              steps.push({kind:'operator',op,args,premises:refs,claims:[{id:ref.id,prop:Composition.count(f)}],children:[]});return ref;
            }
            const source=e=>!e.ref?add(e.op||'count.outside-corner',e.f,[],e.args):e.raw.cells.length===e.f.cells.length?e.ref:
              add('count.reduce-known',e.f,[e.ref]);
            let ref=source(base);
            if(selected.length)ref=add('count.remainder',{cells:left,side,value},[ref,...selected.map(source)]);
            if(left.length!==3)ref=add('count.project',{cells:trio,side,value:v?Math.max(0,bound):Math.min(3,bound)},[ref]);
            yield candidate([...steps,{kind:'operator',op:'bool.outside-corner-majority',args:{anchor:h},premises:[ref],
              claims:[{id,prop:Composition.bool(a,v)}],children:[]}],'outside-corner-majority');return;
          }
          for(let k=j;k<options.length&&budget>0;k++){
            const e=options[k];if(e.f.cells.every(c=>left.includes(c)))
              yield* visit(k+1,left.filter(c=>!e.f.cells.includes(c)),[...selected,e]);
          }
        }
        if(budget<=0)return;
        yield* visit(0,base.f.cells,[]);
      }
    }
  }
  // Start at the requested conclusion and follow predecessors. Keep one
  // shortest route per cell; emit only edges used by the covering witnesses.
  function* mixedCornerCover(ctx,snap,target){
    if(!ctx.outside||snap.version!==2||!ordinary(ctx))return;
    const entries=projectedEntries(ctx,snap),st=snap.st,id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    const faces=E.quadBlocks(ctx.N),ref=id=>({kind:'prop',scope:snap.scope,id});
    for(const src of countPremises(entries,snap.scope,id)){
      if(src===WORK){yield WORK;continue;}
      for(const v of [1,0]){
        const f=src.f;
        if(target&&target.value===v||f.side===(v?'min':'max')||(v?f.value:f.cells.length-f.value)!==1)continue;
        const links=new Map(),add=(a,edge)=>{if(!links.has(a))links.set(a,[]);links.get(a).push(edge);};
        for(const face of faces)for(let i=0;i<4;i++){
          const a=face[i],h=face[3-i];if(st[a]!==-1||st[h]!==v)continue;
          const t=face.filter(c=>c!==a&&c!==h);
          for(const end of t)if(st[end]===-1&&st[t.find(c=>c!==end)]===1-v)add(end,{a,end,h});
        }
        const ends=target?[target.cell]:[...new Set(faces.filter(face=>face.some(c=>f.cells.includes(c))).flat())];
        for(const end of ends){
          yield WORK;if(st[end]!==-1)continue;
          const paths=new Map(),queue=[];
          const seed=(a,op)=>{if(a!==end&&!paths.has(a)){paths.set(a,{a,end,op});queue.push(a);}};
          if(f.cells.includes(end))for(const a of f.cells)seed(a,'bool.count-implication');
          for(const face of faces)if(face.includes(end)){
            const a=face[3-face.indexOf(end)];
            if(Outside.exclusionTurns(ctx.N,st,f,a,end,v))seed(a,'implication.corner-exclusion');
          }
          for(let i=0;i<queue.length;i++)for(const edge of links.get(queue[i])||[]){
            if(edge.a===end||paths.has(edge.a))continue;
            paths.set(edge.a,edge);queue.push(edge.a);
          }
          for(const floor of entries){
            const q=floor.raw,need=v?q.value:q.cells.length-q.value;
            if(q.side===(v?'max':'min')||need<=0)continue;
            const witnesses=q.cells.filter(c=>paths.has(c)).slice(0,q.cells.length-need+1);
            if(!witnesses.length||q.cells.length-witnesses.length>=need)continue;
            const steps=[...src.prefix],memo=new Map();let next=src.nextId;
            const emit=(op,args,premises,prop)=>{
              const k=next++;steps.push({kind:'operator',op,args,premises,claims:[{id:k,prop}],children:[]});return ref(k);
            };
            const route=a=>{
              if(memo.has(a))return memo.get(a);
              const edge=paths.get(a),when={cell:a,val:v},then={cell:end,val:1-v};
              const r=edge.op?emit(edge.op,{},[src.ref],Composition.implies(when,then)):
                emit('bool.transitive',{},[emit('implication.outside-corner',{anchors:[edge.h]},[],Composition.implies(when,{cell:edge.end,val:v})),route(edge.end)],Composition.implies(when,then));
              memo.set(a,r);return r;
            };
            emit('bool.cover',{},[floor.ref,...witnesses.map(route)],Composition.bool(end,1-v));
            yield candidate(steps,'mixed-corner-cover');
          }
          // Publish the geometric implication even without a complete cover.
          for(const edge of paths.values())if(edge.op==='implication.corner-exclusion')
            yield candidate([...src.prefix,{kind:'operator',op:edge.op,args:{},premises:[src.ref],children:[],
              claims:[{id:src.nextId,prop:Composition.implies({cell:edge.a,val:v},{cell:end,val:1-v})}]}],edge.op);
        }
      }
    }
  }
  function* cornerCoverCandidates(ctx,snap,target){
    if(!ctx.outside||snap.version!==2)return;
    const entries=projectedEntries(ctx,snap),tails=safeGoalTails(entries,snap.st,target);
    // At most four diagonals can witness the turn. The other cells must
    // have insufficient room for all the mines in the lower bound.
    const floors=entries.filter(e=>lower(e.f)&&e.f.value>=1&&e.f.cells.length-e.f.value<4);
    if(!tails.size||!floors.length)return;
    const id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    for(const partial of [false,true])for(const src of countPremises(entries,snap.scope,id)){
      if(src===WORK){yield WORK;continue;}
      if(!upper(src.f)||src.f.value!==1)continue;
      for(const cell of src.f.cells)if(tails.has(cell))for(const floor of floors){
        yield WORK;
        const cells=floor.f.cells.filter(a=>Outside.cornerTurns(ctx.N,snap.st,src.f.cells,cell,a));
        const omitted=floor.f.cells.length-cells.length;
        if(Boolean(omitted)!==partial||omitted>=floor.f.value)continue;
        const bound={cells,side:'min',value:floor.f.value-omitted};
        if(!Outside.cornerCover(ctx,snap.st,bound,src.f,cell))continue;
        const steps=[...src.prefix];let ref=floor.ref,next=src.nextId;
        const append=(op,f)=>{
          steps.push({kind:'operator',op,args:{},premises:[ref],claims:[{id:next,prop:Composition.count(f)}],children:[]});
          ref={kind:'prop',scope:snap.scope,id:next++};
        };
        if(partial){
          if(floor.raw.cells.length!==floor.f.cells.length)append('count.reduce-known',
            {cells:floor.f.cells,side:floor.f.side,value:floor.f.value});
          append('count.project',bound);
        }
        steps.push({kind:'operator',op:'bool.outside-corner-cover',args:{},premises:[ref,src.ref],
          claims:[{id:next,prop:Composition.bool(cell,0)}],children:[]});
        yield candidate([...steps,...tails.get(cell)],'outside-corner-cover');
      }
    }
  }
  function* routeCandidates(ctx,snap,target,via){
    if(!ctx.outside||snap.version!==2)return;
    const st=snap.st,entries=projectedEntries(ctx,snap),id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id)),
      name=via?'outside-detour':'outside-path-quota',unknown=new Map((target?[target.cell]:st.flatMap((v,c)=>v===-1?[c]:[])).map(c=>[c,[]])),
      goals=via?[safeGoalTails(entries,st,target),target?.value===0?new Map():unknown]:
        [target?.value===0?new Map():unknown,target?.value===1?new Map():unknown],
      planSafe=via&&target?.value===1,
      vals=[0,1].filter(v=>goals[v].size||(v===0&&planSafe)),pool=new Map();
    if(!vals.length)return;
    function* sources(){
      yield* countPremises(entries,snap.scope,id);
      const reservations=entries.slice();
      for(const w of Outside.cuts(ctx,st))if(!w.conflict)reservations.push({f:w.bound,cut:'count.outside-'+w.kind+'-cut',region:w.region});
      if(planSafe)for(const e of entries.filter(e=>lower(e.f)&&e.f.cells.includes(target.cell)))
        for(const w of groupExitCounts(ctx,snap,e.f.cells)){
          if(w===WORK){yield WORK;continue;}
          if(upper(w.f))reservations.push({f:w.f,cut:w.op,region:w.args.region});
        }
      for(const v of vals)yield* overlapCaps(entries,snap.scope,id,()=>true,v,reservations);
    }
    const input=e=>({fact:e.raw||e.f,prop:e.prop});
    function emit(src,limits,args,cell,val,tail){
      const {prefix,refs,next}=edgeWitness([src,...limits],snap.scope,id);
      return candidate([...prefix,{kind:'operator',op:'bool.'+name,args,premises:refs,
        claims:[{id:next,prop:Composition.bool(cell,via?val:1-val)}],children:[]},...tail],name);
    }
    // Prefer unrestricted routes. The second pass can use a particular safe
    // anchor and any number of restrictions, including derived counts.
    for(const src of sources()){
      if(src===WORK){yield WORK;continue;}
      const key=mathematicalKey(src.f);if(pool.has(key))continue;
      pool.set(key,src);
      for(const v of vals){
        const m=Outside.routeMap(ctx,st,src.raw||src.f,v);if(!m)continue;
        const d=via?null:m.distances(v?m.rim:m.known);
        for(const [c,tail] of goals[v]){
          yield WORK;
          if(via){const w=Outside.routeDetour(m,st,c,null,v);if(w)yield emit(src,[],{ends:w.ends},c,v,tail);}
          else if(m.exceeds(d[c]))yield emit(src,[],{},c,v,tail);
        }
      }
    }
    // A lower bound discovered in this pass can nominate a gate even when
    // no input clue does. Merge its certificate with the route's own prefix.
    if(planSafe){
      for(const e of pool.values()){
        if(!e.prefix?.length)continue;
        for(const [gate] of safeGoalTails([e],st,target)){
          for(const src of pool.values()){
            yield WORK;
            const m=Outside.routeMap(ctx,st,src.raw||src.f,0),w=m&&Outside.routeDetour(m,st,gate,null,0);
            if(!w)continue;
            const {prefix,refs,next}=edgeWitness([e,src],snap.scope,id);
            yield candidate([...prefix,{kind:'operator',op:'bool.outside-detour',args:{ends:w.ends},premises:[refs[1]],
              claims:[{id:next,prop:Composition.bool(gate,0)}],children:[]},
              fillAfterSafe(e,e.f.cells.filter(c=>c!==gate),refs[0])],name);
          }
        }
      }
    }
    for(const v of vals){
      const caps=[...pool.values()].filter(({f})=>(v?upper(f)&&f.value<=1:lower(f)&&f.cells.length-f.value<=1));
      if(v&&ctx.triple)for(const cells of blocks(ctx)){
        const ref={kind:'triple',cells},f=read(ref,ctx,snap);if(f&&f.value<=1)caps.push({ref,f});
      }
      for(const p of snap.facts)if(p.kind==='prop'&&p.content.theory==='implication'&&
        p.content.body.when.val===v&&p.content.body.then.val===1-v)caps.push({ref:refOf(p,2),prop:p.content});
      for(const src of pool.values()){
        const f=src.raw||src.f,build=ls=>Outside.routeMap(ctx,st,f,v,ls.map(input)),limits=caps.filter(e=>e!==src),
          m=build(limits);if(!m)continue;
        const effective=new Set([...m.net.leaves.values(),...m.net.blocked.values()]),used=limits.filter((_,i)=>effective.has(i));
        if((via||v)&&!used.length)continue;
        const fromRim=!via&&v?m.distances(m.rim):null;
        for(const [c,tail] of goals[v]){
          yield WORK;
          let args={};
          if(via){
            const w=Outside.routeDetour(m,st,c,null,v);if(!w)continue;args={ends:w.ends};
          }else if(v){if(!m.exceeds(fromRim[c]))continue;}
          else{
            // Reverse search: one pass from the target gives the cost from
            // EVERY individually required safe anchor (not the nearest one).
            const d=m.distances([c]),near=a=>Math.min(...m.area.map(b=>Math.abs(a%ctx.N-b%ctx.N)+
              Math.abs(Math.floor(a/ctx.N)-Math.floor(b/ctx.N)))),
              anchor=m.known.filter(a=>m.exceeds(d[a])).sort((a,b)=>near(a)-near(b))[0];
            if(anchor===undefined)continue;args={anchor};
          }
          const keep=used.slice(),holds=ls=>{
            const x=build(ls);return via?!!Outside.routeDetour(x,st,c,args.ends,v):
              x.exceeds(x.distances(v?x.rim:[args.anchor])[c]);
          };
          for(let i=keep.length-1;i>=0;i--){yield WORK;if(holds(keep.filter((_,k)=>k!==i)))keep.splice(i,1);}
          yield emit(src,keep,args,c,v,tail);
        }
      }
    }
  }
  function* pathQuotaCandidates(ctx,snap,target){yield* routeCandidates(ctx,snap,target,false);}
  // A residual count names a separator, not an assumed cell assignment.
  // Cancel overlapping caps and checked exit bounds repeatedly. Keep only
  // transitions that consume a positive term without increasing the slack.
  function* residualExitCandidates(ctx,snap,target){
    if(!ctx.outside||!ordinary(ctx)||snap.version!==2||!Number.isInteger(target?.cell)||target.value!==0)return;
    const es=projectedEntries(ctx,snap),id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id)),
      queue=[],seen=new Set(),cutCache=new Map(),g=target.cell;
    const clean=({cells,side,value})=>({cells,side,value});
    function push(fs,refs,steps,next,hasCut,prev){
      const signs=fs.map((_,i)=>i?-1:1),info=Composition.combineCounts(fs,signs,snap);
      if(!info)return;
      const terms=info.form.terms,pos=terms.filter(([,k])=>k>0),slack=info.max-info.form.min;
      if(hasCut&&info.items.some(a=>a.cell===g&&a.val===0))return candidate([...steps,{kind:'operator',
        op:'bool.count-combination',args:{signs},premises:refs,claims:[{id:next,prop:Composition.bool(g,0)}],children:[]}],'outside-residual-exits');
      if(!pos.length||prev&&(pos.length>=prev.pos.length||slack>prev.slack))return;
      const key=JSON.stringify([terms,slack,hasCut]);if(seen.has(key))return;
      seen.add(key);queue.push({fs,refs,steps,next,hasCut,terms,pos,slack});
    }
    for(const e of countPremises(es,snap.scope,id)){
      if(e===WORK){yield WORK;continue;}
      if(lower(e.f)&&e.f.value>0)push([clean(e.f)],[e.ref],e.prefix,e.nextId,false);
    }
    // Search budget only; neither certificate validity nor separator size depends on it.
    let budget=2048;
    for(let i=0;i<queue.length&&budget>0;i++){
      const s=queue[i],domain=new Set(s.pos.map(([c])=>c));
      const support=[...new Set([...s.terms.map(([c])=>c),g])].sort((a,b)=>a-b),key=support.join(',');
      if(!cutCache.has(key)){
        const cuts=[];for(const w of groupExitCounts(ctx,snap,support)){
          if(w===WORK){yield WORK;continue;}if(w.f.side==='max')cuts.push(w);
        }cutCache.set(key,cuts);
      }
      for(const e of [...cutCache.get(key),...es]){
        yield WORK;if(--budget<0)return;
        if(!upper(e.f)||!e.f.cells.some(c=>domain.has(c)))continue;
        const cut=!!e.op,n=s.next,ref=cut?{kind:'prop',scope:snap.scope,id:n}:e.ref;
        if(!cut&&s.refs.some(r=>JSON.stringify(r)===JSON.stringify(ref)))continue;
        const steps=cut?[...s.steps,{kind:'operator',op:e.op,args:e.args,premises:[],claims:[{id:n,prop:Composition.count(e.f)}],children:[]}]:s.steps;
        const out=push([...s.fs,clean(e.f)],[...s.refs,ref],steps,n+Number(cut),s.hasCut||cut,s);if(out)yield out;
      }
    }
  }
  function* quotaExitCandidates(ctx,snap,target){
    if(!ordinary(ctx)||!ctx.outside||target?.value===0||snap.version!==2)return;
    const es=projectedEntries(ctx,snap),id=1+Math.max(0,...snap.facts.filter(f=>f.kind==='prop'&&f.scope===snap.scope).map(f=>f.id));
    function* offer(cell,exits,terms,signs){
      const bound={cells:exits,side:'min',value:1};
      const result=Composition.combineCounts([...terms.map(({f:{cells,side,value}})=>({cells,side,value})),bound],signs,snap);
      if(!result?.items.some(a=>a.cell===cell&&a.val===1))return;
      for(const e of es){
        yield WORK;
        if(!Outside.quotaExit(ctx,snap.st,e.f,exits))continue;
        yield candidate([{kind:'operator',op:'count.outside-quota-exit',args:{},premises:[e.ref],
          claims:[{id,prop:Composition.count(bound)}],children:[]},
          {kind:'operator',op:'bool.count-combination',args:{signs},premises:[...terms.map(t=>t.ref),{kind:'prop',scope:snap.scope,id}],
          claims:[{id:id+1,prop:Composition.bool(cell,1)}],children:[]}],'outside-quota-exit');
        return;
      }
    }
    for(const c of target?[target.cell]:snap.st.flatMap((v,c)=>v===-1?[c]:[])){
      yield* offer(c,[c],[],[1]);
      // Compare a lower and an upper bound. Their common cells cancel;
      // negative terms are exactly the other exits a positive cut can cover.
      for(const lo of es)if(lower(lo.f)&&lo.f.cells.includes(c))for(const hi of es){
        yield WORK;
        if(!upper(hi.f)||hi.f.cells.includes(c)||!hi.f.cells.some(x=>lo.f.cells.includes(x)))continue;
        const exits=[c,...hi.f.cells.filter(x=>!lo.f.cells.includes(x))].sort((a,b)=>a-b);
        if(exits.length>1)yield* offer(c,exits,[lo,hi],[1,-1,1]);
      }
    }
  }
  function* detourCandidates(ctx,snap,target){yield* routeCandidates(ctx,snap,target,true);}
  function proveOutside(ctx,st,target){
    if(!ctx.outside||ctx.target&&(target.cell!==ctx.target.cell||target.value!==ctx.target.value))return null;
    const initial=State.createState(ctx,st),snap=State.snapshot(initial),open=([,recipe])=>recipe(ctx,snap,target);
    for(const proposals of [...outsideGoalRecipes.early.map(open),mineEdgeCandidates(ctx,snap,target),outsideCandidates(ctx,snap),
      ...outsideGoalRecipes.afterEdges.map(open),...outsideGoalRecipes.late.map(open)]){
      const root=checkedRecipeGoal(ctx,initial,target,proposals);if(root)return root;
    }
    // Replayable propagation closure, also usable under the opposite target.
    // Each count and cell assignment is checked before entering the revision.
    for(const refute of [false,true]){
      const assumptions=refute?[{kind:'cell',cell:target.cell,val:1-target.value}]:[],steps=[];
      let state=State.createState(ctx,st,{scope:'root',version:2});
      if(refute)state=State.forkState(state,assumptions,{scope:'root'});
      for(let round=0;round<64;round++){
        const snap=State.snapshot(state),conflict=getConflict(ctx,state);
        if(conflict){if(refute)return {direct:false,scope:'root',imports:[],assumptions,steps,finish:{type:'conflict',conflict}};break;}
        if(!refute&&snap.st[target.cell]===target.value)return {direct:true,scope:'root',imports:[],assumptions:[],steps,finish:{type:'goal'}};
        let next=null;
        for(const proposal of basicCandidates(ctx,snap)){
          if(proposal===WORK)continue;let trial=state;
          for(const step of proposal.steps){const effect=inspectOperator(ctx,trial,step);trial=effect&&State.commitChecked(trial,effect);if(!trial)break;}
          if(trial&&State.key(trial)!==State.key(state)){next={trial,steps:proposal.steps};break;}
        }
        if(!next)break;state=next.trial;steps.push(...next.steps);
      }
    }
    return null;
  }
  function proveClueCombination(ctx,st,target){
    if(!ordinary(ctx)||ctx.clues.length<3)return null;
    for(const result of clueCombinations(ctx,{st,version:2,scope:'root',facts:[]},target))if(result!==WORK)
      return {direct:true,scope:'root',imports:[],assumptions:[],steps:result.steps,finish:{type:'goal'}};
    return null;
  }
  function* basicCandidates(ctx,snap){
    if(ctx.outside&&ordinary(ctx))for(const clue of ctx.clues){
      const rule={type:'clue-unit',clue},out=assignments(ctx,snap,rule);
      if(out?.length)yield candidate([{kind:'derive',rule,conclusions:out}],'clue-unit');
    }
    if(ctx.outside){yield* mineEdgeCandidates(ctx,snap);yield* outsideCandidates(ctx,snap);}
    if(!ordinary(ctx))return;
    const entries=yield* catalog(ctx,snap,true),small=entries.filter(e=>e.fact.cells.length<=MAX_GROUP),
      upperPairs=small.filter(e=>upper(e.fact)&&e.fact.cells.length===2),floors=small.filter(e=>lower(e.fact));
    // A propagation macro stops at a contradiction instead of filling cells
    // that the consumer's checked terminal no longer needs.
    for(const a of entries.filter(e=>lower(e.fact)))for(const b of entries.filter(e=>upper(e.fact))) {
      yield WORK;
      if(a.fact.value>b.fact.value&&subset(mask(a.fact.cells),mask(b.fact.cells)))return;
    }
    // Keep arithmetic before filling zero bounds: two zero singletons can
    // jointly contradict a positive count without paying for two assignments.
    for(const whole of floors){
      yield WORK;if(whole.fact.value<=0)continue;
      const zeros=whole.fact.cells.map(cell=>small.find(e=>upper(e.fact)&&e.fact.cells.length===1&&e.fact.cells[0]===cell&&e.fact.value===0));
      if(zeros.every(Boolean)){
        if(zeros.length>1){const out=emitBound(snap,{cells:whole.fact.cells,side:'max',value:0},{type:'sum'},zeros);if(out){yield out;return;}}
        return;
      }
    }
    for(let i=0;i<upperPairs.length;i++)for(const b of upperPairs.slice(i+1)){
      yield WORK;const a=upperPairs[i],shared=a.fact.cells.filter(c=>b.fact.cells.includes(c));if(shared.length!==1)continue;
      const outside=[...new Set([...a.fact.cells,...b.fact.cells])].filter(c=>!shared.includes(c)).sort((x,y)=>x-y);
      for(const floor of floors){
        yield WORK;if(!same(floor.fact.cells,outside))continue;
        const value=Math.floor((a.fact.value+b.fact.value-floor.fact.value)/2);if(value!==0)continue;
        const out=emitBound(snap,{cells:shared,side:'max',value},{type:'intersection',via:'exclusive'},[a,b,floor]);if(out){yield out;return;}
      }
    }
    for(const clue of ctx.clues||[]){
      yield WORK;
      const rule={type:'clue-unit',clue},out=assignments(ctx,snap,rule);
      if(out?.length)yield candidate([{kind:'derive',rule,conclusions:out}],'clue-unit');
    }
    for(const out of capacityPacks(ctx,snap,entries)) {
      if(out===WORK){yield WORK;continue;}
      yield out;return;
    }
    const links=[],seen=new Set();
    if(ctx.triple)for(const cells of localBlocks(ctx,snap.st.flatMap((v,c)=>v===1?[c]:[]))){
      yield WORK;
      const out=assignments(ctx,snap,{type:'triple-unit',cells});
      for(const a of out||[])if(!seen.has(a.cell)){seen.add(a.cell);links.push({cell:a.cell,cells});}
    }
    if(links.length)yield candidate([{kind:'derive',rule:{type:'triple-batch',links},
      conclusions:links.map(x=>({cell:x.cell,val:0})).sort((a,b)=>a.cell-b.cell)}],'triple-batch');
    for(const f of snap.facts.filter(isCount).sort((a,b)=>countContent(b).cells.length-countContent(a).cells.length)){
      yield WORK;
      const rule={type:snap.version===1&&equal(countContent(f))?'case-count-unit':'count-fill',from:refOf(f,snap.version)},out=assignments(ctx,snap,rule);
      if(out?.length)yield candidate([{kind:'derive',rule,conclusions:out}],'count-fill');
    }
    for(const out of comparisonBounds(ctx,snap,small,undefined,undefined,true)){
      if(out===WORK){yield WORK;continue;}
      const b=out.steps.at(-1)?.bound;
      if(b?.side==='max'&&b.cells.length===2&&b.value===1&&floors.some(e=>equal(e.fact)&&subset(mask(b.cells),mask(e.fact.cells)))){yield out;return;}
    }
    yield* basicPartitions(ctx,snap,entries);
    yield* partitions(ctx,snap,entries,true);
  }
  function* basicPartitions(ctx,snap,entries){
    for(const whole of entries.filter(e=>equal(e.fact)&&e.fact.cells.length<=MAX_GROUP)){
      yield WORK;const W=mask(whole.fact.cells),deficit=whole.fact.cells.length-whole.fact.value;
      if(deficit<=0)continue;
      const caps=entries.filter(e=>upper(e.fact)&&e.fact.value<e.fact.cells.length&&mask(e.fact.cells)!==W&&subset(mask(e.fact.cells),W));
      function* visit(at,used,saved,parts){
        yield WORK;
        if(saved===deficit){
          const rest=whole.fact.cells.filter(c=>!(used&1n<<BigInt(c)));
          const all=rest.length?[...parts,{fact:{cells:rest,side:'max',value:rest.length},origin:{kind:'capacity',cells:rest}}]:parts;
          if(all.length<2)return;
          const build=builder(snap),from=[build.materialize(whole),...all.map(p=>build.materialize(p))],before=build.steps.length;
          for(const p of all)build.add({...p.fact,side:'exact'},{type:'partition-tight',from});
          if(build.steps.length>before)yield candidate(build.steps,'partition-tight');return;
        }
        for(let i=at;i<caps.length;i++){
          yield WORK;const p=caps[i],M=mask(p.fact.cells),next=saved+p.fact.cells.length-p.fact.value;
          if(used&M||next>deficit)continue;yield* visit(i+1,used|M,next,[...parts,p]);
        }
      }
      yield* visit(0,0n,0,[]);
    }
  }
  // A bounded macro producer, never a replacement for the original frontier.
  // Every intermediate effect belongs to its own revision and is checked here
  // and again by the consumer; the emitted certificate keeps all dependencies.
  function createPropagationHandle(ctx,initial,session={},target=null){
    const record=session.register({type:'basic-propagation',maxGroup:MAX_GROUP,macro:true});
    let state=initial,steps=[],iterator=null,pending=null,closed=false,work=0;
    const limit=session.propagationWork??8192,maxSteps=session.propagationSteps??64;
    function close(reason='consumer-close'){if(closed)return;closed=true;iterator?.return?.();record.stopReason=reason;record.exhausted=false;}
    function finish(reason){
      close(reason);record.exhausted=reason==='done';
      return steps.length?{status:'candidate',candidate:candidate(steps,'basic-propagation')}:{status:'done'};
    }
    function take(slice,checks=0){
      if(!session.take(1,checks,slice))return false;
      work++;record.work=work;record.checks=(record.checks||0)+checks;return true;
    }
    return {recordId:record.id,close,advance(slice={workLeft:256,checksLeft:16}){
      if(closed)return {status:'done'};
      while(work<limit&&steps.length<maxSteps){
        if(session.stopped())return finish('total-budget');
        if(pending){
          if(pending.index===pending.candidate.steps.length){
            state=pending.state;steps.push(...pending.candidate.steps);pending=null;iterator?.return?.();iterator=null;continue;
          }
          if(!take(slice,1))return {status:'paused'};
          const step=pending.candidate.steps[pending.index++],effect=inspectOperator(ctx,pending.state,step);
          const next=effect&&State.commitChecked(pending.state,effect);
          if(!next){pending=null;continue;}
          if(target&&effect.assignments.some(a=>a.cell===target.cell&&a.val===target.value)){
            steps.push(...pending.candidate.steps.slice(0,pending.index));return finish('goal');
          }
          pending.state=next;continue;
        }
        if(!take(slice))return {status:'paused'};
        if(!iterator)iterator=basicCandidates(State.context(state),State.snapshot(state));
        const next=iterator.next();if(next.done)return finish('done');
        if(next.value!==WORK)pending={candidate:next.value,state,index:0};
      }
      return finish('propagation-limit');
    }};
  }
  function generateOperators(ctx, state, objective, session,registry=Composition.registry) { return generation(ctx, state, objective, session,false,registry); }
  function generateExactPartitions(ctx, state, session) { return generation(ctx, state, null, session, true); }
  const factFamilies = Object.freeze({ bound: 'bound', 'weighted-count': 'weighted',
    'linear-bound': 'linear', 'weighted-parity': 'parity', 'mine-fact': 'mine' });
  const wireKinds = Object.freeze({ bound: 'bound', linear: 'linear-bound', fact: 'mine-fact' });
  const evidenceKinds = new Set(['clue', 'triple', 'capacity', 'total', 'quad', 'clique']);
  const plainDerives = new Set(['clue-unit', 'triple-unit', 'triple-batch', 'quad-unit', 'quad-quota',
    'quad-overlap-quota', 'quad-diff-cover', 'quad-joint-quota', 'total-unit', 'total-partition',
    'clue-overlap-unit', 'clue-diff', 'conn-cut', 'clue-cut', 'corridor-unit', 'path-quota', 'path-split',
    'weighted-clue-unit', 'liar-clue-unit', 'liar-pair-unit', 'liar-pair-quota', 'liar-overlap-bound',
    'wall-unit', 'wall-group-cover', 'wall-position-cases', 'wall-flag-relay-cases', 'wall-run-transfer',
    'wall-overlap-fill', 'wall-layout-cases']);
  const plainConflicts = new Set(['assume-conflict', 'clue-conflict', 'triple-conflict', 'quad-conflict',
    'total-conflict', 'conn-conflict', 'outside-conflict', 'corridor-conflict', 'clue-diff-conflict', 'path-clue-conflict',
    'quad-quota-conflict', 'wall-conflict', 'liar-clue-conflict', 'liar-pair-conflict', 'weighted-clue-conflict']);
  function structureCopy(value, active = new WeakSet(), depth = 0, budget = { left: 100000 }) {
    if (!value || typeof value !== 'object') return value;
    if (depth > 64 || --budget.left < 0 || active.has(value)) throw new Error('Proof structure exceeds resource limit');
    active.add(value);
    const result = Array.isArray(value) || ArrayBuffer.isView(value)
      ? Array.from(value, x => structureCopy(x, active, depth + 1, budget))
      : Object.fromEntries(Object.entries(value).map(([k, v]) => [k, structureCopy(v, active, depth + 1, budget)]));
    active.delete(value); return result;
  }
  // Only these registered fields are logical references. Nested local tables
  // have their own space; clue IDs, coordinates and presentation data are not IDs.
  function describeStep(step) {
    try {
      if(step?.kind==='operator')return {kind:step.kind,variant:step.op,trust:'atomic',refs:step.premises||[],
        defines:(step.claims||[]).map(c=>({kind:'prop',id:c.id})),children:step.children||[]};
      const refs = [], defines = [], children = [];
      let visits = 0;
      const list = (value, fn) => { if (!Array.isArray(value)) throw new Error('Expected proof list'); value.forEach(fn); };
      function literal(kind, id, path, space, definition = false, implicit = false) {
        if (!Number.isSafeInteger(id) || id < (kind === 'wall-op' ? 0 : 1)) throw new Error('Invalid proof ID');
        const item = { kind, id, family: factFamilies[kind] || null, path: path && path.slice(),
          idPath: path && path.slice(), space: space.slice(), local: space.length > 0, implicit };
        (definition ? defines : refs).push(item);
      }
      function reference(ref, path, space, family) {
        if(ref?.kind==='layout-face'&&ref.from)reference(ref.from,[...path,'from'],space,family);
        if(ref?.kind==='layout-pack'||ref?.kind==='layout-face'){
          refs.push({kind:ref.kind,family:null,ref:structureCopy(ref),path:path.slice(),idPath:null,space:space.slice(),local:space.length>0});return;
        }
        if (!ref || typeof ref !== 'object' || Array.isArray(ref) || typeof ref.kind !== 'string')
          throw new Error('Invalid proof reference');
        const kind = wireKinds[ref.kind] || (factFamilies[ref.kind] ? ref.kind : null);
        if (kind) {
          if (family && factFamilies[kind] !== family) throw new Error('Cross-family proof reference');
          literal(kind, ref.id, [...path, 'id'], space);
          const item = refs.at(-1); item.path = path.slice(); item.wireKind = ref.kind;
          if (ref.scope !== undefined) item.scope = ref.scope;
        } else {
          if (!evidenceKinds.has(ref.kind)) throw new Error('Unknown evidence reference');
          refs.push({ kind: ref.kind, family: null, ref: structureCopy(ref), path: path.slice(),
            idPath: null, space: space.slice(), local: space.length > 0,
            ...(ref.scope !== undefined ? { scope: ref.scope } : {}) });
        }
      }
      function referenceValue(value, path, space, family) {
        if (Array.isArray(value)) list(value, (r, i) => reference(r, [...path, i], space, family));
        else reference(value, path, space, family);
      }
      function trace(value, path, space) {
        if (value === undefined) return;
        list(value, (t, i) => reference(t?.ref, [...path, i, 'ref'], space, 'bound'));
      }
      function routes(value, path, space) {
        if (value === undefined) return;
        list(value, (r, i) => trace(r?.trace, [...path, i, 'trace'], space));
      }
      function child(path, space, type, inheritFacts) {
        children.push({ path: path.slice(), space: space.slice(), type, inheritFacts });
      }
      function steps(value, path, space) {
        list(value, (s, i) => scan(s, [...path, i], space));
      }
      function conflict(cf, path, space) {
        if (!cf) return;
        if (!cf.type && cf.kind) { reference(cf, path, space, 'bound'); return; }
        if (cf.type === 'count-capacity-conflict') {
          const local = path.slice(); child(path, local, 'count-conflict', false);
          steps(cf.caps, [...path, 'caps'], local); reference(cf.from, [...path, 'from'], local, 'bound');
        } else if (cf.type === 'bound-conflict') reference(cf.from, [...path, 'from'], space, 'bound');
        else if (cf.type === 'bound-pair-conflict') {
          reference(cf.lower, [...path, 'lower'], space, 'bound'); reference(cf.upper, [...path, 'upper'], space, 'bound');
        } else if (!plainConflicts.has(cf.type)) throw new Error('Unknown proof conflict');
      }
      function node(value, path) {
        if (!value || value.scope !== undefined || value.imports !== undefined || value.assumptions !== undefined ||
            value.version !== undefined && value.version !== 1) throw new Error('Expected explicit v1 node');
        const local = path.slice(); child(path, local, 'proof', false);
        steps(value.steps, [...path, 'steps'], local); conflict(value.conflict, [...path, 'conflict'], local);
      }
      function relay(value, path) {
        const local = path.slice(); child(path, local, 'relay', false);
        steps(value?.caps, [...path, 'caps'], local); scan(value.group, [...path, 'group'], local);
        list(value.routes, (r, i) => {
          const p = [...path, 'routes', i]; trace(r.trace, [...p, 'trace'], local); trace(r.units, [...p, 'units'], local);
          if (r.cover) relay(r.cover, [...p, 'cover']);
        });
      }
      function scan(s, path, space) {
        if (!s || typeof s.kind !== 'string' || s.scope !== undefined || ++visits > 10000 || path.length > 128) throw new Error('Invalid proof step');
        const r = ruleOf(s), p = [...path, 'rule'];
        if (s.kind === 'lemma') { node(s.subproof, [...path, 'subproof']); return; }
        if (!r || typeof r.type !== 'string' || typeof s.rule !== 'object') throw new Error('Unknown step schema');
        if (factFamilies[s.kind]) literal(s.kind, s.id, [...path, 'id'], space, true);
        if (s.kind === 'bound') {
          if (![...bounds, ...legacyBounds].includes(r.type)) throw new Error('Unknown bound schema');
          referenceValue(r.from, [...p, 'from'], space, 'bound');
          if (r.type === 'source-cover') list(r.replacements, (x, i) => {
            const q = [...p, 'replacements', i];
            if (x.comparison) {
              referenceValue(x.comparison.lower, [...q, 'comparison', 'lower'], space, 'bound');
              referenceValue(x.comparison.upper, [...q, 'comparison', 'upper'], space, 'bound');
            }
            trace(x.trace, [...q, 'trace'], space);
          });
          if (r.type === 'implication-cap') trace(r.trace, [...p, 'trace'], space);
          if (r.type === 'joint-cap' && r.exclusion) {
            trace(r.exclusion.trace, [...p, 'exclusion', 'trace'], space);
            if (r.exclusion.conflict) reference(r.exclusion.conflict, [...p, 'exclusion', 'conflict'], space, 'bound');
          }
          if (r.type === 'group-switch') routes(r.routes, [...p, 'routes'], space);
          return;
        }
        if (s.kind === 'weighted-count') {
          if (r.type !== 'weighted-balance') throw new Error('Unknown weighted schema');
          list(r.subtract, (id, i) => literal(s.kind, id, [...p, 'subtract', i], space)); return;
        }
        if (s.kind === 'linear-bound') {
          if (r.type !== 'linear-combination') throw new Error('Unknown linear schema');
          referenceValue(r.from, [...p, 'from'], space, 'linear'); return;
        }
        if (s.kind === 'weighted-parity') {
          if (!['parity-transfer', 'parity-chain', 'parity-combination'].includes(r.type)) throw new Error('Unknown parity schema');
          if (r.type === 'parity-transfer') literal(s.kind, r.from, [...p, 'from'], space);
          return;
        }
        if (s.kind === 'mine-fact') {
          if (r.type === 'group-source') reference(r.from, [...p, 'from'], space, 'mine');
          else if (r.type === 'cover') {
            reference(r.cap, [...p, 'cap'], space, 'mine'); referenceValue(r.groups, [...p, 'groups'], space, 'mine');
          } else if (r.type === 'resolve') {
            literal(s.kind, r.group, [...p, 'group'], space); list(r.via, (id, i) => literal(s.kind, id, [...p, 'via', i], space));
          } else if (r.type === 'clue-comparison') {
            reference(r.small, [...p, 'small'], space, 'mine'); reference(r.large, [...p, 'large'], space, 'mine');
          } else throw new Error('Unknown mine schema');
          return;
        }
        if (s.kind !== 'derive') throw new Error('Unknown step kind');
        if (['count-fill', 'case-count-unit', 'triple-group-exclusion', 'triple-pack-exclusion',
          'triple-clique-exclusion', 'triple-forward-exclusion'].includes(r.type)) {
          referenceValue(r.from, [...p, 'from'], space, 'bound'); routes(r.routes, [...p, 'routes'], space); return;
        }
        if (r.type === 'triple-pivot-cases') {
          reference(r.from, [...p, 'from'], space, 'bound');
          list(r.cases, (c, i) => {
            const q = [...p, 'cases', i]; child(q, space, 'pivot', true);
            steps(c.steps, [...q, 'steps'], space); trace(c.finish, [...q, 'finish'], space);
          }); return;
        }
        if (r.type === 'triple-deficit-cover') {
          reference(r.from, [...p, 'from'], space, 'bound'); referenceValue(r.parts, [...p, 'parts'], space, 'bound');
          const local = [...p, 'saturation']; child(local, local, 'conditional-parts', false);
          list(r.parts, (_, i) => literal('bound', i + 1, null, local, true, true));
          trace(r.saturation, local, local); routes(r.routes, [...p, 'routes'], [...p, 'routes']); return;
        }
        if (['total-triple-capacity', 'triple-partition-pack', 'exact-group-cover', 'triple-pair-cover'].includes(r.type)) {
          const local = p.slice(), field = r.type === 'total-triple-capacity' ? 'caps' : 'premises';
          child(p, local, 'premises', false); steps(r[field], [...p, field], local);
          if (r.from) reference(r.from, [...p, 'from'], local, 'bound');
          if (r.type === 'triple-pair-cover') referenceValue(r.groups, [...p, 'groups'], local, 'bound');
          if (r.type === 'triple-partition-pack') {
            if (!r.cover || r.cover.type !== 'triple-pack-exclusion') throw new Error('Unknown partition cover');
            reference(r.cover.from, [...p, 'cover', 'from'], local, 'bound');
          }
          if (r.type === 'exact-group-cover') list(r.groups, (g, i) => trace(g.trace, [...p, 'groups', i, 'trace'], local));
          return;
        }
        if (r.type === 'triple-local-relay') { relay(r.cover, [...p, 'cover']); return; }
        if (['clue-overlap-cases', 'group-count-cases', 'cell-count-cases'].includes(r.type)) {
          if (r.type === 'group-count-cases') {
            const local = [...p, 'premises']; child(local, local, 'premises', false);
            steps(r.premises, local, local); reference(r.lower, [...p, 'lower'], local, 'bound');
            reference(r.upper, [...p, 'upper'], local, 'bound');
          }
          list(r.cases, (c, i) => {
            const q = [...p, 'cases', i]; child(q, q, 'count-case', false);
            literal('bound', 1, null, q, true, true); steps(c.steps, [...q, 'steps'], q);
            conflict(c.conflict, [...q, 'conflict'], q);
          }); return;
        }
        if (r.type === 'clue-exclusive-counts') {
          list(r.cases, (c, i) => {
            const q = [...p, 'cases', i]; child(q, q, 'exclusive-case', false);
            literal('bound', 1, null, q, true, true); steps(c.premises, [...q, 'premises'], q);
            trace(c.trace, [...q, 'trace'], q); if (c.conflict) reference(c.conflict, [...q, 'conflict'], q, 'bound');
          }); return;
        }
        if (r.type === 'clue-layout-cases') {
          for (const field of ['layouts', 'excluded']) list(r[field], (c, i) => {
            const q = [...p, field, i]; child(q, q, 'layout', false);
            trace(c.trace, [...q, 'trace'], q); if (c.conflict) reference(c.conflict, [...q, 'conflict'], q, 'bound');
          }); return;
        }
        if (r.type === 'clue-difference-capacity') { reference(r.cap, [...p, 'cap'], p, 'bound'); return; }
        if (r.type === 'wall-chain') {
          child(p, p, 'wall-ops', false);
          list(r.ops, (op, i) => {
            literal('wall-op', i, null, p, true, true);
            list(op.from, (id, j) => literal('wall-op', id, [...p, 'ops', i, 'from', j], p));
          }); return;
        }
        if (r.type === 'liar-count-chain') {
          child(p, p, 'liar-ops', false);
          list(r.ops, (op, i) => {
            literal('liar-op', i + 1, null, p, true, true);
            list(op.from, (ref, j) => {
              const q = [...p, 'ops', i, 'from', j];
              if (Number.isInteger(ref.step) === Number.isInteger(ref.clue)) throw new Error('Invalid liar ref');
              if (ref.step !== undefined) literal('liar-op', ref.step, [...q, 'step'], p);
              else refs.push({ kind: 'clue', family: null, ref: structureCopy(ref), path: q, idPath: null, space: p.slice(), local: true });
            });
          }); return;
        }
        if (!plainDerives.has(r.type)) throw new Error('Unknown derive schema');
      }
      scan(step, [], []);
      const r = ruleOf(step), trust = step?.kind === 'bound' && bounds.includes(r?.type) &&
        !(r.type === 'source-cover' && r.replacements.some(x => !x.comparison)) ||
        step?.kind === 'derive' && derivations.includes(r?.type) ? 'atomic' : 'legacy';
      return { kind: step.kind, variant: r?.type || step.kind, trust, refs, defines, children };
    } catch (_) { return null; }
  }
  function rebaseStep(step, offsets = {}, options = {}) {
    try {
      if (!offsets || typeof offsets !== 'object' || Array.isArray(offsets)) return null;
      if (!options || options.version !== undefined && options.version !== 1) return null;
      const delta = {};
      for (const [kind, family] of Object.entries(factFamilies)) {
        if (offsets[kind] !== undefined && offsets[family] !== undefined && offsets[kind] !== offsets[family]) return null;
        const value = offsets[family] !== undefined ? offsets[family] : offsets[kind] !== undefined ? offsets[kind] : 0;
        if (!Number.isSafeInteger(value) || value < 0) return null;
        delta[family] = value;
      }
      if (Object.keys(offsets).some(k => !Object.hasOwn(delta, k) && !Object.hasOwn(factFamilies, k))) return null;
      const result = structureCopy(step), info = describeStep(result);
      if (!info || result.kind==='operator' || result.scope !== undefined || result.version !== undefined && result.version !== 1 ||
          info.refs.some(r => r.scope !== undefined)) return null;
      for (const item of [...info.refs, ...info.defines]) {
        if (item.local || !item.family || !item.idPath) continue;
        const id = item.id + delta[item.family]; if (!Number.isSafeInteger(id)) return null;
        const path = item.idPath, parent = path.slice(0, -1).reduce((o, k) => o[k], result);
        parent[path.at(-1)] = id;
      }
      return result;
    } catch (_) { return null; }
  }
  const schemaRefs = step => describeStep(step)?.refs || null;
  const schemaDefines = step => describeStep(step)?.defines || null;
  const schemaChildren = step => describeStep(step)?.children || null;
  const registry = Object.freeze([...bounds, ...derivations].map(key => Object.freeze({ key, variant: key,
    trust: 'atomic', versions: Object.freeze(key === 'case-count-unit' ? [1] : [1, 2]),
    refs: schemaRefs, defines: schemaDefines,
    children: schemaChildren, inspect: inspectOperator, generate: generateOperators })).concat(
    [...legacyBounds, ...Object.keys(families), 'legacy-derive', 'source-cover-path',
      ...[...plainDerives].filter(key => !derivations.includes(key)), 'triple-group-exclusion', 'triple-pack-exclusion',
      'triple-clique-exclusion', 'triple-forward-exclusion', 'triple-pivot-cases', 'triple-deficit-cover',
      'total-triple-capacity', 'triple-partition-pack', 'exact-group-cover', 'triple-pair-cover', 'triple-local-relay',
      'clue-overlap-cases', 'group-count-cases', 'cell-count-cases', 'clue-exclusive-counts', 'clue-layout-cases',
      'clue-difference-capacity', 'wall-chain', 'liar-count-chain', 'lemma'].map(key => Object.freeze({
      key, variant: key, trust: 'legacy', versions: Object.freeze([1]), refs: schemaRefs,
      defines: schemaDefines, children: schemaChildren,
      inspect: inspectOperator, generate: null }))).concat([
    Object.freeze({ key: LOCAL_OPERATOR, variant: LOCAL_OPERATOR, trust: 'atomic', versions: Object.freeze([2]),
      refs: schemaRefs, defines: schemaDefines, children: schemaChildren,
      inspect: inspectOperator, generate: generateOperators })
  ]));
  return Object.freeze({ inspectOperator, generateOperators, generateExactPartitions, getConflict, checkConflict,proveOutside,proveGoalRecipe,proveTotalTripleCapacity,proveUniqueIntersection,oneMineProof,
    createConflictHandle, createPropagationHandle, countComplement, boundHolds, rebaseStep, describeStep, registry, createInspector, MAX_GROUP, proveLocalLayout, proveImplicationCover, proveClueCombination,
    LOCAL_OPERATOR, localClueSourceOperator });
});
