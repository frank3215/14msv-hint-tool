/* Pass small, named facts about shared cells from one [W] clue to another.
 * A certificate contains only clue references, prior fact references, and the
 * resulting predicates. Checking a card never calls SAT or the plan search. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintWallChain = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const uniq = a => [...new Set(a)].sort((a, b) => a - b);
  const pop = m => { let n = 0; for (; m; m &= m - 1) n++; return n; };
  const universe = cells => Array.from({ length: 2 ** cells.length }, (_, m) => m);
  const empty = { cells: [], masks: [0] };
  const MAX_BORDER = 6, MAX_CLUES = 10, MAX_CARDS = 24;
  const MAX_DEBITS = 4, MAX_BATCH = 8, MAX_COMBINATIONS = 256, MAX_REST_PAIRS = 32;
  const MAX_STRUCTURE_PAIRS = 24, MAX_STRUCTURE_USES = 384;
  const MAX_CONTACT_USES = 96;
  const pick = (from, to) => {
    const bits = to.map(c => from.includes(c) ? 1 << from.indexOf(c) : 0);
    return m => bits.reduce((v, b, i) => m & b ? v | (1 << i) : v, 0);
  };
  function join(a, b, cells) {
    const shared = a.cells.filter(c => b.cells.includes(c));
    const ka = pick(a.cells, shared), kb = pick(b.cells, shared);
    const pa = pick(a.cells, cells), pb = pick(b.cells, cells);
    const bs = new Map();
    for (const m of b.masks) {
      const key = kb(m);
      if (!bs.has(key)) bs.set(key, new Set());
      bs.get(key).add(pb(m));
    }
    const out = new Set();
    for (const m of a.masks) {
      const v = pa(m);
      for (const u of bs.get(ka(m)) || []) out.add(v | u);
    }
    return { cells, masks: [...out].sort((x, y) => x - y) };
  }
  function local(ctx, st, clue) {
    const ring = E.wallRing(ctx.N, ctx.N, clue.cell), cells = uniq(ring.filter(c => st[c] === -1));
    const p = pick(ring, cells);
    return { cells, masks: E.wallDomain(ring, clue.value, st).map(p) };
  }

  function sharedPair(ctx, st, ids) {
    if (!ctx.wall || ids.length !== 2 || ids[0] === ids[1]) return null;
    const clues = ids.map(id=>ctx.clues.find(c=>c.cell===id));
    if (clues.some(c=>!c)) return null;
    const rings = ids.map(id => E.wallRing(ctx.N, ctx.N, id));
    const shared = uniq(rings[0].filter(c => c >= 0 && rings[1].includes(c)));
    const cells = shared.filter(c=>st[c]===-1);
    return cells.length>=2 ? {ids,clues,rings,shared,cells} : null;
  }

  // Query every assignment of the (at most four) shared unknowns. A missing
  // row is UNSAT, not merely absent from sampled models. No target, third
  // clue, total, or other global constraint enters this local formula.
  function satProjection(ctx, st, {rings,clues,cells}, onSat, given = []) {
    const cnf = [], vars = new Map(uniq(rings.flat().filter(c=>c>=0)).map((c,i)=>[c,i+1]));
    const s = new E.SatSolver();
    s.nVars = vars.size;
    for (const [c,v] of vars) if (st[c]!==-1) s.addClause([st[c]===1?v:-v]);
    for (const cell of given) s.addClause([vars.get(cell)]);
    for (const {cell,value} of clues) E.addWallClue(cnf,ctx.N,ctx.N,cell,value);
    for (const cl of cnf) s.addClause(cl.map(l=>Math.sign(l)*vars.get(Math.abs(l)-1)));
    return universe(cells).filter(m=>{
      onSat?.();
      return s.solveAssume(cells.map((c,j)=>(m&(1<<j)?1:-1)*vars.get(c)));
    });
  }

  function discoverStructure(ctx, st, ids, onSat, domains) {
    const pair = sharedPair(ctx,st,ids);
    if (!pair) return [];
    const joint = satProjection(ctx,st,pair,onSat);
    if (!joint.length) return []; // an inconsistent pair supplies no facts
    const locals = pair.clues.map(c=>domains?.get(c.cell)||local(ctx,st,c));
    const facts = [];
    for (let subset=1; subset<1<<pair.cells.length; subset++) {
      const cells = pair.cells.filter((_,i)=>subset&(1<<i)), n = cells.length;
      if (n<2) continue;
      const observed = uniq(joint.map(pick(pair.cells,cells)));
      const single = locals.map(l=>uniq(l.masks.map(pick(l.cells,cells))));
      function add(f) {
        if (single.every(ms=>ms.some(m=>!allows(f,m)))) facts.push(f);
      }
      const counts = observed.map(pop), lo = Math.min(...counts), hi = Math.max(...counts);
      const count = (lo,hi)=>add({kind:'count',cells,lo,hi});
      if (lo) count(lo,n);
      if (hi<n) count(0,hi);
      if (lo && hi<n) count(lo,hi);
      if (n===2 && observed.length===2 && observed[0]===0 && observed[1]===3) add({kind:'same',cells});
      for (const mask of universe(cells)) {
        // A count already describes all-zero/all-one exclusions when
        // relevant. Keep only mixed patterns not excluded by a smaller subset.
        if (!mask || mask===(1<<n)-1 || observed.includes(mask)) continue;
        if (cells.every((_,i)=>observed.some(m=>!((m^mask)&~(1<<i))))) add({kind:'exclude',cells,mask});
      }
    }
    return facts.sort((a,b)=>factCost(a)-factCost(b));
  }

  const factCost = f=>f.cells.length + (f.kind==='exclude'?3:f.kind==='same'?0.5:f.lo>0&&f.hi<f.cells.length?0.25:0);

  function windowEnds(ring, span) {
    if (span.length === 8) return [];
    const i = ring.indexOf(span[0]);
    return [...new Set([ring[(i+7)&7], ring[(i+span.length)&7]])];
  }

  // For one remaining run, it must cover all remaining flags. A multi-run
  // clue can cover a flag with another run, except at this run's immediate ends.
  function runWindows(ring, length, read, only) {
    if (!Number.isInteger(length) || length<1 || length>8) return [];
    const flags = only ? ring.filter(c => read(c) === 1) : [], windows = [];
    for (let i=0; i<(length===8?1:8); i++) {
      const span = Array.from({length}, (_,j) => ring[(i+j)&7]);
      if (span.every(c => read(c) !== 0) && flags.every(c => span.includes(c)) &&
          windowEnds(ring,span).every(c => read(c) !== 1)) windows.push(span);
    }
    return windows;
  }

  // Bounds constrain how many cells this run occupies, independent of the
  // question asked downstream. Another run may cover cells outside these
  // windows, but never either immediate flank of the selected run.
  function placeWindows(ring, windows, limits, read, only = false) {
    let kept = windows;
    const stages = limits.map(({cells,lo,hi})=>{
      const removed = [];
      kept = kept.filter(span=>{
        const hits = span.filter(c => cells.includes(c)).length;
        if (lo <= hits && hits <= hi) return true;
        removed.push({span,hits}); return false;
      });
      return removed;
    });
    if (!kept.length) return {kept, stages, mines:[], ends:[], safe:[]};
    const mines = kept[0].filter(c=>read(c)===-1 && kept.every(w=>w.includes(c)));
    const flanks = kept.map(w=>windowEnds(ring,w)), ends = flanks[0].filter(c=>read(c)===-1 &&
      flanks.every(w=>w.includes(c)));
    const safe = only ? ring.filter(c=>read(c)===-1 && kept.every(w=>!w.includes(c))) : ends;
    return {kept, stages, mines, ends, safe};
  }

  function structurePlacements(ctx, st, structure, clue, account) {
    const {fact, shared} = structure;
    if (!clue?.value || fact.kind!=='count') return [];
    const id = clue.cell, ring = E.wallRing(ctx.N,ctx.N,id);
    if (!fact.cells.every(c=>ring.includes(c))) return [];
    const cap = account && {...account, cells: account.cells.filter(c=>ring.includes(c))};
    const flags = shared.filter(c=>st[c]===1 && ring.includes(c)), cells = uniq([...fact.cells,...flags]);
    const read = c=>c<0?0:st[c], lengths = [...String(clue.value)].map(Number), only = lengths.length===1;
    const total = E.wallCount(clue.value), options = [];
    for (const length of uniq(lengths).reverse()) {
      // A claim about one window is only useful for a distinguished length.
      if (lengths.indexOf(length)!==lengths.lastIndexOf(length) || cap && cap.need>=Math.min(length,cap.cells.length)) continue;
      const room = total-length;
      const lo = Math.max(0,fact.lo+flags.length-room), hi = Math.min(length,fact.hi+flags.length);
      if (!lo && hi===length) continue;
      const limits = [{cells,lo,hi}];
      if (cap) limits.push({cells:cap.cells,lo:0,hi:cap.need});
      const windows = runWindows(ring,length,read,only), placement = placeWindows(ring,windows,limits,read,only);
      if (placement.kept.length && placement.stages.every(s=>s.length))
        options.push({id, length, cap, only, room, flags, limits, ...placement});
    }
    return options;
  }

  const placesCell = (p, cell, value) => p && (value===1?p.mines:p.safe).includes(cell);
  const singleton = (cell,value) => ({kind:'count',cells:[cell],lo:value,hi:value});
  const exactCell = f => f.kind==='count' && f.cells.length===1 && f.lo===f.hi;
  const ringInfo = (ctx,clue) => ({clue,ring:E.wallRing(ctx.N,ctx.N,clue.cell),lengths:[...String(clue.value)].map(Number)});

  // A mine in a ring without singles needs one of its two neighbours.
  // Through the common edge it forms a pair in another ring without 2-runs.
  // A third ring bars one extension, so either the first neighbour or the
  // remaining extension must be a mine. None of the ring roles is size- or
  // direction-specific.
  function contactGeometry(st, a, b, anchor) {
    const i=a.ring.indexOf(anchor), j=b.ring.indexOf(anchor);
    if (i<0 || j<0 || a.lengths.some(k=>k<2) || b.lengths.includes(2) || Math.max(...b.lengths)<3) return [];
    return [-1,1].flatMap(dir=>{
      const through=a.ring[(i+dir+8)&7], escape=a.ring[(i-dir+8)&7];
      const d=b.ring[(j+1)&7]===through ? 1 : b.ring[(j+7)&7]===through ? -1 : 0;
      if (!d) return [];
      const blocked=b.ring[(j+2*d+8)&7], extension=b.ring[(j-d+8)&7];
      const sites=[anchor,through,escape,blocked,extension];
      return new Set(sites).size===sites.length && sites.slice(1).every(c=>st[c]===-1) ?
        [{anchor,through,escape,blocked,extension,cells:uniq([escape,extension])}] : [];
    });
  }

  const bars = (domain,a,b) => {
    if (!domain?.masks.length || !domain.cells.includes(a) || !domain.cells.includes(b)) return false;
    const pair=pick(domain.cells,[a,b]);
    return domain.masks.every(m=>pair(m)!==3);
  };

  function inspectContact(ctx,st,op,prior,domains) {
    const {anchor}=op, {fact}=op;
    if (!Number.isInteger(anchor) ||
        (st[anchor]===1 ? prior.length!==0 : st[anchor]!==-1 || prior.length!==1 ||
          !exactCell(prior[0]) || prior[0].cells[0]!==anchor || prior[0].lo!==1) ||
        op.clues.length!==3 || fact.kind!=='count' || fact.cells.length!==2 || fact.lo!==1 || fact.hi!==2) return null;
    const infos=op.clues.map(id=>ringInfo(ctx,ctx.clues.find(c=>c.cell===id)));
    const geometry=contactGeometry(st,infos[0],infos[1],anchor).find(w=>
      w.cells.every((c,i)=>c===fact.cells[i]) && bars(domains.get(op.clues[2]),w.through,w.blocked));
    if (!geometry) return null;
    // Join the first two rings without discarding anything the blocker can
    // still constrain, then check the claimed bound from the joined domains.
    const [a,b,c]=op.clues.map(id=>domains.get(id));
    const cells=uniq([...fact.cells,...(prior.length?[anchor]:[])]);
    const pair=join(a,b,uniq([...cells,...c.cells]).filter(i=>a.cells.includes(i)||b.cells.includes(i)));
    const joint=join(pair,c,cells);
    const pinned=pick(cells,[anchor]);
    const possible=joint.masks.filter(m=>!prior.length || pinned(m)===1);
    const observed=uniq(possible.map(pick(cells,fact.cells)));
    return observed.length && observed.every(m=>allows(fact,m)) ?
      {...geometry,ids:op.clues,clues:infos.map(r=>r.clue),after:observed} : null;
  }

  // Screen placements of one distinguished run. Outside that run the flanks
  // are empty and the other runs share a fixed remaining mine budget.
  function runDeduction(info, st, length, pins = [], bound = null) {
    const {ring,lengths}=info, total=E.wallCount(info.clue.value), room=total-length;
    if (lengths.filter(k=>k===length).length!==1 || pins.some(f=>!exactCell(f) || !ring.includes(f.cells[0])) ||
        bound && (bound.kind!=='count' || !bound.cells.every(c=>ring.includes(c)))) return null;
    const assigned=new Map(pins.map(f=>[f.cells[0],f.lo]));
    const read=c=>c<0?0:assigned.get(c)??st[c], flags=ring.filter(c=>read(c)===1);
    const windows=runWindows(ring,length,read,lengths.length===1), kept=[], removed=[];
    for (const span of windows) {
      const ends=windowEnds(ring,span), outside=flags.filter(c=>!span.includes(c));
      if (outside.length>room) continue;
      const free=ring.filter(c=>read(c)===-1 && !span.includes(c) && !ends.includes(c));
      if (outside.length+free.length<room) continue;
      const spare=room-outside.length;
      const hits=bound ? bound.cells.filter(c=>span.includes(c)||outside.includes(c)).length : 0;
      const sites=bound ? bound.cells.filter(c=>free.includes(c)) : [];
      const entry={span,ends,outside,free,spare,hits,sites,max:hits+Math.min(spare,sites.length)};
      if (bound && (entry.max<bound.lo || hits>bound.hi)) removed.push(entry);
      else kept.push(entry);
    }
    const always=test=>kept.length ? ring.filter(c=>read(c)===-1 && kept.every(p=>test(p,c))) : [];
    return {ring,lengths,length,room,flags,kept,removed,mines:always((p,c)=>p.span.includes(c)),
      safe:always((p,c)=>p.ends.includes(c)||(!p.spare&&!p.span.includes(c)))};
  }

  function inspectRun(ctx,st,op,log) {
    if (op.clues.length!==1 || !exactCell(op.fact)) return null;
    const cited=op.from.map(i=>log[i]), contacts=cited.filter(p=>p.contact);
    const pins=cited.filter(p=>!p.contact).map(p=>p.fact);
    if (contacts.length>1 || pins.length>1 || !cited.length) return null;
    const bound=contacts[0]?.fact, clue=ctx.clues.find(c=>c.cell===op.clues[0]);
    const info=ringInfo(ctx,clue), w=runDeduction(info,st,op.length,pins,bound);
    const cell=op.fact.cells[0], value=op.fact.lo;
    if (!placesCell(w,cell,value)) return null;
    const before=runDeduction(info,st,op.length,bound?pins:[],null);
    if (placesCell(before,cell,value) || bound && !w.removed.length) return null;
    return {...w,clue,pins,bound,boundRef:bound ? op.from[cited.indexOf(contacts[0])] : null,
      pinRef:pins.length ? op.from[cited.findIndex(p=>!p.contact)] : null};
  }

  function structureUse(ctx, st, structure, op) {
    if (!structure || !op.clues.length || op.clues.length > 2 ||
        op.fact.kind !== 'count' || op.fact.cells.length !== 1 || op.fact.lo !== op.fact.hi) return null;
    const [id, capId] = op.clues;
    if (structure.ids.includes(capId)) return null;
    const account = capId===undefined ? null : debitGroup(ctx,st,ctx.clues.find(c=>c.cell===capId));
    if (capId!==undefined && !account) return null;
    return structurePlacements(ctx,st,structure,ctx.clues.find(c=>c.cell===id),account)
      .find(p=>placesCell(p,op.fact.cells[0],op.fact.lo)) || null;
  }
  function group(domains, ids, cells) {
    const [a, b = empty] = ids.map(id => domains.get(id));
    const scope = uniq([...a.cells, ...b.cells]);
    return join(a, b, cells ? scope.filter(c => cells.includes(c)) : scope);
  }
  function validFact(f, st) {
    if (!Array.isArray(f?.cells) || !f.cells.length || f.cells.length > MAX_BORDER ||
        !f.cells.every((c, i) => Number.isInteger(c) && st[c] === -1 && (!i || c > f.cells[i - 1]))) return false;
    if (f.kind === 'count') return Number.isInteger(f.lo) && Number.isInteger(f.hi) &&
      f.lo >= 0 && f.lo <= f.hi && f.hi <= f.cells.length && (f.lo > 0 || f.hi < f.cells.length);
    if (f.kind === 'same') return f.cells.length === 2;
    return f.kind === 'exclude' && Number.isInteger(f.mask) && f.mask >= 0 && f.mask < 2 ** f.cells.length;
  }
  const allows = (f, m) => f.kind === 'count' ? f.lo <= pop(m) && pop(m) <= f.hi :
    f.kind === 'same' ? m === 0 || m === 3 : m !== f.mask;
  const isStructure = kind => kind==='shared-structure' || kind==='shared-middle'; // older certificates

  function structureWitness(ctx, st, op, domains) {
    if (op.from.length || op.fact.cells.length<2) return null;
    const pair = sharedPair(ctx,st,op.clues), {fact} = op;
    if (!pair || !fact.cells.every(c=>pair.cells.includes(c))) return null;
    const sides = pair.ids.map(id=>{
      const l = domains.get(id);
      return uniq(l.masks.map(pick(l.cells,pair.cells)));
    });
    const project = pick(pair.cells,fact.cells);
    if (op.kind==='shared-structure' && !sides.every(ms=>ms.some(m=>!allows(fact,project(m))))) return null;
    return {...pair, sides, fact, known:pair.shared.filter(c=>st[c]===1)};
  }

  // Only enumerate the variables actually mentioned by the premises and
  // conclusion; the local ring(s) are first projected on that same interface.
  function inspectOp(domains, op, facts) {
    const cells = uniq([...op.fact.cells, ...facts.flatMap(f => f.cells)]);
    if (cells.length > MAX_BORDER * 2) return null;
    const g = op.clues.length ? group(domains, op.clues, cells) : empty;
    // A fresh variable must occur in a premise. Do not equate absence with zero.
    if (op.fact.cells.some(c => !g.cells.includes(c) && !facts.some(f => f.cells.includes(c)))) return null;
    const gp = pick(cells, g.cells), good = new Set(g.masks);
    const out = pick(cells, op.fact.cells), tests = facts.map(f => [f, pick(cells, f.cells)]);
    const possible = [], kept = [];
    for (const m of universe(cells)) {
      if (!good.has(gp(m))) continue;
      const v = out(m); possible.push(v);
      const reject = tests.some(([f, p]) => !allows(f, p(m)));
      if (reject) continue;
      if (!allows(op.fact, v)) return null;
      kept.push(v);
    }
    return kept.length ? { before: uniq(possible), after: uniq(kept) } : null;
  }
  // Debit only UNKNOWN neighbours: flags (including shared flags) have already
  // been paid for by the board. No assignment of the remaining board is needed.
  function debitGroup(ctx, st, clue) {
    if (!clue) return null;
    const ring = E.wallRing(ctx.N, ctx.N, clue.cell), cells = uniq(ring.filter(c => st[c] === -1));
    const known = ring.filter(c => st[c] === 1).length, count = E.wallCount(clue.value), need = count - known;
    return cells.length && need >= 0 && need <= cells.length ? { id: clue.cell, cells, count, known, need } : null;
  }
  function remainder(ctx, st, groups, limit) {
    if (!Number.isInteger(ctx.total) || !groups.length || groups.length > limit) return null;
    const flags = st.reduce((n, v) => n + Number(v === 1), 0), used = new Set();
    let left = ctx.total - flags;
    for (const g of groups) {
      if (!g || g.cells.some(c => used.has(c))) return null;
      const { cells, need } = g;
      cells.forEach(c => used.add(c));
      left -= need;
    }
    const rest = Array.from(st.keys()).filter(c => st[c] === -1 && !used.has(c));
    return left >= 0 && left <= rest.length ? { flags, groups, rest, left } : null;
  }
  function projectRest(r, cells) {
    if (!r || !cells.every(c => r.rest.includes(c))) return null;
    return { cells, kind: 'count', lo: Math.max(0, r.left - (r.rest.length - cells.length)),
      hi: Math.min(r.left, cells.length) };
  }
  function inspect(ctx, st, rule) {
    if (!ctx.wall || !Array.isArray(rule?.ops) || !rule.ops.length || rule.ops.length > MAX_CARDS) return null;
    const domains = new Map(), log = [];
    for (const op of rule.ops) {
      if (!op || !validFact(op.fact, st) || !Array.isArray(op.clues) ||
          (op.kind !== undefined && !['remainder','structure-window','run-contact','run-window'].includes(op.kind) && !isStructure(op.kind)) ||
          op.clues.length > (op.kind === 'remainder' ? MAX_BATCH : op.kind==='run-contact' ? 3 : 2) ||
          !Array.isArray(op.from) || (!op.clues.length && !op.from.length) || op.from.length > MAX_CARDS ||
          new Set(op.clues).size !== op.clues.length || new Set(op.from).size !== op.from.length ||
          op.from.some(i => !Number.isInteger(i) || i < 0 || i >= log.length)) return null;
      if (op.kind === 'remainder') {
        if (op.from.length || op.fact.kind !== 'count') return null;
        const batch = op.clues.length > MAX_DEBITS;
        if (batch && (rule.ops.length !== 1 || op.fact.cells.length !== 1 || op.fact.lo !== 1 ||
            ctx.target?.value !== 1 || op.fact.cells[0] !== ctx.target.cell)) return null;
        const groups = op.clues.map(id => debitGroup(ctx, st, ctx.clues.find(c => c.cell === id)));
        const account = remainder(ctx, st, groups, batch ? MAX_BATCH : MAX_DEBITS);
        if (batch && (!account || account.left !== account.rest.length)) return null;
        const bounds = projectRest(account, op.fact.cells);
        if (!bounds || bounds.lo < op.fact.lo || bounds.hi > op.fact.hi) return null;
        log.push({ ...op, account, structure:null, window:null, contact:null, run:null }); continue;
      }
      for (const id of op.clues) if (!domains.has(id)) {
        const clue = ctx.clues.find(c => c.cell === id);
        if (!clue) return null;
        domains.set(id, local(ctx, st, clue));
      }
      const prior=op.from.map(i=>log[i].fact);
      if (op.kind==='run-contact') {
        const contact=inspectContact(ctx,st,op,prior,domains);
        if (!contact) return null;
        log.push({...op,contact,after:contact.after,structure:null,window:null,run:null});
        continue;
      }
      const result = inspectOp(domains, op, prior);
      if (!result) return null;
      const run=op.kind==='run-window' ? inspectRun(ctx,st,op,log) : null;
      if (op.kind==='run-window' && !run) return null;
      const structure = isStructure(op.kind) ? structureWitness(ctx,st,op,domains) : null;
      const window = op.from.length===1 ? structureUse(ctx,st,log[op.from[0]].structure,op) : null;
      if (isStructure(op.kind) && !structure || op.kind==='structure-window' && !window) return null;
      log.push({ ...op, ...result, structure, window, run, contact:null });
    }
    const f = log.at(-1).fact;
    return f.kind === 'count' && f.cells.length === 1 && f.lo === f.hi ?
      { log, conclusions: [{ cell: f.cells[0], val: f.lo }] } : null;
  }

  // Find short statements true of every feasible prefix which jointly exclude
  // the incompatible assignments for the next card. No target assumption is
  // written to the proof. 'exclude' is a last resort for a mixed implication.
  function separate(rel, bad) {
    let left = uniq(bad);
    if (!left.length) return [];
    const candidates = [], cells = rel.cells;
    for (let s = 1; s < 1 << cells.length; s++) {
      const group = cells.filter((_, i) => s & 1 << i), p = pick(cells, group);
      const observed = new Set(rel.masks.map(p)), counts = [...observed].map(pop);
      const lo = Math.min(...counts), hi = Math.max(...counts), n = group.length;
      function add(f, cost) {
        const rejects = new Set(left.filter(m => !allows(f, p(m))));
        if (rejects.size) candidates.push({ f, rejects, cost });
      }
      const count = (a, b) => add({ cells: group, kind: 'count', lo: a, hi: b }, 1 + n * 0.13 + Number(a > 0 && b < n && a !== b));
      if (lo === hi) count(lo, hi);
      else { if (lo) count(lo, n); if (hi < n) count(0, hi); }
      if (n === 2 && [...observed].every(v => v === 0 || v === 3)) add({ cells: group, kind: 'same' }, 1.2);
      if (n >= 2) for (const m of new Set(left.map(p))) if (!observed.has(m))
        add({ cells: group, kind: 'exclude', mask: m }, 1.4 + n * 0.4);
    }
    const chosen = [];
    while (left.length) {
      let best, score = 0;
      for (const c of candidates) {
        const n = left.reduce((s, m) => s + Number(c.rejects.has(m)), 0);
        if (n / c.cost > score) { best = c; score = n / c.cost; }
      }
      if (!best) return null;
      chosen.push(best.f);
      left = left.filter(m => !best.rejects.has(m));
    }
    return chosen;
  }

  function plans(ids, domains, target, two, width) {
    const n = ids.length, full = (1 << n) - 1, used = new Map();
    ids.forEach((id, j) => domains.get(id).cells.forEach(c => used.set(c, (used.get(c) || 0) | (1 << j))));
    const border = m => [...used].filter(([c, bits]) => (bits & m) && (c === target || (bits & ~m))).map(([c]) => c).sort((a,b) => a-b);
    const choices = ids.map((id, i) => ({ ids: [id], bits: 1 << i }));
    if (two) for (let i = 1; i < n; i++) for (let j = 0; j < i; j++) {
      if (domains.get(ids[i]).cells.some(c => domains.get(ids[j]).cells.includes(c)))
        choices.push({ ids: [ids[j], ids[i]], bits: 1 << i | 1 << j });
    }
    const paths = new Map([[0, [{ cost: 0, stages: [] }]]]);
    for (let m = 1; m <= full; m++) {
      const cells = border(m), next = [];
      if (cells.length > MAX_BORDER) continue;
      for (const g of choices) if ((m & g.bits) === g.bits) {
        for (const prev of paths.get(m ^ g.bits) || []) {
          const cost = prev.cost + 4 + cells.length ** 2 + (g.ids.length - 1) * 2;
          next.push({ cost, stages: [...prev.stages, { ids: g.ids, cells }] });
        }
      }
      if (next.length) paths.set(m, next.sort((a,b) => a.cost - b.cost).slice(0, width));
    }
    return paths.get(full) || [];
  }

  function makeChain(domains, stages, goal) {
    let rel = empty;
    const history = [];
    for (const { ids, cells } of stages) {
      const g = group(domains, ids, uniq([...rel.cells, ...cells]));
      history.push({ rel, g, ids });
      rel = join(rel, g, cells);
      if (!rel.masks.length) return null;
    }
    if (rel.cells.length !== 1 || rel.cells[0] !== goal.cell || rel.masks.length !== 1 || rel.masks[0] !== goal.value) return null;
    const ops = [], memo = new Map();
    function derive(i, fact) {
      const key = i + ':' + JSON.stringify(fact);
      if (memo.has(key)) return memo.get(key);
      if (i < 0 || ops.length >= MAX_CARDS) throw CUT;
      const { rel: prev, g, ids } = history[i];
      // One reverse projection picks the weakest useful input; the emitted cards
      // are then replayed in the ordinary, forward direction.
      const inputs = { cells: prev.cells, masks: universe(prev.cells) };
      const scope = uniq([...prev.cells, ...fact.cells]);
      const all = join(inputs, g, scope), prevBits = pick(scope, prev.cells), outBits = pick(scope, fact.cells);
      const needed = separate(prev, all.masks.filter(m => !allows(fact, outBits(m))).map(prevBits));
      if (!needed) throw CUT;
      let refs = needed.map(f => derive(i - 1, f));
      for (const j of refs) if (JSON.stringify(ops[j].fact) === JSON.stringify(fact)) { memo.set(key, j); return j; }
      let clues = ids.slice();
      const works = (cs, rs) => inspectOp(domains, { fact, clues: cs }, rs.map(j => ops[j].fact));
      for (const id of ids) {
        const cs = clues.filter(c => c !== id);
        if (works(cs, refs)) clues = cs;
      }
      for (const j of refs.slice()) {
        const rs = refs.filter(k => k !== j);
        if (works(clues, rs)) refs = rs;
      }
      if (!works(clues, refs) || ops.length >= MAX_CARDS) throw CUT;
      const j = ops.length; ops.push({ clues, from: refs, fact }); memo.set(key, j); return j;
    }
    let last;
    try { last = derive(stages.length - 1, { cells: [goal.cell], kind: 'count', lo: goal.value, hi: goal.value }); }
    catch (e) { if (e === CUT) return null; throw e; }
    const needed = new Set(), visit = i => { if (!needed.has(i)) { needed.add(i); ops[i].from.forEach(visit); } };
    visit(last);
    const order = [...needed].sort((a,b) => a-b);
    return order.map(i => ({ ...ops[i], from: ops[i].from.map(j => order.indexOf(j)) }));
  }
  const CUT = Symbol('bound');
  function remainderChain(ctx, st, goal, scopes, domains, load) {
    if (!Number.isInteger(ctx.total)) return null;
    const target = { cells: [goal.cell], kind: 'count', lo: goal.value, hi: goal.value };
    // Normalize only the arithmetic debit. Equal quotas can still describe
    // different layouts, so every original ring stays available for local use.
    const byQuota = new Map();
    for (const clue of ctx.clues) {
      const g = debitGroup(ctx, st, clue);
      if (!g) continue;
      const key = g.cells.join(',') + ':' + g.need;
      if (!byQuota.has(key) || g.id < byQuota.get(key).id) byQuota.set(key, g);
    }
    const groups = [...byQuota.values()].sort((a,b) => a.id-b.id);
    const focus = [...scopes.keys()].filter(id => scopes.get(id).includes(goal.cell));
    const op = (selected, fact) => ({ kind: 'remainder', clues: selected.map(g => g.id), from: [], fact });
    const outside = groups.filter(g => !g.cells.includes(goal.cell));
    function fullBatch() {
      if (goal.value !== 1 || !outside.length || outside.length > MAX_BATCH) return null;
      const batch = remainder(ctx, st, outside, MAX_BATCH);
      return batch && batch.left === batch.rest.length ? [op(outside, target)] : null;
    }
    if (outside.length > MAX_DEBITS) {
      const terminal = fullBatch();
      if (terminal) return terminal;
    }
    const pairs = [];
    let best = null, tried = 0;
    function tryDebits(selected) {
      const account = remainder(ctx, st, selected, MAX_DEBITS);
      if (!account) return;
      const singleton = projectRest(account, target.cells);
      if (singleton && singleton.lo === goal.value && singleton.hi === goal.value) { best = [op(selected, target)]; return; }
      if (best) return;
      for (const id of focus) {
        if (selected.some(g => g.id === id)) continue;
        const overlap = uniq(scopes.get(id).filter(c => account.rest.includes(c)));
        const subsets = universe(overlap).slice(1).sort((a,b) => pop(a) - pop(b));
        for (const mask of subsets) {
          const cells = overlap.filter((_,i) => mask & 1 << i);
          if (cells.length > MAX_BORDER) continue;
          const fact = projectRest(account, cells);
          if (!validFact(fact, st)) continue;
          load(id);
          const last = { clues: [id], from: [0], fact: target };
          if (inspectOp(domains, last, [fact])) { best = [op(selected, fact), last]; return; }
        }
        if (pairs.length >= MAX_REST_PAIRS || !singleton || account.rest.length > MAX_BORDER ||
            overlap.length !== account.rest.length) continue;
        const fact = projectRest(account, account.rest);
        for (const g of selected) {
          if (pairs.length >= MAX_REST_PAIRS) break;
          if (g.cells.some(c => scopes.get(id).includes(c)))
            pairs.push([op(selected, fact), { clues: [g.id, id], from: [0], fact: target }]);
        }
      }
    }
    // Charge every complete candidate, even overlapping ones. Each visited
    // prefix reaches a charged leaf (depth <= 4); no unmetered pruning pass.
    function choose(from, n, selected) {
      if (best?.length === 1 || tried >= MAX_COMBINATIONS) return;
      if (!n) { tried++; tryDebits(selected); return; }
      for (let i = from; i <= groups.length - n && tried < MAX_COMBINATIONS && best?.length !== 1; i++)
        choose(i+1, n-1, [...selected, groups[i]]);
    }
    for (let n = 1; n <= Math.min(groups.length, MAX_DEBITS); n++) choose(0,n,[]);
    // A smaller whole batch is already among the ordinary candidates unless
    // the cap cut them off. Never restart subset search to look for it.
    if (!best && tried === MAX_COMBINATIONS && outside.length <= MAX_DEBITS) best = fullBatch();
    if (best) return best;
    for (const [first, last] of pairs) {
      last.clues.forEach(load);
      if (inspectOp(domains, last, [first.fact])) return [first, last];
    }
    return null;
  }
  function prove(ctx, st, goal) {
    if (!ctx.wall || st[goal.cell] !== -1) return null;
    // Traverse geometry first. Do not enumerate layouts for unrelated clues.
    const byCell = new Map(), scopes = new Map(), clues = new Map(ctx.clues.map(c => [c.cell, c]));
    for (const c of ctx.clues) {
      const scope = E.wallRing(ctx.N, ctx.N, c.cell).filter(i => st[i] === -1);
      scopes.set(c.cell, scope);
      for (const i of scope) {
        if (!byCell.has(i)) byCell.set(i, []);
        byCell.get(i).push(c.cell);
      }
    }
    const ids = [], found = new Set(), queue = [goal.cell], reached = new Set(queue);
    for (let i = 0; i < queue.length; i++) for (const id of byCell.get(queue[i]) || []) {
      if (found.has(id)) continue;
      ids.push(id); found.add(id);
      for (const other of scopes.get(id)) if (!reached.has(other)) { reached.add(other); queue.push(other); }
    }
    const domains = new Map();
    const load = id => { if (!domains.has(id)) domains.set(id, local(ctx, st, clues.get(id))); };
    const step = ops => ({ kind: 'derive', rule: { type: 'wall-chain', ops }, conclusions: [{ cell: goal.cell, val: goal.value }] });
    const quota = remainderChain(ctx, st, goal, scopes, domains, load);
    if (quota) return step(quota);
    if (ids.length < 3) return null;
    let best, bestScore = Infinity;
    function tryGroup(selected, width = 4) {
      selected.forEach(load);
      for (const two of [true, false]) for (const p of plans(selected, domains, goal.cell, two, width)) {
        const ops = makeChain(domains, p.stages, goal);
        if (!ops) continue;
        const score = ops.reduce((s, op) => s + 1 + 0.06 * op.fact.cells.length +
          0.12 * Number(op.clues.length === 2) + (op.fact.kind === 'exclude' ? 0.2 : 0), 0);
        if (score < bestScore) { best = ops; bestScore = score; }
      }
    }
    if (ids.length <= MAX_CLUES) tryGroup(ids);
    if (best?.length >= 5 && ids.length <= 8) tryGroup(ids, 64);
    if (!best && ids.length > 3) {
      // A wide, connected evidence set can contain a much narrower proof.
      // Try connected triples anchored at the target before a bounded prefix.
      const neighbors = id => uniq(scopes.get(id).flatMap(c => byCell.get(c))).filter(j => j !== id);
      const seen = new Set();
      outer: for (const a of byCell.get(goal.cell) || []) for (const b of neighbors(a)) {
        for (const c of uniq([...neighbors(a), ...neighbors(b)])) {
          if (c === a || c === b) continue;
          const triple = uniq([a,b,c]), key = triple.join(',');
          if (seen.has(key)) continue;
          seen.add(key); tryGroup(triple);
          if (best || seen.size >= 64) break outer;
        }
      }
      if (!best && ids.length > MAX_CLUES) tryGroup(ids.slice(0, MAX_CLUES));
    }
    return best && step(best);
  }

  function proveStructure(ctx, st, goal, onSat) {
    if (!ctx.wall || st[goal.cell] !== -1) return null;
    const clues = ctx.clues.slice().sort((a,b) => a.cell-b.cell);
    if (clues.length<2) return null;
    const byId = new Map(clues.map(c=>[c.cell,c])), scopes = new Map(), byCell = new Map();
    for (const c of clues) {
      const cells = E.wallRing(ctx.N,ctx.N,c.cell).filter(i=>st[i]===-1);
      scopes.set(c.cell,cells);
      for (const i of cells) {
        if (!byCell.has(i)) byCell.set(i,[]);
        byCell.get(i).push(c.cell);
      }
    }
    const focus = byCell.get(goal.cell) || [], pairMap = new Map();
    for (const cell of uniq(focus.flatMap(id=>scopes.get(id)))) {
      const ids = byCell.get(cell);
      for (let i=0; i<ids.length; i++) for (let j=0; j<i; j++) {
        const a = ids[j], b = ids[i], key = a+':'+b;
        if (!pairMap.has(key)) pairMap.set(key,[a,b]);
      }
    }
    const score = ids=>ids.filter(id=>focus.includes(id)).length;
    const pairs = [...pairMap.values()].sort((a,b)=>score(b)-score(a));
    const domains = new Map(), ensure = id=>{
      if (!domains.has(id)) domains.set(id,local(ctx,st,byId.get(id)));
    };
    const accounts = new Map(clues.map(c=>[c.cell,debitGroup(ctx,st,c)]));
    const fact = { kind: 'count', cells: [goal.cell], lo: goal.value, hi: goal.value };
    const candidates = [], independent = new Map();
    function use(first, ids, window) {
      ids.forEach(ensure);
      const last = { ...(window?{kind:'structure-window'}:{}), clues:ids, from:[0], fact };
      const key = ids.slice().sort((a,b)=>a-b).join(',');
      if (!independent.has(key)) independent.set(key,!!inspectOp(domains,last,[]));
      if (independent.get(key) || !inspectOp(domains,last,[first.fact])) return null;
      const rule = { type:'wall-chain', ops:[first,last] }, checked = inspect(ctx,st,rule);
      return checked && {kind:'derive',rule,conclusions:checked.conclusions};
    }
    const neighbors = new Map(focus.map(id=>[id,uniq(scopes.get(id).flatMap(c=>byCell.get(c)))]));
    let queried = 0, attempts = 0;
    for (const ids of pairs) {
      const pair = sharedPair(ctx,st,ids);
      if (!pair) continue;
      if (queried++>=MAX_STRUCTURE_PAIRS) break;
      ids.forEach(ensure);
      for (const found of discoverStructure(ctx,st,ids,onSat,domains)) {
        const first = {kind:'shared-structure',clues:ids,from:[],fact:found};
        const receivers = focus.filter(id=>found.cells.some(c=>scopes.get(id).includes(c)));
        if (!receivers.length) continue;
        candidates.push({first,receivers});
        const structure = {...pair,fact:found};
        for (const id of receivers) {
          const clue = byId.get(id), positions = structurePlacements(ctx,st,structure,clue,null);
          if (!positions.length) continue;
          const proves = p=>placesCell(p,goal.cell,goal.value);
          if (positions.some(proves)) {
            const step = use(first,[id],true);
            if (step) return step;
            continue;
          }
          for (const third of neighbors.get(id)) {
            const a = accounts.get(third);
            if (!a || ids.includes(third) || third===id) continue;
            if (!structurePlacements(ctx,st,structure,clue,a).some(proves)) continue;
            const step = use(first,[id,third],true);
            if (step) return step;
          }
        }
      }
    }
    // Even where there is no simple window argument, the same named facts
    // can feed an ordinary local implication. Keep it a two-card proof.
    for (const {first,receivers} of candidates.sort((a,b)=>factCost(a.first.fact)-factCost(b.first.fact))) {
      for (const id of receivers) {
        if (attempts++>=MAX_STRUCTURE_USES) return null;
        const step = use(first,[id],false);
        if (step) return step;
      }
    }
    return null;
  }

  function proveContact(ctx,st,goal,onSat) {
    if (!ctx.wall || st[goal.cell]!==-1 || ctx.clues.length<3) return null;
    const infos=ctx.clues.map(c=>ringInfo(ctx,c));
    const byCell=new Map(), domains=new Map();
    for (const info of infos) for (const cell of info.ring) if (cell>=0) {
      if (!byCell.has(cell)) byCell.set(cell,[]);
      byCell.get(cell).push(info);
    }
    const load=({clue})=>{
      if (!domains.has(clue.cell)) domains.set(clue.cell,local(ctx,st,clue));
      return domains.get(clue.cell);
    };
    const goalFact=singleton(goal.cell,goal.value);
    const receivers=new Map(), visit=(info,mid,tail)=>{
      if (!receivers.has(info)) receivers.set(info,[]);
      receivers.get(info).push({mid,tail});
    };
    for (const info of byCell.get(goal.cell)||[]) visit(info,goalFact,null);
    // Look one ring farther back only when fixing a single cell creates a
    // readable placement deduction for the requested target.
    for (const info of byCell.get(goal.cell)||[]) for (const length of uniq(info.lengths).reverse()) {
      const plain=runDeduction(info,st,length);
      if (!plain || placesCell(plain,goal.cell,goal.value)) continue;
      for (const cell of info.ring) {
        if (cell<0 || st[cell]!==-1 || cell===goal.cell) continue;
        for (const value of [0,1]) {
          const mid=singleton(cell,value);
          if (!placesCell(runDeduction(info,st,length,[mid]),goal.cell,goal.value)) continue;
          for (const other of byCell.get(cell)||[]) if (other!==info)
            visit(other,mid,{kind:'run-window',clues:[info.clue.cell],length,fact:goalFact});
        }
      }
    }
    const anchors=new Map(), verifiedBounds=new Map();
    function proveAnchor(anchor, hints) {
      if (st[anchor]===1) return [];
      const ids=uniq(hints.map(a=>a.clue.cell)), key=anchor+':'+ids.join(',');
      if (!anchors.has(key)) {
        const fact=singleton(anchor,1);
        const nearby=byCell.get(anchor)||[];
        let ops;
        // Try a local single or pair before invoking the bounded chain planner.
        for (let width=1; width<=2&&!ops; width++) for (let i=0; i<nearby.length&&!ops; i++) {
          for (let j=0; j<(width===1?1:i); j++) {
            const group=width===1?[nearby[i]]:[nearby[j],nearby[i]];
            group.forEach(load);
            const op={clues:group.map(x=>x.clue.cell),from:[],fact};
            if (inspectOp(domains,op,[])) { ops=[op]; break; }
          }
        }
        if (!ops) {
          const proof=prove({...ctx,total:null,clues:hints.map(a=>a.clue)},st,{cell:anchor,value:1});
          if (proof?.rule.ops.length<=2) ops=proof.rule.ops;
        }
        anchors.set(key,ops??null);
      }
      return anchors.get(key);
    }
    let best=null, attempts=0;
    for (const [receiver,uses] of receivers) {
      const sources=new Map();
      for (const escape of receiver.ring) if (st[escape]===-1) for (const a of byCell.get(escape)||[]) {
        if (a.lengths.some(k=>k<2)) continue;
        const i=a.ring.indexOf(escape);
        if (!sources.has(a)) sources.set(a,new Set());
        for (const anchor of [a.ring[(i+1)&7],a.ring[(i+7)&7]])
          if (anchor>=0 && st[anchor]!==0) sources.get(a).add(anchor);
      }
      for (const [a,sites] of sources) for (const anchor of sites) {
        for (const b of byCell.get(anchor)) {
          if (a===b) continue;
          for (const w of contactGeometry(st,a,b,anchor)) {
            if (!w.cells.every(c=>receiver.ring.includes(c))) continue;
            const fact={kind:'count',cells:w.cells,lo:1,hi:2};
            const pins=st[anchor]===1?[]:[singleton(anchor,1)];
            const localPins=receiver.ring.includes(anchor)?pins:[];
            for (const length of uniq(receiver.lengths).reverse()) {
              const screened=runDeduction(receiver,st,length,localPins,fact);
              if (!screened?.removed.length) continue;
              const plain=runDeduction(receiver,st,length,localPins);
              const useful=uses.filter(({mid,tail})=>mid.cells[0]!==anchor &&
                (!best || (tail?3:2)<best.rule.ops.length) &&
                placesCell(screened,mid.cells[0],mid.lo) && !placesCell(plain,mid.cells[0],mid.lo));
              if (!useful.length) continue;
              for (const c of byCell.get(w.through)||[]) {
                if (c===a || c===b || !c.ring.includes(w.blocked) || !bars(load(c),w.through,w.blocked)) continue;
                if (attempts++>=MAX_CONTACT_USES) return best;
                const prefix=proveAnchor(anchor,[...new Set([a,b,c,receiver])]);
                if (!prefix) continue;
                const ids=[a,b,c].map(x=>x.clue.cell), key=[anchor,...ids,...fact.cells].join(',');
                if (!verifiedBounds.has(key)) {
                  const triple=[a,b,c];
                  const projected=satProjection(ctx,st,{cells:fact.cells,rings:triple.map(x=>x.ring),
                    clues:triple.map(x=>x.clue)},onSat,pins.map(f=>f.cells[0]));
                  verifiedBounds.set(key,projected.length>0 && !projected.includes(0));
                }
                if (!verifiedBounds.get(key)) continue;
                const from=prefix.length?[prefix.length-1]:[];
                const contact={kind:'run-contact',clues:ids,anchor,from,fact};
                for (const {mid,tail} of useful) {
                  const ops=[...prefix,contact,{kind:'run-window',clues:[receiver.clue.cell],length,
                    from:[...(localPins.length?from:[]),prefix.length],fact:mid}];
                  if (tail) ops.push({...tail,from:[ops.length-1]});
                  if (best && ops.length>=best.rule.ops.length) continue;
                  const rule={type:'wall-chain',ops}, checked=inspect(ctx,st,rule);
                  if (checked) best={kind:'derive',rule,conclusions:checked.conclusions};
                }
              }
            }
          }
        }
      }
    }
    return best;
  }
  // Extract a small sufficient statement from EACH named ring. Replace the
  // first ring with its statement before explaining the second; hence both
  // replacements together still imply the card. Used only for presentation.
  function reasons(ctx, st, op, prior) {
    const ds = op.clues.map(id => local(ctx, st, ctx.clues.find(c => c.cell === id)));
    const common = ds.length === 2 ? ds[0].cells.filter(c => ds[1].cells.includes(c)) : [];
    const scope = uniq([...op.fact.cells, ...prior.flatMap(f => f.cells), ...common]);
    if (scope.length > 12) return null;
    const gs = ds.map(d => join(d, empty, d.cells.filter(c => scope.includes(c))));
    const relations = gs.map(g => { const p = pick(scope, g.cells), allowed = new Set(g.masks);
      return m => allowed.has(p(m)); });
    const test = f => { const p = pick(scope, f.cells); return m => allows(f, p(m)); };
    const premises = prior.map(test), conclusion = test(op.fact);
    const bad = universe(scope).filter(m => !conclusion(m) && premises.every(ok => ok(m)));
    const out = [];
    for (let i = 0; i < gs.length; i++) {
      // A single visible ring has at most eight sites. This presentation pass
      // is independent of the six-cell budget for facts handed to the next card.
      const g = gs[i];
      const p = pick(scope, g.cells);
      const needed = separate(g, bad.filter(m => relations.every((ok,j) => j === i || ok(m))).map(p));
      if (!needed) return null;
      const checks = needed.map(test);
      relations[i] = m => checks.every(ok => ok(m));
      out.push(needed);
    }
    return out;
  }
  return { prove, proveStructure, proveContact, discoverStructure, inspect, isStructure, reasons, allows, runWindows, windowEnds, placeWindows };
});
