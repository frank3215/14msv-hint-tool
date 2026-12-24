/*
 * JS replica of hint-tool/backend/Program.cs (C# + native CSPCore solver).
 * Same algorithm, same candidate ordering, same output protocol:
 *   backbone (flip test) + per-target implicit hitting set (IHS) minimal evidence.
 * Two SAT engines:
 *   - default: engine.js SatSolver + CNF encodings (clues: exact sum==k;
 *     [C]: root + layered reachability; slow reference, ~30s);
 *   - opts.propagator: minisat_js.js FastSatSolver (VSIDS heap, Luby restarts,
 *     learned-clause DB reduction) + theory_conn.js [C] propagator via lazy
 *     clause generation (no [C] CNF). On the 14-clue board ~1.1s vs C# ~0.8-0.9s.
 *
 * Board rows: '.' unknown, digit clue, '?' known-safe, 'F' known-mine.
 * Cells in output are 0-based flat indices (r*N+c), same as the C# server.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./minisat_js.js'), require('./theory_conn.js'),require('./outside_rules.js'));
  } else {
    root.HintIhs = factory(root.HintEngine, root.HintMiniSat, root.HintConnTheory,root.HintOutside);
  }
})(typeof self !== 'undefined' ? self : this, function (E, MS, CT,Outside) {
'use strict';
const { SatSolver, encodeConstraints } = E;
const { FastSatSolver } = MS;

function buildCtx(N, rows, opts) {
  opts = opts || {};
  if((opts.p||opts.e)&&['p','e','wall','multi','liar','cancellation','cross'].filter(k=>opts[k]).length!==1)
    throw new Error('[P]、[E] 与其他数字读法不能同时解释线索');
  if (opts.wall && (opts.multi || opts.liar)) throw new Error('[W] 不能与 [M] 或 [L] 同时解释线索');
  if (opts.cancellation && (opts.multi || opts.liar || opts.wall))
    throw new Error('[N] 相消不能与 [M]、[L] 或 [W] 同时解释线索');
  if (opts.cross && (opts.multi || opts.liar || opts.wall || opts.cancellation || opts.domino))
    throw new Error('[X] 十字线不能与 [M]、[L]、[W]、[N] 或 [D] 同时解释线索');
  const n = N * N;
  const facts = new Int8Array(n).fill(-1);
  const cands = [];
  for (let r = 0; r < N; r++) {
    for (let c = 0; c < N; c++) {
      const ch = rows[r][c];
      const idx = r * N + c;
      const value = E.clueValue(ch, opts.wall);
      if (value >= 0) {
        facts[idx] = 0;
        cands.push({ kind: 'clue', cell: idx, value, multi: opts.multi === true, liar: opts.liar === true, wall: opts.wall === true,
          ...(opts.p?{p:true}:{}),...(opts.e?{e:true}:{}),
          cancellation: opts.cancellation === true, coloring: opts.coloring || 'checker',
          ...(opts.cross ? { cross: true, reach: Number.isInteger(opts.reach) && opts.reach > 0 ? opts.reach : 2 } : {}) });
      } else if (ch === '?') facts[idx] = 0;
      else if (ch === 'F') facts[idx] = 1;
      else if (ch !== '.') throw new Error('棋盘含无效线索');
    }
  }
  if (opts.conn !== false) cands.push({ kind: 'conn' });
  if (opts.outside) cands.push({ kind: 'outside' });
  if (opts.quad) cands.push({ kind: 'quad' });
  if (opts.triple) cands.push({ kind: 'triple' });
  if (opts.domino) cands.push({ kind: 'domino' });
  if(opts.snake)cands.push({kind:'snake'});
  if (opts.balance) cands.push({ kind: 'balance' });
  if (Number.isInteger(opts.total)) cands.push({ kind: 'total', value: opts.total });
  return { N, n, facts, cands, M: cands.length };
}

function popcount(x) { let c = 0; while (x) { x &= x - 1n; c++; } return c; }

// Exact port of Program.cs MinHittingSet (iterative deepening DFS).
function minHittingSet(sets, m) {
  let outMask = 0n;
  function dfs(chosen, count, limit) {
    let bestSet = 0n, bestCnt = m + 1;
    for (const sm of sets) {
      if (sm & chosen) continue;
      const pc = popcount(sm);
      if (pc < bestCnt) { bestCnt = pc; bestSet = sm; if (pc === 1) break; }
    }
    if (!bestSet) { outMask = chosen; return true; }
    if (count === limit) return false;
    let tmp = bestSet;
    while (tmp) {
      const bit = tmp & -tmp;
      tmp ^= bit;
      if (dfs(chosen | bit, count + 1, limit)) return true;
    }
    return false;
  }
  for (let k = 1; k <= m; k++) {
    if (dfs(0n, 0, k)) return outMask;
  }
  return 0n;
}

// Exact port of Program.cs CheckCandidate.
function checkCandidate(cd, model, N) {
  if (cd.kind === 'clue') return E.checkConstraint(cd, model, N);
  if (cd.kind === 'quad' || cd.kind === 'triple' || cd.kind === 'outside' || cd.kind === 'domino'||cd.kind==='snake'||cd.kind==='balance') return E.checkConstraint(cd, model, N);
  const mines = [];
  for (let i = 0; i < N * N; i++) if (model[i]) mines.push(i);
  if (cd.kind === 'total') return mines.length === cd.value;
  if (mines.length <= 1) return true;
  const seen = new Uint8Array(N * N);
  const st = [mines[0]];
  seen[mines[0]] = 1;
  let cnt = 1;
  while (st.length) {
    const v = st.pop(), r = (v / N) | 0, q = v % N;
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (dr === 0 && dc === 0) continue;
      const rr = r + dr, cc = q + dc;
      if (rr < 0 || rr >= N || cc < 0 || cc >= N) continue;
      const u = rr * N + cc;
      if (model[u] && !seen[u]) { seen[u] = 1; cnt++; st.push(u); }
    }
  }
  return cnt === mines.length;
}

/*
 * Same flow as Program.cs ComputeHints:
 *   1) backbone: solve(all) -> M; for each unknown cell, solve(all, flip) == UNSAT => backbone
 *   2) for each backbone target:
 *        model = solve(0, flip)
 *        loop: viol = violated candidates under model; add viol set;
 *              hs = minHittingSet(sets); test = solve(hs, flip)
 *              UNSAT => evidence; SAT => model = test, repeat
 */
function computeHintsJs(N, rows, opts = {}) {
  opts = opts || {};
  return solveContext(buildCtx(N, rows, opts), opts, false);
}
// All and only the cells forced by these facts and this particular evidence
// set. Do not search subsets or consult numbers outside the selected clues.
function computeBackbone(N, facts, constraints) {
  return solveContext({N, n:N*N, facts, cands:constraints, M:constraints.length},
    {propagator:true, outside:constraints.some(c=>c.kind==='outside')}, true);
}
function solveContext(c, opts, backboneOnly) {
  const t0 = Date.now();
  const {N, n, M} = c;
  const flags = c.cands.map((_, i) => 1n << BigInt(i));
  const allMask = (1n << BigInt(M)) - 1n;

  // Pre-encode each candidate constraint once (C# rebuilds the solver each call,
  // so we still clone all clauses per call below to keep the same cost profile).
  // With opts.propagator, [C] is NOT encoded: it runs as a theory propagator
  // (theory_conn.js), mirroring C#'s native ActiveVerticesConnected.
  const connTheory = (opts.propagator && CT && CT.makeConnTheory) ? CT.makeConnTheory(N) : null;
  const outsideTheory = opts.propagator && opts.outside ? Outside.makeOutsideTheory(N) : null;
  let varCount = n;
  const pre = c.cands.map(cd => {
    if (connTheory && cd.kind === 'conn') return null;
    if (outsideTheory && cd.kind === 'outside') return null;
    const e = encodeConstraints(N, [cd]);
    const offset = varCount - n;
    varCount += e.varCount - n;
    return { varCount, clauses: offset ? e.enc[0].map(cl => cl.map(l =>
      Math.abs(l) > n ? l + Math.sign(l) * offset : l)) : e.enc[0] };
  });
  const stats = { calls: 0, solveMs: 0, buildMs: 0, backboneCalls: 0, ihsIters: [], conflicts: 0, decisions: 0 };
  const useFast = !!opts.propagator; // MiniSat-style JS solver + theory propagator

  function solve(mask, flipCell, flipVal) {
    stats.calls++;
    const bits = [];
    let mv = n;
    let useConn = false, useOutside = false;
    for (let i = 0; i < M; i++) {
      if (mask & flags[i]) {
        if (pre[i] === null) { if(c.cands[i].kind==='outside')useOutside=true;else useConn = true; continue; }
        bits.push(i);
        if (pre[i].varCount > mv) mv = pre[i].varCount;
      }
    }
    const tb = Date.now();
    const s = useFast ? new FastSatSolver() : new SatSolver();
    s.nVars = mv;
    const pushClause = useFast ? (cl) => s.addClause(cl) : (cl) => s.clauses.push(cl.slice());
    if (useOutside) for (let r=0;r<N-1;r++) for(let col=0;col<N-1;col++) {
      const a=r*N+col+1,b=a+1,d=a+N,e=d+1;
      pushClause([a,-b,-d,e]); pushClause([-a,b,d,-e]);
    }
    for (let i = 0; i < n; i++) {
      if (c.facts[i] === 1) pushClause([i + 1]);
      else if (c.facts[i] === 0) pushClause([-(i + 1)]);
    }
    for (const i of bits) for (const cl of pre[i].clauses) pushClause(cl.slice());
    if (flipCell >= 0) pushClause([flipVal ? flipCell + 1 : -(flipCell + 1)]);
    s.theory = Outside.combineTheories(useConn?connTheory:null,useOutside?outsideTheory:null);
    const tbMs = Date.now() - tb;
    stats.buildMs += tbMs;

    const ts = Date.now();
    let out = null;
    if (s.ok && s.solve()) {
      out = new Uint8Array(n);
      for (let i = 0; i < n; i++) out[i] = s.val[i + 1] === 1 ? 1 : 0;
    }
    stats.solveMs += Date.now() - ts;
    if (useFast) { stats.conflicts += s.conflicts; stats.decisions += s.decisions; }
    return out;
  }

  // 1) backbone
  const tb0 = Date.now();
  const baseModel = solve(allMask, -1, -1);
  if (!baseModel) return { err: 'inconsistent', stats };
  const backbone = [];
  const variable = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    const r = (i / N) | 0, q = i % N;
    if (variable[i] || c.facts[r * N + q] !== -1) continue;
    stats.backboneCalls++;
    const fm = solve(allMask, i, 1 - baseModel[i]);
    if (!fm) backbone.push({ cell: i, value: baseModel[i] });
    else for (let j=i+1;j<n;j++) if (fm[j] !== baseModel[j]) variable[j]=1;
  }
  const tBackbone = Date.now() - tb0;
  if (backboneOnly) return {backbone, stats};

  // 2) per-target minimal evidence
  const hints = [];
  const unfound = [];
  const tTargets0 = Date.now();
  const targetMs = [];
  for (const { cell, value } of backbone) {
    const tt0 = Date.now();
    if (opts.verbose) console.error('[target] cell', cell, 'val', value);
    const flipLiteral = 1 - value;
    let model = solve(0n, cell, flipLiteral);
    if (!model) { unfound.push({ cell, value }); targetMs.push(Date.now() - tt0); continue; }
    const sets = [];
    const seenSets = new Set();
    let found = null, iters = 0;
    const maxIters = opts.maxIters || ((opts.quad || opts.domino) ? 1200 : 300);
    for (let iter = 0; iter < maxIters; iter++) {
      iters++;
      if (opts.verbose && iter % 10 === 0) console.error('  iter', iter, 'sets', sets.length, 'calls', stats.calls, 'ms', Date.now() - tt0);
      let viol = 0n;
      for (let ci = 0; ci < M; ci++) {
        if (!checkCandidate(c.cands[ci], model, N)) viol |= flags[ci];
      }
      if (viol && !seenSets.has(viol)) { seenSets.add(viol); sets.push(viol); }
      if (sets.length === 0) break;
      const hs = minHittingSet(sets, M);
      if (opts.verbose && iter < 12) console.error('   viol sz', popcount(viol), 'hs sz', popcount(hs), 'hs bits', hs.toString(2));
      if (!hs) break;
      const testModel = solve(hs, cell, flipLiteral);
      if (testModel === null) {
        const cost = popcount(hs);
        const ev = [];
        for (let ci = 0; ci < M; ci++) if (hs & flags[ci]) ev.push(ci);
        found = { cell, value, cost, evidence: ev };
        break;
      }
      model = testModel;
    }
    stats.ihsIters.push(iters);
    if (found) hints.push(found); else unfound.push({ cell, value });
    targetMs.push(Date.now() - tt0);
  }
  const tTargets = Date.now() - tTargets0;

  hints.sort((a, b) => a.cost !== b.cost ? a.cost - b.cost : a.cell - b.cell);

  // Same output protocol as Program.cs
  const lines = [];
  lines.push(`OK ${0} ${M} ${backbone.length}`);
  for (const h of hints) {
    const toks = h.evidence.map(ci => {
      const cd = c.cands[ci];
      return cd.kind === 'clue' ? `clue:${cd.cell}:${cd.value}` : (cd.kind === 'total' ? `total:${cd.value}` : cd.kind);
    });
    lines.push(`H ${h.cost} ${h.cell} ${h.value} ${toks.join(' ')}`);
  }
  for (const u of unfound) lines.push(`U ${u.cell} ${u.value}`);
  lines.push(`DONE ${Date.now() - t0}`);

  return {
    lines, hints, unfound, backbone, stats,
    timing: { totalMs: Date.now() - t0, backboneMs: tBackbone, targetsMs: tTargets, targetMs, solveMs: stats.solveMs, buildMs: stats.buildMs },
  };
}

return { computeHintsJs, computeBackbone, buildCtx, checkCandidate, minHittingSet };
});
