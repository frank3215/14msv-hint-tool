/*
 * 形式化提示理解器 / Formal proof generator for Minesweeper Variant [C] hints.
 *
 * Input: board facts (rows of '.', digit, '?', 'F'), hint evidence (subset of
 * key clues + optional [C]), and a target conclusion (cell is mine / safe).
 *
 * Output: a refutation proof tree. Every node starts from a refutation
 * assumption, applies only sound inference rules, and ends in an explicit
 * conflict:
 *   - clue-unit       : clue counting saturates (all remaining safe / all mine)
 *   - clue-diff       : two clue equations combined (bounds on set sums)
 *   - conn-cut        : [C] 8-connectivity: a cut vertex separating two known
 *                       mines must itself be a mine
 *   - clue-cut        : clue pigeonhole forces ">=1 mine" in a small group S,
 *                       and every other cell of S can only reach known mines
 *                       through x, so [C] forces x to be a mine (direct, no lemma)
 *   - conflict rules  : clue count contradiction, [C] disconnected known mines,
 *                       clue-pair infeasibility
 *   - lemma           : a local property discovered by SAT probing, followed by
 *                       its own complete refutation proof (find first, prove later)
 * SAT is used ONLY as an oracle to choose useful local properties / branching;
 * it never appears as a justification. verifyProof() re-checks every step
 * mechanically against the stated rules.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./minisat_js.js'), require('./theory_conn.js'));
  } else {
    root.HintProver = factory(root.HintEngine, root.HintMiniSat, root.HintConnTheory);
  }
})(typeof self !== 'undefined' ? self : this, function (E, MS, CT) {
  'use strict';
  const { FastSatSolver } = MS;
  const { makeConnTheory } = CT;
  const MINE = 1, SAFE = 0, UNK = -1;

  // ---------- basic helpers ----------
  function cellName(N, i) { return '(' + (Math.floor(i / N) + 1) + ',' + (i % N + 1) + ')'; }
  function cellsName(N, list) { return list.map(i => cellName(N, i)).join('、'); }
  function valText(v) { return v === MINE ? '雷' : '空'; }

  function buildAdj(N) {
    const n = N * N, adj = [];
    for (let i = 0; i < n; i++) {
      const r = Math.floor(i / N), c = i % N, list = [];
      for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
        if (!dr && !dc) continue;
        const rr = r + dr, cc = c + dc;
        if (rr >= 0 && rr < N && cc >= 0 && cc < N) list.push(rr * N + cc);
      }
      adj.push(list);
    }
    return adj;
  }

  function parseRows(N, rows) {
    const n = N * N, facts = new Int8Array(n).fill(UNK);
    for (let r = 0; r < N; r++) {
      const row = rows[r];
      for (let c = 0; c < N; c++) {
        const ch = row[c], i = r * N + c;
        if (ch >= '0' && ch <= '9') facts[i] = SAFE;
        else if (ch === '?') facts[i] = SAFE;
        else if (ch === 'F') facts[i] = MINE;
      }
    }
    return facts;
  }

  // ---------- rule primitives (shared by generator & verifier) ----------
  function clueInfo(st, c, adj) {
    let m = 0; const U = [];
    for (const j of adj[c.cell]) {
      if (st[j] === MINE) m++;
      else if (st[j] === UNK) U.push(j);
    }
    return { m, U };
  }

  function knownMinesArr(st) {
    const a = [];
    for (let i = 0; i < st.length; i++) if (st[i] === MINE) a.push(i);
    return a;
  }

  // connected components of the non-safe graph (unknown or known mine), optionally removing `skip`
  // (skip may be a single cell index, -1, or a Set of cell indices)
  function connComps(st, skip, adj, n) {
    let skipSet = null;
    if (skip instanceof Set) skipSet = skip;
    else if (typeof skip === 'number' && skip >= 0) { skipSet = new Set(); skipSet.add(skip); }
    const comp = new Int16Array(n).fill(-1);
    let cid = 0;
    for (let i = 0; i < n; i++) {
      if ((skipSet && skipSet.has(i)) || st[i] === SAFE || comp[i] >= 0) continue;
      const stack = [i]; comp[i] = cid;
      while (stack.length) {
        const u = stack.pop();
        for (const v of adj[u]) {
          if ((skipSet && skipSet.has(v)) || st[v] === SAFE || comp[v] >= 0) continue;
          comp[v] = cid; stack.push(v);
        }
      }
      cid++;
    }
    return comp;
  }

  // Naive exact-k cardinality encoding (sequential counter) for the SAT oracle's [R] total constraint.
  // Adds auxiliary variables after s.nVars and clauses for at-most-k over `lits`.
  function encodeAtMost(s, lits, k) {
    const m = lits.length;
    if (k < 0) return false;
    if (k >= m) return true;
    if (k === 0) { for (const l of lits) s.addClause([-l]); return true; }
    const base = s.nVars;
    const idx = (i, j) => base + i * k + j; // s[i][j], i=0..m-2, j=1..k
    s.nVars = base + (m - 1) * k;
    for (let i = 0; i <= m - 2; i++) {
      s.addClause([-lits[i], idx(i, 1)]);
      if (i >= 1) {
        for (let j = 2; j <= k; j++) s.addClause([-lits[i], -idx(i - 1, j - 1), idx(i, j)]);
        for (let j = 1; j <= k; j++) s.addClause([-idx(i - 1, j), idx(i, j)]);
      }
    }
    for (let i = 1; i <= m - 1; i++) s.addClause([-lits[i], -idx(i - 1, k)]);
    return true;
  }

  // Find a small subset S of `U` (size 2..3) whose removal separates two known mines.
  // Returns { S, pair } or null.
  function findCorridor(st, U, mines, adj, n) {
    const k = U.length;
    if (k < 2 || mines.length < 2) return null;
    const check = (S) => {
      const comp = connComps(st, new Set(S), adj, n);
      let a = mines[0], b = null;
      for (let i = 1; i < mines.length; i++) if (comp[mines[i]] !== comp[a]) { b = mines[i]; break; }
      return b == null ? null : { S, pair: [a, b] };
    };
    for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) {
      const r = check([U[i], U[j]]);
      if (r) return r;
    }
    if (k >= 3) {
      for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) for (let l = j + 1; l < k; l++) {
        const r = check([U[i], U[j], U[l]]);
        if (r) return r;
      }
    }
    return null;
  }

  // True iff there is an a-b path in the non-safe graph that uses at most (need-1)
  // cells of U\{x} for every spec (i.e. the path-case cover fails).
  function pathSplitCounterexample(st, a, b, specs, adj, n) {
    const k = specs.length;
    const caps = specs.map(s => s.need - 1);
    for (const c of caps) if (c < 0) return false;
    const key = (v, counts) => v + ':' + counts.join(',');
    const c0 = new Array(k).fill(0);
    const seen = new Set([key(a, c0)]);
    const q = [{ v: a, counts: c0 }];
    for (let head = 0; head < q.length; head++) {
      const cur = q[head];
      if (cur.v === b) return true;
      for (const nv of adj[cur.v]) {
        if (st[nv] === SAFE) continue;
        const nc = cur.counts.slice();
        let ok = true;
        for (let i = 0; i < k; i++) {
          if (specs[i].Uset.has(nv)) nc[i]++;
          if (nc[i] > caps[i]) { ok = false; break; }
        }
        if (!ok) continue;
        const kk = key(nv, nc);
        if (seen.has(kk)) continue;
        seen.add(kk);
        q.push({ v: nv, counts: nc });
      }
    }
    return false;
  }

  function diffInfo(st, c1, c2, adj) {
    const i1 = clueInfo(st, c1, adj), i2 = clueInfo(st, c2, adj);
    const r1 = c1.value - i1.m, r2 = c2.value - i2.m;
    const set2 = new Set(i2.U);
    const set1 = new Set(i1.U);
    const S = i1.U.filter(x => set2.has(x));
    const A = i1.U.filter(x => !set2.has(x));
    const B = i2.U.filter(x => !set1.has(x));
    const nA = A.length, nB = B.length, nS = S.length;
    const sMin = Math.max(0, r1 - nA, r2 - nB);
    const sMax = Math.min(nS, r1, r2);
    const feasible = sMin <= sMax;
    const forced = { A: null, B: null, S: null };
    if (feasible) {
      if (nA > 0) {
        if (r1 - sMax === nA) forced.A = MINE;
        else if (r1 - sMin === 0) forced.A = SAFE;
      }
      if (nB > 0) {
        if (r2 - sMax === nB) forced.B = MINE;
        else if (r2 - sMin === 0) forced.B = SAFE;
      }
      if (nS > 0) {
        if (sMin === nS) forced.S = MINE;
        else if (sMax === 0) forced.S = SAFE;
      }
    }
    return { c1, c2, m1: i1.m, m2: i2.m, r1, r2, A, B, S, nA, nB, nS, sMin, sMax, feasible, forced };
  }

  function slimDiff(d) {
    return {
      m1: d.m1, m2: d.m2, r1: d.r1, r2: d.r2,
      A: d.A.slice(), B: d.B.slice(), S: d.S.slice(),
      nA: d.nA, nB: d.nB, nS: d.nS, sMin: d.sMin, sMax: d.sMax,
      forced: { A: d.forced.A, B: d.forced.B, S: d.forced.S },
    };
  }

  // ---------- main proof search ----------
  function proveHint(input) {
    const tStart = Date.now();
    const N = input.N, n = N * N;
    const rows = Array.isArray(input.rows) ? input.rows.slice() : String(input.rows).trim().split(/\r?\n/);
    if (rows.length !== N || rows.some(r => r.length !== N)) return { ok: false, error: '盘面行格式不正确' };
    const facts = parseRows(N, rows);
    const clues = [];
    let conn = false, total = null;
    for (const ev of (input.evidence || [])) {
      if (ev.kind === 'clue') clues.push({ cell: ev.cell, value: ev.value });
      else if (ev.kind === 'conn') conn = true;
      else if (ev.kind === 'total' && Number.isInteger(ev.value)) total = ev.value;
    }
    if (total != null && (total < 0 || total > n)) return { ok: false, error: '[R] 总雷数超出范围' };
    const target = input.target;
    if (!target || target.cell == null || (target.value !== 0 && target.value !== 1)) {
      return { ok: false, error: '目标格无效' };
    }
    if (target.cell < 0 || target.cell >= n) return { ok: false, error: '目标格越界' };
    if (facts[target.cell] !== UNK) return { ok: false, error: '目标格在盘面事实中已是已知格' };
    for (const c of clues) if (facts[c.cell] !== SAFE) return { ok: false, error: '证据线索格不是已知安全格：' + cellName(N, c.cell) };

    const adj = buildAdj(N);
    const connTheory = conn ? makeConnTheory(N) : null;
    const clueCNF = clues.map(c => E.encodeConstraints(N, [{ kind: 'clue', cell: c.cell, value: c.value }]));
    let satVarCount = n;
    for (const e of clueCNF) if (e.varCount > satVarCount) satVarCount = e.varCount;
    const clueClauses = clueCNF.map(e => e.enc[0]);
    let satCalls = 0;

    // SAT oracle: returns a complete model satisfying state + evidence constraints, or null if UNSAT
    function satModel(st, extra) {
      satCalls++;
      const s = new FastSatSolver();
      s.nVars = satVarCount;
      for (let i = 0; i < n; i++) {
        if (st[i] === MINE) s.addClause([i + 1]);
        else if (st[i] === SAFE) s.addClause([-(i + 1)]);
      }
      if (extra) s.addClause([extra.val === MINE ? extra.cell + 1 : -(extra.cell + 1)]);
      for (const cls of clueClauses) for (const cl of cls) s.addClause(cl.slice());
      if (total != null) {
        let mfix = 0; const U = [];
        for (let i = 0; i < n; i++) {
          if (st[i] === MINE) mfix++;
          else if (st[i] === UNK) U.push(i + 1);
        }
        const need = total - mfix;
        if (need < 0 || need > U.length) return null;
        if (!encodeAtMost(s, U, need)) return null;
        if (!encodeAtMost(s, U.map(v => -v), U.length - need)) return null;
      }
      if (connTheory) s.theory = connTheory;
      if (!(s.ok && s.solve())) return null;
      const m = new Int8Array(n);
      for (let i = 0; i < n; i++) m[i] = s.val[i + 1] === 1 ? MINE : SAFE;
      return m;
    }

    // apply one inference rule; returns null if applied, 'none' if nothing applies, or a conflict object
    function applyOneRule(st, steps, record) {
      // 1) clue count conflicts
      for (const c of clues) {
        const info = clueInfo(st, c, adj);
        if (info.m > c.value) return { type: 'clue-conflict', clue: { cell: c.cell, value: c.value }, kind: 'too-many', m: info.m, u: info.U.length };
        if (info.m + info.U.length < c.value) return { type: 'clue-conflict', clue: { cell: c.cell, value: c.value }, kind: 'too-few', m: info.m, u: info.U.length };
      }
      const mines = knownMinesArr(st);
      // 2) [C] conflict: known mines in different non-safe components
      if (conn && mines.length >= 2) {
        const comp = connComps(st, -1, adj, n);
        const groups = new Map();
        for (const mc of mines) {
          const id = comp[mc];
          if (!groups.has(id)) groups.set(id, []);
          groups.get(id).push(mc);
        }
        if (groups.size >= 2) {
          const arr = [...groups.values()];
          return { type: 'conn-conflict', pair: [arr[0][0], arr[1][0]], groups: arr.map(g => g.slice()) };
        }
      }
      // 3) clue units
      for (const c of clues) {
        const info = clueInfo(st, c, adj);
        if (!info.U.length) continue;
        if (info.m === c.value) {
          const conclusions = info.U.map(cell => ({ cell, val: SAFE }));
          for (const x of conclusions) st[x.cell] = x.val;
          if (record) steps.push({
            kind: 'derive', conclusions,
            rule: { type: 'clue-unit', clue: { cell: c.cell, value: c.value }, mode: 'all-safe', m: info.m, u: info.U.length },
          });
          return null;
        }
        if (info.m + info.U.length === c.value) {
          const conclusions = info.U.map(cell => ({ cell, val: MINE }));
          for (const x of conclusions) st[x.cell] = x.val;
          if (record) steps.push({
            kind: 'derive', conclusions,
            rule: { type: 'clue-unit', clue: { cell: c.cell, value: c.value }, mode: 'all-mine', m: info.m, u: info.U.length },
          });
          return null;
        }
      }
      // 3b) [R] total mine count units / conflicts
      if (total != null) {
        let mt = 0; const Ut = [];
        for (let i = 0; i < n; i++) {
          if (st[i] === MINE) mt++;
          else if (st[i] === UNK) Ut.push(i);
        }
        if (mt > total) return { type: 'total-conflict', total, kind: 'too-many', m: mt, u: Ut.length };
        if (mt + Ut.length < total) return { type: 'total-conflict', total, kind: 'too-few', m: mt, u: Ut.length };
        if (Ut.length) {
          if (mt === total) {
            const conclusions = Ut.map(cell => ({ cell, val: SAFE }));
            for (const x of conclusions) st[x.cell] = x.val;
            if (record) steps.push({
              kind: 'derive', conclusions,
              rule: { type: 'total-unit', total, mode: 'all-safe', m: mt, u: Ut.length },
            });
            return null;
          }
          if (mt + Ut.length === total) {
            const conclusions = Ut.map(cell => ({ cell, val: MINE }));
            for (const x of conclusions) st[x.cell] = x.val;
            if (record) steps.push({
              kind: 'derive', conclusions,
              rule: { type: 'total-unit', total, mode: 'all-mine', m: mt, u: Ut.length },
            });
            return null;
          }
        }
      }
      // 4) [C] cut vertex separating known mines -> must be mine
      if (conn && mines.length >= 2) {
        for (let v = 0; v < n; v++) {
          if (st[v] !== UNK) continue;
          const comp = connComps(st, v, adj, n);
          let idA = -1, a = -1, b = -1;
          for (const mc of mines) {
            const id = comp[mc];
            if (idA < 0) { idA = id; a = mc; }
            else if (id !== idA) { b = mc; break; }
          }
          if (b >= 0) {
            st[v] = MINE;
            if (record) steps.push({
              kind: 'derive', conclusions: [{ cell: v, val: MINE }],
              rule: { type: 'conn-cut', cell: v, pair: [a, b] },
            });
            return null;
          }
        }
      }
      // 4a) [C] pigeonhole + cut: a clue forces "at least one mine" in a set S,
      // and every S\{x} cell can only reach known mines through x, so x must be mine.
      // (e.g. clue tells S={x,y} has >=1 mine, and y's only gate is x -> x is mine.)
      if (conn && mines.length >= 1) {
        for (const c of clues) {
          const info = clueInfo(st, c, adj);
          const need = c.value - info.m;
          if (need < 1 || info.U.length < 2) continue;
          for (const x of info.U) {
            const compX = connComps(st, x, adj, n);
            const Q = [];
            for (const y of info.U) {
              if (y === x) continue;
              let hasMine = false;
              for (const mc of mines) if (compX[mc] === compX[y]) { hasMine = true; break; }
              if (!hasMine) Q.push(y);
            }
            const S = [x].concat(Q);
            if (need > info.U.length - S.length) {
              st[x] = MINE;
              if (record) steps.push({
                kind: 'derive', conclusions: [{ cell: x, val: MINE }],
                rule: { type: 'clue-cut', clue: { cell: c.cell, value: c.value }, cell: x, S, m: info.m, u: info.U.length },
              });
              return null;
            }
          }
        }
      }
      // 4b) [C] bottleneck (multi-cell corridor) + clue bound
      // If a set S of the clue's unknown neighbours separates two known mines, then at
      // least one cell of S must be a mine (otherwise those mines are disconnected).
      if (conn && mines.length >= 2) {
        for (const c of clues) {
          const info = clueInfo(st, c, adj);
          if (info.U.length < 2) continue;
          if (info.m + 1 > c.value) {
            const cr = findCorridor(st, info.U, mines, adj, n);
            if (cr) return { type: 'corridor-conflict', clue: { cell: c.cell, value: c.value }, S: cr.S, pair: cr.pair, m: info.m, u: info.U.length };
            continue;
          }
          if (info.m + 1 === c.value && info.U.length > 2) {
            const cr = findCorridor(st, info.U, mines, adj, n);
            if (cr) {
              const Sset = new Set(cr.S);
              const conclusions = info.U.filter(x => !Sset.has(x)).map(cell => ({ cell, val: SAFE }));
              if (conclusions.length) {
                for (const x of conclusions) st[x.cell] = x.val;
                if (record) steps.push({
                  kind: 'derive', conclusions,
                  rule: { type: 'corridor-unit', clue: { cell: c.cell, value: c.value }, S: cr.S, pair: cr.pair, m: info.m, u: info.U.length },
                });
                return null;
              }
            }
          }
        }
      }
      // 5) two-clue difference bounds
      for (let i = 0; i < clues.length; i++) for (let j = i + 1; j < clues.length; j++) {
        const d = diffInfo(st, clues[i], clues[j], adj);
        if (!d.feasible) {
          return { type: 'clue-diff-conflict', c1: { cell: clues[i].cell, value: clues[i].value }, c2: { cell: clues[j].cell, value: clues[j].value }, info: slimDiff(d) };
        }
        const conclusions = [];
        for (const key of ['A', 'B', 'S']) {
          const v = d.forced[key];
          if (v === MINE || v === SAFE) for (const cell of d[key]) conclusions.push({ cell, val: v });
        }
        if (conclusions.length) {
          for (const x of conclusions) st[x.cell] = x.val;
          if (record) steps.push({
            kind: 'derive', conclusions,
            rule: { type: 'clue-diff', c1: { cell: clues[i].cell, value: clues[i].value }, c2: { cell: clues[j].cell, value: clues[j].value }, info: slimDiff(d) },
          });
          return null;
        }
      }
      return 'none';
    }

    function applyRulesToFixpoint(st, steps, record) {
      for (let guard = 0; guard < 10000; guard++) {
        const r = applyOneRule(st, steps, record);
        if (r === 'none') return null;
        if (r && r.type) return r;
      }
      return null;
    }

    // Discover a "path case split" (classification over all [C] mine-paths between two
    // known mines): every path must pass enough cells of U\\{x} for at least one clue,
    // so in every case clue c's remaining mines are used up outside x => x is safe.
    function findPathSplit(st, x) {
      if (st[x] !== UNK) return null;
      const cands = [];
      for (const c of clues) {
        const info = clueInfo(st, c, adj);
        if (!info.U.includes(x)) continue;
        const need = c.value - info.m;
        if (need < 1) continue;
        const outside = info.U.filter(v => v !== x);
        if (outside.length < need) continue;
        cands.push({ c, info, need, outside });
      }
      if (!cands.length) return null;
      const mines = knownMinesArr(st);
      if (mines.length < 2) return null;
      const trySubset = (subset) => {
        const specs = subset.map(cc => ({ Uset: new Set(cc.outside), need: cc.need }));
        for (let i = 0; i < mines.length; i++) for (let j = i + 1; j < mines.length; j++) {
          const a = mines[i], b = mines[j];
          if (pathSplitCounterexample(st, a, b, specs, adj, n)) continue;
          return {
            type: 'path-split',
            pair: [a, b],
            clues: subset.map(cc => ({ cell: cc.c.cell, value: cc.c.value, m: cc.info.m, need: cc.need, outside: cc.outside.slice() })),
          };
        }
        return null;
      };
      for (let sz = 1; sz <= Math.min(3, cands.length); sz++) {
        const combos = [];
        const rec = (start, picked) => {
          if (picked.length === sz) { combos.push(picked.slice()); return; }
          for (let i = start; i < cands.length; i++) { picked.push(i); rec(i + 1, picked); picked.pop(); }
        };
        rec(0, []);
        for (const ids of combos) {
          const r = trySubset(ids.map(i => cands[i]));
          if (r) return r;
        }
      }
      return null;
    }

    function tryDirectProof() {
      const st = facts.slice();
      const steps = [];
      for (let guard = 0; guard < 200; guard++) {
        if (st[target.cell] === target.value) return { assume: null, direct: true, steps };
        const r = applyOneRule(st, steps, true);
        if (r && r.type) return null;
        if (st[target.cell] === target.value) return { assume: null, direct: true, steps };
        if (r === 'none') {
          if (target.value !== SAFE || st[target.cell] !== UNK) return null;
          const ps = findPathSplit(st, target.cell);
          if (!ps) return null;
          st[target.cell] = SAFE;
          steps.push({ kind: 'derive', conclusions: [{ cell: target.cell, val: SAFE }], rule: ps });
        }
      }
      return null;
    }

    function countUnknown(st) { let k = 0; for (let i = 0; i < n; i++) if (st[i] === UNK) k++; return k; }

    // ---- minimal refutation search (DPLL-style case split, cost = proof cards) ----
    // Every state below is already UNSAT (the root assumption makes it so), so branching on
    // a cell is just a case split: prove the opposite branch as a lemma, then continue in
    // the main branch; minimise the total number of cards. A fast greedy proof is built
    // first as an upper bound / timeout fallback.
    const stats = { nodes: 0, lemmas: 0, satCalls: 0 };
    const TIME_BUDGET_MS = 350;
    const deadline = tStart + TIME_BUDGET_MS;
    let work = 0, timedOut = false;
    const WORK_LIMIT = 600000;
    const memo = new Map();

    const inClue = new Uint8Array(n);
    for (const c of clues) for (const j of adj[c.cell]) inClue[j] = 1;
    let candCells = [];
    for (let i = 0; i < n; i++) if (inClue[i]) candCells.push(i);
    if (!candCells.length) for (let i = 0; i < n; i++) candCells.push(i);

    function stateKey(st) {
      let s = '';
      for (let i = 0; i < n; i++) s += st[i] === UNK ? '.' : (st[i] === MINE ? '1' : '0');
      return s;
    }

    // Look-ahead score for a candidate split (cell = val): assumes the opposite branch is
    // refuted as a lemma, so estimate subproof cost by how far the rules get on it.
    function splitEstimate(st, cell, val) {
      const a = st.slice(); a[cell] = 1 - val;
      const sa = [];
      const cfa = applyRulesToFixpoint(a, sa, false);
      const estSub = 1 + sa.length + (cfa ? 1 : 8);
      const b = st.slice(); b[cell] = val;
      const sb = [];
      const cfb = applyRulesToFixpoint(b, sb, false);
      const estMain = sb.length + (cfb ? 1 : 5);
      let sc = 0;
      for (const c of clues) {
        for (const j of adj[c.cell]) if (j === cell) {
          let m = 0, u = 0;
          for (const q of adj[c.cell]) { const v = q === cell ? val : st[q]; if (v === MINE) m++; else if (v === UNK) u++; }
          if (m > c.value || m + u < c.value) sc += 20;
          else if (u === 0 || m === c.value || m + u === c.value) sc += 3;
          break;
        }
      }
      return 1 + estSub + estMain - sc;
    }

    function orderedCands(st) {
      const out = [];
      for (const cell of candCells) {
        if (st[cell] !== UNK) continue;
        out.push({ cell, val: SAFE, score: splitEstimate(st, cell, SAFE) });
        out.push({ cell, val: MINE, score: splitEstimate(st, cell, MINE) });
      }
      out.sort((a, b) => a.score - b.score || a.cell - b.cell);
      return out;
    }

    function overBudget() {
      if (timedOut) return true;
      if ((work++ & 63) === 0 && (Date.now() > deadline || work > WORK_LIMIT)) { timedOut = true; }
      return timedOut;
    }

    let rngState = 20261218;
    function rnd01() {
      rngState = (Math.imul(rngState, 1103515245) + 12345) & 0x7fffffff;
      return rngState / 0x7fffffff;
    }

    // Greedy refutation: pick a high-scoring split, recurse. Always returns a valid segment.
    // With `noisy` the candidate choice is randomised (multi-start search keeps the best).
    function greedyRefute(st0, cell, val, noisy) {
      const st = st0.slice();
      if (st[cell] !== UNK) {
        if (st[cell] !== val) return { cost: 2, steps: [], conflict: { type: 'assume-conflict', cell, val, actual: st[cell] } };
        return { cost: 1, steps: [], conflict: null };
      }
      st[cell] = val;
      const steps = [];
      const cf = applyRulesToFixpoint(st, steps, true);
      if (cf) return { cost: 1 + steps.length + 1, steps, conflict: cf };
      const cont = greedyStall(st, noisy);
      return { cost: 1 + steps.length + cont.cost, steps: steps.concat(cont.steps), conflict: cont.conflict };
    }

    function greedyStall(st, noisy) {
      const cands = orderedCands(st);
      if (noisy) {
        // pick randomly among the top few candidates (weighted toward better scores)
        cands.sort((a, b) => (a.score + (rnd01() - 0.5) * 4) - (b.score + (rnd01() - 0.5) * 4));
      }
      let chosen = null, chosenSub = null;
      for (const { cell, val } of cands) {
        const sub = greedyRefute(st, cell, 1 - val, noisy);
        if (sub && sub.conflict) { chosen = { cell, val }; chosenSub = sub; break; }
      }
      if (!chosen) throw new Error('search stalled unexpectedly');
      const { cell, val } = chosen, sub = chosenSub;
      const tmp = st.slice(); tmp[cell] = val;
      const stepsC = [];
      const cfC = applyRulesToFixpoint(tmp, stepsC, true);
      const lemmaStep = { kind: 'lemma', cell, val, source: 'split', subproof: { assume: { cell, val: 1 - val }, steps: sub.steps, conflict: sub.conflict } };
      if (cfC) {
        return { cost: 1 + sub.cost + stepsC.length + 1, steps: [lemmaStep].concat(stepsC), conflict: cfC };
      }
      const cont = greedyStall(tmp, noisy);
      return { cost: 1 + sub.cost + stepsC.length + cont.cost, steps: [lemmaStep].concat(stepsC, cont.steps), conflict: cont.conflict };
    }

    // Return an exact/optimised segment {cost, steps, conflict} within cap, or null.
    function refuteAssume(st0, cell, val, cap) {
      if (cap < 2 || overBudget()) return null;
      const st = st0.slice();
      if (st[cell] !== UNK) {
        if (st[cell] !== val) {
          return { cost: 2, steps: [], conflict: { type: 'assume-conflict', cell, val, actual: st[cell] } };
        }
        return { cost: 1, steps: [], conflict: null };
      }
      st[cell] = val;
      const steps = [];
      const cf = applyRulesToFixpoint(st, steps, true);
      if (cf) {
        const cost = 1 + steps.length + 1;
        return cost <= cap ? { cost, steps, conflict: cf } : null;
      }
      const rem = cap - 1 - steps.length;
      const cont = solveStall(st, rem);
      if (!cont) return null;
      return { cost: 1 + steps.length + cont.cost, steps: steps.concat(cont.steps), conflict: cont.conflict };
    }

    function solveStall(st, cap) {
      if (cap < 4 || overBudget()) return null;
      const key = stateKey(st);
      const m = memo.get(key);
      if (m) {
        if (m.res && m.res.cost <= cap) return m.res;
        if (m.failCap >= cap) return null;
      }
      const cands = orderedCands(st);
      let best = null;
      for (const { cell, val } of cands) {
        if (overBudget()) break;
        const budget = best ? best.cost - 1 : cap;
        if (budget < 4) break;
        const sub = refuteAssume(st, cell, 1 - val, budget - 2);
        if (!sub || sub.conflict == null) continue;
        const rem = budget - 1 - sub.cost;
        if (rem < 1) continue;
        const tmp = st.slice(); tmp[cell] = val;
        const stepsC = [];
        const cfC = applyRulesToFixpoint(tmp, stepsC, true);
        let segSteps, segConflict, contCost;
        if (cfC) {
          segSteps = stepsC; segConflict = cfC; contCost = stepsC.length + 1;
        } else {
          if (stepsC.length >= rem) continue;
          const cont = solveStall(tmp, rem - stepsC.length);
          if (!cont) continue;
          segSteps = stepsC.concat(cont.steps); segConflict = cont.conflict;
          contCost = stepsC.length + cont.cost;
        }
        const total = 1 + sub.cost + contCost;
        if (total <= budget) {
          const lemmaStep = {
            kind: 'lemma', cell, val, source: 'split',
            subproof: { assume: { cell, val: 1 - val }, steps: sub.steps, conflict: sub.conflict },
          };
          best = { cost: total, steps: [lemmaStep].concat(segSteps), conflict: segConflict };
        }
      }
      if (best) { memo.set(key, { res: best }); return best; }
      if (timedOut) return null;
      memo.set(key, { failCap: Math.max((m && m.failCap) || 0, cap) });
      return null;
    }

    function proveNode(state0, assumeLiteral) {
      stats.nodes++;
      // 1) deterministic greedy proof -> guaranteed fallback
      let best = greedyRefute(state0, assumeLiteral.cell, assumeLiteral.val, false);
      if (!best || !best.conflict) return null;
      let node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: best.steps, conflict: best.conflict };
      // 2) multi-start randomised greedy within a time slice: shrink the proof
      const multiEnd = Date.now() + Math.floor(TIME_BUDGET_MS * 0.55);
      for (let trial = 0; trial < 400 && Date.now() < multiEnd; trial++) {
        rngState = (rngState * 1103515245 + 12345 + trial * 7919) & 0x7fffffff;
        try {
          const cand = greedyRefute(state0, assumeLiteral.cell, assumeLiteral.val, true);
          if (cand && cand.conflict && cand.cost < best.cost) best = cand;
        } catch (e) { /* ignore bad trial */ }
      }
      node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: best.steps, conflict: best.conflict };
      // 3) exact search under the best bound with remaining time
      timedOut = false; work = 0;
      const improved = refuteAssume(state0, assumeLiteral.cell, assumeLiteral.val, best.cost - 1);
      if (improved && improved.conflict && improved.cost < best.cost) {
        node = { assume: { cell: assumeLiteral.cell, val: assumeLiteral.val }, steps: improved.steps, conflict: improved.conflict };
      }
      return node;
    }

    // SAT pre-check: evidence + negation of target must be UNSAT
    const rootAssume = { cell: target.cell, val: 1 - target.value };
    const pre = facts.slice(); pre[target.cell] = rootAssume.val;
    if (satModel(pre, null)) return { ok: false, error: '证据无法推出该结论：存在反例盘面' };

    // Prefer a direct (case-analysis) proof when possible; otherwise fall back to refutation.
    const directRoot = tryDirectProof();
    if (directRoot) {
      const dproof = {
        version: 1, mode: 'direct', N,
        rows: rows.map(r => String(r)),
        facts: Array.from(facts),
        clues: clues.map(c => ({ cell: c.cell, value: c.value })),
        conn,
        total: total == null ? null : total,
        target: { cell: target.cell, value: target.value },
        root: directRoot,
        stats: { nodes: 1, lemmas: 0, satCalls, ms: Date.now() - tStart },
      };
      const dv = verifyProof(dproof);
      dproof.verified = dv.ok;
      dproof.verifyErrors = dv.errors;
      if (!dv.ok) return { ok: false, error: '内部形式化校验失败：' + dv.errors.slice(0, 3).join('；'), proof: dproof };
      return { ok: true, proof: dproof };
    }

    const root0 = proveNode(facts, rootAssume);
    stats.satCalls = satCalls;
    let work2 = 0;
    (function countLem(nd, depth) {
      work2++;
      if (depth > 400 || work2 > 20000) return;
      for (const st of nd.steps) if (st.kind === 'lemma') { stats.lemmas++; countLem(st.subproof, depth + 1); }
    })(root0 || { steps: [] }, 0);
    const root = root0;
    if (!root) return { ok: false, error: '证明搜索超出限制（局面过大或规则不足）' };
    const proof = {
      version: 1, N,
      rows: rows.map(r => String(r)),
      facts: Array.from(facts),
      clues: clues.map(c => ({ cell: c.cell, value: c.value })),
      conn,
      total: total == null ? null : total,
      target: { cell: target.cell, value: target.value },
      root,
      stats: { nodes: stats.nodes, lemmas: stats.lemmas, satCalls, ms: Date.now() - tStart },
    };
    const v = verifyProof(proof);
    proof.verified = v.ok;
    proof.verifyErrors = v.errors;
    if (!v.ok) return { ok: false, error: '内部形式化校验失败：' + v.errors.slice(0, 3).join('；'), proof };
    return { ok: true, proof };
  }

  // ---------- proof verifier ----------
  function verifyProof(proof) {
    const errors = [];
    try {
      if (!proof || !proof.root) return { ok: false, errors: ['证明为空'] };
      const N = proof.N, n = N * N;
      const facts = Int8Array.from(proof.facts);
      const clues = (proof.clues || []).map(c => ({ cell: c.cell, value: c.value }));
      const conn = !!proof.conn;
      const total = (proof.total == null) ? null : proof.total;
      const adj = buildAdj(N);
      // basic sanity: clue cells must be safe facts
      for (const c of clues) if (facts[c.cell] !== SAFE) errors.push('证据线索格 ' + cellName(N, c.cell) + ' 不是已知安全格');
      if (facts[proof.target.cell] !== UNK) errors.push('目标格在盘面事实中应为未知格');
      const ctx = { N, n, clues, conn, total, adj, facts, target: proof.target };
      const st = facts.slice();
      if (proof.mode === 'direct' || (proof.root && proof.root.direct)) {
        if (proof.root.assume) errors.push('直接证明不应有根反设');
        const err = verifyDirectNode(ctx, proof.root, st, '根');
        if (err) errors.push(err);
      } else {
        const want = { cell: proof.target.cell, val: 1 - proof.target.value };
        if (!proof.root.assume || proof.root.assume.cell !== want.cell || proof.root.assume.val !== want.val) {
          errors.push('根反设与目标结论不互补');
        }
        const err = verifyNode(ctx, proof.root, st, '根');
        if (err) errors.push(err);
      }
    } catch (e) {
      errors.push('校验异常：' + ((e && e.message) || e));
    }
    return { ok: errors.length === 0, errors };
  }

  function verifySteps(ctx, steps, st, path) {
    if (!Array.isArray(steps)) return path + ': 缺少步骤列表';
    for (let k = 0; k < steps.length; k++) {
      const step = steps[k];
      const where = path + '·步骤' + (k + 1);
      if (step.kind === 'derive') {
        const err = verifyDerive(ctx, step, st);
        if (err) return where + ': ' + err;
        for (const c of step.conclusions) {
          if (c.cell < 0 || c.cell >= ctx.n || (c.val !== 0 && c.val !== 1)) return where + ': 结论无效';
          if (st[c.cell] !== UNK) return where + ': 结论格 ' + cellName(ctx.N, c.cell) + ' 已被赋值';
        }
        for (const c of step.conclusions) st[c.cell] = c.val;
      } else if (step.kind === 'lemma') {
        if (!step.subproof) return where + ': 引理缺少子证明';
        const sa = step.subproof.assume;
        if (!sa || sa.cell !== step.cell || sa.val !== (1 - step.val)) return where + ': 引理子证明反设与结论不互补';
        if (st[step.cell] !== UNK) return where + ': 引理格已被赋值';
        const subState = st.slice();
        subState[step.cell] = 1 - step.val;
        const serr = verifyNode(ctx, step.subproof, subState, where + '(引理' + cellName(ctx.N, step.cell) + ')');
        if (serr) return serr;
        st[step.cell] = step.val;
      } else return where + ': 未知步骤类型 ' + step.kind;
    }
    return null;
  }

  function verifyNode(ctx, node, state0, path) {
    const st = state0.slice();
    if (!node || !node.assume) return path + ': 缺少反设';
    const { cell, val } = node.assume;
    if (cell < 0 || cell >= ctx.n || (val !== 0 && val !== 1)) return path + ': 反设字面量无效';
    if (st[cell] !== UNK) {
      if (st[cell] === val) { /* redundant */ }
      else {
        if (node.conflict && node.conflict.type === 'assume-conflict' && (!node.steps || node.steps.length === 0)) return null;
        return path + ': 反设与当前赋值直接矛盾，但未以 assume-conflict 结束';
      }
    } else st[cell] = val;
    const stepErr = verifySteps(ctx, node.steps, st, path);
    if (stepErr) return stepErr;
    if (!node.conflict) return path + ': 证明节点未以矛盾结束';
    return verifyConflict(ctx, node.conflict, st, path);
  }

  function verifyDirectNode(ctx, node, state0, path) {
    if (!node || node.assume) return path + ': 直接证明节点格式无效';
    if (node.conflict) return path + ': 直接证明不应以矛盾结束';
    const st = state0.slice();
    const stepErr = verifySteps(ctx, node.steps, st, path);
    if (stepErr) return stepErr;
    if (st[ctx.target.cell] !== ctx.target.value) return path + ': 直接证明结束时未推出目标结论';
    return null;
  }

  function verifyDerive(ctx, step, st) {
    const { N, n, clues, conn, adj } = ctx;
    const rule = step.rule, concl = step.conclusions;
    if (!Array.isArray(concl) || !concl.length) return '步骤没有结论';
    if (rule.type === 'clue-unit') {
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      if (info.U.length === 0) return '线索没有未知邻格';
      const us = new Set(info.U);
      if (rule.mode === 'all-safe') {
        if (!(info.m === c.value)) return '线索实际未满足，不能推出其余格全为空';
        if (concl.length !== info.U.length) return '结论格数量与未知邻格数不符';
        for (const x of concl) {
          if (!us.has(x.cell)) return '结论格不是该线索的未知邻格';
          if (x.val !== SAFE) return '结论值应为空';
          us.delete(x.cell);
        }
        if (us.size) return '遗漏未知邻格';
        return null;
      }
      if (rule.mode === 'all-mine') {
        if (!(info.m + info.U.length === c.value)) return '线索实际未到“缺口等于未知格数”的状态';
        if (concl.length !== info.U.length) return '结论格数量与未知邻格数不符';
        for (const x of concl) {
          if (!us.has(x.cell)) return '结论格不是该线索的未知邻格';
          if (x.val !== MINE) return '结论值应为雷';
          us.delete(x.cell);
        }
        if (us.size) return '遗漏未知邻格';
        return null;
      }
      return '未知线索单元模式';
    }
    if (rule.type === 'total-unit') {
      if (ctx.total == null) return '证据中没有 [R] 总雷数约束';
      if (rule.total !== ctx.total) return '总雷数与证据不符';
      let mt = 0; const Ut = [];
      for (let i = 0; i < n; i++) {
        if (st[i] === MINE) mt++;
        else if (st[i] === UNK) Ut.push(i);
      }
      const us = new Set(Ut);
      if (concl.length !== Ut.length) return '结论格数量应为当前全部未知格';
      for (const x of concl) {
        if (!us.has(x.cell)) return '结论格不是当前未知格';
        if (rule.mode === 'all-safe' && x.val !== SAFE) return '结论值应为空';
        if (rule.mode === 'all-mine' && x.val !== MINE) return '结论值应为雷';
        us.delete(x.cell);
      }
      if (us.size) return '遗漏未知格';
      if (rule.mode === 'all-safe') {
        if (!(mt === ctx.total)) return '盘面已知雷数未达到总雷数，不能推出其余格全为空';
        return null;
      }
      if (rule.mode === 'all-mine') {
        if (!(mt + Ut.length === ctx.total)) return '已知雷数加未知格数不等于总雷数，不能推出未知格全为雷';
        return null;
      }
      return '未知总雷数单元模式';
    }
    if (rule.type === 'conn-cut') {
      if (!conn) return '未启用 [C] 限制';
      const v = rule.cell;
      if (concl.length !== 1 || concl[0].cell !== v || concl[0].val !== MINE) return '结论应为该格必为雷';
      if (st[v] !== UNK) return '该格不是未知格';
      const mines = knownMinesArr(st);
      if (mines.length < 2) return '已知雷少于 2 颗，无法用割点推出必雷';
      const comp0 = connComps(st, -1, adj, n);
      for (const m of mines) if (comp0[m] !== comp0[mines[0]]) return '当前已知雷在非安全图中已不连通（应直接判冲突）';
      const comp1 = connComps(st, v, adj, n);
      let a = rule.pair && rule.pair[0], b = rule.pair && rule.pair[1];
      if (a == null || b == null) {
        const ida = comp1[mines[0]]; a = mines[0]; b = mines.find(x => comp1[x] !== ida);
      }
      if (a == null || b == null || a === b) return '缺少分离见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return '见证格不是已知雷';
      if (comp1[a] === comp1[b]) return '去掉该格后见证雷仍连通，不是分离割点';
      return null;
    }
    if (rule.type === 'clue-cut') {
      if (!conn) return '未启用 [C] 限制';
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      const x = rule.cell;
      const S = Array.isArray(rule.S) ? rule.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return '鸽巢格组无效（至少 2 个不同格子）';
      if (!Sset.has(x)) return '结论格不在鸽巢格组中';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return '鸽巢格不是该线索的当前未知邻格';
      if (st[x] !== UNK) return '结论格不是未知格';
      const need = c.value - info.m;
      if (need < 1) return '线索已满足，无法推出鸽巢组至少一雷';
      if (!(need > info.U.length - S.length)) return '鸽巢格组之外的未知邻格足以容纳所需雷数，无法推出该组至少有一雷';
      const mines = knownMinesArr(st);
      if (mines.length < 1) return '没有已知雷作为连通见证';
      const compX = connComps(st, x, adj, n);
      for (const y of S) {
        if (y === x) continue;
        for (const mc of mines) {
          if (compX[mc] === compX[y]) return '格组中存在可经其他路径连到已知雷的格子，不能断定该格必为雷';
        }
      }
      if (concl.length !== 1 || concl[0].cell !== x || concl[0].val !== MINE) return '结论应为该格必为雷';
      return null;
    }
    if (rule.type === 'path-split') {
      if (!conn) return '未启用 [C] 限制';
      if (concl.length !== 1 || concl[0].val !== SAFE) return '结论应为某格必为空';
      const x = concl[0].cell;
      if (st[x] !== UNK) return '结论格不是未知格';
      const a = rule.pair && rule.pair[0], b = rule.pair && rule.pair[1];
      if (a == null || b == null || a === b) return '缺少连通路径两端的已知雷';
      if (st[a] !== MINE || st[b] !== MINE) return '路径端点不是已知雷';
      const rawClues = Array.isArray(rule.clues) ? rule.clues : [];
      if (!rawClues.length || rawClues.length > 4) return '分类讨论的线索数量无效';
      const specs = [];
      const seen = new Set();
      for (const rc of rawClues) {
        const c = clues.find(y => y.cell === rc.cell && y.value === rc.value);
        if (!c) return '分类讨论中的线索不在证据中';
        if (seen.has(c.cell)) return '分类讨论中的线索重复';
        seen.add(c.cell);
        const info = clueInfo(st, c, adj);
        if (!info.U.includes(x)) return '目标格不是该线索的未知邻格';
        const need = c.value - info.m;
        if (need < 1) return '线索已满足，无法推出目标格必为空';
        const outside = info.U.filter(v => v !== x);
        if (need > outside.length) return '线索所需雷数超过目标格以外的未知邻格数';
        specs.push({ Uset: new Set(outside), need });
      }
      let states = 1;
      for (const sp of specs) states *= sp.need;
      if (states > 200000) return '分类讨论状态过多，无法校验';
      if (pathSplitCounterexample(st, a, b, specs, adj, n)) return '存在一条连通路径在每个线索的（除目标格外）未知邻格中经过的格数都不足，分类讨论未覆盖所有路径';
      return null;
    }
    if (rule.type === 'corridor-unit') {
      if (!conn) return '未启用 [C] 限制';
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      const S = Array.isArray(rule.S) ? rule.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return '瓶颈格组无效（至少 2 个不同格子）';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return '瓶颈格不是该线索的当前未知邻格';
      const a = rule.pair && rule.pair[0], b = rule.pair && rule.pair[1];
      if (a == null || b == null || a === b) return '缺少分离见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return '见证格不是已知雷';
      const comp = connComps(st, Sset, adj, n);
      if (comp[a] === comp[b]) return '去掉瓶颈格组后见证雷仍连通，不构成瓶颈';
      if (!(info.m + 1 === c.value)) return '线索已有雷数与瓶颈组不匹配（需 已有雷数+1=线索值）';
      const rest = info.U.filter(x => !Sset.has(x));
      if (concl.length !== rest.length) return '结论格数量应为瓶颈组以外的全部未知邻格';
      const restSet = new Set(rest);
      for (const x of concl) {
        if (!restSet.has(x.cell)) return '结论格不在瓶颈组以外的未知邻格中';
        if (x.val !== SAFE) return '结论值应为空';
      }
      return null;
    }
    if (rule.type === 'clue-diff') {
      const c1 = clues.find(x => x.cell === rule.c1.cell && x.value === rule.c1.value);
      const c2 = clues.find(x => x.cell === rule.c2.cell && x.value === rule.c2.value);
      if (!c1 || !c2) return '线索不在证据中';
      if (c1.cell === c2.cell) return '两条线索不能相同';
      const d = diffInfo(st, c1, c2, adj);
      if (!d.feasible) return '两线索联立不可行（应作为冲突）';
      const expMap = new Map();
      for (const key of ['A', 'B', 'S']) {
        const v = d.forced[key];
        if (v === MINE || v === SAFE) for (const cell of d[key]) expMap.set(cell, v);
      }
      if (expMap.size === 0) return '该步并未强制任何格子';
      if (concl.length !== expMap.size) return '结论总量与线索联立可强制的格子数不符';
      for (const x of concl) {
        if (!expMap.has(x.cell)) return '结论格不在可强制集合中';
        if (expMap.get(x.cell) !== x.val) return '结论值与联立推导值不符';
      }
      return null;
    }
    return '未知规则类型 ' + rule.type;
  }

  function verifyConflict(ctx, cf, st, path) {
    const { N, n, clues, conn, adj } = ctx;
    if (!cf || !cf.type) return path + ': 缺少矛盾依据';
    if (cf.type === 'clue-conflict') {
      const c = clues.find(x => x.cell === cf.clue.cell && x.value === cf.clue.value);
      if (!c) return path + ': 冲突线索不在证据中';
      const info = clueInfo(st, c, adj);
      if (cf.kind === 'too-many') return info.m > c.value ? null : path + ': 线索实际没有超过雷数';
      if (cf.kind === 'too-few') return info.m + info.U.length < c.value ? null : path + ': 线索实际没有缺少雷数';
      return path + ': 未知线索冲突类型';
    }
    if (cf.type === 'conn-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const mines = knownMinesArr(st);
      if (mines.length < 2) return path + ': 已知雷少于 2 颗';
      const comp = connComps(st, -1, adj, n);
      let a = cf.pair && cf.pair[0], b = cf.pair && cf.pair[1];
      if (a == null || b == null) { a = mines[0]; b = mines.find(x => comp[x] !== comp[a]); }
      if (a == null || b == null || a === b) return path + ': 缺少不连通见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return path + ': 见证格不是已知雷';
      if (comp[a] === comp[b]) return path + ': 见证雷在非安全图中仍然连通';
      return null;
    }
    if (cf.type === 'total-conflict') {
      if (ctx.total == null) return path + ': 证据中没有 [R] 总雷数约束';
      if (cf.total !== ctx.total) return path + ': 总雷数与证据不符';
      let mt = 0, ut = 0;
      for (let i = 0; i < n; i++) { if (st[i] === MINE) mt++; else if (st[i] === UNK) ut++; }
      if (cf.kind === 'too-many') return mt > ctx.total ? null : path + ': 盘面已知雷数实际未超过总雷数';
      if (cf.kind === 'too-few') return mt + ut < ctx.total ? null : path + ': 盘面最多可放雷数实际未少于总雷数';
      return path + ': 未知总雷数冲突类型';
    }
    if (cf.type === 'corridor-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const c = clues.find(x => x.cell === cf.clue.cell && x.value === cf.clue.value);
      if (!c) return path + ': 冲突线索不在证据中';
      const info = clueInfo(st, c, adj);
      const S = Array.isArray(cf.S) ? cf.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return path + ': 瓶颈格组无效';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return path + ': 瓶颈格不是该线索的当前未知邻格';
      const a = cf.pair && cf.pair[0], b = cf.pair && cf.pair[1];
      if (a == null || b == null || a === b) return path + ': 缺少不连通见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return path + ': 见证格不是已知雷';
      const comp = connComps(st, Sset, adj, n);
      if (comp[a] === comp[b]) return path + ': 去掉瓶颈格组后见证雷仍连通';
      if (!(info.m + 1 > c.value)) return path + ': 线索尚有容纳瓶颈组雷的余量，不构成矛盾';
      return null;
    }
    if (cf.type === 'clue-diff-conflict') {
      const c1 = clues.find(x => x.cell === cf.c1.cell && x.value === cf.c1.value);
      const c2 = clues.find(x => x.cell === cf.c2.cell && x.value === cf.c2.value);
      if (!c1 || !c2) return path + ': 冲突线索不在证据中';
      const d = diffInfo(st, c1, c2, adj);
      return d.feasible ? path + ': 两线索联立实际可行' : null;
    }
    if (cf.type === 'assume-conflict') return null;
    return path + ': 未知冲突类型 ' + cf.type;
  }

  // ---------- visual proof renderer (figures + letter tags, no coordinates) ----------
  function escHtml(s) {
    return String(s).replace(/[&<>"']/g, m => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[m]));
  }

  function baseChar(proof, i) {
    const row = proof.rows[Math.floor(i / proof.N)];
    return row[i % proof.N];
  }

  function evidenceSet(proof) {
    const st = new Set();
    for (const c of proof.clues) st.add(c.cell);
    return st;
  }

  // Each card assigns its own letters starting from A, in the order the cards introduce
  // the cells (earlier = more important). A cell is not forced to keep a letter across cards.
  function labeler(cells) {
    const map = new Map();
    for (const c of cells) {
      if (c == null || map.has(c)) continue;
      const k = map.size;
      map.set(c, String.fromCharCode(65 + (k % 26)) + (k >= 26 ? String(Math.floor(k / 26)) : ''));
    }
    return {
      map,
      of: (c) => {
        if (!map.has(c)) {
          const k = map.size;
          map.set(c, String.fromCharCode(65 + (k % 26)) + (k >= 26 ? String(Math.floor(k / 26)) : ''));
        }
        return map.get(c);
      },
    };
  }

  // Render one miniature board figure of `state`.
  function renderFigure(proof, state, opts) {
    opts = opts || {};
    const N = proof.N;
    const evSet = evidenceSet(proof);
    const letters = opts.letters || new Map();
    const clueBadges = opts.clueBadges || new Map();
    const useCells = opts.useCells || new Set();
    const newCells = opts.newCells || new Set();
    const badCells = opts.badCells || new Set();
    const focusCells = opts.focusCells || new Set();
    const cutsetCells = opts.cutsetCells || new Set();
    const sharedCells = opts.sharedCells || new Set();
    const routeMask = new Map();
    if (opts.routeSets) {
      opts.routeSets.forEach((set, idx) => {
        for (const c of set) routeMask.set(c, (routeMask.get(c) || 0) | (1 << idx));
      });
    }
    const assumedSet = new Set(opts.assumedCells || []);
    // Bottleneck "≥1" regions. If a region's cells form a filled axis-aligned rectangle
    // (e.g. a 2x1 pair), draw one big purple "≥1" overlay; otherwise outline each cell.
    const rawRegions = [];
    if (opts.cutsetRegions) for (const reg of opts.cutsetRegions) rawRegions.push(reg);
    if (cutsetCells.size) rawRegions.push([...cutsetCells]);
    const seenReg = new Set();
    const regionCells = new Set();
    const regionRects = [];
    // "groupRegions" are pigeonhole groups shown as a purple "≥1" box even when a member
    // cell has just been assigned (e.g. clue-cut: S={A,B} has ≥1 mine, and A just became a mine).
    for (const grp of (opts.groupRegions || [])) {
      if (!grp || grp.length < 2) continue;
      const cells = grp.slice();
      const key = cells.slice().sort((a, b) => a - b).join(',');
      if (seenReg.has(key)) continue;
      seenReg.add(key);
      let r0 = N, r1 = -1, c0 = N, c1 = -1;
      for (const c of cells) {
        const r = Math.floor(c / N), cc = c % N;
        if (r < r0) r0 = r; if (r > r1) r1 = r;
        if (cc < c0) c0 = cc; if (cc > c1) c1 = cc;
      }
      if ((r1 - r0 + 1) * (c1 - c0 + 1) === cells.length) regionRects.push({ r0, r1, c0, c1, label: null });
      else for (const c of cells) regionCells.add(c);
    }
    const cutsetLabels = opts.cutsetLabels || new Map(); // sorted-cell-key -> single group letter
    const groupBadge = new Map();
    for (const reg of rawRegions) {
      if (!reg || reg.length < 2) continue;
      const cells = reg.filter(c => state[c] === UNK);
      if (cells.length !== reg.length) continue; // region resolved/changed: stop showing it
      const key = cells.slice().sort((a, b) => a - b).join(',');
      if (seenReg.has(key)) continue;
      seenReg.add(key);
      const label = cutsetLabels.get(key) || null;
      let r0 = N, r1 = -1, c0 = N, c1 = -1;
      for (const c of cells) {
        const r = Math.floor(c / N), cc = c % N;
        if (r < r0) r0 = r; if (r > r1) r1 = r;
        if (cc < c0) c0 = cc; if (cc > c1) c1 = cc;
      }
      if ((r1 - r0 + 1) * (c1 - c0 + 1) === cells.length) regionRects.push({ r0, r1, c0, c1, label });
      else {
        for (const c of cells) regionCells.add(c);
        if (label) groupBadge.set(cells.slice().sort((a, b) => a - b)[0], label);
      }
    }
    let html = `<div class="pfig" style="grid-template-columns:repeat(${N},1fr)">`;
    for (let i = 0; i < N * N; i++) {
      const ch = baseChar(proof, i);
      const st = state[i];
      let cls = 'pc', txt = '';
      if (ch >= '0' && ch <= '9') {
        txt = ch; cls += evSet.has(i) ? ' hl' : ' known';
      } else if (ch === '?') {
        txt = '?'; cls += ' q';
      } else if (ch === 'F') {
        txt = '⚑'; cls += ' flag';
      } else if (st === MINE) {
        txt = '雷'; cls += ' mine';
      } else if (st === SAFE) {
        txt = '空'; cls += ' safe';
      } else {
        txt = ''; cls += ' blank';
      }
      if (opts.targetCell === i) {
        cls += ' target';
        if (st === UNK) txt = '!';
      }
      if (opts.comps && opts.comps.has(i)) cls += ' pcomp' + (opts.comps.get(i) % 4);
      if (sharedCells.has(i)) cls += ' shared';
      if (routeMask.has(i)) {
        const m = routeMask.get(i);
        for (let j = 0; j < 4; j++) if (m & (1 << j)) cls += ' rt' + (j + 1);
      }
      if (regionCells.has(i)) cls += ' cutset';
      if (useCells.has(i)) cls += ' use';
      if (focusCells.has(i)) cls += ' focus';
      if (newCells.has(i)) cls += ' new';
      if (badCells.has(i)) cls += ' bad';
      if (assumedSet.has(i)) cls += ' assumed';
      let badges = '';
      if (clueBadges.has(i)) badges += `<span class="pbadge c">${escHtml(clueBadges.get(i))}</span>`;
      let letter = letters.get(i);
      if (letter == null && groupBadge.has(i)) letter = groupBadge.get(i);
      if (letter != null) badges += `<span class="pbadge">${escHtml(letter)}</span>`;
      const rr = Math.floor(i / N) + 1, cc = i % N + 1;
      html += `<div class="${cls}" style="grid-row:${rr};grid-column:${cc}">${badges}${escHtml(txt)}</div>`;
    }
    for (const rect of regionRects) {
      const labHtml = rect.label ? `<span class="pcutletter">${escHtml(rect.label)}</span>` : '';
      html += `<div class="pcutset" style="grid-row:${rect.r0 + 1}/${rect.r1 + 2};grid-column:${rect.c0 + 1}/${rect.c1 + 2}">${labHtml}<span class="pcutcnt">≥1</span></div>`;
    }
    return html + '</div>';
  }

  function cardHtml(fig, text, cls) {
    return `<div class="pstep${cls ? ' ' + cls : ''}"><div class="pstep-fig">${fig}</div><div class="pstep-text">${text}</div></div>`;
  }

  function lettersList(cells, lab) {
    return cells.map(c => `<b>${escHtml(lab.of(c))}</b>`).join('、');
  }

  function minePairRef(a, b, assumedCells, lab, targetCell) {
    const La = lab.of(a), Lb = lab.of(b);
    const aAs = assumedCells.indexOf(a) >= 0, bAs = assumedCells.indexOf(b) >= 0;
    if (!aAs && !bAs) return `已知雷 <b>${escHtml(La)}</b> 与 <b>${escHtml(Lb)}</b>`;
    const desc = (c, L, as) => {
      if (!as) return `已知雷 <b>${escHtml(L)}</b>`;
      return (c === targetCell ? '反设为雷的目标格' : '假设为雷的') + ` <b>${escHtml(L)}</b>`;
    };
    return `${desc(a, La, aAs)} 与 ${desc(b, Lb, bAs)}`;
  }

  function renderDeriveCard(proof, step, stateBefore, assumedCells, regions) {
    const rule = step.rule, concl = step.conclusions;
    const stateAfter = stateBefore.slice();
    for (const c of concl) stateAfter[c.cell] = c.val;
    const opts = {
      newCells: new Set(concl.map(c => c.cell)),
      assumedCells,
      targetCell: proof.target.cell,
      cutsetRegions: (regions || []).slice(),
    };
    let text = '';
    if (rule.type === 'clue-unit') {
      const lab = labeler(concl.map(c => c.cell));
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      const list = lettersList(concl.map(c => c.cell), lab);
      if (rule.mode === 'all-safe') {
        text = `由圈出的线索 ${rule.clue.value}：其邻格中已有 ${rule.m} 颗雷，恰好满足线索，因此其余 ${rule.u} 个未知邻格 ${list} 必为空。`;
      } else {
        text = `由圈出的线索 ${rule.clue.value}：其邻格中已知 ${rule.m} 颗雷，还需 ${rule.clue.value - rule.m} 颗但只剩 ${rule.u} 个未知邻格，因此 ${list} 必${concl.length > 1 ? '全' : ''}为雷。`;
      }
    } else if (rule.type === 'total-unit') {
      const lab = labeler(concl.map(c => c.cell));
      opts.letters = lab.map;
      const list = lettersList(concl.map(c => c.cell), lab);
      if (rule.mode === 'all-safe') {
        text = `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，恰好达到总雷数，因此其余 ${rule.u} 个未知格 ${list} 全为空。`;
      } else {
        text = `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，还差 ${rule.total - rule.m} 颗但只剩 ${rule.u} 个未知格，因此 ${list} 全为雷。`;
      }
    } else if (rule.type === 'conn-cut') {
      const v = rule.cell, a = rule.pair[0], b = rule.pair[1];
      const lab = labeler([v, a, b]);
      opts.letters = lab.map;
      const Lv = lab.of(v);
      text = `由 [C] 八连通：若 <b>${escHtml(Lv)}</b> 为空，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 将分属两个不同的非安全连通块——所有能把它们连起来的路径都必须经过 <b>${escHtml(Lv)}</b>，除此格之外已无其他通路；故 <b>${escHtml(Lv)}</b> 必为雷。`;
    } else if (rule.type === 'clue-cut') {
      const x = rule.cell, S = rule.S;
      const others = S.filter(y => y !== x);
      const lab = labeler([x, ...others]);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      opts.groupRegions = (opts.groupRegions || []).concat([S]);
      const Lx = lab.of(x);
      const Slist = lettersList(S, lab);
      const othersList = lettersList(others, lab);
      const need = rule.clue.value - rule.m;
      const outside = rule.u - S.length;
      text = `由圈出的线索 ${rule.clue.value}：邻格还需 ${need} 颗雷，而组外只剩 ${outside} 个未知邻格、最多放 ${outside} 颗，故 ${Slist} 中至少有一格是雷；而 ${othersList} 若要连到其他已知雷，所有通路都必须经过 <b>${escHtml(Lx)}</b>。因此无论这组里的雷落在哪一格，由 [C] 八连通都要求 <b>${escHtml(Lx)}</b> 必为雷。`;
    } else if (rule.type === 'path-split') {
      const x = concl[0].cell, a = rule.pair[0], b = rule.pair[1];
      const lab = labeler([x, a, b]);
      const Lx = lab.of(x);
      opts.letters = lab.map;
      opts.useCells = new Set(rule.clues.map(rc => rc.cell));
      opts.clueBadges = new Map(rule.clues.map((rc, i) => [rc.cell, String.fromCharCode(0x2460 + i)]));
      opts.routeSets = rule.clues.map(rc => rc.outside || []);
      const labels = ['情况一', '情况二', '情况三', '情况四'];
      const parts = rule.clues.map((rc, i) => {
        const badge = String.fromCharCode(0x2460 + i);
        const title = labels[i] || ('情况' + (i + 1));
        return `${title}：若路径在线索${badge}（数值 ${rc.value}；其邻格还缺 ${rc.need} 颗雷）的未知邻格（除目标格 <b>${escHtml(Lx)}</b> 外）中经过至少 ${rc.need} 格，则这些格全是雷，已用完线索${badge}所需的 ${rc.need} 颗雷，故 <b>${escHtml(Lx)}</b> 必为空；`;
      });
      const tints = ['蓝色', '橙色', '青色', '紫色'];
      const rangeNote = rule.clues.length <= 4
        ? `（图中${rule.clues.map((rc, i) => tints[i] + '框').join('、')}分别圈出各线索的未知邻格，目标格 <b>${escHtml(Lx)}</b> 除外；重合处为双色框。）`
        : '';
      text = `分类讨论（按 [C] 连通路径）：由 [C] 八连通，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 之间必有一条由雷组成的连通路径。无论这条路径怎么走，必有以下至少一种情况成立：<br>${parts.join('<br>')}<br>每种情况都推出 <b>${escHtml(Lx)}</b> 必为空，故 <b>${escHtml(Lx)}</b> 必为空。${rangeNote}`;
    } else if (rule.type === 'corridor-unit') {
      const S = rule.S, a = rule.pair[0], b = rule.pair[1];
      const GP = '__GROUP__';
      const lab = labeler([GP, a, b, ...concl.map(c => c.cell)]);
      const Lg = lab.of(GP);
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      opts.cutsetRegions = (regions || []).concat([S]);
      opts.cutsetLabels = new Map([[S.slice().sort((x, y) => x - y).join(','), Lg]]);
      const restList = lettersList(concl.map(c => c.cell), lab);
      text = `由 [C] 八连通：若瓶颈组 <b>${escHtml(Lg)}</b>（紫色框 ≥1 区域）全为空，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 将分属两个互不连通的非安全连通块——所有能把它们连起来的路径都必须经过这组格子，故瓶颈组 <b>${escHtml(Lg)}</b> 中至少有一格是雷；再由圈出的线索 ${rule.clue.value}：其邻格已有 ${rule.m} 颗雷，最多只剩 ${rule.clue.value - rule.m} 颗可放，这 1 颗只能落在瓶颈组里，因此瓶颈组之外的未知邻格 ${restList} 必为空。`;
    } else if (rule.type === 'clue-diff') {
      const info = rule.info;
      opts.clueBadges = new Map([[rule.c1.cell, '①'], [rule.c2.cell, '②']]);
      opts.useCells = new Set([rule.c1.cell, rule.c2.cell]);
      opts.sharedCells = new Set(info.S);
      const shown = [];
      for (const key of ['A', 'B', 'S']) {
        const v = info.forced[key];
        if (v === MINE || v === SAFE) for (const c of info[key]) shown.push(c);
      }
      const lab = labeler(shown);
      opts.letters = lab.map;
      const names = { A: '线索①独有格', B: '线索②独有格', S: '两线索共有格' };
      const groups = [];
      for (const key of ['A', 'B', 'S']) {
        const v = info.forced[key];
        if (v === MINE || v === SAFE) {
          const cells = info[key];
          groups.push(`${names[key]} ${lettersList(cells, lab)} 必${cells.length > 1 ? '全' : ''}为${v === MINE ? '雷' : '空'}`);
        }
      }
      text = `由线索①与②联立：①的未知邻格需 ${info.r1} 颗雷，②需 ${info.r2} 颗雷；两线索共有格（图中虚线小框）中的雷数 s 满足 ${info.sMin} ≤ s ≤ ${info.sMax}，两式相减解得：${groups.join('；')}。`;
    } else {
      text = '（未知推导规则）';
    }
    return cardHtml(renderFigure(proof, stateAfter, opts), text);
  }

  function renderConflictCard(proof, cf, state, assumedCells, regions) {
    const N = proof.N, n = N * N;
    const opts = { assumedCells, targetCell: proof.target.cell, cutsetRegions: (regions || []).slice() };
    let text = '';
    if (cf.type === 'clue-conflict') {
      opts.badCells = new Set([cf.clue.cell]);
      const cl = `圈出的线索 ${cf.clue.value}`;
      if (cf.kind === 'too-many') text = `矛盾：${cl} 的邻格中已确定有 ${cf.m} 颗雷，超过线索值 ${cf.clue.value}。`;
      else text = `矛盾：${cl} 最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知邻格），达不到线索值 ${cf.clue.value}。`;
    } else if (cf.type === 'conn-conflict') {
      const a = cf.pair[0], b = cf.pair[1];
      const adj = buildAdj(N);
      const comp = connComps(state, -1, adj, n);
      const mines = knownMinesArr(state);
      const ids = [...new Set(mines.map(m => comp[m]))];
      const comps = new Map();
      for (const m of mines) comps.set(m, ids.indexOf(comp[m]));
      opts.comps = comps;
      const lab = labeler([a, b]);
      opts.letters = lab.map;
      opts.badCells = new Set([a, b]);
      text = `矛盾：由 [C] 八连通，排除所有已确定为安全的格子后，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 分属两个互不连通的区域（图中不同底色），已无任何可用格能把它们连起来，与 [C] 矛盾。`;
    } else if (cf.type === 'total-conflict') {
      const cl = `[R] 总雷数=${cf.total}`;
      if (cf.kind === 'too-many') text = `矛盾：由 ${cl}，盘面已确定有 ${cf.m} 颗雷，超过总雷数。`;
      else text = `矛盾：由 ${cl}，盘面最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知格），达不到总雷数。`;
    } else if (cf.type === 'corridor-conflict') {
      const S = cf.S, a = cf.pair[0], b = cf.pair[1];
      const GP = '__GROUP__';
      const lab = labeler([GP, a, b]);
      const Lg = lab.of(GP);
      opts.letters = lab.map;
      opts.useCells = new Set([cf.clue.cell]);
      opts.cutsetRegions = (regions || []).concat([S]);
      opts.cutsetLabels = new Map([[S.slice().sort((x, y) => x - y).join(','), Lg]]);
      opts.badCells = new Set([a, b]);
      text = `矛盾：由 [C] 八连通，若瓶颈组 <b>${escHtml(Lg)}</b>（紫色框 ≥1 区域）全为空，${minePairRef(a, b, assumedCells, lab, proof.target.cell)} 将不连通，故瓶颈组 <b>${escHtml(Lg)}</b> 中至少有一格是雷；但圈出的线索 ${cf.clue.value} 的邻格中已有 ${cf.m} 颗雷，已达到线索值上限，无法再容纳瓶颈组里的雷，与 [C] 矛盾。`;
    } else if (cf.type === 'clue-diff-conflict') {
      opts.clueBadges = new Map([[cf.c1.cell, '①'], [cf.c2.cell, '②']]);
      opts.badCells = new Set([cf.c1.cell, cf.c2.cell]);
      text = `矛盾：线索①与②联立后，两线索共有格所需雷数同时要求 ≥ ${cf.info.sMin} 且 ≤ ${cf.info.sMax}，无解。`;
    } else if (cf.type === 'assume-conflict') {
      opts.badCells = new Set([cf.cell]);
      text = '矛盾：反设与已有赋值直接矛盾。';
    } else {
      text = '矛盾。';
    }
    return cardHtml(renderFigure(proof, state, opts), text, 'pconflict');
  }

  function renderNodeCards(proof, node, stateBefore, assumedCells, regions) {
    const st = stateBefore.slice();
    const assume = node.assume;
    const assumed = assumedCells.slice();
    const regs = (regions || []).slice();
    const regKey = (arr) => arr.slice().sort((a, b) => a - b).join(',');
    const regSeen = new Set(regs.map(regKey));
    const addRegion = (S) => {
      const k = regKey(S);
      if (!regSeen.has(k)) { regSeen.add(k); regs.push(S.slice()); }
    };
    if (assume) {
      if (st[assume.cell] === UNK) st[assume.cell] = assume.val;
      if (assumed.indexOf(assume.cell) < 0) assumed.push(assume.cell);
    }
    if (node.conflict && node.conflict.type === 'assume-conflict') {
      return renderConflictCard(proof, node.conflict, st, assumed, regs);
    }
    let html = '';
    for (const step of node.steps) {
      if (step.kind === 'derive') {
        html += renderDeriveCard(proof, step, st, assumed, regs);
        if (step.rule && step.rule.type === 'corridor-unit') addRegion(step.rule.S);
        for (const c of step.conclusions) st[c.cell] = c.val;
      } else if (step.kind === 'lemma') {
        html += renderLemmaCard(proof, step, st, assumed, regs);
        st[step.cell] = step.val;
      }
    }
    if (node.conflict) html += renderConflictCard(proof, node.conflict, st, assumed, regs);
    return html;
  }

  function renderLemmaCard(proof, step, stateBefore, assumedCells, regions) {
    const cell = step.cell, val = step.val;
    const lab = labeler([cell]);
    const L = lab.of(cell);
    const locOpts = {
      letters: lab.map,
      focusCells: new Set([cell]),
      assumedCells,
      targetCell: proof.target.cell,
      cutsetRegions: (regions || []).slice(),
    };
    const locFig = renderFigure(proof, stateBefore, locOpts);
    const subCards = renderNodeCards(proof, step.subproof, stateBefore, assumedCells, regions);
    const headText = `<b>引理（分情况证明：先反证该格取另一值，再在主分支继续）</b>：<b>${escHtml(L)}</b> 格必为${valText(val)}。<br>` +
      `证明（反证）：假设 <b>${escHtml(L)}</b> 格为${valText(1 - val)}（虚线蓝框；下面每一步的字母都从 A 重新编号，只在该步的图里有效）：`;
    return `<div class="pstep plemma"><div class="pstep-fig">${locFig}</div><div class="pstep-text">${headText}</div></div>` +
      `<div class="pl-sub">${subCards}<div class="pl-subend">上述反设推出矛盾，故 <b>${escHtml(L)}</b> 格必为${valText(val)}，引理得证。</div></div>`;
  }

  function renderProofHtml(proof) {
    const facts = Int8Array.from(proof.facts);
    const target = proof.target;
    const direct = proof.mode === 'direct' || (proof.root && proof.root.direct);
    const rootAssume = direct ? null : proof.root.assume;
    const evParts = [];
    if (proof.clues.length) evParts.push('图中橄榄底的证据线索格');
    if (proof.conn) evParts.push('[C] 八连通');
    if (proof.total != null) evParts.push(`[R] 总雷数=${proof.total}`);
    let html = '<div class="phtml">';
    html += `<div class="ptheorem"><b>定理</b>：在提示证据 [ ${evParts.join(' + ') || '无'} ] 与盘面已知事实（⚑=已知雷；已翻开的数字格与 ? 格=已知安全格）下，${target.value === MINE ? '<b>绿框目标格必为雷</b>' : '<b>绿框目标格必为空</b>'}。</div>`;
    const initFig = renderFigure(proof, facts, { targetCell: target.cell });
    const modeText = direct ? '下面用分类讨论直接证明。' : '下面用反证法证明。';
    const legendTail = direct
      ? '黄色描边=这一步新推出的格子，白色描边=这一步引用的线索，紫色框 ≥1=瓶颈格组（这组格子中至少有一格是雷），图中细框=各分类情况涉及的线索邻格。'
      : '黄色描边=这一步新推出的格子，白色描边=这一步引用的线索，紫色框 ≥1=瓶颈格组（这组格子中至少有一格是雷），红色描边=冲突所在，虚线蓝框=反证假设格。';
    html += cardHtml(initFig, `<b>提示局面</b>：橄榄底=提示证据线索，绿框 <b>!</b> = 目标格。${modeText}每一步左侧都是当时的完整盘面，句子里的字母 <b>A、B、C…</b> 对应该图里左上角带同字母标记的格子——<b>每一步的字母都从 A 开始重新编号</b>，只在该步自己的图里有效；${legendTail}`);
    if (!direct) {
      const st = facts.slice();
      st[rootAssume.cell] = rootAssume.val;
      const assumeFig = renderFigure(proof, st, { assumedCells: [rootAssume.cell], targetCell: target.cell });
      html += cardHtml(assumeFig, `<b>反证假设</b>：绿框目标格为${valText(rootAssume.val)}（虚线蓝框）。`);
    }
    html += renderNodeCards(proof, proof.root, facts, []);
    if (direct) {
      html += `<div class="pconclude">综上，绿框目标格必为${valText(target.value)}。 ∎</div>`;
    } else {
      html += `<div class="pconclude">因此反设不成立，故绿框目标格必为${valText(target.value)}。 ∎</div>`;
    }
    html += '</div>';
    return html;
  }

  // ---------- legacy coordinate-only text proof (debugging aid) ----------
  function renderProofText(proof) {
    const N = proof.N;
    const cn = (i) => cellName(N, i);
    const target = proof.target;
    const evParts = [];
    for (const c of proof.clues) evParts.push(`${cn(c.cell)}=${c.value}`);
    if (proof.conn) evParts.push('[C] 八连通');
    if (proof.total != null) evParts.push(`[R] 总雷数=${proof.total}`);
    const clueRef = (c) => `${cn(c.cell)}=${c.value}`;
    function textDerive(rule, concl) {
      if (rule.type === 'clue-unit') {
        const cells = cellsName(N, concl.map(x => x.cell));
        if (rule.mode === 'all-safe') {
          return `由线索 ${clueRef(rule.clue)}：邻格已有 ${rule.m} 颗雷，恰好满足线索，故其余 ${rule.u} 个未知邻格 ${cells} 全为空。`;
        }
        return `由线索 ${clueRef(rule.clue)}：邻格已有 ${rule.m} 颗雷，还需 ${rule.clue.value - rule.m} 颗但只剩 ${rule.u} 个未知邻格，故 ${cells} 全为雷。`;
      }
      if (rule.type === 'total-unit') {
        const cells = cellsName(N, concl.map(x => x.cell));
        if (rule.mode === 'all-safe') {
          return `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，恰好达到总雷数，故其余 ${rule.u} 个未知格 ${cells} 全为空。`;
        }
        return `由 [R] 总雷数=${rule.total}：盘面已有 ${rule.m} 颗雷，还差 ${rule.total - rule.m} 颗但只剩 ${rule.u} 个未知格，故 ${cells} 全为雷。`;
      }
      if (rule.type === 'conn-cut') {
        const v = rule.cell, a = rule.pair[0], b = rule.pair[1];
        return `由 [C] 八连通：若 ${cn(v)} 为空，${cn(a)} 与 ${cn(b)} 两颗雷将分属两个互不连通的非安全连通块（所有连通路径必经 ${cn(v)}），故 ${cn(v)} 必为雷。`;
      }
      if (rule.type === 'clue-cut') {
        const x = rule.cell, S = rule.S;
        const others = S.filter(y => y !== x);
        const need = rule.clue.value - rule.m;
        const outside = rule.u - S.length;
        return `由线索 ${clueRef(rule.clue)}：邻格还需 ${need} 颗雷，而 ${cellsName(N, S)} 之外的未知邻格只剩 ${outside} 个，故 ${cellsName(N, S)} 中至少有一格是雷；而 ${cellsName(N, others)} 若要连到其他已知雷，所有通路都必须经过 ${cn(x)}；故由 [C] 八连通，${cn(x)} 必为雷。`;
      }
      if (rule.type === 'path-split') {
        const x = concl[0].cell, a = rule.pair[0], b = rule.pair[1];
        const labels = ['情况一', '情况二', '情况三', '情况四'];
        const parts = rule.clues.map((rc, i) => {
          const title = labels[i] || ('情况' + (i + 1));
          return `${title}：若路径在线索 ${clueRef(rc)} 的未知邻格（除目标格 ${cn(x)} 外）中经过至少 ${rc.need} 格，则这些格全是雷，已用完该线索所需的 ${rc.need} 颗雷，因此 ${cn(x)} 必为空`;
        });
        return `分类讨论（按 [C] 连通路径）：由 [C] 八连通，已知雷 ${cn(a)} 与 ${cn(b)} 之间必有一条由雷组成的连通路径；无论路径怎么走，必有至少一种情况成立：${parts.join('；')}。每种情况都推出 ${cn(x)} 必为空，所以 ${cn(x)} 必为空。`;
      }
      if (rule.type === 'corridor-unit') {
        const S = rule.S, a = rule.pair[0], b = rule.pair[1];
        return `由 [C] 八连通：若瓶颈组 ${cellsName(N, S)} 全为空，${cn(a)} 与 ${cn(b)} 两颗雷将分属两个互不连通的非安全连通块（路径必经这组格子），故瓶颈组中至少有一格是雷；再由线索 ${clueRef(rule.clue)}：邻格已有 ${rule.m} 颗雷，恰好只剩 1 颗可放，必落在瓶颈组里，故其余 ${concl.length} 个未知邻格 ${cellsName(N, concl.map(x => x.cell))} 全为空。`;
      }
      if (rule.type === 'clue-diff') {
        const info = rule.info;
        const names = { A: '线索①独有格', B: '线索②独有格', S: '两线索共有格' };
        const groups = [];
        for (const key of ['A', 'B', 'S']) {
          const v = info.forced[key];
          if (v === MINE || v === SAFE) {
            groups.push(`${names[key]} ${cellsName(N, info[key])} 必${info[key].length > 1 ? '全' : ''}为${valText(v)}`);
          }
        }
        return `由线索① ${clueRef(rule.c1)} 与 ② ${clueRef(rule.c2)} 联立：①需 ${info.r1} 颗雷、②需 ${info.r2} 颗雷，共有格雷数 s 满足 ${info.sMin} ≤ s ≤ ${info.sMax}，解得：${groups.join('；')}。`;
      }
      return '（未知推导规则）';
    }
    function textConflict(cf) {
      if (cf.type === 'clue-conflict') {
        if (cf.kind === 'too-many') return `矛盾：线索 ${clueRef(cf.clue)} 的邻格中已确定 ${cf.m} 颗雷，超过线索值 ${cf.clue.value}。`;
        return `矛盾：线索 ${clueRef(cf.clue)} 最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知邻格），达不到线索值 ${cf.clue.value}。`;
      }
      if (cf.type === 'total-conflict') {
        if (cf.kind === 'too-many') return `矛盾：由 [R] 总雷数=${cf.total}，盘面已确定有 ${cf.m} 颗雷，超过总雷数。`;
        return `矛盾：由 [R] 总雷数=${cf.total}，盘面最多只能有 ${cf.m + cf.u} 颗雷（${cf.m} 颗已知 + ${cf.u} 个未知格），达不到总雷数。`;
      }
      if (cf.type === 'conn-conflict') {
        const a = cf.pair[0], b = cf.pair[1];
        return `矛盾：由 [C] 八连通，排除所有已确定为安全的格子后，已知雷 ${cn(a)} 与 ${cn(b)} 分属两个互不连通的区域，已无任何可用格能把它们连起来，与 [C] 矛盾。`;
      }
      if (cf.type === 'corridor-conflict') {
        const a = cf.pair[0], b = cf.pair[1];
        return `矛盾：由 [C] 八连通，若瓶颈组 ${cellsName(N, cf.S)} 全为空，${cn(a)} 与 ${cn(b)} 两颗雷将不连通，故瓶颈组中至少有一格是雷；但线索 ${clueRef(cf.clue)} 的邻格已有 ${cf.m} 颗雷，已达上限、无法再容纳瓶颈组里的雷，矛盾。`;
      }
      if (cf.type === 'clue-diff-conflict') {
        return `矛盾：线索 ${clueRef(cf.c1)} 与 ${clueRef(cf.c2)} 联立后，两线索共有格所需雷数同时要求 ≥ ${cf.info.sMin} 且 ≤ ${cf.info.sMax}，无解。`;
      }
      if (cf.type === 'assume-conflict') {
        return `矛盾：反设 ${cn(cf.cell)} 为${valText(cf.val)} 与已有赋值直接矛盾。`;
      }
      return '矛盾。';
    }
    const lines = [];
    const direct = proof.mode === 'direct' || (proof.root && proof.root.direct);
    lines.push(`定理：在提示证据 [ ${evParts.join(' + ') || '无'} ] 与盘面已知事实下，${cn(target.cell)} 必为${valText(target.value)}。`);
    if (direct) {
      lines.push(`证明（分类讨论，直接证明）：`);
    } else {
      lines.push(`证明（反证）：假设 ${cn(proof.root.assume.cell)} 为${valText(proof.root.assume.val)}。`);
    }
    function emitNode(node, depth) {
      const pad = '  '.repeat(depth);
      if (node.conflict && node.conflict.type === 'assume-conflict') {
        lines.push(pad + textConflict(node.conflict));
        return;
      }
      let n = 0;
      for (const step of node.steps) {
        if (step.kind === 'derive') {
          n++;
          lines.push(pad + `${n}. ` + textDerive(step.rule, step.conclusions));
        } else if (step.kind === 'lemma') {
          n++;
          lines.push(pad + `${n}. 引理：先证 ${cn(step.cell)} 必为${valText(step.val)}（反证其反值）：`);
          const sa = { ...step.subproof, assume: step.subproof.assume };
          lines.push(pad + `   反证假设：假设 ${cn(sa.assume.cell)} 为${valText(sa.assume.val)}。`);
          emitNode(sa, depth + 2);
          lines.push(pad + `   故 ${cn(step.cell)} 必为${valText(step.val)}。`);
        }
      }
      n++;
      if (node.conflict) lines.push(pad + `${n}. ` + textConflict(node.conflict));
    }
    emitNode(proof.root, 0);
    if (direct) lines.push(`故 ${cn(target.cell)} 必为${valText(target.value)}。 ∎`);
    else lines.push(`因此反设不成立，故 ${cn(target.cell)} 必为${valText(target.value)}。 ∎`);
    return lines.join('\n');
  }

  return { proveHint, verifyProof, renderProofHtml, renderProofText, parseRows, cellName };
});
