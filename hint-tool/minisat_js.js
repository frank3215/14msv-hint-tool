/*
 * MiniSat-style CDCL SAT solver for the JS [C]-propagator experiment.
 * Mirrors the structure of MiniSat (which sits under libcsugar.dylib):
 *   - VSIDS variable activities with a binary max-heap + phase saving
 *   - 1-UIP conflict analysis, learned clause database with activity/LBD
 *   - Luby restarts (base 100), learned-clause DB reduction (locks keep reasons)
 *   - lazy-clause-generation theory hook (see theory_conn.js):
 *       at Boolean fixpoint theory.propagate(this) may return
 *       { conflict:[trueLits] } or { props:[{lit, reason:[trueLits]}] };
 *       reasons become clauses [lit, -premises...] and conflicts [-premises...].
 * Literals: nonzero ints (v positive / -v negative). Variables are 1..nVars.
 */
'use strict';

function luby(y, x) {
  let size = 1, seq = 0;
  while (size < x + 1) { seq++; size = 2 * size + 1; }
  while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
  return Math.pow(y, seq);
}

class FastSatSolver {
  constructor() {
    this.nVars = 0;
    this.ok = true;
    this.theory = null;
    this.clauses = [];
    this.deleted = [];
    this.isLearnt = [];
    this.locks = [];
    this.claAct = [];
    this.lbd = [];
    this.learnts = [];
    this.conflicts = 0;
    this.decisions = 0;
    this.maxConflicts = 0; // debug cutoff (0 = unlimited)
  }

  addClause(lits) {
    if (lits.length === 0) { this.ok = false; return -1; }
    const ci = this.clauses.length;
    this.clauses.push(lits);
    this.deleted.push(0);
    this.isLearnt.push(0);
    this.locks.push(0);
    this.claAct.push(0);
    this.lbd.push(0);
    return ci;
  }

  _litIndex(lit) { return lit > 0 ? 2 * (lit - 1) : 2 * (-lit - 1) + 1; }
  _litVal(lit) { const v = this.val[lit > 0 ? lit : -lit]; return lit > 0 ? v : -v; }
  _decisionLevel() { return this.trailLim.length; }

  _init() {
    const n = this.nVars;
    this.val = new Int8Array(n + 1);
    this.level = new Int32Array(n + 1);
    this.reason = new Int32Array(n + 1).fill(-1);
    this.phase = new Int8Array(n + 1).fill(1); // default phase: true (matches the CNF JS solver)
    this.activity = new Float64Array(n + 1);
    this.seen = new Uint8Array(n + 1);
    this.varInc = 1;
    this.claInc = 1;
    this.trail = [];
    this.trailLim = [];
    this.qhead = 0;
    this.watches = new Array(2 * n + 2);
    for (let i = 0; i < this.watches.length; i++) this.watches[i] = [];

    // VSIDS binary heap over variables 1..n
    this.heap = [];
    this.heapPos = new Int32Array(n + 1).fill(-1);
    for (let v = 1; v <= n; v++) { this.heapPos[v] = this.heap.length; this.heap.push(v); }
    for (let i = (this.heap.length >> 1) - 1; i >= 0; i--) this._heapDown(i);

    // metadata arrays already aligned with this.clauses (addClause maintains them)
    this.learnts = [];
    for (let ci = 0; ci < this.clauses.length; ci++) if (this.isLearnt[ci]) this.learnts.push(ci);
    this.maxLearnts = Math.max(3000, Math.floor(this.clauses.length * 1.0));
    this.conflictLimit = 100;
  }

  _heapLessVar(a, b) {
    const aa = this.activity[a], bb = this.activity[b];
    return aa > bb || (aa === bb && a < b);
  }
  _heapUp(i) {
    const h = this.heap, pos = this.heapPos, v = h[i];
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (this._heapLessVar(v, h[p])) { h[i] = h[p]; pos[h[i]] = i; i = p; }
      else break;
    }
    h[i] = v; pos[v] = i;
  }
  _heapDown(i) {
    const h = this.heap, pos = this.heapPos, len = h.length, v = h[i];
    while (true) {
      let l = 2 * i + 1; if (l >= len) break;
      const r = l + 1;
      let best = l;
      if (r < len && this._heapLessVar(h[r], h[l])) best = r;
      if (this._heapLessVar(h[best], v)) { h[i] = h[best]; pos[h[i]] = i; i = best; }
      else break;
    }
    h[i] = v; pos[v] = i;
  }
  _heapInsert(v) {
    if (this.heapPos[v] >= 0) return;
    const h = this.heap;
    h.push(v);
    this.heapPos[v] = h.length - 1;
    this._heapUp(h.length - 1);
  }
  _heapPop() {
    const h = this.heap, pos = this.heapPos;
    if (h.length === 0) return 0;
    const top = h[0];
    const last = h.pop();
    pos[top] = -1;
    if (h.length) { h[0] = last; pos[last] = 0; this._heapDown(0); }
    return top;
  }
  _pickBranchLit() {
    while (this.heap.length) {
      const v = this._heapPop();
      if (this.val[v] === 0) return this.phase[v] >= 0 ? v : -v;
    }
    return 0;
  }

  _enqueue(lit, reasonCid) {
    const v = lit > 0 ? lit : -lit;
    const s = lit > 0 ? 1 : -1;
    const cur = this.val[v];
    if (cur !== 0) return cur === s;
    this.val[v] = s;
    this.level[v] = this._decisionLevel();
    this.reason[v] = reasonCid;
    if (reasonCid >= 0) this.locks[reasonCid]++;
    this.trail.push(lit);
    return true;
  }

  _bumpVar(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 1; i <= this.nVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    const p = this.heapPos[v];
    if (p > 0) this._heapUp(p);
  }
  _varDecay() { this.varInc /= 0.95; }

  _bumpClauseAct(ci) {
    if (ci < 0) return;
    this.claAct[ci] += this.claInc;
    if (this.claAct[ci] > 1e20) {
      for (let i = 0; i < this.claAct.length; i++) this.claAct[i] *= 1e-20;
      this.claInc *= 1e-20;
    }
  }
  _claDecay() { this.claInc /= 0.999; }

  _addInternalClause(lits, isLearnt, lbd) {
    const ci = this.clauses.length;
    this.clauses.push(lits);
    this.deleted.push(0);
    this.isLearnt.push(isLearnt ? 1 : 0);
    this.locks.push(0);
    this.claAct.push(0);
    this.lbd.push(lbd || 0);
    if (lits.length > 1) {
      this.watches[this._litIndex(lits[0])].push(ci);
      this.watches[this._litIndex(lits[1])].push(ci);
    }
    if (isLearnt) this.learnts.push(ci);
    return ci;
  }

  _propagate() {
    const trail = this.trail, watches = this.watches, clauses = this.clauses, deleted = this.deleted;
    while (true) {
      while (this.qhead < trail.length) {
        const p = trail[this.qhead++];
        const ws = watches[this._litIndex(-p)];
        let i = 0, j = 0;
        while (i < ws.length) {
          const ci = ws[i++];
          if (deleted[ci]) continue;
          const c = clauses[ci];
          if (c[0] === -p) { c[0] = c[1]; c[1] = -p; }
          const first = c[0];
          const vFirst = this._litVal(first);
          if (vFirst === 1) { ws[j++] = ci; continue; }
          let found = false;
          for (let k = 2; k < c.length; k++) {
            if (this._litVal(c[k]) !== -1) {
              c[1] = c[k]; c[k] = -p;
              watches[this._litIndex(c[1])].push(ci);
              found = true; break;
            }
          }
          if (found) continue;
          ws[j++] = ci;
          if (vFirst === -1) {
            while (i < ws.length) ws[j++] = ws[i++];
            ws.length = j;
            this.qhead = trail.length;
            return ci;
          }
          if (!this._enqueue(first, ci)) {
            while (i < ws.length) ws[j++] = ws[i++];
            ws.length = j;
            this.qhead = trail.length;
            return ci;
          }
        }
        ws.length = j;
      }
      if (!this.theory) return -1;
      const res = this.theory.propagate(this);
      if (!res) return -1;
      if (res.conflict) {
        const cl = [];
        for (const l of res.conflict) {
          const v = l > 0 ? l : -l;
          if (this.level[v] > 0) cl.push(-l);
        }
        const ci = this._addInternalClause(cl, true, 0);
        return ci;
      }
      let any = false;
      if (res.props) {
        for (const pr of res.props) {
          const v = pr.lit > 0 ? pr.lit : -pr.lit;
          if (this.val[v] !== 0) continue;
          const cl = [pr.lit];
          for (const l of pr.reason) {
            const lv = l > 0 ? l : -l;
            if (this.level[lv] > 0) cl.push(-l);
          }
          const ci = this._addInternalClause(cl, true, 0);
          if (!this._enqueue(pr.lit, ci)) return ci;
          any = true;
        }
      }
      if (!any) return -1;
    }
  }

  _analyze(confl) {
    const seen = this.seen, clauses = this.clauses, trail = this.trail;
    const learnt = [0];
    let pathC = 0, p = 0, idx = trail.length - 1;
    let c = confl;
    this._bumpClauseAct(confl);
    do {
      const cl = clauses[c];
      const start = p === 0 ? 0 : 1;
      for (let j = start; j < cl.length; j++) {
        const q = cl[j], v = q > 0 ? q : -q;
        if (!seen[v] && this.level[v] > 0) {
          seen[v] = 1;
          this._bumpVar(v);
          if (this.level[v] >= this._decisionLevel()) pathC++;
          else learnt.push(q);
        }
      }
      while (idx >= 0 && !seen[trail[idx] > 0 ? trail[idx] : -trail[idx]]) idx--;
      p = trail[idx--];
      const pv = p > 0 ? p : -p;
      seen[pv] = 0;
      pathC--;
      if (pathC > 0) {
        c = this.reason[pv];
        if (c < 0) { /* decision lit at current level with others remaining: shouldn't happen */ }
        else this._bumpClauseAct(c);
      }
    } while (pathC > 0);
    learnt[0] = -p;
    for (let j = 1; j < learnt.length; j++) {
      const q = learnt[j]; seen[q > 0 ? q : -q] = 0;
    }
    let bt = 0;
    if (learnt.length > 1) {
      let maxI = 1;
      for (let j = 2; j < learnt.length; j++) {
        const a = learnt[j] > 0 ? learnt[j] : -learnt[j];
        const b = learnt[maxI] > 0 ? learnt[maxI] : -learnt[maxI];
        if (this.level[a] > this.level[b]) maxI = j;
      }
      const tmp = learnt[1]; learnt[1] = learnt[maxI]; learnt[maxI] = tmp;
      const v1 = learnt[1] > 0 ? learnt[1] : -learnt[1];
      bt = this.level[v1];
    }
    this._claDecay();
    return { learnt, bt };
  }

  _computeLBD(lits) {
    const seen = new Uint8Array(this._decisionLevel() + 1);
    let lbd = 0;
    for (const q of lits) {
      const v = q > 0 ? q : -q;
      const lv = this.level[v];
      if (lv > 0 && !seen[lv]) { seen[lv] = 1; lbd++; }
    }
    return lbd;
  }

  _cancelUntil(lvl) {
    if (this._decisionLevel() <= lvl) return;
    // trailLim[lvl] = trail length at the start of decision level lvl+1,
    // i.e. the end of level lvl (including level-0 units learnt during search).
    const target = this.trailLim[lvl];
    const trail = this.trail, val = this.val, reason = this.reason, level = this.level, phase = this.phase;
    for (let i = trail.length - 1; i >= target; i--) {
      const lit = trail[i];
      const v = lit > 0 ? lit : -lit;
      const r = reason[v];
      if (r >= 0) this.locks[r]--;
      phase[v] = val[v];
      val[v] = 0;
      reason[v] = -1;
      level[v] = 0;
      if (this.heapPos[v] < 0) this._heapInsert(v);
    }
    trail.length = target;
    this.qhead = target;
    this.trailLim.length = lvl;
  }

  _reduceDB() {
    const cand = [];
    for (const ci of this.learnts) {
      if (this.deleted[ci]) continue;
      if (this.locks[ci] > 0) continue;
      if (this.clauses[ci].length <= 2) continue;
      cand.push(ci);
    }
    cand.sort((a, b) => (this.claAct[a] - this.claAct[b]) || (this.clauses[b].length - this.clauses[a].length));
    const removeN = cand.length >> 1;
    for (let k = 0; k < removeN; k++) {
      const ci = cand[k];
      this.deleted[ci] = 1;
      this.claAct[ci] = 0;
    }
    if (removeN > 0) this.learnts = this.learnts.filter(ci => !this.deleted[ci]);
    this.maxLearnts = Math.floor(this.maxLearnts * 1.1);
  }

  solve() {
    if (!this.ok) return false;
    this._init();
    const clauses = this.clauses;
    for (let ci = 0; ci < clauses.length; ci++) {
      const c = clauses[ci];
      if (c.length === 0) return false;
      if (c.length === 1) {
        if (!this._enqueue(c[0], ci)) return false;
      } else {
        this.watches[this._litIndex(c[0])].push(ci);
        this.watches[this._litIndex(c[1])].push(ci);
      }
    }
    if (this._propagate() !== -1) return false;
    this._baseTrailLen = this.trail.length;

    let conflSinceRestart = 0;
    let restartCnt = 0;
    let nextReduce = this.maxLearnts;
    while (true) {
      const confl = this._propagate();
      if (confl !== -1) {
        this.conflicts++;
        conflSinceRestart++;
        if (this.maxConflicts && this.conflicts >= this.maxConflicts) {
          let avgLen = 0;
          for (const ci of this.learnts) avgLen += this.clauses[ci].length;
          avgLen = this.learnts.length ? avgLen / this.learnts.length : 0;
          console.error(`[maxConflicts] conflicts=${this.conflicts} decisions=${this.decisions} learnts=${this.learnts.length} avgLearntLen=${avgLen.toFixed(1)} trail=${this.trail.length} level=${this._decisionLevel()}`);
          throw new Error('maxConflicts');
        }
        if (this._decisionLevel() === 0 || clauses[confl].length === 0) return false;
        const { learnt, bt } = this._analyze(confl);
        this._cancelUntil(bt);
        const lbd = this._computeLBD(learnt);
        const ci = this._addInternalClause(learnt, true, lbd);
        if (!this._enqueue(learnt[0], ci)) return false;
        this._varDecay();
        if (this.learnts.length > nextReduce) {
          this._reduceDB();
          nextReduce = Math.max(this.maxLearnts, 1000);
        }
        continue;
      }
      if (conflSinceRestart >= this.conflictLimit) {
        this._cancelUntil(0);
        conflSinceRestart = 0;
        restartCnt++;
        this.conflictLimit = Math.max(100, Math.floor(100 * luby(2, restartCnt)));
        continue;
      }
      const next = this._pickBranchLit();
      if (next === 0) return true;
      this.decisions++;
      this.trailLim.push(this.trail.length);
      this._enqueue(next, -1);
    }
  }
}

if (typeof module === 'object' && module.exports) module.exports = { FastSatSolver };
else (typeof self !== 'undefined' ? self : this).HintMiniSat = { FastSatSolver };
