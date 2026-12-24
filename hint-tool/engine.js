/*
 * Hint understanding tool - core engine.
 * Works in both browser (window.HintEngine) and Node (module.exports).
 *
 * Contents:
 *   - SatSolver: small CDCL SAT solver (watched literals, 1-UIP learning, restarts)
 *   - CNF encoders for: clue (sum == k), [C] connected mines, [Q] no empty 2x2,
 *     [R] total mines, [B] equal row and column mine counts
 *   - solveMax(): MaxSAT by descending subset search over the (few) constraints
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./wall2_core.js'),require('./eye_core.js'),require('./snake_core.js'),require('./balance_core.js'));
  else root.HintEngine = factory(root.HintWall2Core,root.HintEyeCore,root.HintSnakeCore,root.HintBalanceCore);
})(typeof self !== 'undefined' ? self : this, function (Wall2,Eye,Snake,Balance) {
  'use strict';

  // ------------------------------------------------------------------
  // CDCL SAT solver. Literals are non-zero ints: v (positive), -v (negative).
  // ------------------------------------------------------------------
  class SatSolver {
    constructor() {
      this.nVars = 0;
      this.clauses = []; // arrays of int literals (mutated during solve: watched literal swaps)
      this.ok = true;
      // Optional theory propagator (lazy clause generation); see theory_conn.js.
      // Must expose propagate(solver) -> null | { conflict:[trueLits] }
      //                                   | { props:[{lit, reason:[trueLits]}] }.
      this.theory = null;
    }
    newVar() { return ++this.nVars; }

    addClause(lits) {
      const set = new Set();
      for (const l of lits) {
        if (l === 0) throw new Error('literal 0');
        if (set.has(-l)) return; // tautology
        set.add(l);
      }
      const c = Array.from(set);
      if (c.length === 0) { this.ok = false; return; }
      this.clauses.push(c);
    }

    // ---- internals (valid after _init()) ----
    _init() {
      const n = this.nVars;
      this.val = new Int8Array(n + 1);      // 0 unknown, 1 true, -1 false
      this.level = new Int32Array(n + 1);
      this.reason = new Int32Array(n + 1).fill(-1);
      this.phase = new Int8Array(n + 1).fill(1);  // saved polarity (default true)
      this.activity = new Float64Array(n + 1);
      this.varInc = 1;
      this.trail = [];
      this.trailLim = [];
      this.qhead = 0;
      this.seen = new Uint8Array(n + 1);
      this.watches = new Array(2 * n + 2);
      for (let i = 0; i < this.watches.length; i++) this.watches[i] = [];
    }
    _litIndex(lit) { return lit > 0 ? 2 * (lit - 1) : 2 * (-lit - 1) + 1; }
    _decisionLevel() { return this.trailLim.length; }
    _value(lit) { const v = this.val[Math.abs(lit)]; return lit > 0 ? v : -v; }

    _enqueue(lit, reason) {
      const v = Math.abs(lit);
      const s = lit > 0 ? 1 : -1;
      if (this.val[v] !== 0) return this.val[v] === s;
      this.val[v] = s;
      this.level[v] = this._decisionLevel();
      this.reason[v] = reason;
      this.trail.push(lit);
      return true;
    }

    _propagate() {
      const trail = this.trail;
      const watches = this.watches;
      const clauses = this.clauses;
      while (true) {
        while (this.qhead < trail.length) {
          const p = trail[this.qhead++];
          const ws = watches[this._litIndex(-p)];
          let i = 0, j = 0;
          while (i < ws.length) {
            const ci = ws[i++];
            const c = clauses[ci];
            // Make c[1] the watched literal that just became false (-p).
            if (c[0] === -p) { c[0] = c[1]; c[1] = -p; }
            const first = c[0];
            const vFirst = this._value(first);
            if (vFirst === 1) { ws[j++] = ci; continue; }
            let found = false;
            for (let k = 2; k < c.length; k++) {
              if (this._value(c[k]) !== -1) {
                c[1] = c[k];
                c[k] = -p;
                watches[this._litIndex(c[1])].push(ci);
                found = true;
                break;
              }
            }
            if (found) continue; // dropped from this watch list
            ws[j++] = ci;
            if (vFirst === -1) {
              // conflict: keep remaining watches untouched
              while (i < ws.length) ws[j++] = ws[i++];
              ws.length = j;
              this.qhead = trail.length;
              return ci;
            }
            // unit: propagate first (c[0] stays the implied literal)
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
        // Boolean propagation is at fixpoint: run the theory propagator.
        // Derived literals get a lazy reason clause [lit, -premise...] and are
        // enqueued exactly like ordinary propagated literals; conflicts become
        // clauses [-premise...] and feed the normal 1-UIP analysis.
        const res = this.theory.propagate(this);
        if (!res) return -1;
        if (res.conflict) {
          const cl = [];
          for (const l of res.conflict) if (this.level[Math.abs(l)] > 0) cl.push(-l);
          const ci = clauses.length;
          clauses.push(cl);
          if (cl.length > 1) {
            watches[this._litIndex(cl[0])].push(ci);
            watches[this._litIndex(cl[1])].push(ci);
          }
          return ci;
        }
        let any = false;
        if (res.props) {
          for (const pr of res.props) {
            const v = Math.abs(pr.lit);
            if (this.val[v] === (pr.lit > 0 ? 1 : -1)) continue; // already true
            if (this.val[v] !== 0) continue;                     // already opposite
            const cl = [pr.lit];
            for (const l of pr.reason) if (this.level[Math.abs(l)] > 0) cl.push(-l);
            const ci = clauses.length;
            clauses.push(cl);
            if (cl.length > 1) {
              watches[this._litIndex(cl[0])].push(ci);
              watches[this._litIndex(cl[1])].push(ci);
            }
            if (!this._enqueue(pr.lit, ci)) return ci;
            any = true;
          }
        }
        if (!any) return -1;
      }
    }

    _bumpVar(v) {
      this.activity[v] += this.varInc;
      if (this.activity[v] > 1e100) {
        for (let i = 1; i <= this.nVars; i++) this.activity[i] *= 1e-100;
        this.varInc *= 1e-100;
      }
    }

    // 1-UIP conflict analysis. Returns [learntClause, backtrackLevel].
    _analyze(confl) {
      const n = this.nVars;
      const seen = this.seen;
      const learnt = [0];
      let pathC = 0;
      let p = 0;
      let idx = this.trail.length - 1;
      let c = confl;
      do {
        const cl = this.clauses[c];
        const start = (p === 0) ? 0 : 1; // reason clause: cl[0] is the implied literal
        for (let j = start; j < cl.length; j++) {
          const q = cl[j];
          const v = Math.abs(q);
          if (!seen[v] && this.level[v] > 0) {
            seen[v] = 1;
            this._bumpVar(v);
            if (this.level[v] >= this._decisionLevel()) pathC++;
            else learnt.push(q);
          }
        }
        while (idx >= 0 && !seen[Math.abs(this.trail[idx])]) idx--;
        p = this.trail[idx--];
        const pv = Math.abs(p);
        c = this.reason[pv];
        seen[pv] = 0;
        pathC--;
      } while (pathC > 0);
      learnt[0] = -p;
      for (let j = 1; j < learnt.length; j++) seen[Math.abs(learnt[j])] = 0;

      let bt = 0;
      if (learnt.length > 1) {
        let maxI = 1;
        for (let j = 2; j < learnt.length; j++) {
          if (this.level[Math.abs(learnt[j])] > this.level[Math.abs(learnt[maxI])]) maxI = j;
        }
        const tmp = learnt[1]; learnt[1] = learnt[maxI]; learnt[maxI] = tmp;
        bt = this.level[Math.abs(learnt[1])];
      }
      return [learnt, bt];
    }

    _cancelUntil(lvl) {
      if (this._decisionLevel() > lvl) {
        // trailLim[lvl] = end of level lvl (keeps level-0 units learnt during search)
        const target = this.trailLim[lvl];
        for (let i = this.trail.length - 1; i >= target; i--) {
          const v = Math.abs(this.trail[i]);
          this.phase[v] = this.val[v];
          this.val[v] = 0;
          this.reason[v] = -1;
        }
        this.trail.length = target;
        this.qhead = target;
        this.trailLim.length = lvl;
      }
    }

    _pickBranchLit() {
      let best = 0, bestAct = -1;
      for (let v = 1; v <= this.nVars; v++) {
        if (this.val[v] === 0 && this.activity[v] > bestAct) {
          bestAct = this.activity[v];
          best = v;
        }
      }
      return best;
    }

    solve() {
      this._init();
      const clauses = this.clauses;
      // Level-0 units and watch attachment.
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

      let conflicts = 0;
      let restartLimit = 100;
      let nextDecay = 2000;
      while (true) {
        const confl = this._propagate();
        if (confl !== -1) {
          conflicts++;
          if (this._decisionLevel() === 0) return false;
          const [learnt, bt] = this._analyze(confl);
          this._cancelUntil(bt);
          const ci = clauses.length;
          clauses.push(learnt);
          if (learnt.length > 1) {
            this.watches[this._litIndex(learnt[0])].push(ci);
            this.watches[this._litIndex(learnt[1])].push(ci);
          }
          if (!this._enqueue(learnt[0], ci)) return false; // should not happen
          this.varInc /= 0.95;
        } else {
          if (conflicts >= restartLimit) {
            this._cancelUntil(0);
            restartLimit = Math.floor(restartLimit * 1.5) + 1;
            conflicts = 0;
          }
          const v = this._pickBranchLit();
          if (v === 0) return true; // all variables assigned -> model in this.val
          this.trailLim.push(this.trail.length);
          this._enqueue(this.phase[v] >= 0 ? v : -v, -1);
        }
      }
    }

    // Incremental solve with assumptions, reusing level-0 state and learned clauses.
    // Caller must have attached all permanent clauses before the first call.
    _ensureInit() {
      if (this._inited) return this._ok0;
      this._inited = true;
      this._init();
      const clauses = this.clauses;
      for (let ci = 0; ci < clauses.length; ci++) {
        const c = clauses[ci];
        if (c.length === 0) { this._ok0 = false; return false; }
        if (c.length === 1) {
          if (!this._enqueue(c[0], ci)) { this._ok0 = false; return false; }
        } else {
          this.watches[this._litIndex(c[0])].push(ci);
          this.watches[this._litIndex(c[1])].push(ci);
        }
      }
      if (this._propagate() !== -1) { this._ok0 = false; return false; }
      this._baseTrailLen = this.trail.length;
      this._ok0 = true;
      return true;
    }

    solveAssume(assumps) {
      assumps = assumps || [];
      if (!this._ensureInit()) return false;
      this._cancelUntil(0);
      this.qhead = this.trail.length;
      const clauses = this.clauses;
      let conflicts = 0;
      let restartLimit = 100;
      while (true) {
        const confl = this._propagate();
        if (confl !== -1) {
          conflicts++;
          if (this._decisionLevel() === 0) return false;
          const [learnt, bt] = this._analyze(confl);
          this._cancelUntil(bt);
          const ci = clauses.length;
          clauses.push(learnt);
          if (learnt.length > 1) {
            this.watches[this._litIndex(learnt[0])].push(ci);
            this.watches[this._litIndex(learnt[1])].push(ci);
          }
          if (!this._enqueue(learnt[0], ci)) return false;
          this.varInc /= 0.95;
        } else {
          if (conflicts >= restartLimit) {
            this._cancelUntil(0);
            this.qhead = this.trail.length;
            restartLimit = Math.floor(restartLimit * 1.5) + 1;
            conflicts = 0;
          }
          // next decision: assumptions first
          let decLit = 0;
          if (this._decisionLevel() < assumps.length) {
            const p = assumps[this._decisionLevel()];
            const v = this._value(p);
            if (v === -1) return false;
            if (v === 1) {
              // dummy level to keep assumption index aligned with decision level
              this.trailLim.push(this.trail.length);
              continue;
            }
            decLit = p;
            this.trailLim.push(this.trail.length);
            this._enqueue(decLit, -1);
            continue;
          }
          const v = this._pickBranchLit();
          if (v === 0) return true;
          this.trailLim.push(this.trail.length);
          this._enqueue(this.phase[v] >= 0 ? v : -v, -1);
        }
      }
    }
  }

  // ------------------------------------------------------------------
  // CNF encoders
  // ------------------------------------------------------------------

  // Enumerate k-subsets of arr (indices), calling cb(subsetArrayOfItems).
  function forEachCombination(arr, k, cb) {
    const n = arr.length;
    if (k < 0 || k > n) return;
    const idx = [];
    (function rec(start, left) {
      if (left === 0) { cb(idx.map(i => arr[i])); return; }
      for (let i = start; i <= n - left; i++) {
        idx.push(i);
        rec(i + 1, left - 1);
        idx.pop();
      }
    })(0, k);
  }

  // sum(lits) == v  (scope size is small, <= 8 for minesweeper clues)
  function addEqualsK(cls, lits, v) {
    const m = lits.length;
    if (v < 0 || v > m) { cls.push([]); return; }
    // at most v: every (v+1)-subset cannot be all true
    forEachCombination(lits, v + 1, sub => cls.push(sub.map(l => -l)));
    // at least v: every (m-v+1)-subset cannot be all false
    forEachCombination(lits, m - v + 1, sub => cls.push(sub.slice()));
  }

  // One symbol per cell keeps archived rows and cell indices stable for clues 10–13.
  const CLUE_CODES = '0123456789ABCD';
  const WALL_VALUES = Object.freeze([0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 22, 23, 24, 33, 111, 112, 113, 122, 1111]);
  const WALL_CODES = '012345678abcdefghijklmn';
  const clueValue = (ch, wall = false) => ch && ch.length === 1
    ? (wall ? (WALL_VALUES[WALL_CODES.indexOf(ch)] ?? -1) : CLUE_CODES.indexOf(ch)) : -1;
  const clueCode = (value, wall = false) => wall ? WALL_CODES[WALL_VALUES.indexOf(value)] : CLUE_CODES[value];
  const mineWeight = (row, col, multi) => multi && (row + col) % 2 === 1 ? 2 : 1;
  const clueMatches = (value, actual, liar, cancellation = false, cross = false) => {
    if (cross) return actual === value; // [X] 十字线普通雷数，精确相等
    if (cancellation) return actual === value || actual === -value;
    if (liar) return Math.abs(actual - value) === 1;
    return actual === value;
  };

  // [X] cross-line clue: the clue cell plus the four axis directions at
  // distances 1..reach (default 2). Horizontal and vertical arms overlap only
  // at the centre, so the result is sorted and de-duplicated. Boundary cells
  // are clipped; an 8x8 interior clue covers at most 9 cells.
  function crossRegion(N, cell, reach = 2) {
    const r = Math.floor(cell / N), c = cell % N;
    const out = new Set([cell]);
    for (let d = 1; d <= reach; d++) {
      const candidates = [[r - d, c], [r + d, c], [r, c - d], [r, c + d]];
      for (const [rr, cc] of candidates) {
        if (rr >= 0 && rr < N && cc >= 0 && cc < N) out.add(rr * N + cc);
      }
    }
    return [...out].sort((a, b) => a - b);
  }

  function crossSum(board, N, cell, reach = 2) {
    let sum = 0;
    for (const i of crossRegion(N, cell, reach)) if (board[i]) sum++;
    return sum;
  }

  // [X] CNF: ordinary exact sum over the cross-line region literals. The region
  // has at most 9 cells for reach 2, so the subset enumeration in addEqualsK
  // stays small.
  function addCrossClue(cls, lits, value) {
    addEqualsK(cls, lits, value);
  }

  // [X] is mutually exclusive with the other clue-semantics variants.
  function crossConflict(c) {
    return c && (c.multi === true || c.liar === true || c.wall === true ||
      c.cancellation === true || c.kind === 'cancellation-clue');
  }

  // [N] cancellation variant: checker coloring Coloring[r,c]=(r+c)%2.
  // Even-color mines carry sign +1, odd-color mines -1, i.e. weight 1-2*color.
  // The clue value is the absolute signed sum (difference of the two color counts).
  function cancellationSign(N, cell, coloring = 'checker') {
    const r = Math.floor(cell / N), c = cell % N;
    if (coloring !== 'checker') throw new Error('暂只支持 checker 相消染色');
    return ((r + c) & 1) === 0 ? 1 : -1;
  }

  function cancellationSum(board, N, cell) {
    const r = Math.floor(cell / N), col = cell % N;
    let sum = 0;
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const rr = r + dr, cc = col + dc;
      if (rr >= 0 && rr < N && cc >= 0 && cc < N && board[rr * N + cc])
        sum += cancellationSign(N, rr * N + cc);
    }
    return sum;
  }

  // [N] CNF: the signed neighbour sum must equal +value or -value (for value 0
  // this is just sum == 0). Neighbour count is at most 8, so enumerate every
  // assignment mask and forbid the ones whose signed sum is not allowed.
  function addCancellationClue(cls, lits, signs, value) {
    const m = lits.length;
    for (let mask = 0; mask < 1 << m; mask++) {
      let sum = 0;
      for (let i = 0; i < m; i++) if (mask & (1 << i)) sum += signs[i];
      if (sum !== value && sum !== -value)
        cls.push(lits.map((lit, i) => mask & (1 << i) ? -lit : lit));
    }
  }

  function readTotal(N, items, editor = false) {
    let total = null;
    for (const { kind, value } of items) {
      if (kind !== 'total' || (editor && (value == null || value === ''))) continue;
      if (!Number.isInteger(value) || value < 0 || value > N * N) return { error: '[R] 总雷数须为 0 至 ' + N * N + ' 的整数' };
      if (total !== null && total !== value) return { error: '[R] 总雷数冲突' };
      total = value;
    }
    return { total };
  }

  const wallOffsets = [[-1, -1], [-1, 0], [-1, 1], [0, 1], [1, 1], [1, 0], [1, -1], [0, -1]];
  function wallRing(height, width, cell) {
    const r = Math.floor(cell / width), c = cell % width;
    return wallOffsets.map(([dr, dc]) => {
      const rr = r + dr, cc = c + dc;
      return rr < 0 || rr >= height || cc < 0 || cc >= width ? -1 : rr * width + cc;
    });
  }
  const wallValuesByMask = Array.from({ length: 256 }, (_, mask) => {
    if (mask === 255) return 8;
    const lengths = [];
    for (let k = 0; k < 8; k++) {
      const bit = i => mask & (1 << (i & 7));
      if (!bit(k) || bit(k - 1)) continue;
      let length = 1;
      while (bit(k + length)) length++;
      lengths.push(length);
    }
    return Number(lengths.sort((a, b) => a - b).join(''));
  });
  const wallMasksByValue = new Map(WALL_VALUES.map(v => [v, []]));
  wallValuesByMask.forEach((v, m) => wallMasksByValue.get(v).push(m));
  function wallDomain(ring, value, state) {
    let mines = 0, empty = 0;
    ring.forEach((cell, k) => {
      if (cell < 0 || state[cell] === 0) empty |= 1 << k;
      else if (state[cell] === 1) mines |= 1 << k;
    });
    return (wallMasksByValue.get(value) || []).filter(mask => (mask & mines) === mines && !(mask & empty));
  }
  const wallCount = value => [...String(value)].reduce((sum, digit) => sum + Number(digit), 0);
  const wallLabel = (value, stacked = false) => {
    const digits = [...String(value)];
    return stacked && digits.length > 2 ? digits.slice(0, 2).join(' ') + '\n' + digits.slice(2).join(' ') : digits.join(' ');
  };
  function wallClue(board, height, width, cell) {
    return wallValuesByMask[wallRing(height, width, cell).reduce((m, i, k) => i >= 0 && board[i] ? m | (1 << k) : m, 0)];
  }
  function addWallClue(cls, height, width, cell, value) {
    const ring = wallRing(height, width, cell);
    const present = ring.reduce((m, i, k) => i >= 0 ? m | (1 << k) : m, 0);
    // Forbid only complete assignments to the in-board neighbours. Off-board sites stay empty.
    for (let mask = present; ; mask = (mask - 1) & present) {
      if (wallValuesByMask[mask] !== value)
        cls.push(ring.flatMap((i, k) => i < 0 ? [] : [mask & (1 << k) ? -(i + 1) : i + 1]));
      if (!mask) break;
    }
  }

  // [D] domino: every mine has exactly one in-board orthogonal mine neighbour.
  // Orthogonal neighbours only; diagonal contact is allowed. Off-board sites
  // are not counted, so boundary cells use their in-board neighbours alone.
  function orthNeighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N;
    const out = [];
    if (r > 0) out.push(cell - N);
    if (r + 1 < N) out.push(cell + N);
    if (c > 0) out.push(cell - 1);
    if (c + 1 < N) out.push(cell + 1);
    return out;
  }

  // Reusable CNF for the global [D] constraint. Only the shared x_i variables
  // are used: for each v, if v is a mine then at least one orth neighbour is a
  // mine (pairing), and no pair of orth neighbours can both be mines (at most
  // one partner). When v is safe all clauses built for v are tautological via
  // -x_v, so safe cells impose nothing.
  function addDominoClauses(cls, N) {
    const n = N * N;
    for (let v = 0; v < n; v++) {
      const nb = orthNeighbors(N, v);
      cls.push([-(v + 1), ...nb.map(u => u + 1)]);
      for (let i = 0; i < nb.length; i++) {
        for (let j = i + 1; j < nb.length; j++) {
          cls.push([-(v + 1), -(nb[i] + 1), -(nb[j] + 1)]);
        }
      }
    }
  }

  function dominoClauses(N) {
    const cls = [];
    addDominoClauses(cls, N);
    return cls;
  }

  function checkDomino(board, N) {
    const n = N * N;
    for (let v = 0; v < n; v++) {
      if (!board[v]) continue;
      let partners = 0;
      for (const u of orthNeighbors(N, v)) if (board[u]) partners++;
      if (partners !== 1) return false;
    }
    return true;
  }

  // [D] Three-cell runs: one center cell plus any two distinct orthogonal
  // neighbours. Opposite neighbours form a straight three; perpendicular
  // neighbours form an L. Diagonal triples are never included. Each block is
  // sorted and deduplicated by its cell set.
  function dominoRunBlocks(N) {
    const blocks = [];
    const seen = new Set();
    for (let v = 0; v < N * N; v++) {
      const nb = orthNeighbors(N, v);
      for (let i = 0; i < nb.length; i++) {
        for (let j = i + 1; j < nb.length; j++) {
          const block = [v, nb[i], nb[j]].sort((a, b) => a - b);
          const key = block.join(',');
          if (seen.has(key)) continue;
          seen.add(key);
          blocks.push(block);
        }
      }
    }
    return blocks;
  }

  function addWeightedClue(cls, lits, weights, value, liar) {
    // At most eight distinct neighbours. Forbid assignments with a disallowed sum.
    const m = lits.length;
    const max = weights.reduce((a, w) => a + w, 0);
    if (!liar && (value < 0 || value > max)) cls.push([]);
    else if (!liar && (value === 0 || value === max)) {
      for (const lit of lits) cls.push([value === 0 ? -lit : lit]);
    } else {
      for (let mask = 0; mask < 1 << m; mask++) {
        let sum = 0;
        for (let i = 0; i < m; i++) if (mask & (1 << i)) sum += weights[i];
        if (!clueMatches(value, sum, liar)) cls.push(lits.map((lit, i) => mask & (1 << i) ? -lit : lit));
      }
    }
  }

  // Sinz sequential-counter at-most-k encoding over lits.
  function addAtMostK(cls, lits, k, newVar) {
    const n = lits.length;
    if (k < 0) { cls.push([]); return; }
    if (k === 0) { for (const l of lits) cls.push([-l]); return; }
    if (k >= n) return;
    const s = [];
    for (let i = 0; i < n - 1; i++) {
      const row = [];
      for (let j = 0; j < k; j++) row.push(newVar());
      s.push(row);
    }
    cls.push([-lits[0], s[0][0]]);
    for (let i = 1; i < n - 1; i++) {
      cls.push([-lits[i], s[i][0]]);
      cls.push([-s[i - 1][0], s[i][0]]);
      for (let j = 1; j < k; j++) {
        cls.push([-lits[i], -s[i - 1][j - 1], s[i][j]]);
        cls.push([-s[i - 1][j], s[i][j]]);
      }
      cls.push([-lits[i], -s[i - 1][k - 1]]);
    }
    cls.push([-lits[n - 1], -s[n - 2][k - 1]]);
  }

  function addAtLeastK(cls, lits, k, newVar) {
    addAtMostK(cls, lits.map(l => -l), lits.length - k, newVar);
  }

  function addCardinalityRange(cls, lits, min, max, newVar) {
    addAtMostK(cls, lits, max, newVar);
    if (min > 0) addAtLeastK(cls, lits, min, newVar);
  }

  function addEqualsKCard(cls, lits, k, newVar) {
    addCardinalityRange(cls, lits, k, k, newVar);
  }

  // [C] eight-connected: the set of mines must induce one connected component
  // in the 8-neighbour grid graph (empty / single mine is connected).
  // Root = smallest-index mine. Reachability layers: R[t][v] = "v is a mine and
  // reachable from root within t steps through mines". T = N*N-1 steps suffice.
  function addConnected(cls, N, newVar, orthogonal) {
    const n = N * N;
    const x = i => i + 1; // mine literal of cell i
    const nb = [];
    for (let i = 0; i < n; i++) {
      const r = Math.floor(i / N), c = i % N;
      const list = [];
      for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
        if (!dr && !dc) continue;
          if (orthogonal && Math.abs(dr) + Math.abs(dc) !== 1) continue;
        const rr = r + dr, cc = c + dc;
        if (rr >= 0 && rr < N && cc >= 0 && cc < N) list.push(rr * N + cc);
      }
      nb.push(list);
    }
    // root[v] <=> v is the smallest-index mine
    const root = [];
    for (let v = 0; v < n; v++) root.push(newVar());
    for (let v = 0; v < n; v++) {
      cls.push([-root[v], x(v)]);
      for (let u = 0; u < v; u++) cls.push([-root[v], -x(u)]);
      const cl = [-x(v), root[v]];
      for (let u = 0; u < v; u++) cl.push(x(u));
      cls.push(cl);
    }
    const T = n - 1;
    // R[t][v]
    const R = [];
    for (let t = 0; t <= T; t++) R.push(new Array(n));
    for (let v = 0; v < n; v++) {
      R[0][v] = newVar();
      cls.push([-R[0][v], root[v]]);
      cls.push([-root[v], R[0][v]]);
    }
    for (let t = 1; t <= T; t++) {
      const prev = R[t - 1];
      const cur = R[t];
      for (let v = 0; v < n; v++) {
        const rv = newVar();
        cur[v] = rv;
        cls.push([-rv, x(v)]); // only mines can be reached
        const back = [-rv, prev[v]];
        for (const u of nb[v]) back.push(prev[u]);
        cls.push(back); // rv -> prev[v] or some neighbour was reached
        cls.push([-x(v), -prev[v], rv]);
        for (const u of nb[v]) cls.push([-x(v), -prev[u], rv]);
      }
    }
    for (let v = 0; v < n; v++) cls.push([-x(v), R[T][v]]);
  }

  function addConnected8(cls,N,newVar){addConnected(cls,N,newVar,false);}
  function addConnected4(cls,N,newVar){addConnected(cls,N,newVar,true);}

  function quadBlock(N, top) {
    if (!Number.isInteger(top) || top < 0 || top >= N * (N - 1) || top % N === N - 1) return null;
    return [top, top + 1, top + N, top + N + 1];
  }

  // Independent layered CNF for [O]. All boundary mines share the exterior;
  // safe reachability instead starts at the first safe cell, inside the board.
  function addOutside(cls,N,newVar){
    const n=N*N,adj=Array.from({length:n},(_,c)=>{
      const r=Math.floor(c/N),k=c%N;
      return [r?c-N:-1,k?c-1:-1,k+1<N?c+1:-1,r+1<N?c+N:-1].filter(u=>u>=0);
    }),edge=c=>c<N||c>=n-N||c%N===0||c%N===N-1;
    for(const sign of [-1,1]){
      const lit=c=>sign*(c+1),roots=Array.from({length:n},()=>newVar());
      for(let c=0;c<n;c++){
        cls.push([-roots[c],lit(c)]);
        if(sign===1){if(edge(c))cls.push([-lit(c),roots[c]]);else cls.push([-roots[c]]);}
        else {for(let u=0;u<c;u++)cls.push([-roots[c],-lit(u)]);
          cls.push([-lit(c),roots[c],...Array.from({length:c},(_,u)=>lit(u))]);}
      }
      let prev=roots;
      for(let t=1;t<n;t++){
        const cur=Array.from({length:n},()=>newVar());
        for(let c=0;c<n;c++){
          cls.push([-cur[c],lit(c)],[-cur[c],prev[c],...adj[c].map(u=>prev[u])]);
          for(const u of [c,...adj[c]])cls.push([-lit(c),-prev[u],cur[c]]);
        }
        prev=cur;
      }
      for(let c=0;c<n;c++)cls.push([-lit(c),prev[c]]);
    }
  }

  function quadBlocks(N) {
    const blocks = [];
    for (let r = 0; r < N - 1; r++) for (let c = 0; c < N - 1; c++) blocks.push(quadBlock(N, r * N + c));
    return blocks;
  }

  // Every consecutive length-three segment, including both diagonals.
  function tripleBlocks(N) {
    const blocks = [];
    for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
      for (const [dr, dc] of [[0, 1], [1, 0], [1, 1], [1, -1]]) {
        const rr = r + 2 * dr, cc = c + 2 * dc;
        if (rr >= 0 && rr < N && cc >= 0 && cc < N)
          blocks.push([r * N + c, (r + dr) * N + c + dc, rr * N + cc]);
      }
    }
    return blocks;
  }

  // Build CNF clauses for every constraint, sharing variable numbering.
  // facts are NOT part of enc; they are added separately per SAT call.
  function encodeConstraints(N, constraints) {
    const n = N * N;
    let varCount = n;
    const newVar = () => ++varCount;
    const enc = [];
    const hasCross = constraints.some(c => c.cross === true || c.kind === 'cross-clue');
    if (hasCross && constraints.some(c => c.kind === 'domino'))
      throw new Error('[X] 十字线不能与 [D] 多米诺同时启用');
    for (const c of constraints) {
      const cls = [];
      const isCross = c.cross === true || c.kind === 'cross-clue';
      if((c.p||c.e)&&[c.p,c.e,c.wall,c.multi,c.liar,c.cancellation,isCross].filter(Boolean).length!==1)
        throw new Error('[P]、[E] 与其他数字读法不能同时解释一条线索');
      if (isCross && crossConflict(c))
        throw new Error('[X] 十字线不能与 [M]、[L]、[N] 或 [W] 同时解释线索');
      if(c.kind==='clue'&&c.p){
        Wall2.addClue(cls,N,c.cell,c.value);
      }else if(c.kind==='clue'&&c.e){
        Eye.addClue(cls,N,c.cell,c.value,newVar,addEqualsKCard);
      }else if (c.kind === 'clue' && c.wall) {
        addWallClue(cls, N, N, c.cell, c.value);
      } else if (c.kind === 'clue' || c.kind === 'cancellation-clue' || isCross) {
        if (isCross) {
          const reach = Number.isInteger(c.reach) && c.reach > 0 ? c.reach : 2;
          const lits = crossRegion(N, c.cell, reach).map(i => i + 1);
          addCrossClue(cls, lits, c.value);
        } else {
        const r = Math.floor(c.cell / N), col = c.cell % N;
        const lits = [];
        for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
          if (!dr && !dc) continue;
          const rr = r + dr, cc = col + dc;
          if (rr >= 0 && rr < N && cc >= 0 && cc < N) lits.push(rr * N + cc + 1);
        }
        if (c.cancellation === true || c.kind === 'cancellation-clue') {
          const signs = lits.map(lit => cancellationSign(N, lit - 1, c.coloring));
          addCancellationClue(cls, lits, signs, c.value);
        } else if (c.multi || c.liar) {
          const weights = lits.map(l => mineWeight(Math.floor((l - 1) / N), (l - 1) % N, c.multi));
          addWeightedClue(cls, lits, weights, c.value, c.liar);
        }
        else addEqualsK(cls, lits, c.value);
        }
      } else if (c.kind === 'conn') {
        addConnected8(cls, N, newVar);
      } else if (c.kind === 'outside') {
        addOutside(cls,N,newVar);
      } else if (c.kind === 'triple') {
        for (const block of tripleBlocks(N)) cls.push(block.map(i => -(i + 1)));
      } else if (c.kind === 'quad') {
        for (const block of quadBlocks(N)) cls.push(block.map(i => i + 1));
      } else if (c.kind === 'total') {
        const lits = [];
        for (let i = 0; i < n; i++) lits.push(i + 1);
        addEqualsKCard(cls, lits, c.value, newVar);
      } else if (c.kind === 'domino') {
        addDominoClauses(cls, N);
      } else if(c.kind==='snake'){
        Snake.addClauses(cls,N,newVar,addEqualsKCard,addConnected4);
      } else if (c.kind === 'balance') {
        if (!Balance) throw new Error('[B] 均衡核心未加载');
        Balance.addClauses(cls, N, newVar);
      } else {
        throw new Error('unknown constraint kind ' + c.kind);
      }
      enc.push(cls);
    }
    return { varCount, enc };
  }

  function clueSum(board, N, cell, multi) {
    const r = Math.floor(cell / N), col = cell % N;
    let sum = 0;
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const rr = r + dr, cc = col + dc;
      if (rr >= 0 && rr < N && cc >= 0 && cc < N && board[rr * N + cc]) sum += mineWeight(rr, cc, multi);
    }
    return sum;
  }

  // Check whether a constraint holds on a complete board (1 = mine, 0 = safe).
  function checkConstraint(c, board, N) {
    const n = N * N;
    const isCross = c.cross === true || c.kind === 'cross-clue';
    if (c.kind === 'clue' || c.kind === 'cancellation-clue' || isCross) {
      if(c.p)return Wall2.clue(board,N,c.cell)===c.value;
      if(c.e)return Eye.clue(Array.from(board,Number),N,c.cell)===c.value;
      if (c.wall) return wallClue(board, N, N, c.cell) === c.value;
      if (isCross)
        return clueMatches(c.value, crossSum(board, N, c.cell, c.reach || 2), false, false, true);
      if (c.cancellation === true || c.kind === 'cancellation-clue')
        return clueMatches(c.value, cancellationSum(board, N, c.cell), false, true);
      return clueMatches(c.value, clueSum(board, N, c.cell, c.multi), c.liar);
    }
    if(c.kind==='snake')return Snake.check(board,N).ok;
    if (c.kind === 'triple') return tripleBlocks(N).every(block => block.some(i => !board[i]));
    if (c.kind === 'quad') return quadBlocks(N).every(block => block.some(i => board[i]));
    if(c.kind==='outside'){
      const seen=new Set();let safes=0;
      const adj=c=>{const r=Math.floor(c/N),k=c%N;return [r?c-N:-1,k?c-1:-1,k+1<N?c+1:-1,r+1<N?c+N:-1].filter(u=>u>=0);};
      for(let i=0;i<n;i++)if(!seen.has(i)){
        const val=!!board[i],q=[i];seen.add(i);let edge=false;
        for(let j=0;j<q.length;j++){const v=q[j];edge||=v<N||v>=n-N||v%N===0||v%N===N-1;
          for(const u of adj(v))if(!!board[u]===val&&!seen.has(u)){seen.add(u);q.push(u);}}
        if(val&&!edge||!val&&++safes>1)return false;
      }
      return true;
    }
    if (c.kind === 'total') {
      let s = 0;
      for (let i = 0; i < n; i++) s += board[i] ? 1 : 0;
      return s === c.value;
    }
    if (c.kind === 'balance') return Balance.check(board, N);
    if (c.kind === 'conn') {
      const mines = [];
      for (let i = 0; i < n; i++) if (board[i]) mines.push(i);
      if (mines.length <= 1) return true;
      const inSet = new Uint8Array(n);
      for (const m of mines) inSet[m] = 1;
      const stack = [mines[0]];
      const seen = new Uint8Array(n);
      seen[mines[0]] = 1;
      let cnt = 1;
      while (stack.length) {
        const v = stack.pop();
        const r = Math.floor(v / N), col = v % N;
        for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
          if (!dr && !dc) continue;
          const rr = r + dr, cc = col + dc;
          if (rr < 0 || rr >= N || cc < 0 || cc >= N) continue;
          const u = rr * N + cc;
          if (inSet[u] && !seen[u]) { seen[u] = 1; cnt++; stack.push(u); }
        }
      }
      return cnt === mines.length;
    }
    if (c.kind === 'domino') return checkDomino(board, N);
    throw new Error('unknown constraint kind ' + c.kind);
  }

  function popcount(x) {
    let c = 0;
    while (x) { x &= x - 1; c++; }
    return c;
  }

  // MaxSAT: maximize the number of satisfied constraints subject to hard facts.
  // facts: Int8Array(n) with -1 unknown / 0 safe / 1 mine
  // constraints: [{kind:'clue',cell,value} | {kind:'conn'} | {kind:'total',value}]
  // Returns {max, total, results:[{mask, witness:Uint8Array, satisfied:[indices]}], calls}
  function solveMax(N, facts, constraints) {
    const n = N * N;
    const m = constraints.length;
    if (m > 20) throw new Error('too many constraints for subset search: ' + m);
    const { varCount, enc } = encodeConstraints(N, constraints);
    const cache = new Map();
    const unsatMasks = [];
    let calls = 0;

    function satCheck(mask) {
      if (cache.has(mask)) return cache.get(mask);
      for (const um of unsatMasks) if ((um & mask) === um) { cache.set(mask, null); return null; }
      const s = new SatSolver();
      for (let i = 0; i < varCount; i++) s.newVar();
      for (let i = 0; i < n; i++) {
        if (facts[i] === 1) s.addClause([i + 1]);
        else if (facts[i] === 0) s.addClause([-(i + 1)]);
      }
      for (let i = 0; i < m; i++) {
        if (mask & (1 << i)) for (const cl of enc[i]) s.addClause(cl);
      }
      calls++;
      let res = null;
      if (s.ok && s.solve()) {
        const witness = new Uint8Array(n);
        for (let i = 0; i < n; i++) witness[i] = s.val[i + 1] === 1 ? 1 : 0;
        res = { mask, witness };
      }
      cache.set(mask, res);
      if (!res) unsatMasks.push(mask);
      return res;
    }

    for (let k = m; k >= 0; k--) {
      const results = [];
      const limit = 1 << m;
      for (let mask = 0; mask < limit; mask++) {
        if (popcount(mask) !== k) continue;
        const r = satCheck(mask);
        if (r) {
          const satisfied = [];
          for (let i = 0; i < m; i++) {
            if (checkConstraint(constraints[i], r.witness, N)) satisfied.push(i);
          }
          results.push({ mask, witness: r.witness, satisfied });
        }
      }
      if (results.length) return { max: k, total: m, results, calls };
    }
    return { max: -1, total: m, results: [], calls };
  }

  // ------------------------------------------------------------------
  // Auto hint computation (mimics the game's ExplainStep in simplified form)
  // ------------------------------------------------------------------
  // candidates: [{kind:'clue',cell,value} | {kind:'conn'} |
  //              {kind:'balance'} | {kind:'total',value}]
  // Returns { evidence:[candidate indices], targets:[{cell, value}], cost, backbone, stats } or null.
  function computeHint(N, facts, candidates, opts) {
    opts = opts || {};
    const n = N * N;
    const maxCheapCost = opts.maxCost == null ? 4 : opts.maxCost;
    const t0 = Date.now();
    let satCalls = 0, solveMs = 0, buildMs = 0, backboneCalls = 0, bbMs = 0;

    function lit(i, v) { return v ? i + 1 : -(i + 1); }

    // Pre-encode each non-global candidate independently (clues share only x
    // vars; [C]/[B] get their own aux var blocks). This avoids re-encoding on
    // every SAT call.
    const pre = candidates.map(c => {
      if (c.kind === 'total' || c.kind === 'balance') return null;
      const e = encodeConstraints(N, [c]);
      return { varCount: e.varCount, clauses: e.enc[0] };
    });

    function solveWith(cons, extraLit) {
      satCalls++;
      const useGeneric = cons.some(c => c.kind === 'total' || c.kind === 'balance');
      const s = new SatSolver();
      if (useGeneric) {
        const { varCount, enc } = encodeConstraints(N, cons);
        for (let i = 0; i < varCount; i++) s.newVar();
        for (let i = 0; i < n; i++) {
          if (facts[i] === 1) s.addClause([i + 1]);
          else if (facts[i] === 0) s.addClause([-(i + 1)]);
        }
        if (extraLit) s.addClause([extraLit]);
        for (const e of enc) for (const cl of e) s.addClause(cl);
      } else {
        let maxVar = n;
        const blocks = [];
        for (const c of cons) {
          const pe = pre[c._ci != null ? c._ci : candidates.indexOf(c)];
          blocks.push(pe);
          if (pe.varCount > maxVar) maxVar = pe.varCount;
        }
        s.nVars = maxVar;
        for (let i = 0; i < n; i++) {
          if (facts[i] === 1) s.clauses.push([i + 1]);
          else if (facts[i] === 0) s.clauses.push([-(i + 1)]);
        }
        if (extraLit) s.clauses.push([extraLit]);
        for (const b of blocks) for (const cl of b.clauses) s.clauses.push(cl.slice());
      }
      const tt0 = Date.now();
      const ok = s.ok && s.solve();
      solveMs += Date.now() - tt0;
      return ok ? s : null;
    }

    // 1) Backbone under all non-global candidates (cheap clues + [C]),
    //    using one incremental solver (learned clauses carry over between flips).
    const cheapIdx = [];
    for (let i = 0; i < candidates.length; i++) {
      if (candidates[i].kind !== 'total' && candidates[i].kind !== 'balance') {
        candidates[i]._ci = i;
        cheapIdx.push(i);
      }
    }
    if (!cheapIdx.length) return null;
    const cheapCons = cheapIdx.map(i => candidates[i]);
    let maxVar = n;
    for (const i of cheapIdx) if (pre[i].varCount > maxVar) maxVar = pre[i].varCount;
    const fullSolver = new SatSolver();
    fullSolver.nVars = maxVar;
    for (let i = 0; i < n; i++) {
      if (facts[i] === 1) fullSolver.clauses.push([i + 1]);
      else if (facts[i] === 0) fullSolver.clauses.push([-(i + 1)]);
    }
    for (const i of cheapIdx) for (const cl of pre[i].clauses) fullSolver.clauses.push(cl.slice());
    const tb = Date.now();
    satCalls++;
    if (!fullSolver.solveAssume([])) return null;
    const M = new Uint8Array(n);
    for (let i = 0; i < n; i++) M[i] = fullSolver.val[i + 1] === 1 ? 1 : 0;
    const backbone = [];
    for (let i = 0; i < n; i++) {
      if (facts[i] !== -1) continue;
      backboneCalls++;
      satCalls++;
      if (!fullSolver.solveAssume([lit(i, 1 - M[i])])) backbone.push({ cell: i, value: M[i] });
    }
    bbMs = Date.now() - tb;
    if (!backbone.length) return { evidence: [], targets: [], cost: 0, backbone: [], stats: { satCalls, ms: Date.now() - t0 } };

    // 2) Cost-ordered evidence search over cheap candidates (each cost 1).
    const maxK = Math.min(cheapIdx.length, maxCheapCost);
    // perCell mode: for every deducible cell find its own minimum-cost evidence
    if (opts.perCell) {
      const foundMap = new Map(); // cell -> {cell, value, cost, evidence}
      // Build one incremental solver for a subset of candidates;
      // then test all backbone flips on the same solver (learned clauses shared).
      function subsetSolver(combo) {
        let mv = n;
        for (const i of combo) if (pre[i].varCount > mv) mv = pre[i].varCount;
        const s = new SatSolver();
        s.nVars = mv;
        for (let i = 0; i < n; i++) {
          if (facts[i] === 1) s.clauses.push([i + 1]);
          else if (facts[i] === 0) s.clauses.push([-(i + 1)]);
        }
        for (const ci of combo) for (const cl of pre[ci].clauses) s.clauses.push(cl.slice());
        return s;
      }
      for (let k = 1; k <= maxK; k++) {
        const combo = [];
        (function rec(start, left) {
          if (foundMap.size === backbone.length) return;
          if (left === 0) {
            const sv = subsetSolver(combo);
            satCalls++;
            if (!sv.solveAssume([])) return; // inconsistent
            for (const b of backbone) {
              if (foundMap.has(b.cell)) continue;
              satCalls++;
              if (!sv.solveAssume([lit(b.cell, 1 - b.value)])) {
                foundMap.set(b.cell, { cell: b.cell, value: b.value, cost: k, evidence: combo.slice() });
              }
            }
            return;
          }
          for (let i = start; i <= cheapIdx.length - left; i++) {
            combo.push(cheapIdx[i]);
            rec(i + 1, left - 1);
            combo.pop();
            if (foundMap.size === backbone.length) return;
          }
        })(0, k);
        if (foundMap.size === backbone.length) break;
      }
      const hints = Array.from(foundMap.values());
      const unfound = backbone.filter(b => !foundMap.has(b.cell));
      return {
        backbone, hints, unfound,
        cost: hints.length ? Math.min(...hints.map(h => h.cost)) : -1,
        maxCost: maxK,
        stats: { satCalls, ms: Date.now() - t0, solveMs, bbMs, backboneCalls }
      };
    }
    for (let k = 1; k <= maxK; k++) {
      const combo = [];
      let found = null;
      (function rec(start, left) {
        if (found) return;
        if (left === 0) {
          const cons = combo.map(i => candidates[i]);
          let plainKnown = null; // null unknown, true SAT, false UNSAT
          const forced = [];
          let consistent = true;
          for (const b of backbone) {
            const flip = solveWith(cons, lit(b.cell, 1 - b.value));
            if (flip) continue; // consistent and b not forced
            if (plainKnown === null) { plainKnown = !!solveWith(cons, 0); }
            if (!plainKnown) { consistent = false; break; }
            forced.push(b);
          }
          if (consistent && forced.length) found = { evidence: combo.slice(), targets: forced, cost: k };
          return;
        }
        for (let i = start; i <= cheapIdx.length - left; i++) {
          combo.push(cheapIdx[i]);
          rec(i + 1, left - 1);
          combo.pop();
          if (found) return;
        }
      })(0, k);
      if (found) {
        found.backbone = backbone;
        found.stats = { satCalls, ms: Date.now() - t0, solveMs, bbMs, backboneCalls };
        return found;
      }
    }
    return { evidence: [], targets: [], cost: -1, backbone, stats: { satCalls, ms: Date.now() - t0 } };
  }

  return {
    SatSolver,
    encodeConstraints,
    checkConstraint,
    ruleFlags: Object.freeze(['conn', 'outside', 'quad', 'triple', 'multi', 'liar', 'wall', 'domino', 'cancellation', 'cross','p','e','snake','balance']),
    tripleBlocks,
    quadBlock,
    quadBlocks,
    orthNeighbors,
    addDominoClauses,
    dominoClauses,
    checkDomino,
    dominoRunBlocks,
    solveMax,
    addEqualsK,
    addWeightedEqualsK: (cls, lits, weights, value) => addWeightedClue(cls, lits, weights, value, false),
    addWeightedClue,
    addEqualsKCard,
    addCardinalityRange,
    clueCode,
    clueValue,
    clueMatches,
    readTotal,
    clueSum,
    crossRegion,
    crossSum,
    addCrossClue,
    cancellationSign,
    cancellationSum,
    addCancellationClue,
    WALL_VALUES,
    wallClue,
    wallCount,
    wallLabel,
    wallRing,
    wallDomain,
    addWallClue,
    mineWeight,
    addConnected8,
    addConnected4,
    computeHint,
  };
});
