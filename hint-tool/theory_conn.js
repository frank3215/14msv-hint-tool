/*
 * JS port of the [C] eight-connected propagator (the role of C++ Minisat's
 * ActiveVerticesConnected constraint), exposed as a lazy-clause-generation
 * theory for engine.js SatSolver.
 *
 * Given the partial assignment of x_v (1 = mine/active, -1 = safe/removed,
 * 0 = unknown), let A = active, R = removed, G' = G \ R:
 *   - if two active mines lie in different components of G' -> conflict;
 *   - if A non-empty, every unknown vertex outside the component C of an
 *     active mine cannot be a mine (it would form a separate component) ->
 *     force that variable false;
 *   - if |A| >= 2, any unknown vertex v whose removal from G' disconnects two
 *     active mines must be a mine -> force v true.
 * All three rules are sound for "the mines induce one 8-connected component".
 * Reasons are returned as true literals (premises); SatSolver turns them into
 * clauses [-premise...] / [lit, -premise...] and learns from them normally.
 */
'use strict';

function makeConnTheory(height, width = height) {
  const n = height * width;
  const adj = [];
  for (let i = 0; i < n; i++) {
    const r = (i / width) | 0, c = i % width, list = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const rr = r + dr, cc = c + dc;
      if (rr >= 0 && rr < height && cc >= 0 && cc < width) list.push(rr * width + cc + 1);
    }
    adj.push(list);
  }

  return {
    propagate(solver) {
      const val = solver.val;
      const active = [], removed = [], undef = [];
      for (let v = 1; v <= n; v++) {
        const x = val[v];
        if (x === 1) active.push(v);
        else if (x === -1) removed.push(v);
        else undef.push(v);
      }
      if (active.length === 0) return null;
      const A = active[0];
      const removedMark = new Uint8Array(n + 1);
      for (const r of removed) removedMark[r] = 1;

      // Component of A in G \ R
      const comp = new Uint8Array(n + 1);
      comp[A] = 1;
      const q = [A];
      for (let qi = 0; qi < q.length; qi++) {
        const v = q[qi];
        for (const u of adj[v - 1]) if (!removedMark[u] && !comp[u]) { comp[u] = 1; q.push(u); }
      }

      // Rule 1: several active components -> conflict (premises: A, B true; R false)
      for (let k = 1; k < active.length; k++) {
        const b = active[k];
        if (!comp[b]) {
          const conflict = [A, b];
          for (const r of removed) conflict.push(-r);
          return { conflict };
        }
      }

      const props = [];
      // Rule 2: unknown vertices outside A's component cannot be mines
      for (const v of undef) {
        if (!comp[v]) {
          const reason = [A];
          for (const r of removed) reason.push(-r);
          props.push({ lit: -v, reason });
        }
      }

      // Rule 3: cut vertices separating active mines are forced to be mines
      if (active.length >= 2) {
        for (const v of undef) {
          if (!comp[v]) continue;
          const seen = new Uint8Array(n + 1);
          seen[v] = 1; seen[A] = 1;
          const qq = [A];
          for (let qi = 0; qi < qq.length; qi++) {
            const x = qq[qi];
            for (const u of adj[x - 1]) if (!removedMark[u] && !seen[u]) { seen[u] = 1; qq.push(u); }
          }
          let b = 0;
          for (let k = 1; k < active.length; k++) if (!seen[active[k]]) { b = active[k]; break; }
          if (b) {
            const reason = [A, b];
            for (const r of removed) reason.push(-r);
            props.push({ lit: v, reason });
          }
        }
      }
      return props.length ? { props } : null;
    }
  };
}

if (typeof module === 'object' && module.exports) module.exports = { makeConnTheory };
else (typeof self !== 'undefined' ? self : this).HintConnTheory = { makeConnTheory };
