/* Reduce the archived facts needed for one hint. Runs in a Web Worker or Node. */
(function (factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./minisat_js.js'), require('./theory_conn.js'),require('./outside_rules.js'));
  } else {
    importScripts('engine.js?v=12', 'minisat_js.js', 'theory_conn.js?v=2','outside_rules.js?v=1');
    const { simplify } = factory(self.HintEngine, self.HintMiniSat, self.HintConnTheory,self.HintOutside);
    self.onmessage = ({ data }) => {
      try { self.postMessage({ result: simplify(data) }); }
      catch (e) { self.postMessage({ error: e.message }); }
    };
  }
})(function (E, MS, CT,Outside) {
  'use strict';

  const area = b => (b.bottom - b.top) * (b.right - b.left);
  const range = (a, b) => Array.from({ length: b - a }, (_, i) => a + i);
  function inside(b, cell, n) {
    const r = Math.floor(cell / n), c = cell % n;
    return r >= b.top && r < b.bottom && c >= b.left && c < b.right;
  }

  function requiredAxes(n, target, clues) {
    const rows = new Set([Math.floor(target / n)]), cols = new Set([target % n]);
    // Preserve each clue's original in-bounds neighbours, even if their facts are erased.
    for (const clue of clues) {
      const row = Math.floor(clue.cell / n), col = clue.cell % n;
      for (const r of range(Math.max(0, row - 1), Math.min(n, row + 2))) rows.add(r);
      for (const c of range(Math.max(0, col - 1), Math.min(n, col + 2))) cols.add(c);
    }
    return { rows, cols };
  }

  function enclosingRects(n, needed) {
    const rects = [];
    for (let top = Math.min(...needed.rows); top >= 0; top--) for (let left = Math.min(...needed.cols); left >= 0; left--) {
      for (let bottom = Math.max(...needed.rows) + 1; bottom <= n; bottom++) for (let right = Math.max(...needed.cols) + 1; right <= n; right++) {
        rects.push({ top, left, bottom, right });
      }
    }
    return rects.sort((a, b) => area(a) - area(b));
  }

  function makeModel(height, width, clues, quad, conn, weights, liar, wall, triple, outside) {
    const size = height * width;
    const pin = new Set(clues.map(c => c.cell));
    const base = clues.map(c => [-(c.cell + 1)]);
    for (const { cell, value } of clues) {
      if (wall) {
        E.addWallClue(base, height, width, cell, value);
        continue;
      }
      const row = Math.floor(cell / width), col = cell % width, neighbors = [];
      for (let r = Math.max(0, row - 1); r < Math.min(height, row + 2); r++) {
        for (let c = Math.max(0, col - 1); c < Math.min(width, col + 2); c++) {
          if (r !== row || c !== col) neighbors.push(r * width + c + 1);
        }
      }
      if (weights || liar) E.addWeightedClue(base, neighbors, neighbors.map(v => weights ? weights[v - 1] : 1), value, liar);
      else E.addEqualsK(base, neighbors, value);
    }
    if (quad) for (let r = 0; r < height - 1; r++) for (let c = 0; c < width - 1; c++) {
      const a = r * width + c + 1;
      base.push([a, a + 1, a + width, a + width + 1]);
    }
    if (triple) for (let r = 0; r < height; r++) for (let c = 0; c < width; c++) {
      for (const [dr, dc] of [[0, 1], [1, 0], [1, 1], [1, -1]]) {
        const rr = r + 2 * dr, cc = c + 2 * dc;
        if (rr >= 0 && rr < height && cc >= 0 && cc < width)
          base.push([-(r * width + c + 1), -((r + dr) * width + c + dc + 1), -(rr * width + cc + 1)]);
      }
    }
    const theory = Outside.combineTheories(conn ? CT.makeConnTheory(height, width) : null,
      outside?Outside.makeOutsideTheory(height,width):null);

    return (known, extra = 0, bounds) => {
      const solver = new MS.FastSatSolver();
      solver.nVars = size;
      solver.theory = theory;
      for (const clause of base) solver.addClause(clause.slice());
      for (const lit of known) solver.addClause([lit]);
      if (extra) solver.addClause([extra]);
      if (bounds) {
        const fixed = new Int8Array(size + 1);
        for (const cell of pin) fixed[cell + 1] = -1;
        for (const lit of known) fixed[Math.abs(lit)] = Math.sign(lit);
        if (extra) fixed[Math.abs(extra)] = Math.sign(extra);
        const unknown = [];
        let flags = 0;
        for (let v = 1; v <= size; v++) {
          if (fixed[v] === 0) unknown.push(v);
          else if (fixed[v] === 1) flags++;
        }
        const min = Math.max(0, bounds.min - flags), max = Math.min(unknown.length, bounds.max - flags);
        if (min > max) return null;
        const clauses = [];
        E.addCardinalityRange(clauses, unknown, min, max, () => ++solver.nVars);
        for (const clause of clauses) solver.addClause(clause);
      }
      return solver.solve() ? solver.val : null;
    };
  }

  function simplify({ grid, target, evidence, multi, liar, wall }) {
    const n = grid.length, size = n * n, raw = grid.join('');
    const clues = evidence.filter(e => e.kind === 'clue');
    if ((wall && (multi || liar)) || raw[target] !== '.' || !evidence.length ||
        clues.some(c => E.clueValue(raw[c.cell], wall) !== c.value)) {
      throw new Error('原提示缺少有效的目标格或证据。');
    }
    const pin = new Set(clues.map(c => c.cell));
    const quad = evidence.some(e => e.kind === 'quad');
    const triple = evidence.some(e => e.kind === 'triple');
    const conn = evidence.some(e => e.kind === 'conn');
    const outside = evidence.some(e => e.kind === 'outside');
    const total = evidence.find(e => e.kind === 'total')?.value;
    const weights = multi ? Array.from(raw, (_, i) => E.mineWeight(Math.floor(i / n), i % n, true)) : null;
    const full = makeModel(n, n, clues, quad, conn, weights, liar, wall, triple, outside);
    const bounds = total == null ? undefined : { min: total, max: total };
    const model = (facts, extra) => full(facts, extra, bounds);
    const optional = [];
    for (let i = 0; i < size; i++) {
      if (pin.has(i) || raw[i] === '.') continue;
      optional.push(raw[i] === 'F' ? i + 1 : -(i + 1));
    }

    const original = model(optional);
    if (!original) throw new Error('原盘面与原提示证据矛盾，无法简化。');
    const opposite = -original[target + 1] * (target + 1);
    if (model(optional, opposite)) throw new Error('原提示不能唯一确定目标格，无法简化。');

    let rows = range(0, n), cols = range(0, n), retained = optional, view = null;
    const needed = requiredAxes(n, target, clues);
    const steps = [];

    function compactView(rs, cs) {
      const index = new Int16Array(size).fill(-1);
      rs.forEach((r, y) => cs.forEach((c, x) => { index[r * n + c] = y * cs.length + x; }));
      const local = lit => index[Math.abs(lit) - 1] >= 0;
      const mapLit = lit => Math.sign(lit) * (index[Math.abs(lit) - 1] + 1);
      const compactSize = rs.length * cs.length;
      const compactWeights = weights && rs.flatMap(r => cs.map(c => weights[r * n + c]));
      const compact = makeModel(rs.length, cs.length, clues.map(c => ({ ...c, cell: index[c.cell] })), quad, conn, compactWeights, liar, wall, triple, outside);
      // All clue cells and their neighbours are inside. The exterior can
      // contribute any count between its fixed flags and flags + unknowns
      // under [R] alone; the compact model has no exterior [C] or [Q] rules.
      const mineRange = total == null ? null : facts => {
        let flags = 0, safe = 0;
        for (const lit of facts) if (!local(lit)) {
          if (lit > 0) flags++;
          else safe++;
        }
        const unknown = size - compactSize - flags - safe;
        return {
          min: Math.max(0, total - flags - unknown),
          max: Math.min(compactSize, total - flags),
          flags, safe, unknown,
        };
      };
      return {
        local, mineRange,
        solve: (facts, extra) => compact(facts.filter(local).map(mapLit), mapLit(extra), mineRange?.(facts)),
      };
    }

    function record(step) {
      if (view?.mineRange) step.mineRange = view.mineRange(retained);
      steps.push(step);
    }

    function removeFacts() {
      let changed = false;
      // With the geometry fixed, a counterexample remains valid under later deletions.
      // [O] can prove directly on a square compact board, but a non-square
      // compact (or a rule set that board cannot express) falls back to the
      // original board, so the original board must keep forcing the target.
      const compactProof = !multi && !liar && !wall && rows.length === cols.length && !bounds;
      for (const lit of retained) {
        const trial = retained.filter(other => other !== lit);
        if (view?.solve(trial, opposite) || ((!outside || bounds || !compactProof) && model(trial, opposite))) continue;
        retained = trial;
        record({ kind: 'fact', cell: Math.abs(lit) - 1 });
        changed = true;
      }
      return changed;
    }

    function tryRemoveLine(axis, line) {
      const rs = axis === 'row' ? rows.filter(r => r !== line) : rows;
      const cs = axis === 'col' ? cols.filter(c => c !== line) : cols;
      const candidate = compactView(rs, cs);
      const nextFacts = total == null ? retained.filter(candidate.local) : retained;

      // Deleting a row or column redraws the remaining lines as adjacent, so
      // the compact board itself is the puzzle shown to the reader. Validate
      // that board directly (both for [O] and [C]); facts hidden inside the
      // removed lines may be cropped with them. Facts erased explicitly are
      // still checked against both boards in removeFacts().
      if (!candidate.solve(nextFacts, -opposite) || candidate.solve(nextFacts, opposite)) return false;
      if (!outside && !conn && retained.length !== nextFacts.length && model(nextFacts, opposite)) return false;
      rows = rs;
      cols = cs;
      retained = nextFacts;
      view = candidate;
      record({ kind: axis, line });
      return true;
    }

    const lineRemovable = line => true;
    function removeLine() {
      for (const line of cols) if (lineRemovable(line) && !needed.cols.has(line) && tryRemoveLine('col', line)) return true;
      for (const line of rows) if (lineRemovable(line) && !needed.rows.has(line) && tryRemoveLine('row', line)) return true;
      return false;
    }

    // [O] 不能裁剪边界（会改变“板外”的形状）；但可删中间行列并逐格验证简化盘面仍唯一确定目标。
    if (outside) {
      do {
        while (removeLine()) { /* recheck coordinates and connectivity after every cut */ }
      } while (removeFacts());
      return { steps };
    }
    if (conn) {
      do {
        while (removeLine()) { /* recheck coordinates and connectivity after every cut */ }
        // A previously inconsistent crop can become feasible after removing facts.
      } while (removeFacts());
      return { steps };
    }

    if (total != null) {
      for (const b of enclosingRects(n, needed)) {
        if (area(b) === size) break;
        const rs = range(b.top, b.bottom), cs = range(b.left, b.right);
        const candidate = compactView(rs, cs);
        if (!candidate.solve(retained, -opposite) || candidate.solve(retained, opposite)) continue;
        rows = rs;
        cols = cs;
        view = candidate;
        record({ kind: 'crop', rows, cols });
        break;
      }
    } else {
      // Under clue-only or [Q] evidence, filling the discarded exterior with mines
      // extends every solution of the crop: no clue touches the exterior, and
      // every omitted [Q] block has an exterior mine. So checking the full board
      // with only the in-crop facts is equivalent to checking the smaller board.
      const counterexamples = [];
      for (const candidate of enclosingRects(n, needed)) {
        if (area(candidate) === size) break; // the full board is already verified
        if (counterexamples.some(violations => violations.every(i => !inside(candidate, i, n)))) continue;
        const facts = optional.filter(lit => inside(candidate, Math.abs(lit) - 1, n));
        const counterexample = model(facts, opposite);
        if (!counterexample) {
          rows = range(candidate.top, candidate.bottom);
          cols = range(candidate.left, candidate.right);
          retained = facts;
          steps.push({ kind: 'crop', rows, cols });
          break;
        }
        counterexamples.push(optional.filter(lit => counterexample[Math.abs(lit)] !== Math.sign(lit))
          .map(lit => Math.abs(lit) - 1));
      }
    }

    removeFacts();
    return { steps };
  }

  return { simplify };
});
