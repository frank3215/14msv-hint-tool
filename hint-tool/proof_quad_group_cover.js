/* Discovery support for an existing v2 remainder bound.
 *
 * General relation: let W be any current-scope group having at most k mines
 * (or exactly k). If k pairwise disjoint groups G_i contained in W each
 * require at least one mine, then every cell in W outside the union of the
 * G_i is safe. W may come from the board total or from any published count
 * fact. k may be 1. The relation does not depend on the board size, on W
 * being the whole board, on the number or sizes of the groups, or on the
 * sources of the unit lower bounds.
 *
 * Unit lower bounds are intentional: the shared proof writer already renders
 * "k groups each need one of the k mines" directly. Larger lower bounds need
 * a level of arithmetic that this discovery path does not claim to render
 * simply.
 *
 * No new checker is registered here. Each emitted step is an ordinary v2
 * `remainder` bound reading either raw total/quad evidence or facts already
 * published in the snapshot; the public operator checker remains the sole
 * authority.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'));
  else root.HintQuadGroupCover = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const VARIANT = 'quad-group-cover';
  const WORK = 4096;             // discovery budget only
  const MAX_PACKINGS = 32;       // retained distinct packings per whole
  const MAX_CANDIDATES = 8;      // candidates yielded per proposal call
  const UNK = -1;

  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const sameCells = (a, b) => a.length === b.length && a.every((c, i) => c === b[i]);
  const factKey = fact => JSON.stringify([fact.cells, fact.side, fact.value]);

  function snapshotFact(f, st) {
    let body, ref;
    if (f?.kind === 'bound') {
      body = f.content || f.bound;
      ref = { kind: 'bound', scope: f.scope, id: f.id };
    } else if (f?.kind === 'prop' && f.content?.theory === 'count') {
      body = f.content.body;
      ref = { kind: 'prop', scope: f.scope, id: f.id };
    } else return null;
    if (!body || !Array.isArray(body.cells) || !body.cells.length ||
        !['min', 'max', 'exact'].includes(body.side) || !Number.isInteger(body.value)) return null;
    if (body.cells.some(c => !Number.isInteger(c) || c < 0 || c >= st.length || st[c] !== UNK)) return null;
    const cells = sorted(body.cells);
    if (new Set(cells).size !== cells.length ||
        body.value < 0 || body.value > cells.length) return null;
    return { cells, side: body.side, value: body.value, ref };
  }

  function collect(ctx, snap, target) {
    const st = snap.st, n = st.length;
    if (!target || !Number.isInteger(target.cell) || target.cell < 0 || target.cell >= n ||
        target.value !== 0 || st[target.cell] !== UNK) return null;

    const published = new Map();
    for (const f of snap.facts || []) {
      if (f.scope !== undefined && f.scope !== snap.scope) continue;
      const fact = snapshotFact(f, st);
      if (fact && !published.has(factKey(fact))) published.set(factKey(fact), fact);
    }

    const unknown = sorted(st.flatMap((v, c) => v === UNK ? [c] : []));
    const wholes = [];
    const wholeKeys = new Set();
    const addWhole = fact => {
      if (!['exact', 'max'].includes(fact.side) || fact.value < 1 ||
          fact.value > fact.cells.length) return;
      const key = factKey(fact);
      if (!wholeKeys.has(key)) {
        wholeKeys.add(key);
        wholes.push(fact);
      }
    };
    if (Number.isInteger(ctx?.total) && unknown.length) {
      const flags = st.filter(v => v === 1).length, value = ctx.total - flags;
      if (value >= 1 && value <= unknown.length)
        addWhole({ cells: unknown, side: 'exact', value, ref: { kind: 'total' } });
    }
    for (const fact of published.values()) addWhole(fact);

    const lowers = new Map();
    const addLower = fact => {
      if (!(fact.side === 'min' || fact.side === 'exact') || fact.value !== 1) return;
      const key = factKey(fact);
      if (!lowers.has(key)) lowers.set(key, fact);
    };
    for (const fact of published.values()) addLower(fact);

    if (ctx?.quad === true && Number.isInteger(ctx.N) && ctx.N > 0) {
      for (const block of E.quadBlocks(ctx.N)) {
        if (!Array.isArray(block) || block.some(c => st[c] === 1)) continue;
        const cells = sorted(block.filter(c => st[c] === UNK));
        if (!cells.length) continue;
        const existing = [...lowers.values()].find(g =>
          g.side === 'min' && g.value === 1 && sameCells(g.cells, cells));
        if (!existing) addLower({ cells, side: 'min', value: 1, ref: { kind: 'quad', top: block[0] } });
      }
    }
    return { target, wholes, lowers: [...lowers.values()] };
  }

  function* packings(whole, lowers, target, workBudget) {
    const k = whole.value;
    if (k < 1) return;
    const inWhole = new Set(whole.cells);
    const seen = new Set();
    const candidates = [];
    for (const g of lowers) {
      if (g.value !== 1 || g.value > k || g.cells.includes(target.cell) ||
          !g.cells.every(c => inWhole.has(c))) continue;
      const key = JSON.stringify([g.cells, g.value]);
      if (seen.has(key)) continue;
      seen.add(key);
      let mask = 0n;
      for (const c of g.cells) mask |= 1n << BigInt(c);
      candidates.push({ ...g, mask });
    }
    candidates.sort((a, b) =>
      b.value - a.value || b.cells.length - a.cells.length ||
      a.cells.join(',').localeCompare(b.cells.join(',')) ||
      String(a.ref.kind === 'quad' ? a.ref.top : '').localeCompare(String(b.ref.kind === 'quad' ? b.ref.top : '')));
    const suffix = new Array(candidates.length + 1).fill(0);
    for (let i = candidates.length - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + candidates[i].value;

    let work = 0, best = [];
    const score = p => [p.outside.length, p.groups.length, p.groups.map(g => g.cells.join(',')).join('|')];
    const better = (a, b) => {
      for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] < b[i];
      return false;
    };
    function record(used, chosen) {
      const outside = whole.cells.filter(c => !(used & (1n << BigInt(c))));
      if (!outside.includes(target.cell)) return;
      const packing = { whole, groups: chosen.slice(), outside };
      const s = score(packing);
      if (best.length >= MAX_PACKINGS) {
        const worst = best[best.length - 1];
        if (!better(s, score(worst))) return;
      }
      best.push(packing);
      best.sort((a, b) => {
        const sa = score(a), sb = score(b);
        for (let i = 0; i < sa.length; i++) if (sa[i] !== sb[i]) return sa[i] < sb[i] ? -1 : 1;
        return 0;
      });
      if (best.length > MAX_PACKINGS) best.pop();
    }
    function search(start, used, sum, chosen) {
      if (work++ > workBudget) return;
      if (sum === k) { record(used, chosen); return; }
      if (sum > k || sum + suffix[start] < k) return;
      for (let i = start; i < candidates.length; i++) {
        if (work++ > workBudget) return;
        const g = candidates[i];
        if (g.value > k - sum) continue;
        if (used & g.mask) continue;
        chosen.push(g);
        search(i + 1, used | g.mask, sum + g.value, chosen);
        chosen.pop();
      }
    }
    search(0, 0n, 0, []);
    for (const p of best) yield p;
  }

  function* propose(ctx, snap, targetArg) {
    if (!snap || snap.version !== 2 || !Array.isArray(snap.facts)) return;
    const target = targetArg || ctx?.target;
    const data = collect(ctx, snap, target);
    if (!data) return;
    const nextBoundId = (snap.facts || [])
      .filter(f => f.kind === 'bound' && f.scope === snap.scope)
      .reduce((m, f) => Math.max(m, f.id || 0), 0) + 1;
    let emitted = 0;
    const streams = data.wholes.map(whole => ({
      whole,
      iterator: packings(whole, data.lowers, target, WORK),
    }));
    while (streams.length) {
      for (let i = 0; i < streams.length;) {
        if (emitted >= MAX_CANDIDATES) return;
        const stream = streams[i];
        const next = stream.iterator.next();
        if (next.done) {
          streams.splice(i, 1);
          continue;
        }
        const packing = next.value;
        const outside = packing.outside.slice();
        const step = {
          kind: 'bound',
          id: nextBoundId + emitted,
          bound: { cells: outside, side: 'max', value: 0 },
          rule: { type: 'remainder', from: [stream.whole.ref, ...packing.groups.map(g => g.ref)] },
          conclusions: outside.map(cell => ({ cell, val: 0 })),
        };
        emitted++;
        yield { steps: [step], provider: 'composition', variant: VARIANT, discoveryEffort: 1 };
        i++;
      }
    }
  }

  return { VARIANT, WORK, MAX_PACKINGS, MAX_CANDIDATES, propose };
});
