/* Certified lower bounds on signed sums of 0/1 mine indicators. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintLinearBounds = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const UNK = -1, MINE = 1;
  const MAX_FACTOR = 16, MAX_REFS = 32, MAX_COEFF = 1000000;
  const order = (a, b) => a[0] - b[0];

  function countForm(N, st, cells, need, weighted, sign) {
    const terms = [];
    for (const c of cells) {
      const w = E.mineWeight(Math.floor(c / N), c % N, weighted);
      if (st[c] === MINE) need -= w;
      else if (st[c] === UNK) terms.push([c, sign * w]);
    }
    return { terms, min: sign * need };
  }

  function read(ref, ctx, st, established) {
    if (ref.kind === 'linear') {
      const previous = established.get(ref.id);
      if (!previous) return null;
      const min = previous.min - previous.terms.reduce((m, [c, k]) => m + (st[c] === MINE ? k : 0), 0);
      return { min, terms: previous.terms.filter(([c]) => st[c] === UNK) };
    }
    if (ref.kind === 'quad') {
      const block = ctx.quad && E.quadBlock(ctx.N, ref.top);
      if (!block || block.some(c => st[c] === MINE)) return null;
      const terms = block.filter(c => st[c] === UNK).map(c => [c, 1]);
      return terms.length ? { terms, min: 1 } : null;
    }
    if (!['min', 'max'].includes(ref.side)) return null;
    const sign = ref.side === 'min' ? 1 : -1;
    if (ref.kind === 'clue') {
      const clue = ctx.clues.find(c => c.cell === ref.cell);
      return clue ? countForm(ctx.N, st, ctx.adj[clue.cell], clue.value, ctx.multi, sign) : null;
    }
    if (ref.kind === 'total' && Number.isInteger(ctx.total)) {
      return countForm(ctx.N, st, st.keys(), ctx.total, false, sign);
    }
    return null;
  }

  function add(parts) {
    const coeff = new Map();
    let min = 0;
    for (const { form, factor = 1 } of parts) {
      min += factor * form.min;
      for (const [c, k] of form.terms) coeff.set(c, (coeff.get(c) || 0) + factor * k);
    }
    return { terms: [...coeff].filter(([, k]) => k !== 0).sort(order), min };
  }

  // Removed terms contribute at most k for a positive coefficient and at
  // most zero for a negative coefficient. This gives the tight projection
  // using only each cell's own 0/1 range.
  function project(form, cells) {
    const terms = [], dropped = [];
    let max = 0;
    for (const term of form.terms) {
      if (cells.has(term[0])) terms.push(term);
      else { dropped.push(term); max += Math.max(0, term[1]); }
    }
    return { bound: { terms, min: form.min - max }, dropped, max };
  }

  // After dividing a lower bound, each coefficient can be rounded up
  // because the indicators are nonnegative. Then the sum is an integer.
  function roundUp(form, divisor) {
    if (divisor === 1) return form;
    return {
      terms: form.terms.map(([c, k]) => [c, Math.ceil(k / divisor)]).filter(([, k]) => k !== 0),
      min: Math.ceil(form.min / divisor),
    };
  }

  function fill(bound) {
    const max = bound.terms.reduce((m, [, k]) => m + Math.max(0, k), 0);
    if (max < bound.min) return [];
    return bound.terms.flatMap(([cell, k]) =>
      max - Math.abs(k) < bound.min ? [{ cell, val: k > 0 ? MINE : 0 }] : []);
  }

  function inspect(step, ctx, st, established) {
    const { bound, rule } = step;
    if (step.id !== established.size + 1 || rule?.type !== 'linear-combination' ||
        !Array.isArray(bound?.terms) || !bound.terms.length || bound.terms.length > st.length ||
        !Number.isInteger(bound.min) || Math.abs(bound.min) > MAX_COEFF ||
        !Array.isArray(rule.from) || !rule.from.length || rule.from.length > MAX_REFS) return null;
    const { divisor = 1 } = rule;
    if (!Number.isInteger(divisor) || divisor < 1 || divisor > MAX_COEFF) return null;
    const cells = new Set();
    for (const term of bound.terms) {
      if (!Array.isArray(term) || term.length !== 2 || !Number.isInteger(term[0]) || st[term[0]] !== UNK ||
          !Number.isInteger(term[1]) || term[1] === 0 || Math.abs(term[1]) > MAX_COEFF || cells.has(term[0])) return null;
      cells.add(term[0]);
    }
    const seen = new Set(), sources = [];
    for (const ref of rule.from) {
      if (!ref) return null;
      const factor = ref.factor ?? 1;
      if (!Number.isInteger(factor) || factor < 1 || factor > MAX_FACTOR) return null;
      const key = ref.kind === 'linear' ? `linear:${ref.id}` : ref.kind === 'quad' ? `quad:${ref.top}`
        : ref.kind === 'total' ? `total:${ref.side}` : `clue:${ref.cell}:${ref.side}`;
      const form = read(ref, ctx, st, established);
      if (!form || seen.has(key)) return null;
      seen.add(key);
      sources.push({ ref, form, factor });
    }
    const raw = add(sources), projected = project(raw, cells);
    const rounded = roundUp(projected.bound, divisor);
    if (rounded.min !== bound.min || rounded.terms.length !== bound.terms.length ||
        !rounded.terms.every(([c, k], i) => bound.terms[i][0] === c && bound.terms[i][1] === k)) return null;
    return { sources, raw, ...projected, bound: rounded, divisor, beforeRounding: projected.bound };
  }

  // Two ordinary clues count their common region alike. When the larger
  // exclusive region has just one slot beyond the gap, any mine on the
  // smaller side fills every slot on the larger side.
  function regionComparison({ sources, bound }) {
    if (sources.length !== 2 || sources.some(p => p.ref.kind !== 'clue')) return null;
    const small = sources.find(p => p.ref.side === 'max');
    const large = sources.find(p => p.ref.side === 'min');
    if (!small || !large || small.factor !== large.factor ||
        small.form.terms.some(([, k]) => k !== -1) || large.form.terms.some(([, k]) => k !== 1)) return null;
    const low = new Set(small.form.terms.map(([c]) => c));
    const high = new Set(large.form.terms.map(([c]) => c));
    const shared = [...low].filter(c => high.has(c));
    const smaller = [...low].filter(c => !high.has(c));
    const larger = [...high].filter(c => !low.has(c));
    const positive = bound.terms.filter(([, k]) => k > 0);
    if (positive.length !== 1 || bound.terms.length < 2) return null;
    const cell = positive[0][0];
    const triggers = bound.terms.filter(([, k]) => k < 0).map(([c]) => c);
    const gap = large.form.min + small.form.min;
    if (!larger.includes(cell) || !triggers.every(c => smaller.includes(c)) || gap !== larger.length - 1) return null;
    return { small, large, shared, smaller, larger, gap, cell, triggers };
  }

  function forcesMine(form, from, to) {
    if (from === to) return false;
    const coeff = new Map(form.terms);
    if (!(coeff.get(from) < 0 && coeff.get(to) > 0)) return false;
    const otherMax = form.terms.reduce((n, [c, k]) => n + (c === to ? 0 : Math.max(0, k)), 0);
    return otherMax + coeff.get(from) < form.min;
  }

  // If the budget cannot supply one separate mine per group, one of the
  // candidates outside it or shared by groups must be a mine. Each such
  // candidate must be the conclusion or imply it via an earlier bound.
  function regionCover({ sources }, cell) {
    const caps = sources.filter(p => (p.ref.kind === 'clue' || p.ref.kind === 'total') && p.ref.side === 'max');
    const groups = sources.filter(p => p.ref.kind === 'quad');
    const prior = sources.filter(p => p.ref.kind === 'linear');
    if (caps.length !== 1 || groups.length + prior.length + 1 !== sources.length) return null;
    const [cap] = caps;
    const quota = -cap.form.min;
    if (quota < 0 || groups.length <= quota || cap.form.terms.some(([, k]) => k !== -1)) return null;
    const budget = new Set(cap.form.terms.map(([c]) => c));
    const hits = new Map();
    for (const { form } of groups) {
      for (const [c] of form.terms) hits.set(c, (hits.get(c) || 0) + 1);
    }
    const required = [...hits].filter(([c, count]) => count > 1 || !budget.has(c)).map(([c]) => c);
    if (!required.length) return null;
    const triggers = required.filter(c => c !== cell);
    const reasons = new Set();
    for (const c of triggers) {
      const reason = prior.find(p => forcesMine(p.form, c, cell));
      if (!reason) return null;
      reasons.add(reason.ref.id);
    }
    return { cap, quota, budget, groups, containsCell: required.includes(cell), triggers, reasons: [...reasons].sort((a, b) => a - b) };
  }

  const plain = (kind, cell, side) => ({ kind, cell, side });
  const stepFor = (id, bound, from, conclusions, divisor = 1) => ({
    kind: 'linear-bound', id, bound,
    rule: { type: 'linear-combination', from, ...(divisor > 1 ? { divisor } : {}) },
    ...(conclusions ? { conclusions } : {}),
  });

  // A group can carry a small point quota but still require whole mines.
  // Try groups whose mines each consume at least the same budget threshold.
  function wholeMineQuota(sources, target) {
    if (target.value !== 0) return null;
    const origins = sources.filter(p => p.ref.side === 'min');
    if (origins.length !== 1) return null;
    const [origin] = origins;
    const consumers = sources.filter(p => p !== origin);
    const budget = add(consumers);
    const costs = new Map(budget.terms.map(([c, k]) => [c, -k]));
    const charge = costs.get(target.cell);
    if (!charge) return null;
    const eligible = origin.form.terms.filter(([c]) => c !== target.cell && costs.has(c));
    const targetSet = new Set([target.cell]);
    for (const factor of new Set(eligible.map(([c]) => costs.get(c)))) {
      const group = eligible.filter(([c]) => costs.get(c) >= factor);
      const keep = new Set(group.map(([c]) => c));
      const { bound: points } = project(origin.form, keep);
      if (points.min <= 0) continue;
      const divisor = Math.max(...group.map(([, k]) => k));
      const mines = roundUp(points, divisor);
      const { bound } = project(add([{ form: budget }, { form: mines, factor }]), targetSet);
      const conclusions = fill(bound);
      if (conclusions[0]?.val !== target.value) continue;
      return { assume: null, direct: true, steps: [
        stepFor(1, mines, [origin.ref], undefined, divisor),
        stepFor(2, bound, [...consumers.map(p => p.ref), { kind: 'linear', id: 1, factor }], conclusions),
      ] };
    }
    return null;
  }

  // Search short signed sums of local clue equations. After cancellation,
  // bound every remaining cell except the target by its own capacity.
  // Single clues and pairs already have their own exact weighted search.
  function proveClueCombination(ctx, st, target, limit = 1) {
    if (!ctx.multi) {
      for (const step of clueCombinationCandidates(ctx, st, target)) if (step) return { assume: null, direct: true, steps: [step] };
      return null;
    }
    if (ctx.clues.length < 3) return null;
    const MAX_CLUES = 4, MAX_SETS_PER_SIZE = 2048;
    const { cell } = target;
    const parts = new Map(), links = new Map();
    for (const c of ctx.clues) {
      const [lo, hi] = ['min', 'max'].map(side => plain('clue', c.cell, side));
      const form = read(lo, ctx, st);
      if (!form.terms.length) continue;
      parts.set(c.cell, [
        { ref: hi, form: { min: -form.min, terms: form.terms.map(([i, k]) => [i, -k]) } },
        { ref: lo, form },
      ]);
    }
    const neighbors = clue => {
      if (!links.has(clue)) {
        const cells = parts.get(clue)[1].form.terms;
        links.set(clue, new Set(cells.flatMap(([i]) => ctx.adj[i].filter(j => parts.has(j)))));
      }
      return links.get(clue);
    };
    const keep = new Set([cell]);
    let integerProof = null;
    let frontier = ctx.adj[cell].filter(c => parts.has(c)).map(c => [c]);
    for (let size = 2; size <= MAX_CLUES && frontier.length; size++) {
      const next = new Map();
      expand: for (const set of frontier) for (const clue of set) for (const extra of neighbors(clue)) {
        if (set.includes(extra)) continue;
        const children = [...set, extra].sort((a, b) => a - b);
        next.set(children.join(','), children);
        if (next.size >= MAX_SETS_PER_SIZE) break expand;
      }
      frontier = [...next.values()];
      if (size < 3) continue;
      const all = (1 << size) - 1;
      for (const set of frontier) for (let mask = 1; mask < all; mask++) {
        const sources = set.map((c, i) => parts.get(c)[(mask >> i) & 1]);
        const { bound } = project(add(sources), keep);
        const conclusions = fill(bound);
        if (conclusions[0]?.val === target.value) {
          return { assume: null, direct: true, steps: [stepFor(1, bound, sources.map(p => p.ref), conclusions)] };
        }
        if (limit > 1 && !integerProof) integerProof = wholeMineQuota(sources, target);
      }
    }
    return integerProof;
  }

  // Connected clue sets, arbitrary signs, no board layouts or SAT oracle.
  // Null yields charge discovery work and let the shared scheduler resume.
  function* clueCombinationCandidates(ctx, st, target, options = {}) {
    if (ctx.multi || ctx.liar || ctx.wall || ctx.clues.length < 3) return;
    const maxClues = Math.min(8, options.maxClues ?? 8), maxSets = options.maxSets ?? 256;
    let work = options.work ?? 30000;
    const parts = new Map(), links = new Map();
    for (const clue of [...ctx.clues].sort((a,b) => a.cell-b.cell)) {
      yield null;
      const ref = plain('clue', clue.cell, 'min'), form = read(ref, ctx, st);
      if (form.terms.length) parts.set(clue.cell, [
        { ref: plain('clue', clue.cell, 'max'), form: { min: -form.min, terms: form.terms.map(([c,k]) => [c,-k]) } },
        { ref, form },
      ]);
    }
    const neighbors = cell => {
      if (!links.has(cell)) links.set(cell, new Set(parts.get(cell)[1].form.terms
        .flatMap(([c]) => ctx.adj[c].filter(q => parts.has(q)))));
      return links.get(cell);
    };
    const seeds = target ? ctx.adj[target.cell].filter(c => parts.has(c)) : [...parts.keys()];
    let frontier = seeds.map(c => [c]);
    for (let size = 2; size <= maxClues && frontier.length; size++) {
      const next = new Map();
      expand: for (const set of frontier) for (const clue of set) for (const extra of neighbors(clue)) {
        yield null;
        if (--work < 0) return;
        if (set.includes(extra)) continue;
        const child = [...set, extra].sort((a,b) => a-b);
        next.set(child.join(','), child);
        if (next.size >= maxSets) break expand;
      }
      frontier = [...next.values()];
      if (size < 3) continue;
      for (const set of frontier) for (let signs = 1; signs < (1 << size)-1; signs++) {
        yield null;
        if (--work < 0) return;
        const sources = set.map((c,i) => parts.get(c)[signs >> i & 1]), bound = add(sources), conclusions = fill(bound);
        if (!conclusions.length || target && !conclusions.some(a => a.cell === target.cell && a.val === target.value)) continue;
        // Retain the whole cancelled form: the same argument explains every
        // forced cell, rather than projecting it to a cryptic singleton.
        yield stepFor(1, bound, sources.map(p => p.ref), conclusions);
      }
    }
  }

  // Subtract any two clues, then transfer a one-sided bound to a third.
  // Keep every eligible term: cancelling an extra weight w improves the
  // final slack by w, whether it raises the lower bound or lowers capacity.
  function proveWeightedQuota(ctx, st, target) {
    if (!ctx.multi || ctx.clues.length < 3) return null;
    const clues = new Map(ctx.clues.map(c => [c.cell, c.value]));
    const cache = new Map();
    const part = (cell, sign) => {
      if (!cache.has(cell)) {
        const lo = countForm(ctx.N, st, ctx.adj[cell], clues.get(cell), true, 1);
        const hi = { terms: lo.terms.map(([c, w]) => [c, -w]), min: -lo.min };
        cache.set(cell, {
          min: { ref: plain('clue', cell, 'min'), form: lo },
          max: { ref: plain('clue', cell, 'max'), form: hi },
        });
      }
      return cache.get(cell)[sign > 0 ? 'min' : 'max'];
    };
    // Adjacency is symmetric. Visit only clues sharing an unknown cell;
    // a disjoint second clue cannot tighten the projected bound.
    const nearby = terms => new Set(terms.flatMap(([c]) => ctx.adj[c].filter(i => clues.has(i))));
    const sign = target.value === MINE ? -1 : 1;
    for (const finish of ctx.adj[target.cell]) {
      if (!clues.has(finish)) continue;
      const consumer = part(finish, -sign);
      const eligible = consumer.form.terms.filter(([c]) => c !== target.cell);
      const cells = new Set(eligible.map(([c]) => c));
      for (const base of nearby(eligible)) {
        if (base === finish) continue;
        const origin = part(base, sign);
        for (const other of nearby(origin.form.terms)) {
          if (other === base || other === finish) continue;
          const guide = part(other, -sign);
          const difference = add([origin, guide]);
          const keep = new Set(difference.terms.filter(([c, k]) => k * sign > 0 && cells.has(c)).map(([c]) => c));
          if (!keep.size) continue;
          const { bound: group } = project(difference, keep);
          const trivial = group.terms.reduce((n, [, k]) => n + Math.min(0, k), 0);
          if (group.min <= Math.max(trivial, project(origin.form, keep).bound.min)) continue;
          const bound = add([consumer, { form: group }]);
          const conclusions = fill(bound);
          if (!conclusions.some(x => x.cell === target.cell && x.val === target.value)) continue;
          return { direct: true, assume: null, steps: [
            stepFor(1, group, [origin.ref, guide.ref]),
            stepFor(2, bound, [consumer.ref, { kind: 'linear', id: 1 }], conclusions),
          ] };
        }
      }
    }
    return null;
  }

  function finishCover(target, cover, refs, relation) {
    const targetSet = new Set([target.cell]);
    const tryFinish = (form, from, prior) => {
      const { bound } = project(form, targetSet);
      const conclusions = fill(bound);
      if (conclusions.length !== 1 || conclusions[0].val !== target.value) return null;
      return prior ? [prior, stepFor(2, bound, from, conclusions)] : [stepFor(1, bound, from, conclusions)];
    };
    if (!relation) return tryFinish(cover, refs);
    const coverTerms = new Map(cover.terms);
    const keep = new Set([target.cell, ...relation.form.terms
      .filter(([c, k]) => k * (coverTerms.get(c) || 0) < 0).map(([c]) => c)]);
    if (keep.size === 1) return null;
    const { bound } = project(relation.form, keep);
    for (let factor = 1; factor <= 4; factor++) {
      const result = tryFinish(add([{ form: cover }, { form: bound, factor }]),
        [...refs, { kind: 'linear', id: 1, ...(factor > 1 ? { factor } : {}) }],
        stepFor(1, bound, relation.refs));
      if (result) return result;
    }
    return null;
  }

  // Local discovery: square bounds minus a clue's capacity give an
  // inequality. Cancel terms with a second inequality from any clue pair.
  // Verification supports arbitrary combinations independently of this search.
  function prove(ctx, st, target) {
    if (!ctx.quad || !ctx.clues.length) return null;
    const part = ref => ({ ref, form: read(ref, ctx, st, new Map()) });
    const clues = ctx.clues.map(c => part(plain('clue', c.cell, 'max'))).filter(p => p.form.terms.length);
    const quads = E.quadBlocks(ctx.N).map(b => part({ kind: 'quad', top: b[0] })).filter(p => p.form);
    const relations = [];
    for (const a of clues) for (const b of clues) {
      if (a === b) continue;
      const pos = part(plain('clue', a.ref.cell, 'min'));
      const form = add([pos, b]);
      if (form.terms.length > 1) relations.push({ form, refs: [pos.ref, b.ref] });
    }
    let effort = 20000;
    // For a forced mine, try the quotas that need fewer squares to exhaust
    // first so the coverage witness does not depend on clue input order.
    const caps = target.value === MINE ? [...clues].sort((a, b) => b.form.min - a.form.min || a.ref.cell - b.ref.cell) : clues;
    for (const cap of caps) {
      const capCells = new Set(cap.form.terms.map(([c]) => c));
      // Only bring in neighboring clue groups; unrelated squares would add
      // at least as much capacity as their own lower bound.
      const local = new Set([target.cell, ...capCells]);
      for (const c of clues) if (c.form.terms.some(([i]) => capCells.has(i) || i === target.cell)) {
        for (const [i] of c.form.terms) local.add(i);
      }
      const options = quads.filter(q => q.form.terms.every(([i]) => local.has(i)) &&
        q.form.terms.some(([i]) => capCells.has(i) || i === target.cell));
      if (!options.length) continue;
      const coverHasTarget = capCells.has(target.cell) || options.some(q => q.form.terms.some(([i]) => i === target.cell));
      const useful = relations.filter(r => r.form.terms.some(([i]) => local.has(i)) &&
        (coverHasTarget || r.form.terms.some(([i]) => i === target.cell)));
      const sizes = Array.from({ length: Math.min(9, options.length) }, (_, i) => i + 1)
        .sort((a, b) => Math.abs(a + cap.form.min - 1) - Math.abs(b + cap.form.min - 1) || a - b);
      const parts = [cap];
      let work = Math.min(4000, effort);
      const before = work;
      function pick(start, count) {
        if (work-- <= 0) return null;
        if (!count) {
          const cover = add(parts), refs = parts.map(p => p.ref);
          const one = finishCover(target, cover, refs);
          if (one) return one;
          for (const relation of useful) {
            if (work-- <= 0) break;
            const steps = finishCover(target, cover, refs, relation);
            if (steps) return steps;
          }
          return null;
        }
        for (let i = start; i + count <= options.length && work > 0; i++) {
          parts.push(options[i]);
          const found = pick(i + 1, count - 1);
          parts.pop();
          if (found) return found;
        }
        return null;
      }
      for (const size of sizes) {
        const steps = pick(0, size);
        if (steps) return { assume: null, direct: true, steps };
        if (work <= 0) break;
      }
      effort -= before - work;
      if (effort <= 0) break;
    }
    return null;
  }

  return { inspect, fill, add, project, prove, proveWeightedQuota, proveClueCombination, clueCombinationCandidates, regionComparison, regionCover };
});
