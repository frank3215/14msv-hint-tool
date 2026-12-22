/* Checked mine groups and implications between individual mine cells. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintMineRules = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';
  const UNK = -1, MINE = 1;
  const ascending = (a, b) => a - b;
  const ordered = cells => [...cells].sort(ascending);
  const same = (a, b) => a.length === b.length && a.every((c, i) => c === b[i]);

  function readCount(ref, ctx, st) {
    let cells, value;
    if (ref?.kind === 'clue' && !ctx.multi && !ctx.liar && !ctx.wall) {
      const clue = ctx.clues.find(c => c.cell === ref.cell);
      if (!clue) return null;
      cells = ctx.adj[clue.cell];
      value = clue.value;
    } else if (ref?.kind === 'total' && Number.isInteger(ctx.total)) {
      cells = st.keys();
      value = ctx.total;
    } else return null;
    const known = [], unknown = [];
    for (const c of cells) {
      if (st[c] === MINE) known.push(c);
      if (st[c] === UNK) unknown.push(c);
    }
    const quota = value - known.length;
    const source = ref.kind === 'clue' ? { kind: 'clue', cell: ref.cell } : { kind: 'total' };
    return quota >= 0 && quota <= unknown.length ? { ref: source, known, cells: unknown, quota } : null;
  }

  function readGroup(ref, ctx, st, established) {
    if (ref?.kind === 'quad') {
      const block = ctx.quad && E.quadBlock(ctx.N, ref.top);
      if (!block || block.some(c => st[c] === MINE)) return null;
      return { ref: { kind: 'quad', top: ref.top }, cells: block.filter(c => st[c] === UNK) };
    }
    if (ref?.kind === 'fact') {
      const fact = established.get(ref.id);
      if (fact?.type !== 'group' || fact.cells.some(c => st[c] === MINE)) return null;
      return { ref: { kind: 'fact', id: ref.id }, cells: fact.cells.filter(c => st[c] === UNK) };
    }
    const count = readCount(ref, ctx, st);
    return count?.quota > 0 ? count : null;
  }

  function compare(small, large) {
    if (!small || !large || small.ref.kind !== 'clue' || large.ref.kind !== 'clue' ||
        small.ref.cell === large.ref.cell) return null;
    const shared = small.cells.filter(c => large.cells.includes(c));
    const smaller = small.cells.filter(c => !large.cells.includes(c));
    const larger = large.cells.filter(c => !small.cells.includes(c));
    const gap = large.quota - small.quota;
    if (!smaller.length || !larger.length || gap !== larger.length - 1) return null;
    return { small, large, shared, smaller, larger, gap };
  }

  // Clues and the total carry their remaining exact count. A square or
  // an established existential group only guarantees one mine.
  const demand = group => group.quota ?? 1;

  // Without these candidates each mine costs one slot and serves one group.
  function cover(cap, groups) {
    if (!cap || groups.some(g => !g?.cells.length)) return null;
    const need = groups.reduce((n, g) => n + demand(g), 0);
    if (need <= cap.quota) return null;
    const budget = new Set(cap.cells);
    const seen = new Set(), candidates = new Set();
    for (const group of groups) for (const c of group.cells) {
      if (!budget.has(c) || seen.has(c)) candidates.add(c);
      seen.add(c);
    }
    return { cap, groups: groups.map(g => ({ ...g, need: demand(g) })), need, candidates: ordered(candidates) };
  }

  function follow(edges, targets) {
    const next = new Map(targets.map(c => [c, null]));
    const queue = [...targets];
    for (let i = 0; i < queue.length; i++) for (const edge of edges.get(queue[i]) || []) {
      for (const c of edge.cells) if (!next.has(c)) {
        next.set(c, edge);
        queue.push(c);
      }
    }
    return next;
  }

  function addEdge(edges, edge) {
    if (!edges.has(edge.target)) edges.set(edge.target, []);
    edges.get(edge.target).push(edge);
  }

  function routes(cells, next) {
    if (!cells.every(c => next.has(c))) return null;
    return cells.map(start => {
      const path = [];
      let end = start;
      for (let edge; (edge = next.get(end)); end = edge.target) path.push(edge);
      return { start, end, path };
    });
  }

  function inspect(step, ctx, st, established) {
    const { id, fact, rule } = step;
    if (id !== established.size + 1 || !Array.isArray(fact?.cells) || !fact.cells.length ||
        fact.cells.length > st.length || !fact.cells.every((c, i) =>
          Number.isInteger(c) && st[c] === UNK && (!i || c > fact.cells[i - 1]))) return null;
    if (rule?.type === 'clue-comparison' && fact.type === 'implication') {
      const info = compare(readCount(rule.small, ctx, st), readCount(rule.large, ctx, st));
      return info && info.larger.includes(fact.target) && fact.cells.every(c => info.smaller.includes(c)) ? info : null;
    }
    if (fact.type !== 'group') return null;
    if (rule?.type === 'group-source') {
      const source = readGroup(rule.from, ctx, st, established);
      return source && same(ordered(source.cells), fact.cells) ? { source } : null;
    }
    if (rule?.type === 'cover' && Array.isArray(rule.groups)) {
      const groups = rule.groups.map(ref => readGroup(ref, ctx, st, established));
      if (groups.some(g => !g) || new Set(groups.map(({ ref }) => ref.kind + ':' + (ref.cell ?? ref.top ?? ref.id ?? ''))).size !== groups.length) return null;
      const info = cover(readCount(rule.cap, ctx, st), groups);
      return info && same(info.candidates, fact.cells) ? info : null;
    }
    if (rule?.type === 'resolve' && Array.isArray(rule.via) && rule.via.length &&
        new Set(rule.via).size === rule.via.length && !rule.via.includes(rule.group)) {
      const source = readGroup({ kind: 'fact', id: rule.group }, ctx, st, established);
      if (!source?.cells.length) return null;
      const edges = new Map();
      for (const id of rule.via) {
        const edge = established.get(id);
        if (edge?.type !== 'implication' || st[edge.target] === 0) return null;
        addEdge(edges, { ...edge, id });
      }
      const paths = routes(source.cells, follow(edges, fact.cells));
      const used = paths && new Set(paths.flatMap(r => r.path.map(e => e.id)));
      return used?.size === rule.via.length ? { source, paths } : null;
    }
    return null;
  }

  function fill(fact) {
    return fact.type === 'group' && fact.cells.length === 1 ? [{ cell: fact.cells[0], val: MINE }] : [];
  }

  function step(id, fact, rule) {
    const conclusions = fill(fact);
    return { kind: 'mine-fact', id, fact, rule, ...(conclusions.length ? { conclusions } : {}) };
  }

  function prove(ctx, st, target, singleStep = false) {
    const plain = !ctx.multi && !ctx.liar && !ctx.wall;
    if (target.value !== MINE || (!ctx.quad && (!plain || ctx.clues.length < 2))) return null;
    const cell = target.cell, targetGroup = { type: 'group', cells: [cell] };
    const clues = plain ? ctx.clues.map(c => readCount({ kind: 'clue', cell: c.cell }, ctx, st)).filter(Boolean) : [];
    const groups = clues.filter(c => c.quota > 0);
    if (ctx.quad) for (const block of E.quadBlocks(ctx.N)) {
      const group = readGroup({ kind: 'quad', top: block[0] }, ctx, st);
      if (group?.cells.length) groups.push(group);
    }
    const tot = readCount({ kind: 'total' }, ctx, st);
    if (tot?.quota > 0) groups.push(tot);
    const edges = new Map();
    if (!singleStep) for (const small of clues) for (const large of clues) {
      const info = compare(small, large);
      if (!info) continue;
      for (const target of info.larger) addEdge(edges, {
        target, cells: info.smaller,
        rule: { type: 'clue-comparison', small: small.ref, large: large.ref },
      });
    }
    const next = follow(edges, [cell]);
    const root = steps => ({ direct: true, assume: null, steps });
    function finish(candidates, rule) {
      if (same(candidates, [cell])) return root([step(1, targetGroup, rule)]);
      const paths = routes(candidates, next);
      if (!paths) return null;
      const needed = new Map();
      for (const { start, path } of paths) {
        let trigger = start;
        for (const edge of path) {
          if (!needed.has(edge)) needed.set(edge, new Set());
          needed.get(edge).add(trigger);
          trigger = edge.target;
        }
      }
      const steps = [...needed].map(([edge, triggers], i) => step(i + 1, {
        type: 'implication', cells: ordered(triggers), target: edge.target,
      }, edge.rule));
      const group = steps.length + 1;
      steps.push(step(group, { type: 'group', cells: candidates }, rule));
      steps.push(step(group + 1, targetGroup, { type: 'resolve', group, via: [...needed.keys()].map((_, i) => i + 1) }));
      return root(steps);
    }

    for (const group of groups) {
      if (group.cells.every(c => next.has(c))) {
        return finish(ordered(group.cells), { type: 'group-source', from: group.ref });
      }
    }
    let remaining = 16000;
    for (const cap of [...clues, ...(tot ? [tot] : [])].sort((a, b) => a.quota - b.quota)) {
      const budget = new Set(cap.cells);
      const eligible = groups.filter(g => g !== cap && g.cells.every(c => budget.has(c) || next.has(c)))
        .map(group => ({ group, need: demand(group), ordinary: group.cells.filter(c => !next.has(c)) }));
      const suffix = new Array(eligible.length + 1).fill(0);
      for (let i = eligible.length - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + eligible[i].need;
      let need = cap.quota + 1;
      if (suffix[0] < need) continue;
      // Ordinary cells must be disjoint. Cells that already lead to the
      // target may overlap or be outside the budget.
      const used = new Set();
      const selected = [];
      const picks = [0];
      let local = 4000;
      while (picks.length && remaining-- > 0 && local-- > 0) {
        const depth = selected.length;
        const i = picks[depth]++;
        if (suffix[i] < need) {
          picks.pop();
          const last = selected.pop();
          if (last) {
            need += last.need;
            for (const c of last.ordinary) used.delete(c);
          }
          continue;
        }
        const item = eligible[i];
        if (item.ordinary.some(c => used.has(c))) continue;
        if (item.need >= need) {
          const info = cover(cap, [...selected.map(x => x.group), item.group]);
          if (info.candidates.length) {
            const result = finish(info.candidates, { type: 'cover', cap: cap.ref, groups: info.groups.map(g => g.ref) });
            if (result) return result;
          }
          continue;
        }
        selected.push(item);
        need -= item.need;
        for (const c of item.ordinary) used.add(c);
        picks.push(i + 1);
      }
      if (remaining <= 0) break;
    }
    return null;
  }

  function resolveRoutes(paths, fact, target) {
    const indirect = paths.filter(r => r.path.length);
    const direct = paths.filter(r => !r.path.length);
    const singleEdge = indirect.length > 0 && indirect.every(r =>
      r.path.length === 1 && r.path[0].id === indirect[0].path[0].id);
    const compact = fact.cells.length === 1 && singleEdge && (!direct.length || fact.cells[0] === target);
    return { indirect, direct, compact };
  }

  return { inspect, fill, prove, resolveRoutes };
});
