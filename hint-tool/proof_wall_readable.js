/* Prototype display adapter. The existing wall-unit remains the proof rule.
 * find and inspect both reconstruct the geometry from the replayed before.
 * No layout table, target assumption, or certificate-supplied display plan
 * participates in this human explanation. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine'), require('./proof_core'), require('./proof_view'));
  else root.HintWallReadable = factory(root.HintEngine, root.HintProofCore, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (E, Core, View) {
  'use strict';

  const sorted = cells => [...cells].sort((a, b) => a - b);
  const same = (a, b) => a.length === b.length && sorted(a).every((c, i) => c === sorted(b)[i]);
  const read = (before, cell) => cell < 0 ? Core.SAFE : before[cell];
  const lengths = clue => [...String(clue.value)].map(Number);
  const assignmentsKey = xs => JSON.stringify(xs.map(x => [x.cell, x.val]).sort((a, b) => a[0] - b[0]));

  // A cyclic set becomes paths only when at least one ring position is absent.
  function arcs(ring, keep) {
    const cut = ring.findIndex(cell => !keep(cell));
    if (cut < 0) return [];
    const result = [];
    let path = [];
    for (let j = 1; j <= ring.length; j++) {
      const cell = ring[(cut + j) % ring.length];
      if (keep(cell)) path.push(cell);
      else if (path.length) { result.push(path); path = []; }
    }
    return result;
  }

  function context(ctx, before) {
    if (!ctx?.wall || ['multi', 'liar', 'cancellation', 'cross'].some(k => ctx[k]) ||
        !Core.validRows(ctx.N, ctx.rows, true) || before?.length !== ctx.N * ctx.N ||
        !Array.from(before).every(x => [-1, 0, 1].includes(x))) return null;
    const initial = Core.parseRows(ctx.N, ctx.rows, true);
    if (Array.from(initial).some((x, i) => x !== Core.UNK && before[i] !== x)) return null;
    // This is an authorized catalog, not the two-clue theorem input. Do not
    // validate or copy unrelated numbers here. A chosen pair is checked below.
    const clues = ctx.clues;
    if (!Array.isArray(clues) || clues.length < 2 ||
        clues.some(c => !Core.validTarget({ cell: c?.cell, value: 0 }, ctx.N * ctx.N)) ||
        new Set(clues.map(c => c.cell)).size !== clues.length ||
        ctx.evidence !== undefined && !Array.isArray(ctx.evidence)) return null;
    return ctx;
  }

  function* pairs(ctx, singlesOnly = false) {
    for (const source of ctx.clues) {
      if (singlesOnly && lengths(source).some(n => n !== 1)) continue;
      for (const receiver of ctx.clues)
        if (source.cell !== receiver.cell) yield { source: source.cell, receiver: receiver.cell };
    }
  }

  function selected(ctx, before, refs) {
    if (!refs || refs.source === refs.receiver) return null;
    const originals = [refs.source, refs.receiver].map(id => ctx.clues.find(c => c.cell === id));
    if (originals.some(c => !c)) return null;
    const clues = originals.map(({ cell, value }) => ({ cell, value }));
    if (ctx.evidence !== undefined && clues.some(clue => {
      const e = ctx.evidence.find(e => e?.kind === 'clue' && e.cell === clue.cell);
      return !e || e.value !== clue.value;
    })) return null;
    if (Core.clueEvidenceError(ctx.N, ctx.rows, before, clues, false, false, true)) return null;
    return { ...ctx, clues };
  }

  function relation(ctx, before, source, receiver, target) {
    if (!Core.validTarget(target, ctx.N * ctx.N) || target.value !== Core.SAFE ||
        before[target.cell] !== Core.UNK) return null;
    const ns = lengths(source), nr = lengths(receiver), k = ns.length;
    // One mine per source arc requires isolated single runs. With k common
    // mines and exactly one extra mine, a required nonsingle run is at most
    // two long in this partition. This derives the 11/12 original structure,
    // without fixing the number of arcs or either literal clue value.
    if (ns.some(n => n !== 1) || E.wallCount(receiver.value) !== k + 1 ||
        !nr.some(n => n > 1)) return null;
    const sourceRing = E.wallRing(ctx.N, ctx.N, source.cell);
    const receiverRing = E.wallRing(ctx.N, ctx.N, receiver.cell);
    const groups = arcs(sourceRing, c => read(before, c) !== Core.SAFE);
    if (groups.length !== k || groups.some(g => g.length > 2 ||
        g.filter(c => before[c] === Core.MINE).length > 1 ||
        g.some(c => !receiverRing.includes(c)))) return null;
    const common = groups.flat();
    const receiverGroups = arcs(receiverRing, c => common.includes(c));
    // This also checks preserved adjacency and forbids any edge between
    // distinct common groups in the receiving ring.
    if (receiverGroups.length !== groups.length ||
        groups.some(g => !receiverGroups.some(h => same(g, h)))) return null;
    const rest = arcs(receiverRing, c => read(before, c) !== Core.SAFE && !common.includes(c));
    if (rest.length !== 1 || rest[0].length < 3) return null;
    const unique = rest[0], interior = unique.slice(1, -1);
    if (!interior.includes(target.cell)) return null;
    const boundary = [];
    receiverRing.forEach((a, i) => {
      const b = receiverRing[(i + 1) % receiverRing.length];
      if (common.includes(a) && unique.includes(b)) boundary.push([a, b]);
      if (unique.includes(a) && common.includes(b)) boundary.push([b, a]);
    });
    if (!boundary.length || boundary.some(([, c]) => interior.includes(c))) return null;
    // A long run must be this single boundary pair. Longer runs would need
    // two mines in one group or in the unique arc.
    if (nr.filter(n => n === 2).length !== 1 ||
        nr.some(n => n > 2) || nr.length !== k) return null;
    return {
      source, receiver, sourceRing, receiverRing, groups, common, unique, interior, boundary,
      sourceSafe: sorted(sourceRing.filter(c => c >= 0 && before[c] === Core.SAFE)),
      outsideSlots: sourceRing.filter(c => c < 0).length,
      sourceFlags: common.filter(c => before[c] === Core.MINE),
      target: { ...target }, k,
    };
  }

  function inspect(ctx, before, step, target = ctx?.target, refs) {
    const c = context(ctx, before);
    if (!c || step?.kind !== 'derive' || step.rule?.type !== 'wall-unit' ||
        !Array.isArray(step.rule.cells) || !step.rule.cells.length ||
        step.rule.cells.some(id => !c.clues.some(clue => clue.cell === id)) ||
        !Array.isArray(step.conclusions) || !step.conclusions.length ||
        step.conclusions.some(x => !Core.validTarget({ cell: x?.cell, value: x?.val }, c.N * c.N)))
      return null;
    for (const pair of refs ? [refs] : pairs(c)) {
      if (step.rule.cells.some(id => id !== pair.source && id !== pair.receiver)) continue;
      const local = selected(c, before, pair);
      if (!local) continue;
      // Reuse the shared rule, restricted to the selected actual evidence.
      // This is a display witness check, not another proof operator.
      const original = Core.inspectWall(local, before, step.rule);
      if (!original || original.layouts.some(l => !l.masks.length) ||
          assignmentsKey(Core.wallConclusions(before, original.layouts)) !== assignmentsKey(step.conclusions))
        continue;
      const [source, receiver] = local.clues;
      const r = relation(local, before, source, receiver, target);
      if (!r) continue;
      // Four cards explain only interior safe cells. Decline a partial display
      // replacement when the original wall-unit also proves other results.
      if (step.conclusions.some(x => x.val !== Core.SAFE || !r.interior.includes(x.cell)) ||
          !step.conclusions.some(x => x.cell === target.cell && x.val === target.value)) continue;
      return { ...r, refs: { ...pair }, evidence: local.clues.map(c => ({ kind: 'clue', ...c })),
        conclusions: step.conclusions.map(x => ({ ...x })) };
    }
    return null;
  }

  function findPresentation(ctx, before, target = ctx?.target) {
    const c = context(ctx, before);
    if (!c) return null;
    for (const refs of pairs(c, true)) {
      const local = selected(c, before, refs);
      if (!local) continue;
      const [source, receiver] = local.clues;
      if (!relation(local, before, source, receiver, target)) continue;
      for (const ids of [[source.cell, receiver.cell], [receiver.cell]]) {
        const rule = { type: 'wall-unit', cells: ids };
        const original = Core.inspectWall(local, before, rule);
        if (!original || original.layouts.some(l => !l.masks.length)) continue;
        const step = { kind: 'derive', rule, conclusions: Core.wallConclusions(before, original.layouts) };
        const witness = inspect(c, before, step, target, refs);
        if (witness) return { step, refs: witness.refs, evidence: witness.evidence };
      }
    }
    return null;
  }

  function find(ctx, before, target = ctx?.target) {
    return findPresentation(ctx, before, target)?.step || null;
  }

  // Temporary, unhooked planner entry. A source flag can already force its
  // adjacent source cell empty. Replay that ordinary single-ring wall-unit
  // first so the readable adapter does not hide an unrelated assignment.
  // One prefix is a search budget, not a premise or a bound on arc length.
  function findRoot(ctx, before, target = ctx?.target) {
    const c = context(ctx, before);
    if (!c) return null;
    const direct = find(c, before, target);
    if (direct) return { assume: null, direct: true, steps: [direct] };
    for (const refs of pairs(c, true)) {
      const chosen = selected(c, before, refs);
      if (!chosen || lengths(chosen.clues[0]).some(n => n !== 1)) continue;
      const rule = { type: 'wall-unit', cells: [refs.source] };
      const local = Core.inspectWall(chosen, before, rule);
      if (!local || local.layouts.some(l => !l.masks.length)) continue;
      const conclusions = Core.wallConclusions(before, local.layouts);
      if (!conclusions.length || conclusions.some(x => x.cell === target.cell)) continue;
      const next = Array.from(before);
      conclusions.forEach(x => { next[x.cell] = x.val; });
      const last = find(c, next, target);
      if (last) return { assume: null, direct: true, steps: [
        { kind: 'derive', rule, conclusions }, last,
      ] };
    }
    return null;
  }

  function render(ctx, before, step, { first = 1, refs, writer = View.createProofWriter(ctx) } = {}) {
    const d = inspect(ctx, before, step, ctx.target, refs);
    if (!d) return null;
    const named = (api, cells) => cells.map(c => api.cell(c)).join('、');
    const group = (api, cells) => cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
    const groups = api => d.groups.map(g => group(api, g)).join('、');
    const edge = (api, [a, b]) => `${api.cell(a)}与${api.cell(b)}`;
    const ends = [...new Set(d.boundary.map(([, c]) => c))];
    const arcEnds = [d.unique[0], d.unique.at(-1)];
    const reserved = [...d.groups, d.unique].map((cells, i) => ({
      cells, color: ['blue', 'orange', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime'][i],
    })).filter(g => g.cells.length > 1);
    const make = (offset, describe, conclusions = []) => writer.card({
      number: first + offset, before, conclusions, reserved, describe, css: 'pwall-arcs-readable',
    });
    const cards = [
      make(0, api => ({
        title: `${groups(api)}各有一颗雷`,
        text: [
          `${api.clue(d.source.cell)}的读数为「${E.wallLabel(d.source.value)}」，表示${d.k}颗互不相邻的单雷。`,
          `${d.sourceSafe.length ? `${named(api, d.sourceSafe)}已翻开，都是空格。` : ''}` +
          `${d.outsideSlots ? '图中的板外位置也为空。' : ''}` +
          `其余位置沿环分成${groups(api)}这${d.k}段。每段只有一格或相邻两格，至多放一颗单雷。`,
          `${d.sourceFlags.length ? `${named(api, d.sourceFlags)}已有旗，也算在这些段里。` : ''}` +
          `这些段一共要放${d.k}颗单雷，所以各有一颗雷。`,
        ],
      })),
      make(1, api => ({
        title: `${group(api, d.unique)}恰有一颗雷`,
        text: [
          `${api.clue(d.receiver.cell)}的读数为「${E.wallLabel(d.receiver.value)}」，环上共有${d.k + 1}颗雷。`,
          `由结论${first}，两环公共的${groups(api)}各有一颗雷，这${d.k}颗雷已经在公共格里。` +
          `环上其余能放雷的位置只剩${group(api, d.unique)}，所以这里恰有最后一颗雷。`,
        ],
      })),
      make(2, api => ({
        title: `双雷段必须跨过${d.boundary.map(e => edge(api, e)).join('、')}的交界`,
        text: [
          `由结论${first}和结论${first + 1}，公共的${groups(api)}各只有一颗雷，独有的${group(api, d.unique)}也只有一颗雷，各段内部都不能连成双雷。`,
          `${api.clue(d.receiver.cell)}环上各段之间能相接的边只有${d.boundary.map(e => edge(api, e)).join('、')}。` +
          `读数「${E.wallLabel(d.receiver.value)}」要求一段连续双雷，所以这段双雷必须跨过这些交界，` +
          `独有弧里的这一雷必在${named(api, ends)}。`,
        ],
      })),
      make(3, api => ({
        title: `${named(api, d.conclusions.map(x => x.cell))}为空`,
        text: `由结论${first + 1}，独有的${group(api, d.unique)}只有一颗雷。` +
          `由结论${first + 2}，跨边界双雷的这一雷在两端${named(api, arcEnds)}，` +
          `所以中间的${named(api, d.conclusions.map(x => x.cell))}为空。`,
      }), d.conclusions),
    ];
    return { witness: d, cards, html: writer.html(ctx, cards), text: writer.text(cards) };
  }

  return { prototype: true, find, findPresentation, findRoot, inspect, render };
});
