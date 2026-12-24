/*
 * Proofwriter cards for one checked [C] capacity-partition chain.
 *
 * The view folds the source count into each capacity remainder card and folds
 * the mechanical singleton fill into the separator card. It renders three
 * concrete facts:
 *
 *   1. the first source group contains a mine;
 *   2. the second source group contains a mine;
 *   3. the shared target is a mine.
 *
 * Every target and group is taken from the checked trace. No coordinate,
 * board id, fixed side size, or fixed reading appears in the wording.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'));
  else
    root.HintConnCapacityPartitionView = factory(root.HintProofCore, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Core, View) {
  'use strict';

  const sorted = cells => [...new Set(cells)].sort((a, b) => a - b);
  const same = (a, b) => a.length === b.length && a.every((cell, index) => cell === b[index]);
  const plain = value => String(value).replace(/<[^>]*>/g, '');
  const fail = message => { throw new Error('连通分隔计数图卡：' + message); };

  function owner(entries, ref, beforeIndex, fallbackScope) {
    const scope = ref?.scope ?? fallbackScope;
    return entries.find(entry => entry.index < beforeIndex &&
      (entry.facts || []).some(fact =>
        fact.kind === ref?.kind && fact.id === ref?.id &&
        (fact.scope ?? entry.scope) === scope));
  }

  function clueForBase(proof, before, base) {
    const adj = Core.buildAdj(proof.N);
    for (const clue of proof.clues || []) {
      const unknown = sorted((adj[clue.cell] || []).filter(cell => before[cell] === -1));
      const known = (adj[clue.cell] || []).filter(cell => before[cell] === 1).length;
      const need = clue.value - known;
      if (same(unknown, base.cells) &&
          (base.side === 'exact' ? need === base.value : need >= base.value)) return clue;
    }
    return null;
  }

  function remainderInfo(entry, target) {
    if (!entry || entry.step?.kind !== 'bound' || entry.step.rule?.type !== 'remainder' ||
        !Array.isArray(entry.premises) || entry.premises.length !== 2) return null;
    const fact = entry.step.bound, base = entry.premises[0]?.fact,
      cap = entry.premises[1]?.fact, capRef = entry.premises[1]?.ref;
    if (!fact || !base || !cap || !['min', 'exact'].includes(base.side) ||
        fact.side !== 'min' || fact.value < 1 ||
        !base.cells.includes(target) || fact.cells.includes(target) === false ||
        capRef?.kind !== 'capacity' || cap.side !== 'max' ||
        !same(sorted(cap.cells), sorted(capRef.cells || [])) ||
        cap.value !== cap.cells.length) return null;
    const rest = base.cells.filter(cell => !cap.cells.includes(cell)).sort((a, b) => a - b);
    if (!same(sorted(fact.cells), rest) || !same(sorted(entry.step.bound.cells), rest) ||
        fact.value !== base.value - cap.cells.length ||
        cap.cells.includes(target) ||
        !base.cells.every(cell => entry.before[cell] === -1)) return null;
    const side = rest.filter(cell => cell !== target);
    if (!side.length || !cap.cells.length) return null;
    return { entry, fact, base, cap: sorted(cap.cells), side };
  }

  function analyze(proof, traceOrEntries) {
    const entries = Array.isArray(traceOrEntries)
      ? traceOrEntries : Array.isArray(traceOrEntries?.steps) ? traceOrEntries.steps : [];
    const target = proof?.target?.cell;
    if (!proof || proof.version !== 2 || proof.target?.value !== 1 ||
        !Number.isInteger(target) || target < 0 || target >= proof.N * proof.N) return null;

    for (const link of entries) {
      if (link.step?.op !== 'count.conn-separator' ||
          !Array.isArray(link.premises) || link.premises.length !== 2 ||
          !Array.isArray(link.step.claims) || link.step.claims.length !== 1) continue;
      const claim = link.step.claims[0]?.prop;
      if (claim?.theory !== 'count' || !same(sorted(claim.body?.cells || []), [target]) ||
          claim.body.side !== 'min' || claim.body.value !== 1) continue;

      const sources = [];
      for (const premise of link.premises) {
        if (!premise?.fact || !['min', 'exact'].includes(premise.fact.side) ||
            premise.fact.value < 1) { sources.length = 0; break; }
        const creator = owner(entries, premise.ref, link.index, link.scope);
        const info = remainderInfo(creator, target);
        if (!info || !same(sorted(premise.fact.cells), sorted(info.fact.cells)) ||
            premise.fact.value !== info.fact.value ||
            premise.fact.side !== info.fact.side) { sources.length = 0; break; }
        sources.push(info);
      }
      if (sources.length !== 2) continue;
      const [first, second] = sources;
      if (!same(sorted(first.base.cells), sorted(second.base.cells)) ||
          first.base.value !== second.base.value ||
          first.side.some(cell => second.side.includes(cell))) continue;

      const clue = clueForBase(proof, first.entry.before, first.base);
      if (!clue || !clueForBase(proof, second.entry.before, second.base)) continue;

      const adj = Core.buildAdj(proof.N);
      const goals = new Set(second.side), seen = new Set(first.side), queue = [...first.side];
      for (let at = 0; at < queue.length; at++) {
        const cell = queue[at];
        for (const next of adj[cell] || []) {
          if (next === target || link.before[next] === 0 || seen.has(next)) continue;
          seen.add(next); queue.push(next);
        }
      }
      if (queue.some(cell => goals.has(cell))) continue;

      return {
        target, clue, base: first.base, link, sources,
        first, second,
      };
    }
    return null;
  }

  function atLeast(value) {
    return value === 1 ? '至少有一颗雷' : `至少有 ${value} 颗雷`;
  }

  function groupName(api, cells) {
    return cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
  }

  function deficit(value) {
    return value === 1 ? '还差一颗雷' : `还差 ${value} 颗雷`;
  }

  function cards(proof, traceOrEntries, info, writer = View.createProofWriter(proof)) {
    const target = info.target;
    const reserved = [
      { cells: info.first.side, color: 'blue' },
      { cells: info.second.side, color: 'orange' },
    ];
    const out = [];
    for (const [index, source] of info.sources.entries()) {
      const before = source.entry.before, fact = source.fact, base = source.base;
      const card = writer.card({
        number: index + 1,
        before,
        conclusions: [],
        reserved,
        css: 'pcount-card',
        describe: api => {
          const sourceCount = base.side === 'exact'
            ? `${api.clue(info.clue.cell)}看到的未知邻格里一共要有 ${base.value} 颗雷。`
            : `${api.clue(info.clue.cell)}看到的未知邻格里至少有 ${base.value} 颗雷。`;
          return {
            title: `${api.letter(target)}、${groupName(api, source.side)}中${atLeast(fact.value)}`,
            text: [
              sourceCount,
              `${groupName(api, source.cap)}只有 ${source.cap.length} 格，即使全放雷也${deficit(fact.value)}；` +
                `还差的雷只能在${api.letter(target)}、${groupName(api, source.side)}中，` +
                `所以${api.letter(target)}、${groupName(api, source.side)}中${atLeast(fact.value)}。`,
            ],
          };
        },
      });
      card.before = before.slice();
      out.push(card);
    }
    const finalCard = writer.card({
      number: out.length + 1,
      before: info.link.before,
      conclusions: [{ cell: target, val: 1 }],
      reserved,
      css: 'punified-card',
      describe: api => ({
        title: `${api.letter(target)}是雷`,
        text: [
          `前两张卡分别说明，${api.letter(target)}、${groupName(api, info.first.side)}这一组里${atLeast(info.first.fact.value)}，` +
            `${api.letter(target)}、${groupName(api, info.second.side)}这一组里${atLeast(info.second.fact.value)}。`,
          `按「${api.wiki('conn-separator', '雷路经过分隔组')}」，所有雷必须连成一片，已知安全格挡住绕路；` +
            `从第一组任一颗雷到第二组任一颗雷的雷路，都必须经过${api.letter(target)}` +
            `（起点或终点是${api.letter(target)}也算经过），所以${api.letter(target)}是雷。`,
        ],
      }),
    });
    finalCard.before = info.link.before.slice();
    out.push(finalCard);
    return out;
  }

  function render(proof, traceOrEntries, options = {}) {
    const info = analyze(proof, traceOrEntries);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const list = cards(proof, traceOrEntries, info, writer);
    for (const card of list) {
      card.scope = options.scope || info.link.scope || 'root';
      card.role = 'derive';
    }
    return {
      writer,
      cards: list,
      info,
      html: writer.html(proof, list, options.assumedCells || []),
      text: writer.text(list),
    };
  }

  function handlesOp(op) {
    return op === 'count.conn-separator';
  }

  return Object.freeze({
    handlesOp,
    analyze,
    cards,
    render,
    plain,
  });
});
