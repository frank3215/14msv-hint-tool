/*
 * Proofwriter cards for a replayed variable-length [X] source-union chain.
 *
 * The view consumes the public replay trace and folds the uniform chain into
 * four conclusions:
 *   1. the union of the selected exact sources has an upper bound;
 *   2. total plus the outside full-mine bound makes that union exact
 *      (when no unknown cell lies outside the union, total itself is that
 *      exact count and there is no empty outside-fill step);
 *   3. one selected source's exclusive group has a lower bound;
 *   4. the source's overlap with every other source is empty.
 *
 * It supports any source count >= 2 whose counts can be traced to displayed
 * authorized clues. Other published counts need their own presented proof.
 * When more than three sources are present, the source listing is paged two
 * sources per card. Each source page highlights only its own sources. A
 * separate text summary restates every page bound before taking the overall
 * bound, so no card paints all previously shown sources into one anonymous
 * region. When every source has one mine, both the source pages and the
 * summary state that directly without asking the reader to add page bounds.
 * All cells, clues, colors, and letters come from createProofWriter.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_cross_count_view.js'));
  else
    root.HintProofXOverlapTightView = factory(root.HintProofCore, root.HintProofView,
      root.HintProofCrossCountView);
})(typeof self !== 'undefined' ? self : this, function (Core, View, CrossCountView) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const VARIANT = 'x-source-union-tight';
  const SOURCE_PAGE_SIZE = 2;
  const fail = message => { throw new Error('X 来源并集图卡：' + message); };
  const sorted = cells => [...new Set(cells)].sort((a, b) => a - b);
  const same = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const plain = value => String(value).replace(/<[^>]*>/g, '');
  const valuesOf = value =>
    Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;
  const refKey = ref => `${ref?.kind || ''}:${ref?.scope}:${ref?.id}`;
  const factBody = fact => {
    if (!fact) return null;
    if (fact.kind === 'bound') return fact.content || fact.bound || null;
    if (fact.kind === 'prop' && fact.content?.theory === 'count') return fact.content.body;
    return null;
  };
  const entryRefs = entry => {
    if (Array.isArray(entry.premises)) return entry.premises.map(item => item.ref);
    const step = entry.step || {}, rule = step.rule || {};
    return [...(Array.isArray(rule.from) ? rule.from : rule.from ? [rule.from] : [])];
  };

  function validState(state, n) {
    return Array.isArray(state) && state.length === n &&
      state.every(value => value === UNK || value === 0 || value === 1);
  }

  function proofInfo(proof, entry) {
    if (!proof || proof.version !== 2 || proof.cross !== true)
      fail('只支持 [X] 来源并集证明');
    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面行无效');
    if (!Core.validTarget(proof.target, n) || proof.target.value !== SAFE)
      fail('目标格必须是空格');
    const before = valuesOf(entry?.before);
    if (!validState(before, n)) fail('缺少有效的重放前状态');
    return { N, n };
  }

  function normalizeRooms(entries) {
    const owner = new Map();
    for (const entry of entries) {
      for (const fact of entry.facts || []) {
        owner.set(refKey({ kind: fact.kind, scope: fact.scope, id: fact.id }), entry);
      }
    }
    return { owner };
  }

  function sourceCardCount(sourceCount) {
    return sourceCount <= 3 ? 1 : Math.ceil(sourceCount / SOURCE_PAGE_SIZE);
  }

  function expectedCardCount(info) {
    return sourceCardCount(info.sources.length) + (info.sources.length > 3 ? 1 : 0) + 3;
  }

  function analyzeUniqueSourceChain(proof, entries) {
    if (!proof || proof.version !== 2 || proof.cross !== true || proof.reach !== 2 ||
        proof.target?.value !== SAFE || proof.total != null)
      return null;
    if (['multi', 'liar', 'wall', 'cancellation', 'domino', 'p', 'e', 'snake',
      'balance', 'conn', 'outside', 'quad', 'triple'].some(key => proof[key] === true))
      return null;
    if (entries.length !== 4 || !Array.isArray(proof.clues) || proof.clues.length !== 2)
      return null;
    const [e1, e2, e3, e4] = entries;
    if (e1.step?.kind !== 'operator' || e1.step.op !== 'x.count-source' ||
        e2.step?.kind !== 'operator' || e2.step.op !== 'x.count-source' ||
        e3.step?.kind !== 'bound' || e3.step.rule?.type !== 'remainder' ||
        e4.step?.kind !== 'operator' || e4.step.op !== 'bool.unique-intersection')
      return null;
    if (!CrossCountView || typeof CrossCountView.inspect !== 'function' ||
        typeof CrossCountView.card !== 'function')
      fail('X 来源卡面接口不可用');
    const first = CrossCountView.inspect(proof, e1);
    const second = CrossCountView.inspect(proof, e2);
    if (!first || !second || first.need !== 1 || second.need <= 1) return null;
    const cells1 = sorted(first.cells), cells2 = sorted(second.cells);
    const shared = sorted(cells1.filter(cell => cells2.includes(cell)));
    const exclusive1 = sorted(cells1.filter(cell => !cells2.includes(cell)));
    const exclusive2 = sorted(cells2.filter(cell => !cells1.includes(cell)));
    const boundValue = second.need - first.need;
    if (!shared.length || !exclusive1.length || !exclusive2.length ||
        boundValue <= 0 || exclusive2.length !== boundValue) return null;
    const bound = e3.step;
    if (!bound.bound || bound.bound.side !== 'min' ||
        bound.bound.value !== boundValue ||
        !same(sorted(bound.bound.cells), exclusive2) ||
        !Array.isArray(bound.conclusions) ||
        bound.conclusions.length !== exclusive2.length ||
        bound.conclusions.some((item, index) =>
          item?.cell !== exclusive2[index] || item?.val !== MINE)) return null;
    const unique = e4.step;
    const prem = unique.premises || [];
    if (unique.args?.val !== 1 || prem.length !== 2 ||
        prem[0].kind !== 'prop' || prem[0].scope !== 'root' ||
        prem[0].id !== first.claim.id ||
        prem[1].kind !== 'prop' || prem[1].scope !== 'root' ||
        prem[1].id !== second.claim.id) return null;
    const claims = (unique.claims || []).map(claim => ({
      id: claim.id, cell: claim.prop.body.cell, val: claim.prop.body.val,
    }));
    if (claims.length !== exclusive1.length ||
        claims.some((item, index) =>
          item.cell !== exclusive1[index] || item.val !== SAFE) ||
        !claims.some(item => item.cell === proof.target.cell &&
          item.val === SAFE)) return null;
    const n = proof.N * proof.N;
    const before = entries.map(entry => valuesOf(entry.before));
    const after = entries.map(entry => valuesOf(entry.after));
    if (before.some(state => !validState(state, n)) ||
        after.some(state => !validState(state, n))) return null;
    if (!same(after[0], before[0]) || !same(after[1], before[1]) ||
        !same(before[1], after[0]) || !same(before[2], after[1]) ||
        !same(before[3], after[2])) return null;
    const expectedThird = before[2].slice();
    for (const cell of exclusive2) expectedThird[cell] = MINE;
    if (!same(after[2], expectedThird)) return null;
    if (!exclusive2.every(cell => before[3][cell] === MINE)) return null;
    const reads4 = e4.reads;
    if (!Array.isArray(reads4) || !exclusive2.every(cell =>
        reads4.some(read => read?.cell === cell && read?.val === MINE))) return null;
    const expectedFourth = before[3].slice();
    for (const item of claims) expectedFourth[item.cell] = item.val;
    if (!same(after[3], expectedFourth)) return null;
    return {
      kind: 'x-unique-source-chain',
      N: proof.N, n, target: proof.target.cell,
      sources: [first, second], sourceEntries: [e1, e2],
      first, second, cells1, cells2, shared, exclusive1, exclusive2,
      boundEntry: e3, boundStep: bound, boundValue,
      uniqueEntry: e4, uniqueStep: unique, claims,
      before: {
        first: before[0].slice(), second: before[1].slice(),
        third: before[2].slice(), fourth: before[3].slice(),
      },
      after: {
        first: after[0].slice(), second: after[1].slice(),
        third: after[2].slice(), fourth: after[3].slice(),
      },
    };
  }

  function analyze(proof, traceOrEntries) {
    const entries = Array.isArray(traceOrEntries)
      ? traceOrEntries
      : Array.isArray(traceOrEntries?.steps) ? traceOrEntries.steps : [];
    if (!entries.length) return null;
    const chain = analyzeUniqueSourceChain(proof, entries);
    if (chain) return chain;
    if (!proof || proof.version !== 2 || proof.cross !== true || proof.target?.value !== SAFE)
      return null;
    if (proof.mode !== 'direct' || proof.root?.direct !== true ||
        proof.root.assumptions?.length || proof.root.imports?.length ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length !== entries.length ||
        entries.some((entry, index) => entry.children?.length ||
          JSON.stringify(entry.step) !== JSON.stringify(proof.root.steps[index]))) return null;
    const target = proof.target.cell, N = proof.N, n = N * N;
    if (!Number.isInteger(target) || target < 0 || target >= n) return null;
    proofInfo(proof, entries[0]);
    const { owner } = normalizeRooms(entries);
    const ownerOf = ref => owner.get(refKey(ref)) || null;
    const bodyOfRef = ref => {
      const entry = ownerOf(ref);
      return entry ? factBody((entry.facts || []).find(fact =>
        fact.kind === ref.kind && fact.scope === ref.scope && fact.id === ref.id)) : null;
    };
    const premiseBody = premise => premise?.fact || bodyOfRef(premise?.ref);
    const validExact = body => body && body.side === 'exact' &&
      Array.isArray(body.cells) && body.cells.length > 0 &&
      Number.isInteger(body.value) && body.value >= 0 && body.value <= body.cells.length;
    const validLower = body => body && ['min', 'exact'].includes(body.side) &&
      Array.isArray(body.cells) && body.cells.length > 0 &&
      Number.isInteger(body.value) && body.value >= 0 && body.value <= body.cells.length;

    const clueFor = (ref, depth = 0) => {
      if (!ref || depth > 8) return null;
      const entry = ownerOf(ref);
      if (!entry) return null;
      if (entry.step?.kind === 'operator' && entry.step.op === 'x.count-source' &&
          Number.isInteger(entry.step.args?.clue?.cell))
        return { ...entry.step.args.clue };
      if (entry.step?.kind === 'bound' && entry.step.rule?.type === 'reduce-known' &&
          entry.premises?.length === 1)
        return clueFor(entry.premises[0].ref, depth + 1);
      return null;
    };

    const sourceOf = (ref, body) => {
      if (!validExact(body) || new Set(body.cells).size !== body.cells.length) return null;
      return { ref, cells: body.cells.slice(), value: body.value, clue: clueFor(ref) };
    };

    const candidates = [];

    // Shape A: S1 exact 1 + exclusive lower 1 -> bool.unique-intersection.
    for (const entry of entries) {
      if (entry.step?.kind !== 'operator' || entry.step.op !== 'bool.unique-intersection' ||
          entry.step.args?.val !== 1) continue;
      const claims = entry.step.claims || [];
      if (!claims.some(claim => claim.prop?.theory === 'bool' &&
          claim.prop.body?.cell === target && claim.prop.body?.val === SAFE)) continue;
      const prem = entry.premises || [];
      if (prem.length !== 2) continue;
      const anchorRef = prem[0].ref, exclusiveRef = prem[1].ref;
      const anchorBody = premiseBody(prem[0]), exclusiveBody = premiseBody(prem[1]);
      if (!validExact(anchorBody) || anchorBody.value !== 1 ||
          !anchorBody.cells.includes(target) || !validLower(exclusiveBody) ||
          exclusiveBody.value !== anchorBody.value ||
          exclusiveBody.cells.some(cell => !anchorBody.cells.includes(cell))) continue;
      const overlap = sorted(anchorBody.cells.filter(cell => !exclusiveBody.cells.includes(cell)));
      if (!overlap.length || !overlap.includes(target)) continue;
      const claimedSafe = claims.map(claim => claim.prop?.theory === 'bool' &&
        claim.prop.body?.val === SAFE ? claim.prop.body.cell : -1);
      if (claimedSafe.some(cell => !overlap.includes(cell)) ||
          claimedSafe.some(cell => !Number.isInteger(cell))) continue;
      candidates.push({
        finalKind: 'unique-intersection', finalEntry: entry, overlapEntry: null,
        anchorRef, exclusiveRef, anchorBody, exclusiveBody, overlap,
      });
    }

    // Shape B: overlap max 0 from remainder, then count.fill empties it.
    for (const entry of entries) {
      if (entry.step?.kind !== 'operator' || entry.step.op !== 'count.fill') continue;
      const claims = entry.step.claims || [];
      if (!claims.some(claim => claim.prop?.theory === 'bool' &&
          claim.prop.body?.cell === target && claim.prop.body?.val === SAFE)) continue;
      const refs = entryRefs(entry);
      if (refs.length !== 1) continue;
      const overlapRef = refs[0];
      const overlapEntry = ownerOf(overlapRef);
      if (!overlapEntry || overlapEntry.step?.kind !== 'bound' ||
          overlapEntry.step.rule?.type !== 'remainder') continue;
      const overlapBody = bodyOfRef(overlapRef);
      if (!overlapBody || overlapBody.side !== 'max' || overlapBody.value !== 0 ||
          !Array.isArray(overlapBody.cells) || !overlapBody.cells.includes(target)) continue;
      const prem = overlapEntry.premises || [];
      if (prem.length !== 2) continue;
      const anchorRef = prem[0].ref, exclusiveRef = prem[1].ref;
      const anchorBody = premiseBody(prem[0]), exclusiveBody = premiseBody(prem[1]);
      if (!validExact(anchorBody) || !anchorBody.cells.includes(target) ||
          !validLower(exclusiveBody) || exclusiveBody.value !== anchorBody.value ||
          exclusiveBody.cells.some(cell => !anchorBody.cells.includes(cell))) continue;
      const overlap = sorted(anchorBody.cells.filter(cell => !exclusiveBody.cells.includes(cell)));
      if (!overlap.length || !overlap.includes(target) ||
          !same(overlap, sorted(overlapBody.cells))) continue;
      candidates.push({
        finalKind: 'fill', finalEntry: entry, overlapEntry, overlapRef,
        anchorRef, exclusiveRef, anchorBody, exclusiveBody, overlap,
      });
    }

    for (const candidate of candidates) {
      // A zero anchor is already safe on its own. Repeating its zero count
      // through the other sources adds no justification for the exclusive
      // group, while the upper bound of those sources cannot prove a mine is
      // already present. Reject this degenerate chain in the reader view.
      if (!(candidate.anchorBody.value > 0)) continue;
      const exclusiveEntry = ownerOf(candidate.exclusiveRef);
      if (!exclusiveEntry || exclusiveEntry.step?.kind !== 'bound' ||
          exclusiveEntry.step.rule?.type !== 'remainder') continue;
      const exclusivePrem = exclusiveEntry.premises || [];
      if (exclusivePrem.length !== 2) continue;
      const unionExactPrem = exclusivePrem[0], otherCapPrem = exclusivePrem[1];
      const unionExactRef = unionExactPrem.ref, otherCapRef = otherCapPrem.ref;
      const unionExactEntry = ownerOf(unionExactRef);
      const unionExactBody = premiseBody(unionExactPrem);
      const otherCapBody = premiseBody(otherCapPrem);
      if (!validExact(unionExactBody) || !otherCapBody ||
          !['max', 'exact'].includes(otherCapBody.side)) continue;
      if (unionExactBody.value - otherCapBody.value !== candidate.exclusiveBody.value) continue;
      const union = sorted(unionExactBody.cells);
      const otherUnion = sorted(otherCapBody.cells);
      if (!candidate.anchorBody.cells.every(cell => union.includes(cell))) continue;
      if (sorted(candidate.exclusiveBody.cells).some(cell => otherUnion.includes(cell))) continue;
      if (!same(sorted([...otherUnion, ...candidate.exclusiveBody.cells]), union)) continue;

      const otherCapEntry = ownerOf(otherCapRef);
      let others;
      if (otherCapEntry?.step?.kind === 'bound' &&
          otherCapEntry.step.rule?.type === 'source-cover') {
        const items = otherCapEntry.premises || [];
        if (items.length < 2) continue;
        others = items.map(item => sourceOf(item.ref, premiseBody(item)));
        if (others.some(source => !source)) continue;
        if (otherCapBody.side !== 'max' ||
            !same(sorted(others.flatMap(source => source.cells)), otherUnion) ||
            otherCapBody.value !== others.reduce((sum, source) => sum + source.value, 0)) continue;
      } else {
        if (otherCapBody.side !== 'exact') continue;
        const other = sourceOf(otherCapRef, otherCapBody);
        if (!other) continue;
        others = [other];
        if (!same(otherUnion, sorted(other.cells)) || otherCapBody.value !== other.value) continue;
      }
      const otherSum = others.reduce((sum, source) => sum + source.value, 0);
      if (otherCapBody.value !== otherSum) continue;

      const isPartition = unionExactEntry?.step?.kind === 'bound' &&
        unionExactEntry.step.rule?.type === 'partition-tight';
      let sources, totalBody, outside, unionCapVal, totalEntry, unionCapEntry = null;
      let outsideEntry = null;

      if (isPartition) {
        let totalPrem = null, unionCapPrem = null, outsidePrem = null;
        for (const item of unionExactEntry.premises || []) {
          const body = premiseBody(item), sourceEntry = ownerOf(item.ref);
          if (!body || !sourceEntry) continue;
          if (sourceEntry.step?.kind === 'bound' && sourceEntry.step.rule?.type === 'source' &&
              sourceEntry.step.rule.from?.[0]?.kind === 'total') totalPrem = item;
          else if (sourceEntry.step?.kind === 'bound' && sourceEntry.step.rule?.type === 'source' &&
              sourceEntry.step.rule.from?.[0]?.kind === 'capacity') outsidePrem = item;
          else if (sourceEntry.step?.kind === 'bound' && sourceEntry.step.rule?.type === 'source-cover' &&
              body.side === 'max' && same(sorted(body.cells), union) &&
              refKey(item.ref) !== refKey(otherCapRef)) unionCapPrem = item;
        }
        if (!totalPrem || !unionCapPrem || !outsidePrem) continue;
        totalEntry = ownerOf(totalPrem.ref);
        unionCapEntry = ownerOf(unionCapPrem.ref);
        outsideEntry = ownerOf(outsidePrem.ref);
        const totalB = premiseBody(totalPrem), unionCapBody = premiseBody(unionCapPrem);
        const outsideBody = premiseBody(outsidePrem);
        if (!validExact(totalB) || !unionCapBody || unionCapBody.side !== 'max' ||
            !outsideBody || outsideBody.side !== 'max' ||
            unionCapBody.value !== unionExactBody.value) continue;
        outside = sorted(outsideBody.cells);
        if (!outside.length || outsideBody.value !== outside.length ||
            union.some(cell => outside.includes(cell)) ||
            !same(sorted([...union, ...outside]), sorted(totalB.cells)) ||
            totalB.value !== unionCapBody.value + outside.length) continue;
        const items = unionCapEntry.premises || [];
        sources = items.map(item => sourceOf(item.ref, premiseBody(item)));
        if (sources.length < 2 || sources.some(source => !source)) continue;
        if (!same(sorted(sources.flatMap(source => source.cells)), union) ||
            sources.reduce((sum, source) => sum + source.value, 0) !== unionCapBody.value) continue;
        totalBody = totalB;
        unionCapVal = unionCapBody.value;
      } else {
        if (!unionExactEntry || !Array.isArray(unionExactEntry.before)) continue;
        const before = valuesOf(unionExactEntry.before);
        if (!validState(before, n)) continue;
        const unknownBefore = before.flatMap((value, cell) => value === UNK ? [cell] : []);
        if (!same(union, unknownBefore)) continue;
        if (!Number.isInteger(proof.total)) continue;
        const knownBefore = before.reduce((sum, value) => sum + Number(value === MINE), 0);
        const remainingBefore = proof.total - knownBefore;
        if (!Number.isInteger(remainingBefore) ||
            unionExactBody.value !== remainingBefore) continue;
        outside = [];
        totalBody = unionExactBody;
        totalEntry = unionExactEntry;
        unionCapVal = unionExactBody.value;
        sources = [
          sourceOf(candidate.anchorRef, candidate.anchorBody),
          ...others,
        ];
        if (sources.some(source => !source)) continue;
        if (!same(sorted(sources.flatMap(source => source.cells)), union) ||
            sources.reduce((sum, source) => sum + source.value, 0) !== unionCapVal) continue;
      }

      const anchorAt = sources.findIndex(source =>
        refKey(source.ref) === refKey(candidate.anchorRef) &&
        same(source.cells, sorted(candidate.anchorBody.cells)) &&
        source.value === candidate.anchorBody.value);
      if (anchorAt < 0) continue;
      if (new Set(sources.map(source => refKey(source.ref))).size !== sources.length) continue;
      const rest = sources.filter((_, index) => index !== anchorAt);
      if (rest.length !== others.length || rest.some(source => !others.some(other =>
        refKey(other.ref) === refKey(source.ref) &&
        same(other.cells, source.cells) && other.value === source.value))) continue;
      if (sources.filter(source => source.cells.includes(target)).length < 2) continue;
      if (!others.some(source => source.cells.includes(target))) continue;
      if (!same(sorted(others.flatMap(source => source.cells)), otherUnion)) continue;
      if (otherSum !== otherCapBody.value) continue;

      const exclusive = sorted(candidate.anchorBody.cells.filter(cell => !otherUnion.includes(cell)));
      if (!same(exclusive, sorted(candidate.exclusiveBody.cells))) continue;
      const overlap = sorted(candidate.anchorBody.cells.filter(cell => otherUnion.includes(cell)));
      if (!same(overlap, candidate.overlap) || !overlap.includes(target)) continue;
      if (unionCapVal - otherCapBody.value !== candidate.anchorBody.value) continue;
      if (sources.some(source => !source.clue || !proof.clues.some(clue =>
          clue.cell === source.clue.cell && clue.value === source.clue.value))) continue;
      // Every replayed step must belong to the displayed goal derivation.
      // A generic derived count cannot silently replace its own proof here.
      const needed = new Set(), pending = [candidate.finalEntry];
      while (pending.length) {
        const entry = pending.pop();
        if (!entry || needed.has(entry)) continue;
        needed.add(entry);
        for (const ref of entryRefs(entry)) {
          const previous = ownerOf(ref);
          if (previous) pending.push(previous);
        }
      }
      if (needed.size !== entries.length) continue;

      const firstEntry = unionCapEntry || unionExactEntry;
      if (!firstEntry || !Array.isArray(firstEntry.before) || !unionExactEntry ||
          !Array.isArray(unionExactEntry.before) ||
          !Array.isArray(exclusiveEntry.before) || !Array.isArray(candidate.finalEntry.before)) continue;

      return {
        N, target, sources, anchor: sources[anchorAt], others,
        union, outside, exclusive, overlap, otherUnion,
        unionCap: unionCapVal, totalValue: totalBody.value,
        outsideValue: outside.length, otherCap: otherCapBody.value,
        r1: candidate.anchorBody.value,
        outsideEmpty: outside.length === 0,
        finalKind: candidate.finalKind,
        entries: {
          unionCap: unionCapEntry, total: totalEntry, outside: outsideEntry,
          partition: isPartition ? unionExactEntry : null, unionExact: unionExactEntry,
          otherCap: otherCapEntry, exclusive: exclusiveEntry,
          overlap: candidate.overlapEntry, final: candidate.finalEntry,
        },
        before: {
          first: firstEntry.before.slice(),
          second: unionExactEntry.before.slice(),
          third: exclusiveEntry.before.slice(),
          fourth: candidate.finalEntry.before.slice(),
        },
      };
    }
    return null;
  }

  function exactWords(count, length) {
    if (count === 0) return length === 1 ? '为空' : '全为空';
    if (count === length) return length === 1 ? '是雷' : '全为雷';
    return `恰有 ${count} 颗雷`;
  }

  function atLeastWords(count, length) {
    if (count === 0) return length === 1 ? '没有雷' : '都没有雷';
    return `至少有 ${count} 颗雷`;
  }

  function cardList(proof, info, writer) {
    const union = api => api.group(info.union);
    const cards = [];
    const firstBefore = info.before.first.slice();
    let number = 0;

    const sourceLine = (api, source) => source.clue
      ? `${api.clue(source.clue.cell)}的十字线去掉已知旗后，${api.group(source.cells)}${exactWords(source.value, source.cells.length)}。`
      : `${api.group(source.cells)}${exactWords(source.value, source.cells.length)}。`;
    const sourceLabel = (api, source) =>
      source.clue ? `${api.clue(source.clue.cell)}对应的来源` : '这个来源';
    const ruleLine = api =>
      `按「${api.wiki('x-cross-line', '[X] 十字线')}」规则，每条线索只数自己横竖十字线上的雷。`;

    if (info.sources.length <= 3) {
      number++;
      const card = writer.card({
        number,
        before: firstBefore.slice(),
        conclusions: [],
        css: 'pcount-card',
        describe: api => {
          const lines = [];
          if (info.sources.some(source => source.clue)) lines.push(ruleLine(api));
          for (const source of info.sources) lines.push(sourceLine(api, source));
          lines.push(
            `这些来源组的雷都落在${union(api)}里。同一格即使同时属于几个来源组，` +
            `也只占一颗雷，所以${union(api)}至多有 ${info.unionCap} 颗雷。`);
          return { title: `${union(api)}至多有 ${info.unionCap} 颗雷`, text: lines };
        },
      });
      card.before = firstBefore.slice();
      card.scope = 'root';
      card.role = 'step';
      cards.push(card);
    } else {
      const pages = [];
      for (let start = 0; start < info.sources.length; start += SOURCE_PAGE_SIZE)
        pages.push(info.sources.slice(start, start + SOURCE_PAGE_SIZE));
      pages.forEach((pageSources, pageIndex) => {
        number++;
        const pageUnion = sorted(pageSources.flatMap(source => source.cells));
        const pageSum = pageSources.reduce((sum, source) => sum + source.value, 0);
        const card = writer.card({
          number,
          before: firstBefore.slice(),
          conclusions: [],
          css: 'pcount-card',
          describe: api => {
            const lines = [];
            if (pageSources.some(source => source.clue)) lines.push(ruleLine(api));
            for (const source of pageSources) lines.push(sourceLine(api, source));
            const pageGroup = api.group(pageUnion);
            if (pageSources.length === 1) {
              lines.push(
                `这一页只有这一个来源，它的雷都落在${pageGroup}里，` +
                `所以${pageGroup}至多有 ${pageSum} 颗雷。`);
            } else if (pageSources.every(source => source.value === 1)) {
              lines.push(
                `这一页的两个来源各恰有 1 颗雷。同一格即使同时被这两个来源数到，` +
                `也只占一颗雷，所以${pageGroup}至多有 ${pageSum} 颗雷。`);
            } else {
              lines.push(
                `这一页的两个来源组的雷都落在${pageGroup}里。同一格即使同时被这两个来源数到，` +
                `也只占一颗雷，所以${pageGroup}至多有 ${pageSum} 颗雷。`);
            }
            return {
              title: `${pageGroup}至多有 ${pageSum} 颗雷`,
              text: lines,
            };
          },
        });
        card.before = firstBefore.slice();
        card.scope = 'root';
        card.role = 'step';
        cards.push(card);
      });

      if (pages.length > 1) {
        number++;
        const allOne = info.sources.every(source => source.value === 1);
        const summary = writer.card({
          number,
          before: firstBefore.slice(),
          conclusions: [],
          css: 'pcount-card',
          describe: api => {
            const lines = pages.map((pageSources, pageIndex) => {
              const labels = pageSources.map(source => api.clue(source.clue.cell)).join('、');
              const pageSum = pageSources.reduce((sum, source) => sum + source.value, 0);
              if (pageSources.length === 1)
                return `第 ${pageIndex + 1} 张来源卡列出了${labels}，这一页只有一个来源，至多有 ${pageSum} 颗雷。`;
              if (pageSources.every(source => source.value === 1))
                return `第 ${pageIndex + 1} 张来源卡列出了${labels}，这两个来源各恰有 1 颗雷，` +
                  `这一页合起来至多有 ${pageSum} 颗雷。`;
              return `第 ${pageIndex + 1} 张来源卡列出了${labels}，这两个来源合起来至多有 ${pageSum} 颗雷。`;
            });
            lines.push(allOne
              ? `本卡列出的 ${info.sources.length} 个来源各恰有 1 颗雷。` +
                `每个来源的雷都落在这些来源合在一起的格子里；同一颗雷即使被几个来源同时数到也只占一颗，` +
                `所以这些来源合起来至多有 ${info.unionCap} 颗雷。`
              : `各页的雷数上界已经在上面逐页重述。同一格即使同时被几页的来源数到，` +
                `把这些上界合在一起只会多算，不会少算，` +
                `所以这些来源合起来至多有 ${info.unionCap} 颗雷。`);
            return { title: `这些来源合起来至多有 ${info.unionCap} 颗雷`, text: lines };
          },
        });
        summary.before = firstBefore.slice();
        summary.scope = 'root';
        summary.role = 'step';
        cards.push(summary);
      }
    }

    number++;
    const second = writer.card({
      number,
      before: info.before.second.slice(),
      conclusions: [],
      css: 'punified-card',
      describe: api => {
        if (info.outside.length === 0) {
          return {
            title: `这些来源合起来恰有 ${info.unionCap} 颗雷`,
            text: [
              `前一张卡已经说明，这些来源合起来至多有 ${info.unionCap} 颗雷。`,
              `这些来源看到的格子外面已经没有别的未定格：图中${union(api)}就是全盘所有还没翻开的格子。全盘未定格还要放 ${info.totalValue} 颗雷，所以${union(api)}恰有 ${info.totalValue} 颗雷。`,
            ],
          };
        }
        const outside = info.outside.length === 1
          ? api.cell(info.outside[0]) : api.group(info.outside);
        const outsideState = info.outside.length === 1 ? '是雷' : '全为雷';
        return {
          title: `这些来源合起来恰有 ${info.unionCap} 颗雷`,
          text: [
            `前一张卡已经说明，这些来源合起来至多有 ${info.unionCap} 颗雷。`,
            `全盘未定格还要放 ${info.totalValue} 颗雷；并集外的${outside}只有 ` +
              `${info.outside.length} 格，每格最多一颗雷，全放雷也只有 ${info.outside.length} 颗。` +
              `因此至少有 ${info.unionCap} 颗雷必须落进这些来源看到的全部格子，也就是图中的${union(api)}。`,
            `而图中的${union(api)}至多也只有 ${info.unionCap} 颗，所以这些格子恰好有 ` +
              `${info.unionCap} 颗雷；余下的 ${info.outside.length} 颗雷只能全放在` +
              `${outside}，因此${outside}${outsideState}。`,
          ],
        };
      },
    });
    second.before = info.before.second.slice();
    second.scope = 'root';
    second.role = 'step';
    cards.push(second);

    number++;
    const third = writer.card({
      number,
      before: info.before.third.slice(),
      conclusions: [],
      css: 'punified-card',
      describe: api => {
        const selected = api.group(info.exclusive);
        const otherCount = info.others.length;
        const othersAllOne = info.others.every(source => source.value === 1);
        const anchorName = sourceLabel(api, info.anchor);
        const otherText = otherCount === 1
          ? `另一个来源是${sourceLabel(api, info.others[0])}，` +
            `它的未知格就是${api.group(info.otherUnion)}，其中恰有 ${info.otherCap} 颗雷。`
          : othersAllOne
            ? `除它以外还有 ${otherCount} 个来源，` +
              `${info.sources.length <= 3 ? '前一张来源卡' : '前面各张来源卡'}已经逐一列出。` +
              `这些其他来源每个都恰有 1 颗雷，雷都落在${api.group(info.otherUnion)}里；` +
              `同一颗雷即使被几个来源同时数到也不会多出来，` +
              `所以${api.group(info.otherUnion)}至多有 ${info.otherCap} 颗雷。`
            : `除它以外还有 ${otherCount} 个来源，` +
            `${info.sources.length <= 3 ? '前一张来源卡' : '前面各张来源卡'}已经逐一列出。` +
            `每个其他来源的雷都落在${api.group(info.otherUnion)}里；把它们的雷数合起来是 ` +
            `${info.otherCap}，同一颗雷即使被几个来源同时数到也不会多出来，` +
            `所以${api.group(info.otherUnion)}至多有 ${info.otherCap} 颗雷。`;
        const last =
          `这些来源合起来的格子已经有 ${info.unionCap} 颗雷，其他来源合起来至多占 ${info.otherCap} 颗；` +
          `因此至少还有 ${info.r1} 颗必须落在${selected}，所以${selected}` +
          `至少有 ${info.r1} 颗雷。`;
        return {
          title: `${selected}${atLeastWords(info.r1, info.exclusive.length)}`,
          text: [
            `先单独看${anchorName}。`,
            `前一张卡已经说明，这些来源合起来的格子恰有 ${info.unionCap} 颗雷。`,
            otherText,
            last,
          ],
        };
      },
    });
    third.before = info.before.third.slice();
    third.scope = 'root';
    third.role = 'step';
    cards.push(third);

    const conclusions = info.overlap.map(cell => ({ cell, val: SAFE }));
    number++;
    const fourth = writer.card({
      number,
      before: info.before.fourth.slice(),
      conclusions,
      css: 'punified-card',
      describe: api => ({
        title: `${api.letter(info.target)}为空`,
        text: [
          `前一张卡已经说明，${api.group(info.exclusive)}` +
            `${atLeastWords(info.r1, info.exclusive.length)}。`,
          `${sourceLabel(api, info.anchor)}看到的格子中，` +
            `${api.group(info.anchor.cells)}${exactWords(info.r1, info.anchor.cells.length)}。` +
            `${sourceLabel(api, info.anchor)}已经把它那 ${info.r1} 颗雷全部放在${api.group(info.exclusive)}里，` +
              `所以与全部其余来源有重合的` +
              `${api.group(info.overlap)}不能再有雷。`,
          info.overlap.length === 1
            ? `因此${api.cell(info.target)}为空。`
            : `因此${api.group(info.overlap)}全为空，${api.cell(info.target)}也在其中。`,
        ],
      }),
    });
    fourth.before = info.before.fourth.slice();
    fourth.scope = 'root';
    fourth.role = 'step';
    cards.push(fourth);
    return cards;
  }

  function assertCards(proof, info, cards) {
    const n = proof.N * proof.N;
    const expected = expectedCardCount(info);
    const sourceCards = sourceCardCount(info.sources.length);
    const paginated = info.sources.length > 3;
    if (!(info.r1 > 0)) fail('锚点读数必须为正，零锚点由更早的直接空结论处理');
    if (cards.length !== expected) fail(`应得到 ${expected} 张事实卡`);
    for (const card of cards) {
      if (!validState(card.after, n)) fail('图卡后的盘面无效');
      const text = plain(card.title + ' ' + card.text);
      if (/(?:\(\s*\d+\s*[,，]\s*\d+\s*\)|第\s*\d+\s*[行列])/.test(text))
        fail('图卡不得出现坐标');
      if (/(假设|反证|分类讨论|枚举|矛盾|名额|容量|份雷|=|≤|≥|\+|−)/.test(text))
        fail('图卡只能使用朴素的雷、空语言：' + text);
      if (/undefined|NaN|\u0001|\u0002/.test(text))
        fail('图卡留有未替换标记');
    }
    const sourcesPerCard = paginated ? SOURCE_PAGE_SIZE : 3;
    for (let index = 0; index < sourceCards; index++) {
      const card = cards[index];
      if (card.references.clues.length > sourcesPerCard)
        fail(`单张来源卡最多列出 ${sourcesPerCard} 个来源`);
      const groups = new Set(card.references.groups.map(group => sorted(group).join(',')));
      if (groups.size > sourcesPerCard + 1)
        fail('来源卡只应显示当前列的来源及其并集');
    }
    if (paginated) {
      const summary = cards[sourceCards];
      if (summary.references.groups.length)
        fail('分页汇总卡不得重新涂出全部来源格');
      for (const source of info.sources)
        if (source.clue && !summary.references.clues.includes(source.clue.cell))
          fail('分页汇总卡没有重述全部来源页');
    }
    for (let index = 0; index < cards.length - 1; index++)
      if (!cards[index].after.every((value, cell) => value === cards[index].before[cell]))
        fail('最后一张卡之前的卡不得提前推出格子结论');
    const listedClues = new Set();
    for (let index = 0; index < sourceCardCount(info.sources.length); index++)
      for (const cell of cards[index].references.clues) listedClues.add(cell);
    for (const source of info.sources.filter(source => source.clue))
      if (!listedClues.has(source.clue.cell))
        fail('来源线索没有使用线索序号');
    const finalCard = cards[cards.length - 1];
    if (!finalCard.opts.letters.has(info.target))
      fail('目标格没有使用单格字母');
    for (const cell of info.overlap)
      if (finalCard.after[cell] !== SAFE) fail('最后一张卡没有把重叠组推为空');
  }

  function uniqueSourceCards(proof, info, writer) {
    const sourceCards = info.sourceEntries.map((entry, index) => {
      const built = CrossCountView.card(proof, entry, { number: index + 1, writer });
      if (!built?.card) fail('X 来源步骤无法生成来源图卡');
      const card = built.card;
      card.before = info.before[index === 0 ? 'first' : 'second'].slice();
      card.scope = 'root';
      card.role = 'derive';
      card.recordIndices = [index];
      return card;
    });
    const boundBefore = info.before.third.slice();
    const boundConclusions = info.boundStep.conclusions
      .map(item => ({ cell: item.cell, val: item.val }));
    const boundCard = writer.card({
      number: 3,
      before: boundBefore,
      conclusions: boundConclusions,
      css: 'punified-card px-unique-intersection',
      describe: api => {
        const firstGroup = api.group(info.cells1);
        const secondGroup = api.group(info.cells2);
        const sharedGroup = api.group(info.shared);
        const exclusiveGroup = api.group(info.exclusive2);
        const letters = info.exclusive2.map(cell => api.letter(cell));
        const title = info.exclusive2.length === 1
          ? `${letters[0]}是雷`
          : `${letters.join('、')}全是雷`;
        const clue1 = api.clue(info.first.clue.cell);
        const clue2 = api.clue(info.second.clue.cell);
        return {
          title,
          text: [
            `由${clue1}，${firstGroup}里恰有 ${info.first.need} 颗雷。`,
            `由${clue2}，${secondGroup}里恰有 ${info.second.need} 颗雷。`,
            `第一组只有 ${info.first.need} 颗雷，所以两组共有的${sharedGroup}里至多有 ${info.first.need} 颗雷。`,
            `第二组除了共有格，只有${exclusiveGroup}这 ${info.exclusive2.length} 格；第二组还要放 ${info.second.need} 颗雷，共有格至多占 ${info.first.need} 颗，所以${exclusiveGroup}至少有 ${info.boundValue} 颗雷。`,
            `${exclusiveGroup}一共只有 ${info.exclusive2.length} 格，每格最多放一颗雷，所以${exclusiveGroup}全是雷。`,
          ],
        };
      },
    });
    boundCard.before = boundBefore.slice();
    boundCard.scope = 'root';
    boundCard.role = 'derive';
    boundCard.recordIndices = [2];

    const uniqueBefore = info.before.fourth.slice();
    const uniqueConclusions = info.claims
      .map(item => ({ cell: item.cell, val: item.val }));
    const uniqueCard = writer.card({
      number: 4,
      before: uniqueBefore,
      conclusions: uniqueConclusions,
      css: 'punified-card px-unique-intersection',
      describe: api => {
        const firstGroup = api.group(info.cells1);
        const secondGroup = api.group(info.cells2);
        const sharedGroup = api.group(info.shared);
        const exclusiveGroup = api.group(info.exclusive2);
        const safeGroup = api.group(info.exclusive1);
        const letters = info.claims.map(item => api.letter(item.cell));
        const title = info.claims.length === 1
          ? `${letters[0]}为空`
          : `${letters.join('、')}全为空`;
        const clue1 = api.clue(info.first.clue.cell);
        const clue2 = api.clue(info.second.clue.cell);
        const targetLetter = api.letter(proof.target.cell);
        const sharedMines = info.second.need - info.exclusive2.length;
        return {
          title,
          text: [
            `前一张卡已经说明，第二组独有的这 ${info.exclusive2.length} 格全是雷；它们在本图标作${exclusiveGroup}。`,
            `由${clue1}，${firstGroup}里恰有 ${info.first.need} 颗雷。`,
            `由${clue2}，${secondGroup}里恰有 ${info.second.need} 颗雷；${exclusiveGroup}已经占了 ${info.exclusive2.length} 颗，所以共有的${sharedGroup}里恰有 ${sharedMines} 颗雷。`,
            `第一组只有 ${info.first.need} 颗雷，而这 ${info.first.need} 颗雷已经全在共有的${sharedGroup}里，所以第一组剩下的${safeGroup}不能有雷。`,
            `因此${safeGroup}全为空，目标${targetLetter}也在其中。`,
          ],
        };
      },
    });
    uniqueCard.before = uniqueBefore.slice();
    uniqueCard.scope = 'root';
    uniqueCard.role = 'derive';
    uniqueCard.recordIndices = [3];
    return [...sourceCards, boundCard, uniqueCard];
  }

  function assertUniqueSourceCards(proof, info, cards) {
    if (cards.length !== 4) fail('X 唯一交集链应得到 4 张事实卡');
    const keys = ['first', 'second', 'third', 'fourth'];
    for (let index = 0; index < cards.length; index++) {
      const card = cards[index];
      if (!card || card.scope !== 'root' || card.role !== 'derive' ||
          !same(card.recordIndices, [index]) ||
          !same(card.before, info.before[keys[index]]) ||
          !same(card.after, info.after[keys[index]]))
        fail('X 唯一交集卡片的步骤、前后状态或记录索引不符');
      const text = plain(card.title + ' ' + card.text);
      if (/(假设|反证|分类讨论|枚举|矛盾|名额|容量|份雷|=|≤|≥|\+|−)/.test(text))
        fail('X 唯一交集图卡只能使用朴素的雷、空语言：' + text);
      if (/undefined|NaN|\u0001|\u0002/.test(text))
        fail('X 唯一交集图卡留有未替换标记');
      if (/(?:\(\s*\d+\s*[,，]\s*\d+\s*\)|第\s*\d+\s*[行列])/.test(text))
        fail('X 唯一交集图卡不得出现坐标');
    }
    const clues = [info.first.clue.cell, info.second.clue.cell];
    for (const card of cards.slice(0, 2))
      if (!clues.some(cell => card.references.clues.includes(cell)))
        fail('X 来源卡没有用线索序号标出 X 线索');
    const boundCard = cards[2], uniqueCard = cards[3];
    if (!same(sorted(boundCard.opts.newCells || []), info.exclusive2) ||
        !info.exclusive2.every(cell => boundCard.after[cell] === MINE) ||
        !clues.every(cell => boundCard.references.clues.includes(cell)))
      fail('X 余量图卡没有完整覆盖全部独有格为雷的结论');
    const boundLetters = info.exclusive2.map(cell => boundCard.opts.letters.get(cell));
    const boundTitle = info.exclusive2.length === 1
      ? `${boundLetters[0]}是雷`
      : `${boundLetters.join('、')}全是雷`;
    if (plain(boundCard.title) !== boundTitle)
      fail('X 余量图卡标题必须直接写全部雷结论');
    const uniqueCells = info.claims.map(item => item.cell);
    if (!same(sorted(uniqueCard.opts.newCells || []),
        sorted(uniqueCells)) ||
        !info.claims.every(item => uniqueCard.after[item.cell] === SAFE) ||
        !clues.every(cell => uniqueCard.references.clues.includes(cell)) ||
        !uniqueCard.opts.letters.has(proof.target.cell))
      fail('X 唯一交集图卡没有完整覆盖全部空格结论与目标');
    const uniqueLetters = uniqueCells.map(cell => uniqueCard.opts.letters.get(cell));
    const uniqueTitle = uniqueCells.length === 1
      ? `${uniqueLetters[0]}为空`
      : `${uniqueLetters.join('、')}全为空`;
    if (plain(uniqueCard.title) !== uniqueTitle)
      fail('X 唯一交集图卡标题必须直接写全部空结论');
    const uniqueText = plain(uniqueCard.text);
    const uniqueExclusiveColors = new Set(info.exclusive2.map(cell =>
      uniqueCard.opts.regionColors.get(cell)));
    if (!uniqueText.includes(`前一张卡已经说明，第二组独有的这 ${info.exclusive2.length} 格全是雷；它们在本图标作`) ||
        uniqueExclusiveColors.size !== 1 || uniqueExclusiveColors.has(undefined) ||
        !info.exclusive2.every(cell => uniqueCard.opts.regionColors.has(cell)))
      fail('X 唯一交集图卡没有把前一张卡的独有雷组与当前图区域对应');
    const declared = new Set([...info.cells1, ...info.cells2]);
    for (const card of cards.slice(2))
      for (const cell of card.opts.regionColors.keys())
        if (!declared.has(cell))
          fail('X 唯一交集图卡涂出了未经本证书声明的格');
  }

  function render(proof, traceOrEntries, options = {}) {
    const info = analyze(proof, traceOrEntries);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    if (info.kind === 'x-unique-source-chain') {
      const cards = uniqueSourceCards(proof, info, writer);
      assertUniqueSourceCards(proof, info, cards);
      return {
        writer, info, cards,
        html: writer.html(proof, cards, options.assumedCells || []),
        text: writer.text(cards),
      };
    }
    const cards = cardList(proof, info, writer);
    assertCards(proof, info, cards);
    return {
      writer, info, cards,
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
  }

  return Object.freeze({
    VARIANT, handles: op => op === 'x.count-source' || op === 'count.fill' ||
      op === 'bool.unique-intersection',
    analyze, render, plain,
  });
});
