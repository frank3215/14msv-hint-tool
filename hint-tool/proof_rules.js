/* Validate rule-specific deductions and contradictions. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./count_bounds_core.js'), require('./liar_counts.js'),
      require('./proof_core.js'),require('./wall_position_cases.js'),require('./wall_group_cover.js'));
  } else {
    root.HintProofRules = factory(root.HintEngine, root.HintCountBoundsCore, root.HintLiarCounts, root.HintProofCore,root.HintWallPositions,root.HintWallGroupCover);
  }
})(typeof self !== 'undefined' ? self : this, function (E, Count, Liar, Core, Positions, GroupCover) {
  'use strict';
  const {
    MINE, SAFE, UNK, PATH_SPLIT_BUDGET, clueInfo, weightedInfo, totalPartitionInfo, quadPackingInfo,
    quadOverlapInfo, quadJointInfo, knownMinesArr, connComps, pathSplitCase, pathQuotaInfo, pathQuotaCaps,
    cluePathDistances, pathSplitReachable, reachableCells, sameCells, diffInfo, quadDiffCoverInfo,
    overlapUnitInfo, sameCountConclusions, isPathCaseSplit, findQuadPacking, findCorridor, slimDiff,
    diffConclusions, quadGroup,
  } = Core;

  const deduction = (rule, conclusions) => ({ kind: 'derive', rule, conclusions });

  // Each rule reads the same board and returns a certificate step or conflict.
  // Ordering is an explanation preference; only the proof driver writes cells.
  function createLocalRules(ctx) {
    const { N, n, adj, facts, clues, total, conn, quad, multi, liar, wall, target } = ctx;
    const specialClues = multi || liar || wall;
    const blocks = quad ? E.quadBlocks(N) : [];
    const plainClues = specialClues ? [] : clues;
    const liarOrder = liar ? clues.slice().sort((a, b) =>
      Number(adj[b.cell].includes(target.cell)) - Number(adj[a.cell].includes(target.cell))) : [];
    const liarPairs = liarOrder.flatMap((a, i) => liarOrder.slice(i + 1)
      .filter(b => adj[a.cell].some(cell => adj[b.cell].includes(cell) && facts[cell] === UNK))
      .map(b => [a, b]));
    const wallOrder = wall ? clues.slice().sort((a, b) =>
      Number(adj[b.cell].includes(target.cell)) - Number(adj[a.cell].includes(target.cell))) : [];
    const wallPairs = wallOrder.flatMap((a, i) => wallOrder.slice(i + 1)
      .filter(b => adj[a.cell].some(cell => adj[b.cell].includes(cell) && facts[cell] === UNK))
      .map(b => [a.cell, b.cell]));
    const nearBlocks = quad ? plainClues.map(c => blocks.filter(block => block.some(i => adj[c.cell].includes(i)))) : [];
    const inClue = new Uint8Array(n);
    for (const c of clues) for (const cell of adj[c.cell]) inClue[cell] = 1;
    const preferredMine = group => group.find(m => facts[m] !== MINE) ?? group[0];

    function quadConflict(st) {
      for (const block of blocks) {
        if (block.every(i => st[i] === SAFE)) return { type: 'quad-conflict', top: block[0] };
      }
      return null;
    }
    function tripleRule(st, conflictsOnly) {
      if (!ctx.triple) return null;
      for (const cells of E.tripleBlocks(N)) {
        if (cells.every(i => st[i] === MINE)) return { type: 'triple-conflict', cells };
        const unknown = cells.filter(i => st[i] === UNK);
        if (!conflictsOnly && unknown.length === 1 && cells.filter(i => st[i] === MINE).length === 2)
          return deduction({ type: 'triple-unit', cells }, [{ cell: unknown[0], val: SAFE }]);
      }
      return null;
    }

    function liarClues(st, conflictsOnly) {
      if (liar) {
        const domains = new Map();
        for (const clue of liarOrder) {
          const info = Count.numericClueInfo(ctx, st, clue);
          if (!info.need.length) return { type: 'liar-clue-conflict', clue };
          domains.set(clue.cell, info);
          if (conflictsOnly) continue;
          const conclusions = Liar.fillCountDomain(ctx, info.cells, info.need);
          if (conclusions.length) return deduction({ type: 'liar-clue-unit', clue }, conclusions);
        }
        for (const [c1, c2] of liarPairs) {
          const pair = Liar.pairInfo(ctx, domains.get(c1.cell), domains.get(c2.cell));
          if (!pair) continue;
          if (!pair.common.length) return { type: 'liar-pair-conflict', c1, c2 };
          if (!conflictsOnly && pair.conclusions.length) return deduction({ type: 'liar-pair-unit', c1, c2 }, pair.conclusions);
        }
      }
      return null;
    }

    function weightedClues(st, conflictsOnly) {
      if (multi && !liar) for (const clue of clues) {
        const info = weightedInfo(N, st, clue, adj);
        if (!info.possible) return { type: 'weighted-clue-conflict', clue };
        if (conflictsOnly) continue;
        for (const cell of info.unknown) {
          for (const val of [SAFE, MINE]) {
            if (weightedInfo(N, st, clue, adj, { cell, val: 1 - val }).possible) continue;
            return { kind: 'derive', conclusions: [{ cell, val }], rule: { type: 'weighted-clue-unit', clue } };
          }
        }
      }
      return null;
    }

    function wallClues(st, conflictsOnly, goal) {
      if (!wall) return null;
      const domain = new Map();
      function derive(cells, layouts) {
        if (!goal && layouts.some(l => !l.masks.length)) return { type: 'wall-conflict', cells };
        if (conflictsOnly) return null;
        const conclusions = Core.wallConclusions(st, layouts);
        if (conclusions.length && (!goal || conclusions.some(c => c.cell === goal.cell && c.val === goal.value)))
          return deduction({ type: 'wall-unit', cells }, conclusions);
        return null;
      }
      for (const clue of wallOrder) {
        const local = Core.wallLocal(N, st, clue);
        domain.set(clue.cell, local);
        if (goal && !local.ring.includes(goal.cell)) continue;
        const step = derive([clue.cell], [local]);
        if (step) return step;
      }
      for (const cells of wallPairs) {
        const [a, b] = cells.map(cell => domain.get(cell));
        if (goal && !a.ring.includes(goal.cell) && !b.ring.includes(goal.cell)) continue;
        const pair = Core.wallPair(st, a, b);
        if (!pair) continue;
        const step = derive(cells, pair.layouts);
        if (step) return step;
      }
      return null;
    }

    function plainClueConflict(st) {
      for (const c of plainClues) {
        const info = clueInfo(st, c, adj);
        if (info.m > c.value) return { type: 'clue-conflict', clue: { cell: c.cell, value: c.value }, kind: 'too-many', m: info.m, u: info.U.length };
        if (info.m + info.U.length < c.value) return { type: 'clue-conflict', clue: { cell: c.cell, value: c.value }, kind: 'too-few', m: info.m, u: info.U.length };
      }
      return null;
    }

    function connConflict(st, conflictsOnly, connState) {
      const { comp0, mines } = connState();
      if (comp0 && mines.length >= 2) {
        const groups = new Map();
        for (const mc of mines) {
          const id = comp0[mc];
          if (!groups.has(id)) groups.set(id, []);
          groups.get(id).push(mc);
        }
        if (groups.size >= 2) {
          const arr = [...groups.values()];
          return { type: 'conn-conflict', pair: arr.slice(0, 2).map(preferredMine), groups: arr };
        }
      }
      return null;
    }

    function* quadUnits(st) {
      for (const block of blocks) {
        const group = quadGroup(st, block);
        if (group.length === 1) yield deduction({ type: 'quad-unit', top: block[0] },
          [{ cell: group[0], val: MINE }]);
      }
    }

    function* clueUnits(st) {
      for (const clue of plainClues) {
        const { m, U } = clueInfo(st, clue, adj);
        if (!U.length || (m !== clue.value && m + U.length !== clue.value)) continue;
        const val = m === clue.value ? SAFE : MINE;
        yield deduction({ type: 'clue-unit', clue, mode: val === SAFE ? 'all-safe' : 'all-mine', m, u: U.length },
          U.map(cell => ({ cell, val })));
      }
    }

    function quadQuota(st, conflictsOnly) {
      // Each disjoint [Q] group consumes at least one of the clue's remaining mines.
      let quadDerivation = null;
      for (let j = 0; j < nearBlocks.length; j++) {
        const clue = clues[j];
        const { m, U } = clueInfo(st, clue, adj);
        const need = clue.value - m;
        if (need < 0 || need >= U.length) continue;
        const pack = findQuadPacking(st, U, nearBlocks[j]);
        if (!pack) continue;
        if (pack.tops.length > need) return { type: 'quad-quota-conflict', clue, tops: pack.tops.slice(0, need + 1) };
        if (!conflictsOnly && pack.tops.length === need && pack.outside.length && !quadDerivation) {
          quadDerivation = { ...pack, clue };
        }
      }
      if (quadDerivation) {
        const { outside, clue, tops } = quadDerivation;
        const conclusions = outside.map(cell => ({ cell, val: SAFE }));
        return { kind: 'derive', conclusions, rule: { type: 'quad-quota', clue, tops } };
      }
      if (!conflictsOnly) for (let j = 0; j < nearBlocks.length; j++) {
        const source = clues[j];
        const { m } = clueInfo(st, source, adj);
        for (const clue of clues) {
          if (clue === source) continue;
          const d = diffInfo(st, source, clue, adj);
          if (!d.feasible || !d.A.length || !d.S.length || !d.B.length || d.r2 - d.sMax >= d.B.length) continue;
          const count = source.value - m - (d.r2 - d.B.length);
          if (count < 1 || count > d.A.length) continue;
          const pack = findQuadPacking(st, d.A, nearBlocks[j]);
          if (!pack || pack.tops.length < count) continue;
          const tops = pack.tops.slice(0, count);
          const info = quadOverlapInfo(N, st, source, clue, tops, adj);
          if (!info) continue;
          const conclusions = info.rest.map(cell => ({ cell, val: MINE }));
          return { kind: 'derive', conclusions, rule: { type: 'quad-overlap-quota', source, clue, tops } };
        }
      }
      return null;
    }

    function totalCount(st, conflictsOnly) {
      if (total != null) {
        let mt = 0; const Ut = [];
        for (let i = 0; i < n; i++) {
          if (st[i] === MINE) mt++;
          else if (st[i] === UNK) Ut.push(i);
        }
        if (mt > total) return { type: 'total-conflict', total, kind: 'too-many', m: mt, u: Ut.length };
        if (mt + Ut.length < total) return { type: 'total-conflict', total, kind: 'too-few', m: mt, u: Ut.length };
        if (!conflictsOnly && Ut.length) {
          if (mt === total) {
            const conclusions = Ut.map(cell => ({ cell, val: SAFE }));
            return {
              kind: 'derive', conclusions,
              rule: { type: 'total-unit', total, mode: 'all-safe', m: mt, u: Ut.length },
            };
          }
          if (mt + Ut.length === total) {
            const conclusions = Ut.map(cell => ({ cell, val: MINE }));
            return {
              kind: 'derive', conclusions,
              rule: { type: 'total-unit', total, mode: 'all-mine', m: mt, u: Ut.length },
            };
          }
        }
      }
      return null;
    }

    function pathConflict(st, conflictsOnly, connState, checkPathConflicts) {
      if (specialClues || !checkPathConflicts || !conn) return null;
      const { mines } = connState();
      if (mines.length >= 2) return findCluePathConflict(st, mines, preferredMine(mines));
      return null;
    }

    function clueOverlap(st, conflictsOnly) {
      // A shared group can exhaust a clue before any of its cells are assigned.
      if (!conflictsOnly) for (const source of plainClues) for (const clue of plainClues) {
        if (source.cell === clue.cell) continue;
        const info = overlapUnitInfo(st, source, clue, adj);
        if (!info) continue;
        const { S, m, need, rest } = info;
        const conclusions = rest.map(cell => ({ cell, val: SAFE }));
        return {
          kind: 'derive', conclusions,
          rule: { type: 'clue-overlap-unit', source: { ...source }, clue: { ...clue }, S, m, need },
        };
      }
      return null;
    }

    function connCut(st, conflictsOnly, connState) {
      if (conflictsOnly || !conn) return null;
      const { comp0, mines } = connState();
      // 4) [C] cut vertices, including a cut between a clue-forced mine group
      // and a known mine. Prefer ordinary cuts that feed the evidence clues,
      // then the group argument, before adding cuts elsewhere on the board.
      if (comp0) {
        const anchor = preferredMine(mines);
        const groups = plainClues.map(clue => {
          const { m, U } = clueInfo(st, clue, adj);
          return { clue, m, U, need: clue.value - m };
        }).filter(g => g.need > 0 && g.need < g.U.length);
        let groupCut = null, deferredCut = null;
        for (let x = 0; x < n && (mines.length >= 2 || groups.length); x++) {
          if (st[x] !== UNK) continue;
          const comp = connComps(st, x, adj, n);
          const a = mines[0], b = mines.find(m => comp[m] !== comp[a]);
          if (b != null) {
            const cut = { type: 'conn-cut', cell: x, pair: [a, b] };
            if (inClue[x]) return deduction(cut, [{ cell: x, val: MINE }]);
            if (!deferredCut) deferredCut = cut;
            continue;
          }
          if (groupCut) continue;
          for (const { clue, m, U, need } of groups) {
            const S = U.includes(x) ? [x] : [];
            for (const y of U) {
              if (y !== x && comp0[y] === comp0[anchor] && comp[y] !== comp[anchor]) S.push(y);
            }
            // Outside S there isn't room for all the remaining mines.
            const size = U.length - need + 1;
            if (S.length < size) continue;
            groupCut = { type: 'clue-cut', clue: { ...clue }, cell: x, S: S.slice(0, size), anchor, m, u: U.length };
            break;
          }
        }
        const cut = groupCut || deferredCut;
        if (cut) return deduction(cut, [{ cell: cut.cell, val: MINE }]);
      }
      return null;
    }

    function corridor(st, conflictsOnly, connState) {
      // 4b) [C] bottleneck (multi-cell corridor) + clue bound
      // If a set S of the clue's unknown neighbours separates two known mines, then at
      // least one cell of S must be a mine (otherwise those mines are disconnected).
      if (!conn || !plainClues.length) return null;
      const { mines } = connState();
      if (mines.length >= 2) {
        for (const c of plainClues) {
          const info = clueInfo(st, c, adj);
          if (info.U.length < 2) continue;
          if (info.m + 1 > c.value) {
            const cr = findCorridor(st, info.U, mines, adj, n);
            if (cr) return { type: 'corridor-conflict', clue: { cell: c.cell, value: c.value }, S: cr.S, pair: cr.pair, m: info.m, u: info.U.length };
            continue;
          }
          if (!conflictsOnly && info.m + 1 === c.value && info.U.length > 2) {
            const cr = findCorridor(st, info.U, mines, adj, n);
            if (cr) {
              const Sset = new Set(cr.S);
              const conclusions = info.U.filter(x => !Sset.has(x)).map(cell => ({ cell, val: SAFE }));
              if (conclusions.length) {
                return {
                  kind: 'derive', conclusions,
                  rule: { type: 'corridor-unit', clue: { cell: c.cell, value: c.value }, S: cr.S, pair: cr.pair, m: info.m, u: info.U.length },
                };
              }
            }
          }
        }
      }
      return null;
    }

    function* cluePairs(st, conflictsOnly, alternates = false) {
      for (let i = 0; i < plainClues.length; i++) for (let j = i + 1; j < plainClues.length; j++) {
        const c1 = plainClues[i], c2 = plainClues[j];
        if (alternates && !adj[c1.cell].some(c => st[c] === UNK && adj[c2.cell].includes(c))) continue;
        const d = diffInfo(st, c1, c2, adj), info = slimDiff(d);
        if (!d.feasible) {
          if (!alternates) yield { type: 'clue-diff-conflict', c1, c2, info };
          continue;
        }
        if (conflictsOnly) continue;
        const conclusions = diffConclusions(d);
        if (conclusions.length) yield deduction({ type: 'clue-diff', c1, c2, info }, conclusions);
      }
    }

    function pathMineRepresentatives(st, mines, charged) {
      // Known mines joined by a path of zero cost are interchangeable.
      const comp = connComps(st, charged, adj, n);
      const reps = [], seen = new Set();
      for (const m of mines) if (!seen.has(comp[m])) { seen.add(comp[m]); reps.push(m); }
      return reps;
    }

    function findCluePathConflict(st, mines, anchor) {
      const ordered = anchor === mines[0] ? mines : [anchor, ...mines.filter(m => m !== anchor)];
      for (const clue of clues) {
        const { m, U } = clueInfo(st, clue, adj);
        const remaining = clue.value - m;
        if (remaining < 1 || remaining >= U.length) continue;
        const reps = pathMineRepresentatives(st, ordered, new Set(U));
        for (let i = 0; i < reps.length - 1; i++) {
          const a = reps[i];
          const dist = cluePathDistances(st, a, U, adj);
          const b = reps.slice(i + 1).find(v => dist[v] > remaining);
          if (b != null) return { type: 'path-clue-conflict', clue, pair: [a, b], group: U, m, min: dist[b] };
        }
      }
      return null;
    }

    function findPathWitness(st, mines, caps, work) {
      const reps = pathMineRepresentatives(st, mines, new Set(caps.flatMap(c => c.outside)));
      for (let i = 0; i < reps.length - 1; i++) {
        const a = reps[i], others = reps.slice(i + 1);
        const reached = pathSplitReachable(st, a, caps, adj, work, others);
        if (!reached) return null;
        const b = others.find(v => !reached[v]);
        if (b != null) return { pair: [a, b], reachable: reachableCells(reached) };
      }
      return null;
    }

    function findPathQuota(st, x, mines, work) {
      if (st[x] !== UNK || mines.length < 2 || work.left <= 0) return null;
      for (const clue of clues) {
        const outer = pathSplitCase(st, clue, x, adj);
        if (!outer || outer.need < 2) continue;
        for (const source of clues) {
          if (work.left <= 0) return null;
          if (source.cell === clue.cell) continue;
          const info = pathQuotaInfo(st, outer, source, adj);
          if (!info) continue;
          const witness = findPathWitness(st, mines, pathQuotaCaps(info), work);
          if (witness) return { type: 'path-quota', clue, source, m: outer.m, ...info, ...witness };
        }
      }
      return null;
    }

    // Discover a "path case split" (classification over all [C] mine-paths between two
    // known mines): every path must pass enough cells of U\\{x} for at least one clue,
    // so in every case clue c's remaining mines are used up outside x => x is safe.
    function findPathSplit(st, x, mines, work) {
      if (st[x] !== UNK || mines.length < 2 || work.left <= 0) return null;
      const cands = clues.map(c => pathSplitCase(st, c, x, adj)).filter(Boolean).sort((a, b) => a.cell - b.cell);
      // Try shorter explanations first, but let any adjacent clues participate.
      const choose = (start, left, cases) => {
        if (work.left <= 0) return null;
        if (!left) {
          const witness = findPathWitness(st, mines, cases, work);
          return witness && { type: 'path-split', clues: cases.slice(), ...witness };
        }
        for (let i = start; i + left <= cands.length && work.left > 0; i++) {
          cases.push(cands[i]);
          const found = choose(i + 1, left - 1, cases);
          cases.pop();
          if (found) return found;
        }
        return null;
      };
      const maxCases = work.caseFree ? 1 : cands.length;
      for (let size = 1; size <= Math.min(maxCases, cands.length) && work.left > 0; size++) {
        const found = choose(0, size, []);
        if (found) return found;
      }
      return null;
    }

    function findPathRule(st, x, mines, work) {
      return (!work.caseFree && findPathQuota(st, x, mines, work)) || findPathSplit(st, x, mines, work);
    }


    const nextRules = [
      tripleRule, quadConflict, liarClues, weightedClues, (st, conflictsOnly) => wallClues(st, conflictsOnly), plainClueConflict, connConflict,
      (st, conflictsOnly) => !conflictsOnly && quadUnits(st).next().value,
      (st, conflictsOnly) => !conflictsOnly && clueUnits(st).next().value,
      quadQuota, totalCount, pathConflict, clueOverlap, connCut, corridor,
      (st, conflictsOnly) => cluePairs(st, conflictsOnly).next().value,
    ];
    function next(st, conflictsOnly, checkPathConflicts) {
      let cached;
      const connState = () => {
        if (cached) return cached;
        const mines = knownMinesArr(st);
        const comp0 = conn && mines.length ? connComps(st, -1, adj, n) : null;
        return (cached = { mines, comp0 });
      };
      for (const find of nextRules) {
        const result = find(st, conflictsOnly, connState, checkPathConflicts);
        if (result) return result;
      }
      return null;
    }
    function* alternates(st) {
      yield* cluePairs(st, false, true);
      yield* clueUnits(st);
      yield* quadUnits(st);
    }
    return { next, alternates, blocks, plainClues, liarOrder, liarPairs, inClue, findPathRule, findPathQuota, wallClues };
  }

  function verifyDerive(ctx, step, st, bounds) {
    const { N, n, clues, conn, adj } = ctx;
    const rule = step.rule, concl = step.conclusions;
    if (!Array.isArray(concl) || !concl.length) return '步骤没有结论';
    if(rule.type==='triple-pivot-cases') {
      const info=Count.inspectPivotCases(rule,ctx,st,bounds);
      return info&&sameCountConclusions(info.conclusions,concl) ? null : '单格雷空分类、前置约束或局部推导不成立';
    }
    if(rule.type==='clue-difference-capacity') {
      const info=Count.inspectDifferenceCapacity(rule,ctx,st);
      return info&&sameCountConclusions(info.conclusions,concl)?null:'线索作差或独有区无三连容量不成立';
    }
    if(rule.type==='clue-exclusive-counts') {
      const info=Count.inspectExclusiveCounts(rule,ctx,st);
      return info&&sameCountConclusions(info.conclusions,concl)?null:'独有区雷数覆盖、排除证据或公共区扣减不成立';
    }
    if(rule.type==='clue-layout-cases') {
      const info=Count.inspectLayoutCases(rule,ctx,st);
      return info&&sameCountConclusions(info.conclusions,concl)?null:'局部雷位枚举不完整、排除证据或分支结论无效';
    }
    if(rule.type==='total-triple-capacity') {
      const info=Count.inspectTotalCapacity(rule,ctx,st);
      return info&&sameCountConclusions(info.conclusions,concl)?null:'总雷数扣减的区域容量不成立';
    }
    if(rule.type==='exact-group-cover') {
      const info=Count.inspectExactGroupCover(rule,ctx,st);
      return info&&sameCountConclusions(info.conclusions,concl)?null:'精确扣减、全雷组覆盖或正向推导不成立';
    }
    if(rule.type==='triple-partition-pack') {
      const info=Count.inspectPartitionPack(rule,ctx,st);
      return info&&sameCountConclusions(info.conclusions,concl)?null:'分区容量扣减或全雷组覆盖不成立';
    }
    if (rule.type === 'triple-batch') {
      const info = Count.inspectTripleBatch(rule, ctx, st);
      return info && sameCountConclusions(info.conclusions, concl) ? null : '[T] 并列三连排空关系不成立';
    }
    if (rule.type === 'triple-pair-cover') {
      const info = Count.inspectPairCover(rule,ctx,st);
      return info && sameCountConclusions(info.conclusions,concl) ? null : '[T] 两组计数或共同格覆盖不成立';
    }
    if (rule.type === 'triple-local-relay') {
      const info = Count.inspectLocalRelay(rule, ctx, st);
      return info && sameCountConclusions(info.conclusions, concl) ? null : '[T] 局部格组、正向蕴含或引用接力不成立';
    }
    if (rule.type === 'triple-deficit-cover') {
      const info = Count.inspectDeficitCover(rule, ctx, st, bounds);
      return info && sameCountConclusions(info.conclusions, concl) ? null : '[T] 区域缺额、饱和蕴含或补集覆盖不成立';
    }
    if (rule.type === 'triple-forward-exclusion') {
      const info = Count.inspectTripleForward(rule, ctx, st, bounds);
      return info && sameCountConclusions(info.conclusions, concl) ? null : '[T] 正向蕴含或必含雷格组不成立';
    }
    if (rule.type === 'triple-clique-exclusion') {
      const info = Count.inspectTripleClique(rule, ctx, st, bounds);
      return info && sameCountConclusions(info.conclusions, concl) ? null : '[T] 候选全雷组、互斥关系或分组容量不成立';
    }
    if (rule.type === 'triple-pack-exclusion') {
      const info = Count.inspectTriplePack(rule, ctx, st, bounds);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '[T] 候选全雷组的容量、互不重叠或三连几何不成立';
    }
    if (rule.type === 'triple-group-exclusion') {
      const info = Count.inspectTripleCover(rule, ctx, st, bounds);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '[T] 必含雷格组、已知雷或三连覆盖关系不成立';
    }
    if (rule.type === 'triple-unit') {
      const cells = ctx.triple && E.tripleBlocks(N).find(b => sameCells(b, rule.cells));
      const [x] = concl;
      return cells && concl.length === 1 && x.val === SAFE && st[x.cell] === UNK &&
        cells.includes(x.cell) && cells.every(i => i === x.cell || st[i] === MINE)
        ? null : '[T] 三连格或已知雷与结论不符';
    }
    if(rule.type==='wall-group-cover'){
      const checked=GroupCover.inspect(ctx,st,rule);
      return checked&&sameCountConclusions(checked.conclusions,concl)?null:'[W] 共有格分组、雷段能碰到的组数或剩余容量无法推出该结论';
    }
    if(rule.type==='wall-position-cases'){
      const checked=Positions.inspect(ctx,st,rule);
      return checked && sameCountConclusions(checked.conclusions,concl)?null:'[W] 唯一余雷的位置、排除理由或各分支的雷段结论不符';
    }
    if (rule.type === 'wall-flag-relay-cases') {
      const info=Core.inspectWallFlagRelay(ctx,st,rule);
      return info && sameCountConclusions(info.conclusions,concl) ? null : '[W] 旗的段长分类、分支中引用的线索或共享雷段无法推出所报结论';
    }
    if (rule.type === 'wall-run-transfer') {
      const info=Core.inspectWallRunTransfer(ctx,st,rule);
      return info && sameCountConclusions(info.conclusions,concl) ? null : '[W] 共有格的雷数下界或可放雷段的共同位置与结论不符';
    }
    if (rule.type === 'wall-overlap-fill') {
      const info=Core.inspectWallOverlapFill(ctx,st,rule);
      return info && sameCountConclusions(info.conclusions,concl) ? null : '[W] 公共区界限、区外余量或成组落子不符';
    }
    if (rule.type === 'wall-layout-cases') {
      const info = Core.inspectWallCases(ctx, st, rule);
      return info && sameCountConclusions(info.conclusions,concl) ? null : '[W] 分类不完整、分支依据无效或合并结论不符';
    }
    if (rule.type === 'wall-chain') {
      const info = Core.WallChain.inspect(ctx, st, rule);
      return info && sameCountConclusions(info.conclusions, concl) ? null : '[W] 雷段或引用的格组关系无法推出该结论';
    }
    if (rule.type === 'wall-unit') {
      const info = Core.inspectWall(ctx, st, rule);
      return info && sameCountConclusions(Core.wallConclusions(st, info.layouts), concl)
        ? null : '[W] 合法雷段排布无法推出这些格';
    }
    if (rule.type === 'liar-clue-unit') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.liar && clue && Count.numericClueInfo(ctx, st, clue);
      return info && sameCountConclusions(Liar.fillCountDomain(ctx, info.cells, info.need), concl)
        ? null : '[L] 线索允许的雷数无法确定这些格';
    }
    if (rule.type === 'liar-pair-unit') {
      const info = Liar.inspectPair(ctx, st, rule);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '[L] 两条线索的公共区域无法推出这些格';
    }
    if (rule.type === 'liar-pair-quota') {
      const info = Liar.inspectQuota(ctx, st, rule);
      return info && sameCells(rule.cases, info.pair.common) && sameCountConclusions(info.conclusions, concl)
        ? null : '[L] 两条线索在第三条线索邻域的计数不能确定这些格';
    }
    if (rule.type === 'liar-count-chain' || rule.type === 'liar-overlap-bound') {
      const info = Liar.inspectChain(ctx, st, rule);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '[L] 引用的中间结论或计数界无法推出该格';
    }
    if (rule.type === 'total-partition') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = clue && totalPartitionInfo(ctx, st, clue);
      return info && sameCountConclusions(info.conclusions, concl)
        ? null : '线索计数与 [R] 总雷数无法确定这些格';
    }
    if (rule.type === 'weighted-clue-unit') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const [x] = concl;
      return ctx.multi && !ctx.liar && clue && concl.length === 1 && adj[clue.cell].includes(x.cell) && st[x.cell] === UNK &&
        (x.val === SAFE || x.val === MINE) &&
        weightedInfo(N, st, clue, adj, x).possible &&
        !weightedInfo(N, st, clue, adj, { cell: x.cell, val: 1 - x.val }).possible
        ? null : '线索无法确定该格的加权计数';
    }
    if ((ctx.multi || ctx.liar || ctx.wall) && !['quad-unit', 'total-unit', 'conn-cut'].includes(rule.type)) return '当前模式不可用普通线索规则';
    if (rule.type === 'count-fill') {
      if (rule.partial) {
        const forced = Count.fill(rule.from, ctx, st, bounds);
        return forced && concl.every(x => forced.some(c => c.cell === x.cell && c.val === x.val)) ? null : '区域雷数不足以推出这些格';
      }
      return sameCountConclusions(Count.fill(rule.from, ctx, st, bounds), concl)
        ? null : '雷数界限没有确定这些格，或结论格不符';
    }
    if (rule.type === 'quad-unit') {
      if (!ctx.quad) return '未启用 [Q] 无方';
      const block = E.quadBlock(N, rule.top);
      const [x] = concl;
      return block && concl.length === 1 && x.val === MINE && st[x.cell] === UNK &&
        block.includes(x.cell) && block.every(i => i === x.cell || st[i] === SAFE)
        ? null : '[Q] 结论格必须是有效 2×2 区域里唯一未确定为空的格';
    }
    if (rule.type === 'quad-diff-cover') {
      const clue = ref => clues.find(c => c.cell === ref?.cell && c.value === ref?.value);
      const c1 = clue(rule.c1), c2 = clue(rule.c2), [x] = concl;
      return ctx.quad && c1 && c2 && concl.length === 1 && x.val === MINE &&
        quadDiffCoverInfo(N, st, c1, c2, x.cell, rule.tops, adj)
        ? null : '[Q] 方块重计与线索相减不足以确定这格为雷';
    }
    if (rule.type === 'quad-quota') {
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.quad && quadPackingInfo(N, st, clue, rule.tops, adj);
      if (!info) return '[Q] 格组必须互不重叠、尚无已知雷，且候选格都在线索邻域内';
      return info.groups.length === info.need && concl.every(x => x.val === SAFE) &&
        sameCells(concl.map(x => x.cell).sort((a, b) => a - b), info.outside)
        ? null : '[Q] 未恰好用完该线索雷数，或组外格结论不符';
    }
    if (rule.type === 'quad-overlap-quota') {
      const source = clues.find(c => c.cell === rule.source?.cell && c.value === rule.source?.value);
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.quad && quadOverlapInfo(N, st, source, clue, rule.tops, adj);
      return info && concl.every(x => x.val === MINE) &&
        sameCells(concl.map(x => x.cell).sort((a, b) => a - b), info.rest)
        ? null : '[Q] 格组不能给共有格提供足够的雷数上界，或结论格不符';
    }
    if (rule.type === 'quad-joint-quota') {
      const source = clues.find(c => c.cell === rule.source?.cell && c.value === rule.source?.value);
      const clue = clues.find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
      const info = ctx.quad && quadJointInfo(N, st, source, clue, rule, adj);
      const sorted = concl.slice().sort((a, b) => a.cell - b.cell);
      return info && sorted.length === info.conclusions.length &&
        sorted.every((x, i) => x.cell === info.conclusions[i].cell && x.val === info.conclusions[i].val)
        ? null : '[Q] 两对方块没有满足共有格与雷数限制，或结论格不符';
    }
    if (rule.type === 'clue-unit') {
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      if (info.U.length === 0) return '线索没有未知邻格';
      const us = new Set(info.U);
      if (rule.mode === 'all-safe') {
        if (!(info.m === c.value)) return '线索实际未满足，不能推出其余格全为空';
        if (!rule.partial && concl.length !== info.U.length) return '结论格数量与未知邻格数不符';
        for (const x of concl) {
          if (!us.has(x.cell)) return '结论格不是该线索的未知邻格';
          if (x.val !== SAFE) return '结论值应为空';
          us.delete(x.cell);
        }
        if (!rule.partial && us.size) return '遗漏未知邻格';
        return null;
      }
      if (rule.mode === 'all-mine') {
        if (!(info.m + info.U.length === c.value)) return '线索实际未到“缺口等于未知格数”的状态';
        if (!rule.partial && concl.length !== info.U.length) return '结论格数量与未知邻格数不符';
        for (const x of concl) {
          if (!us.has(x.cell)) return '结论格不是该线索的未知邻格';
          if (x.val !== MINE) return '结论值应为雷';
          us.delete(x.cell);
        }
        if (!rule.partial && us.size) return '遗漏未知邻格';
        return null;
      }
      return '未知线索单元模式';
    }
    if (rule.type === 'total-unit') {
      if (ctx.total == null) return '证据中没有 [R] 总雷数约束';
      if (rule.total !== ctx.total) return '总雷数与证据不符';
      let mt = 0; const Ut = [];
      for (let i = 0; i < n; i++) {
        if (st[i] === MINE) mt++;
        else if (st[i] === UNK) Ut.push(i);
      }
      const us = new Set(Ut);
      if (concl.length !== Ut.length) return '结论格数量应为当前全部未知格';
      for (const x of concl) {
        if (!us.has(x.cell)) return '结论格不是当前未知格';
        if (rule.mode === 'all-safe' && x.val !== SAFE) return '结论值应为空';
        if (rule.mode === 'all-mine' && x.val !== MINE) return '结论值应为雷';
        us.delete(x.cell);
      }
      if (us.size) return '遗漏未知格';
      if (rule.mode === 'all-safe') {
        if (!(mt === ctx.total)) return '盘面已知雷数未达到总雷数，不能推出其余格全为空';
        return null;
      }
      if (rule.mode === 'all-mine') {
        if (!(mt + Ut.length === ctx.total)) return '已知雷数加未知格数不等于总雷数，不能推出未知格全为雷';
        return null;
      }
      return '未知总雷数单元模式';
    }
    if (rule.type === 'conn-cut') {
      if (!conn) return '未启用 [C] 限制';
      const v = rule.cell;
      if (concl.length !== 1 || concl[0].cell !== v || concl[0].val !== MINE) return '结论应为该格必为雷';
      if (st[v] !== UNK) return '该格不是未知格';
      const mines = knownMinesArr(st);
      if (mines.length < 2) return '已知雷少于 2 颗，无法用割点推出必雷';
      const comp0 = connComps(st, -1, adj, n);
      for (const m of mines) if (comp0[m] !== comp0[mines[0]]) return '当前已知雷在非安全图中已不连通（应直接判冲突）';
      const comp1 = connComps(st, v, adj, n);
      let a = rule.pair && rule.pair[0], b = rule.pair && rule.pair[1];
      if (a == null || b == null) {
        const ida = comp1[mines[0]]; a = mines[0]; b = mines.find(x => comp1[x] !== ida);
      }
      if (a == null || b == null || a === b) return '缺少分离见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return '见证格不是已知雷';
      if (comp1[a] === comp1[b]) return '去掉该格后见证雷仍连通，不是分离割点';
      return null;
    }
    if (rule.type === 'clue-cut') {
      if (!conn) return '未启用 [C] 限制';
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      const x = rule.cell;
      const S = Array.isArray(rule.S) ? rule.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return '鸽巢格组无效（至少 2 个不同格子）';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return '鸽巢格不是该线索的当前未知邻格';
      if (st[x] !== UNK) return '结论格不是未知格';
      const need = c.value - info.m;
      if (rule.m !== info.m || rule.u !== info.U.length) return '线索的已知雷数或未知邻格数与盘面不符';
      if (need < 1) return '线索已满足，无法推出鸽巢组至少一雷';
      if (!(need > info.U.length - S.length)) return '鸽巢格组之外的未知邻格足以容纳所需雷数，无法推出该组至少有一雷';
      // Older proofs only use x in S and don't record a particular witness.
      const anchor = rule.anchor ?? (Sset.has(x) ? knownMinesArr(st)[0] : undefined);
      if (!Number.isInteger(anchor) || st[anchor] !== MINE) return '连通见证格不是已知雷';
      const compX = connComps(st, x, adj, n);
      for (const y of S) {
        if (y !== x && compX[y] === compX[anchor]) return '格组中存在可绕过结论格连到见证雷的格子';
      }
      if (concl.length !== 1 || concl[0].cell !== x || concl[0].val !== MINE) return '结论应为该格必为雷';
      return null;
    }
    if (rule.type === 'clue-overlap-unit') {
      const source = clues.find(c => c.cell === rule.source.cell && c.value === rule.source.value);
      const clue = clues.find(c => c.cell === rule.clue.cell && c.value === rule.clue.value);
      if (!source || !clue || source.cell === clue.cell) return '需要两条不同的证据线索';
      const info = overlapUnitInfo(st, source, clue, adj);
      if (!info) return '共有格中必有的雷数未用尽另一条线索的余量';
      if (rule.m !== info.m || rule.need !== info.need || !Array.isArray(rule.S) ||
          rule.S.length !== info.S.length || info.S.some((cell, i) => rule.S[i] !== cell)) {
        return '共有格或雷数与盘面不符';
      }
      const rest = new Set(info.rest);
      if (concl.length !== rest.size || concl.some(c => c.val !== SAFE || !rest.delete(c.cell))) {
        return '结论应为共有格以外的未知邻格全为空';
      }
      return null;
    }
    if (isPathCaseSplit(rule)) {
      if (!conn) return '未启用 [C] 限制';
      if (concl.length !== 1 || concl[0].val !== SAFE) return '结论应为某格必为空';
      const x = concl[0].cell;
      if (!Number.isInteger(x) || st[x] !== UNK) return '结论格不是未知格';
      if (!Array.isArray(rule.pair) || rule.pair.length !== 2) return '缺少连通路径两端的已知雷';
      const [a, b] = rule.pair;
      if (!Number.isInteger(a) || !Number.isInteger(b) || a === b || st[a] !== MINE || st[b] !== MINE) return '路径端点不是两颗不同的已知雷';
      const evidenceClue = rc => clues.find(c => c.cell === rc?.cell && c.value === rc.value);
      let cases = [];
      if (rule.type === 'path-quota') {
        const clue = evidenceClue(rule.clue), source = evidenceClue(rule.source);
        if (!clue || !source || clue.cell === source.cell) return '缺少两条不同的证据线索';
        const outer = pathSplitCase(st, clue, x, adj);
        const info = outer && pathQuotaInfo(st, outer, source, adj);
        if (!info) return '线索未形成不含目标格的定额格组';
        if (rule.m !== outer.m || rule.exact !== info.exact || rule.remaining !== info.remaining ||
            !sameCells(rule.group, info.group) || !sameCells(rule.rest, info.rest)) {
          return '分类讨论的雷数或圈选格与盘面不符';
        }
        cases = pathQuotaCaps(info);
      } else {
        if (!Array.isArray(rule.clues) || !rule.clues.length || rule.clues.length > adj[x].length) return '分类讨论的线索数量无效';
        const seen = new Set();
        for (const rc of rule.clues) {
          const c = evidenceClue(rc);
          if (!c) return '分类讨论中的线索不在证据中';
          if (seen.has(c.cell)) return '分类讨论中的线索重复';
          seen.add(c.cell);
          const actual = pathSplitCase(st, c, x, adj);
          if (!actual) return '该线索无法形成目标格之外的路径分类';
          if (rc.m !== actual.m || rc.need !== actual.need || !sameCells(rc.outside, actual.outside)) {
            return '分类讨论的雷数或圈选格与盘面不符';
          }
          cases.push(actual);
        }
      }
      const comp = connComps(st, -1, adj, n);
      if (comp[a] !== comp[b]) return '两个路径端点在非安全图中已不连通';
      const reached = pathSplitReachable(st, a, cases, adj, { left: PATH_SPLIT_BUDGET }, [b]);
      if (!reached) return '路径覆盖校验超出搜索预算';
      if (reached[b]) return '存在一条路径未达到任一组的门槛，分类讨论未覆盖所有路径';
      if (rule.reachable != null && !sameCells(rule.reachable, reachableCells(reached))) return '路径覆盖图的可达格与计算结果不符';
      return null;
    }
    if (rule.type === 'corridor-unit') {
      if (!conn) return '未启用 [C] 限制';
      const c = clues.find(x => x.cell === rule.clue.cell && x.value === rule.clue.value);
      if (!c) return '线索不在证据中';
      const info = clueInfo(st, c, adj);
      const S = Array.isArray(rule.S) ? rule.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return '瓶颈格组无效（至少 2 个不同格子）';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return '瓶颈格不是该线索的当前未知邻格';
      const a = rule.pair && rule.pair[0], b = rule.pair && rule.pair[1];
      if (a == null || b == null || a === b) return '缺少分离见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return '见证格不是已知雷';
      const comp = connComps(st, Sset, adj, n);
      if (comp[a] === comp[b]) return '去掉瓶颈格组后见证雷仍连通，不构成瓶颈';
      if (!(info.m + 1 === c.value)) return '线索已有雷数与瓶颈组不匹配（需 已有雷数+1=线索值）';
      const rest = info.U.filter(x => !Sset.has(x));
      if (concl.length !== rest.length) return '结论格数量应为瓶颈组以外的全部未知邻格';
      const restSet = new Set(rest);
      for (const x of concl) {
        if (!restSet.has(x.cell)) return '结论格不在瓶颈组以外的未知邻格中';
        if (x.val !== SAFE) return '结论值应为空';
      }
      return null;
    }
    if (rule.type === 'clue-diff') {
      const c1 = clues.find(x => x.cell === rule.c1.cell && x.value === rule.c1.value);
      const c2 = clues.find(x => x.cell === rule.c2.cell && x.value === rule.c2.value);
      if (!c1 || !c2) return '线索不在证据中';
      if (c1.cell === c2.cell) return '两条线索不能相同';
      const d = diffInfo(st, c1, c2, adj);
      if (!d.feasible) return '两线索联立不可行（应作为冲突）';
      const expMap = new Map();
      for (const key of ['A', 'B', 'S']) {
        const v = d.forced[key];
        if (v === MINE || v === SAFE) for (const cell of d[key]) expMap.set(cell, v);
      }
      if (expMap.size === 0) return '该步并未强制任何格子';
      if (concl.length !== expMap.size) return '结论总量与线索联立可强制的格子数不符';
      for (const x of concl) {
        if (!expMap.has(x.cell)) return '结论格不在可强制集合中';
        if (expMap.get(x.cell) !== x.val) return '结论值与联立推导值不符';
      }
      return null;
    }
    return '未知规则类型 ' + rule.type;
  }

  function verifyConflict(ctx, cf, st, path) {
    const { N, n, clues, conn, adj } = ctx;
    if (!cf || !cf.type) return path + ': 缺少矛盾依据';
    if (cf.type === 'count-capacity-conflict') return Count.inspectCountConflict(cf, ctx, st) ? null : path + ': 区域容量矛盾不成立';
    if (cf.type === 'triple-conflict') {
      const cells = ctx.triple && E.tripleBlocks(ctx.N).find(b => sameCells(b, cf.cells));
      return cells && cells.every(i => st[i] === MINE) ? null : path + ': [T] 三连矛盾不成立';
    }
    if (cf.type === 'wall-conflict') {
      const info = Core.inspectWall(ctx, st, cf);
      return info && info.layouts.some(l => !l.masks.length) ? null : path + ': [W] 线索仍有合法雷段排布';
    }
    if (cf.type === 'liar-clue-conflict') {
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue?.value);
      return ctx.liar && clue && !Count.numericClueInfo(ctx, st, clue).need.length ? null : path + ': [L] 线索仍可满足';
    }
    if (cf.type === 'liar-pair-conflict') {
      const info = Liar.inspectPair(ctx, st, cf);
      return info && !info.common.length ? null : path + ': [L] 两条线索仍可满足';
    }
    if (cf.type === 'weighted-clue-conflict') {
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue?.value);
      return ctx.multi && !ctx.liar && clue && !weightedInfo(N, st, clue, adj).possible
        ? null : path + ': 加权线索仍可满足';
    }
    if ((ctx.multi || ctx.liar || ctx.wall) && !['quad-conflict', 'total-conflict', 'conn-conflict'].includes(cf.type)) return path + ': 当前模式不可用普通线索矛盾';
    if (cf.type === 'quad-conflict') {
      if (!ctx.quad) return path + ': 未启用 [Q] 无方';
      const block = E.quadBlock(N, cf.top);
      return block && block.every(i => st[i] === SAFE) ? null : path + ': [Q] 没有出现全空的 2×2 区域';
    }
    if (cf.type === 'quad-quota-conflict') {
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue?.value);
      const info = ctx.quad && quadPackingInfo(N, st, clue, cf.tops, adj);
      return info && info.groups.length > info.need ? null : path + ': [Q] 格组未超出线索的剩余雷数';
    }
    if (cf.type === 'clue-conflict') {
      const c = clues.find(x => x.cell === cf.clue.cell && x.value === cf.clue.value);
      if (!c) return path + ': 冲突线索不在证据中';
      const info = clueInfo(st, c, adj);
      if (cf.kind === 'too-many') return info.m > c.value ? null : path + ': 线索实际没有超过雷数';
      if (cf.kind === 'too-few') return info.m + info.U.length < c.value ? null : path + ': 线索实际没有缺少雷数';
      return path + ': 未知线索冲突类型';
    }
    if (cf.type === 'conn-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const mines = knownMinesArr(st);
      if (mines.length < 2) return path + ': 已知雷少于 2 颗';
      const comp = connComps(st, -1, adj, n);
      let a = cf.pair && cf.pair[0], b = cf.pair && cf.pair[1];
      if (a == null || b == null) { a = mines[0]; b = mines.find(x => comp[x] !== comp[a]); }
      if (a == null || b == null || a === b) return path + ': 缺少不连通见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return path + ': 见证格不是已知雷';
      if (comp[a] === comp[b]) return path + ': 见证雷在非安全图中仍然连通';
      return null;
    }
    if (cf.type === 'path-clue-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const clue = clues.find(c => c.cell === cf.clue?.cell && c.value === cf.clue.value);
      if (!clue) return path + ': 冲突线索不在证据中';
      if (!Array.isArray(cf.pair) || cf.pair.length !== 2) return path + ': 缺少路径端点';
      const [a, b] = cf.pair;
      if (!Number.isInteger(a) || !Number.isInteger(b) || a === b || st[a] !== MINE || st[b] !== MINE) {
        return path + ': 路径端点不是两颗不同的已知雷';
      }
      const { m, U } = clueInfo(st, clue, adj);
      if (cf.m !== m || !sameCells(cf.group, U)) return path + ': 线索的已知雷数或圈选格与盘面不符';
      const remaining = clue.value - m;
      if (remaining < 1 || remaining >= U.length) return path + ': 该线索无法形成正的路径雷数上限';
      const min = cluePathDistances(st, a, U, adj)[b];
      if (min < 0) return path + ': 两端在非安全图中已经不连通';
      if (min <= remaining) return path + ': 存在不超过线索雷数上限的路径';
      if (cf.min !== min) return path + ': 最短路的计数与盘面不符';
      return null;
    }
    if (cf.type === 'total-conflict') {
      if (ctx.total == null) return path + ': 证据中没有 [R] 总雷数约束';
      if (cf.total !== ctx.total) return path + ': 总雷数与证据不符';
      let mt = 0, ut = 0;
      for (let i = 0; i < n; i++) { if (st[i] === MINE) mt++; else if (st[i] === UNK) ut++; }
      if (cf.kind === 'too-many') return mt > ctx.total ? null : path + ': 盘面已知雷数实际未超过总雷数';
      if (cf.kind === 'too-few') return mt + ut < ctx.total ? null : path + ': 盘面最多可放雷数实际未少于总雷数';
      return path + ': 未知总雷数冲突类型';
    }
    if (cf.type === 'corridor-conflict') {
      if (!conn) return path + ': 未启用 [C] 限制';
      const c = clues.find(x => x.cell === cf.clue.cell && x.value === cf.clue.value);
      if (!c) return path + ': 冲突线索不在证据中';
      const info = clueInfo(st, c, adj);
      const S = Array.isArray(cf.S) ? cf.S : [];
      const Sset = new Set(S);
      if (S.length < 2 || Sset.size !== S.length) return path + ': 瓶颈格组无效';
      const us = new Set(info.U);
      for (const s of S) if (!us.has(s)) return path + ': 瓶颈格不是该线索的当前未知邻格';
      const a = cf.pair && cf.pair[0], b = cf.pair && cf.pair[1];
      if (a == null || b == null || a === b) return path + ': 缺少不连通见证雷';
      if (st[a] !== MINE || st[b] !== MINE) return path + ': 见证格不是已知雷';
      const comp = connComps(st, Sset, adj, n);
      if (comp[a] === comp[b]) return path + ': 去掉瓶颈格组后见证雷仍连通';
      if (!(info.m + 1 > c.value)) return path + ': 线索尚有容纳瓶颈组雷的余量，不构成矛盾';
      return null;
    }
    if (cf.type === 'clue-diff-conflict') {
      const c1 = clues.find(x => x.cell === cf.c1.cell && x.value === cf.c1.value);
      const c2 = clues.find(x => x.cell === cf.c2.cell && x.value === cf.c2.value);
      if (!c1 || !c2) return path + ': 冲突线索不在证据中';
      const d = diffInfo(st, c1, c2, adj);
      return d.feasible ? path + ': 两线索联立实际可行' : null;
    }
    if (cf.type === 'assume-conflict') return path + ': 反设未与进入该证明节点前的事实冲突';
    return path + ': 未知冲突类型 ' + cf.type;
  }

  return { createLocalRules, verifyDerive, verifyConflict };
});
