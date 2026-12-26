/* Render checked certificates as cards or as coordinate-only debug text. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./count_bounds_core.js'), require('./weighted_counts.js'),
      require('./linear_bounds.js'), require('./mine_rules.js'), require('./liar_counts.js'),
      require('./proof_core.js'), require('./proof_view.js'), require('./proof_algebra_view.js'),
      require('./proof_liar_view.js'), require('./proof_certificate.js'),require('./wall_position_cases.js'),require('./wall_group_cover.js'),require('./cancellation_proof.js'),require('./cross_proof.js'),require('./proof_wall_readable.js'),require('./proof_weighted_difference_view.js'),require('./proof_wall_enumeration_view.js'),require('./proof_triple_fill_groups_view.js'),require('./proof_clue_overlap_unit_view.js'),require('./proof_conn_gate_single_view.js'),require('./proof_n_zero_pairs_view.js'),require('./proof_count_relay_view.js'),require('./proof_no_mine_neighbor_view.js'),require('./proof_cross_disjoint_groups_view.js'),require('./proof_local_clue_view.js'),require('./proof_search.js'));
  } else {
    root.HintProofRender = factory(root.HintEngine, root.HintCountBoundsCore, root.HintWeightedCounts, root.HintLinearBounds,
      root.HintMineRules, root.HintLiarCounts, root.HintProofCore, root.HintProofView,
      root.HintProofAlgebraView, root.HintProofLiarView, root.HintProofCertificate,root.HintWallPositions,root.HintWallGroupCover,root.HintCancellationProof,root.HintCrossProof,root.HintWallReadable,root.HintProofWeightedDifferenceView,root.HintWallEnumerationView,root.HintProofTripleFillGroupsView,root.HintProofClueOverlapUnitView,root.HintConnGateSingleView,root.HintProofNZeroPairsView,root.HintProofCountRelayView,root.HintProofNoMineNeighborView,root.HintProofCrossDisjointGroupsView,root.HintProofLocalClueView,root.HintProofSearch);
  }
})(typeof self !== 'undefined' ? self : this, function (E, Count, Weighted, Linear, MineRules, Liar, Core, View, AlgebraView, LiarView, Certificate, Positions, GroupCover, Cancellation, Cross, WallReadable, WeightedDifference,WallEnumeration,TripleFillGroupsView,ClueOverlapUnitView,ConnGateSingleView,NZeroPairsView,CountRelayView,NoMineNeighborView,CrossDisjointGroupsView,LocalClueView,ProofSearch) {
  'use strict';
  const {
    MINE, SAFE, UNK, cellName, cellsName, valText, buildAdj, weightedInfo, totalPartitionInfo, quadPackingInfo,
    quadOverlapInfo, quadJointInfo, connComps, cluePathDistances, reachableCells, diffInfo, quadDiffCoverInfo, isPathCaseSplit,
  } = Core;
  const {
    caseBadge, caseRegion, caseCard, escHtml, labeler, renderFigure, cardHtml, conclusionCard, assignmentTitle, lettersList, sumOf, regionToken,
    FORMULA_COLORS, unitTerms, formulaRegions, formulaDetails, groupedProofCard, countWords,
  } = View;
  const {
    describeLinearStep, renderLinearCard, describeWholeMineQuota, describeWeightedCombination, describeMineCover,
    coverCells, linearCoverQuota, renderMineFactCard, describeWeightedStep, renderWeightedCard, isWeightedStep,
    isParityStep, describeParityStep, renderParityCard, parityOutcome, describeWeightedOverlap, plainOverlapRegion,
    renderWeightedOverlapCard, describeClueDiff, describeQuadDiffCover, describeQuadQuotaConflict,
    describeCountStep, renderCountCard,
  } = AlgebraView;
  const {
    weightedReason, describeLiarClue, describeCellConclusions, renderLiarCountChain, describeLiarCountChain,
    describeLiarPairQuota, describeLiarPair, describeLiarDifference, renderLiarPair,
  } = LiarView;
  const { createBranch, applyAssignments, cardCount, proofComplexity } = Certificate;

  function basicCounts(N, state, clue) {
    if (clue) {
      const { m, U } = Core.clueInfo(state, clue, buildAdj(N));
      return { m, u: U.length };
    }
    let m = 0, u = 0;
    for (const cell of state) { if (cell === MINE) m++; else if (cell === UNK) u++; }
    return { m, u };
  }

  // conn-gate-quota 见证的 need/outside 是校验器里“可选、仅在为整数时比对”的自报字段。
  // 手工证书可能缺字段且仍通过校验；渲染时若直接插值会出现 undefined。这里按本步之前的
  // 盘面与 gate 格集重算同一口径（need=线索剩余名额，outside=未知邻格中既不在候选区也
  // 不在窄口里的数量），已提供整数自报值时仍以证书为准（校验器已核对一致）。
  function resolveWitnessCounts(N, state, clueRef, cells, gateCells, needField, outsideField) {
    let need = needField;
    let outside = outsideField;
    if (!Number.isInteger(need) || !Number.isInteger(outside)) {
      let calcNeed = null, calcOutside = null;
      if (clueRef && Number.isInteger(clueRef.cell) && Number.isInteger(clueRef.value)) {
        const info = Core.clueInfo(state, clueRef, buildAdj(N));
        if (info && Array.isArray(info.U)) {
          calcNeed = clueRef.value - info.m;
          const S = new Set(Array.isArray(cells) ? cells : []);
          const G = new Set(Array.isArray(gateCells) ? gateCells : []);
          calcOutside = info.U.filter(x => !S.has(x) && !G.has(x)).length;
        }
      }
      if (!Number.isInteger(need)) need = calcNeed;
      if (!Number.isInteger(outside)) outside = calcOutside;
    }
    return { need, outside };
  }

  // 一条线索的未知邻格若全落在两线的公共组中，公共组就承担它的全部余量；
  // 另一条线索的独有组若正好被剩余名额全部占满或完全排除，可直接正向叙述。
  function clueDiffFill(info) {
    if (!info || !info.feasible || !info.S.length) return null;
    const sides = [
      ['A', 'B', info.r1, info.r2, info.m1, info.m2, info.c1, info.c2],
      ['B', 'A', info.r2, info.r1, info.m2, info.m1, info.c2, info.c1],
    ];
    for (const [subsetKey, extraKey, sharedCount, otherCount, subsetKnown, extraKnown, subsetClue, extraClue] of sides) {
      if (info[subsetKey].length || !info[extraKey].length) continue;
      const extraNeed = otherCount - sharedCount;
      if (extraNeed !== 0 && extraNeed !== info[extraKey].length) continue;
      const val = extraNeed === 0 ? SAFE : MINE;
      if (info.forced[extraKey] !== val) continue;
      return { shared: info.S, extra: info[extraKey], sharedCount, otherCount, extraVal: val,
        subsetClue, extraClue, subsetKnown, extraKnown };
    }
    return null;
  }

  function clueDiffOutcomeParts(api, conclusions) {
    return [MINE, SAFE].map(val => {
      const cells = [...new Set(conclusions.filter(x => x.val === val).map(x => x.cell))].sort((a, b) => a - b);
      if (!cells.length) return '';
      return cells.length === 1 ? `${api.cell(cells[0])}必为${valText(val)}`
        : `${api.group(cells)}${val === MINE ? '全为雷' : '均为空'}`;
    }).filter(Boolean);
  }

  function inspectReadableClueDiff(proof, step, stateBefore) {
    const rule = step?.rule;
    if (!rule || rule.type !== 'clue-diff' || proof.multi || proof.liar || proof.wall || proof.cancellation || proof.cross) return null;
    const info = diffInfo(stateBefore, rule.c1, rule.c2, buildAdj(proof.N));
    const fill = clueDiffFill(info);
    if (!fill) return null;
    const expected = [];
    if (fill.sharedCount === 0 || fill.sharedCount === fill.shared.length)
      for (const cell of fill.shared) expected.push({ cell, val: fill.sharedCount === fill.shared.length ? MINE : SAFE });
    for (const cell of fill.extra) expected.push({ cell, val: fill.extraVal });
    const actual = new Map((step.conclusions || []).map(x => [x.cell, x.val]));
    if (expected.length !== actual.size || expected.some(x => actual.get(x.cell) !== x.val)) return null;
    return fill;
  }

  function readableClueDiffCard(proof, step, stateBefore, number) {
    const fill = inspectReadableClueDiff(proof, step, stateBefore);
    if (!fill) return null;
    const writer = View.createProofWriter({ N: proof.N, clues: proof.clues, target: proof.target });
    const card = writer.card({
      number, before: stateBefore, conclusions: step.conclusions,
      reserved: [{ cells: fill.shared, color: 'shared' }],
      describe: r => {
        const shared = r.group(fill.shared), extra = r.group(fill.extra);
        const subset = r.clue(fill.subsetClue.cell), other = r.clue(fill.extraClue.cell);
        const extraWord = fill.extra.length === 1 ? '这一格' : `这 ${fill.extra.length} 格`;
        const fillPhrase = fill.extra.length === 1 ? '这一格是雷' : `这 ${fill.extra.length} 格全是雷`;
        const title = clueDiffOutcomeParts(r, step.conclusions).join('，');
        const sharedLine = `两条线索共同看到${shared}，共同区里的雷数两边相同。` +
          `${subset}的未知邻格全在${shared}里，` +
          `${subset}${fill.subsetKnown ? '扣除已有雷后' : ''}还需 ${fill.sharedCount} 颗雷，` +
          `因此${r.count({ cells: fill.shared, side: 'exact', value: fill.sharedCount })}。`;
        const extraLine = fill.extraVal === MINE
          ? `${other}看到的共同区同样是${shared}，此外只多看到${extra}${extraWord}。` +
            `${other}的未知邻格一共要有 ${fill.otherCount} 颗雷，其中${shared}占 ${fill.sharedCount} 颗；` +
            `另外只剩${extra}${extraWord}，所以${fillPhrase}。`
          : `${other}看到的共同区同样是${shared}，此外只多看到${extra}${extraWord}。` +
            `${other}的未知邻格一共要有 ${fill.otherCount} 颗雷，其中${shared}占 ${fill.sharedCount} 颗；` +
            `这条线索所需的雷已经全部在${shared}里，${extra}不能再放雷。`;
        return { title, text: [sharedLine, extraLine, `因此${title}。`] };
      },
    });
    return { writer, card, fill };
  }

  function wallFact(f, name) {
    const group = cells => cells.map(name).join('、'), all = group(f.cells);
    if (f.kind === 'same') return all + ' 同为雷或同为空';
    if (f.kind === 'count') {
      if (f.cells.length === 1) return all + (f.lo ? ' 必为雷' : ' 必为空');
      if (f.hi === 0 || f.lo === f.cells.length) return all + (f.hi ? ' 全为雷' : ' 全为空');
      if (f.lo === f.hi) return all + ` 中恰有 ${f.lo} 颗雷`;
      if (f.hi === f.cells.length) return all + ` 中至少有 ${f.lo} 颗雷`;
      if (!f.lo) return all + ` 中至多有 ${f.hi} 颗雷`;
      return all + ` 中有 ${f.lo} 到 ${f.hi} 颗雷`;
    }
    const positive = f.cells.filter((_, i) => f.mask & 1 << i);
    const negative = f.cells.filter((_, i) => !(f.mask & 1 << i));
    if (!positive.length) return all + ' 中至少有一颗雷';
    if (!negative.length) return all + ' 中至少有一格为空';
    const when = positive.length === 1 ? group(positive) + ' 有雷时' : group(positive) + ' 全为雷时';
    return when + '，' + group(negative) + (negative.length === 1 ? ' 也有雷' : ' 中至少有一颗雷');
  }
  const wallClueWords = clue => {
    const lengths = [...String(clue.value)];
    if (clue.value === 0) return '周围无雷';
    if (lengths.length === 1) return `周围只有${clue.value === 1 ? '一颗雷' : '一段连续的 ' + clue.value + ' 颗雷'}`;
    if (lengths.every(x => x === '1')) return `周围有 ${lengths.length} 颗互不相连的单雷`;
    return `周围有 ${lengths.length} 段雷，长度分别为 ${lengths.join('、')}`;
  };
  const wallSpan = (ring, state) => {
    const gaps = [];
    if (ring.some(i => i < 0)) gaps.push('越界位置');
    if (ring.some(i => i >= 0 && state[i] === SAFE)) gaps.push('已知空格');
    const hasFlag = ring.some(i => state[i] === MINE);
    const parts = [...(gaps.length ? ['避开' + gaps.join('和')] : []), ...(hasFlag ? ['盖住已知雷'] : [])];
    return parts.length ? parts.join('并') + '后，' : '';
  };
  function wallRemainderText(facts, result, name) {
    const groups = new Map();
    for (const f of facts) if (f.kind === 'count') {
      const key = f.cells.slice().sort((a,b) => a-b).join(',');
      const g = groups.get(key);
      if (!g) groups.set(key, { ...f });
      else { g.lo = Math.max(g.lo, f.lo); g.hi = Math.min(g.hi, f.hi); }
    }
    const n = result.cells.length;
    for (const whole of groups.values()) {
      if (whole.cells.length <= n || whole.lo > whole.hi || !result.cells.every(c => whole.cells.includes(c))) continue;
      const rest = whole.cells.filter(c => !result.cells.includes(c));
      const parts = [...groups.values()].filter(g => g.cells.every(c => rest.includes(c)));
      const covered = parts.flatMap(g => g.cells);
      if (covered.length !== rest.length || new Set(covered).size !== rest.length || parts.some(g => g.lo > g.hi)) continue;
      const lower = whole.lo - parts.reduce((s,g) => s + g.hi, 0);
      const upper = whole.hi - parts.reduce((s,g) => s + g.lo, 0);
      const lo = Math.max(0, lower), hi = Math.min(n, upper);
      if (lo > hi) continue;
      const expr = (a, field, b) => [a, ...parts.map(g => g[field])].join(' − ') + ' = ' + b + ' 颗雷';
      const prefix = parts.length === 1 ? '从大区扣去小区，剩余' : '从整区扣掉互不重叠的子区，剩余';
      if (lo < result.lo || hi > result.hi) {
        const own = [...groups.values()].find(g => sameWallSet(g.cells,result.cells)), v = result.lo;
        if (own && v === result.hi && own.lo <= v && own.hi >= v) {
          const side = lower === v && own.hi === v ? '至少有 '+expr(whole.lo,'hi',lower) :
            upper === v && own.lo === v ? '至多有 '+expr(whole.hi,'lo',upper) : '';
          if (side) return prefix+side+'。本卡还给出'+wallFact(own,name)+'；两界相合，恰有 '+v+' 雷。';
        }
        continue;
      }
      if (lower === upper) {
        const merged = parts.filter(p => !facts.some(f => f.kind === 'count' && sameWallSet(f.cells,p.cells) && f.lo === f.hi));
        return merged.map(p => p.cells.map(name).join('、')+'的上下界都是 '+p.lo+'，故恰有 '+p.lo+' 雷。').join('')+
          prefix + '恰有 ' + expr(whole.lo, 'hi', lower) + '。';
      }
      const bounds = [];
      if (lo > 0) bounds.push('至少有 ' + expr(whole.lo, 'hi', lower));
      if (hi < n) bounds.push('至多有 ' + expr(whole.hi, 'lo', upper));
      if (bounds.length) return prefix + bounds.join('，') + '。';
    }
    return '';
  }
  const sameWallSet = (a,b) => a.length === b.length && a.every(c => b.includes(c));
  // Cancel a shared subtotal, then bound the equal pair by a single cell.
  // No split on the mine value of either consequent is needed.
  function wallSameQuota(facts, result, name) {
    if (result.kind !== 'exclude' || result.cells.length !== 3) return '';
    const on = result.cells.filter((_,i) => result.mask & (1 << i));
    if (on.length !== 1) return '';
    const [x] = on, off = result.cells.filter(c => c !== x);
    const counts = facts.filter(f => f.kind === 'count');
    for (const y of off) for (const low of counts) {
      const z = off.find(c => c !== y), s = low.cells.filter(c => c !== y);
      if (!low.cells.includes(y) || !s.length || s.includes(x) || s.includes(z)) continue;
      const v = low.lo;
      if (!counts.some(f => sameWallSet(f.cells,[x,...s]) && f.hi-1 === v)) continue;
      for (const eq of facts.filter(f => f.kind === 'same')) {
        if (eq.cells.some(c => s.includes(c) || result.cells.includes(c))) continue;
        const group = [...s,...eq.cells];
        const cap = counts.find(f => sameWallSet(f.cells,group) && f.hi >= v && f.hi < v+2);
        if (!cap || !counts.some(f => sameWallSet(f.cells,[...group,z]) && f.lo === v+1)) continue;
        const sum = s.map(name).join('+'), pair = eq.cells.map(name).join('+');
        const X=name(x),Y=name(y),Z=name(z),names=eq.cells.map(name).join('、');
        const compare=X+'+'+sum+' ≤ '+(v+1)+' ≤ '+Z+'+'+pair+'+'+sum;
        const free=cap.hi-2;
        const together=names+'同值，两格合计只能是 0 或 2。';
        const link=free<0 ? '两颗已经超过上限 '+cap.hi+'，所以这两格都空。' :
          '两格一起占 2 雷时，'+sum+' 至多 '+cap.hi+'−2='+free+'；而 '+Y+'+'+sum+' 至少为 '+v+'，'+
          (free===v-1?'少的一颗必须由'+Y+'补上。':'即使'+Y+'有雷也不够，所以这两格只能都空。');
        return '把两条界写在一起：'+compare+'。两端扣去相同的 '+sum+'，得 '+X+' ≤ '+Z+'+'+pair+'。\n'+
          together+link+'\n'+X+'有雷就要求右边至少一雷；'+
          (free>=0&&free===v-1?'其中'+names+'有雷已能保证'+Y+'有雷，因此'+Y+'、'+Z+'中至少有一雷。':'其中'+names+'都空，这颗只能在'+Z+'。');
      }
    }
    return '';
  }
  function combineWallFacts(facts, result, name) {
    if (facts.length < 2) return '';
    if (result.kind === 'count') {
      const arithmetic = wallRemainderText(facts, result, name);
      if (arithmetic) return arithmetic;
      // Two disjoint demands add. A cap on the cells omitted from the
      // conclusion can pay for only part of that sum.
      if (result.lo>0 && result.hi===result.cells.length && result.cells.length>1) {
        const groups=facts.filter(f=>f.kind==='count' && f.lo>0 &&
          f.cells.some(c=>result.cells.includes(c)) && f.cells.some(c=>!result.cells.includes(c)));
        for (const [i,a] of groups.entries()) for (const b of groups.slice(i+1)) {
          if (a.cells.some(c=>b.cells.includes(c))) continue;
          const all=[...a.cells,...b.cells], mid=all.filter(c=>!result.cells.includes(c));
          if (!result.cells.every(c=>all.includes(c))) continue;
          const cap=facts.find(f=>f.kind==='count' && sameWallSet(f.cells,mid) && a.lo+b.lo-f.hi>=result.lo);
          if (!cap) continue;
          const ls=cs=>cs.map(name).join('、'), sum=a.lo+b.lo;
          return '〔'+ls(a.cells)+'〕至少 '+a.lo+' 雷，〔'+ls(b.cells)+'〕至少 '+b.lo+' 雷，两组不重叠，合计至少 '+sum+
            ' 雷。'+ls(mid)+'合计至多占 '+cap.hi+' 雷，剩下的'+ls(result.cells)+'至少有 '+sum+' − '+cap.hi+' = '+(sum-cap.hi)+' 雷。';
        }
      }
    }
    const substitution = wallSameQuota(facts, result, name);
    if (substitution) return substitution;
    if (result.kind === 'count' && result.cells.length === 1 && !result.hi) {
      const [x] = result.cells;
      for (const f of facts) {
        if (f.kind !== 'exclude' || f.cells.length !== 2 || !f.cells.includes(x) ||
            f.mask !== 1 << f.cells.indexOf(x)) continue;
        if (facts.some(g => g.kind === 'count' && g.hi === 1 && f.cells.every(c => g.cells.includes(c))))
          return name(x) + '上的雷要求' + name(f.cells.find(c => c !== x)) +
            '同时有雷，两格就要占两颗；结论给的上限只有一颗，放不下。';
      }
    }
    if ((result.kind === 'same' || result.cells.length === 1) && facts.length >= 2) {
      const links = wallLinks(facts, result, name);
      if (links) return links;
    }
    if (facts.some(f => f.kind !== 'count')) return '';
    if (facts.length !== 2) return '';
    const [a,b] = facts, shared = a.cells.filter(c => b.cells.includes(c));
    const exact = f => f.lo === f.hi;
    const covers = (xs, ys) => xs.length === ys.length && xs.every(c => ys.includes(c));
    if (!shared.length && exact(a) && exact(b) && covers(a.cells.concat(b.cells), result.cells))
      return `两组不重叠，相加得 ${a.lo} + ${b.lo} = ${a.lo+b.lo} 颗雷。`;
    if (!shared.length) return '';
    const left = a.cells.filter(c => !shared.includes(c)), right = b.cells.filter(c => !shared.includes(c));
    if (!covers([...left, ...right], result.cells)) return '';
    if ((!left.length || !right.length) && exact(a) && exact(b)) {
      const [outer,inner] = left.length ? [a,b] : [b,a];
      return `从大区扣去小区，剩余 ${outer.lo} − ${inner.lo} = ${outer.lo-inner.lo} 颗雷。`;
    }
    if (left.length === 1 && right.length === 1) {
      const equal = exact(a) && exact(b) && a.lo === b.lo;
      if (equal || (a.hi === b.lo || b.hi === a.lo))
        return '两边扣去' + shared.map(name).join('、') + ' 的相同雷数，' +
          (equal ? '余下两格的雷数相等。' : '可直接比较余下两格。');
    }
    return '';
  }
  // Explain a forced cell by a group that needs a mine, each possible supplier
  // of which implies the same destination. Signed literals also cover empties.
  function wallLinks(facts, result, name) {
    const graph = new Map(), covers = [], debits = [];
    const word = x => name(Math.abs(x)-1) + (x > 0 ? '有雷' : '为空');
    const edge = (a,b,reason) => {
      if (!graph.has(a)) graph.set(a, new Map());
      if (!graph.get(a).has(b)) graph.get(a).set(b, reason);
    };
    function clause(xs, reason) {
      covers.push({ xs, reason });
      if (xs.length === 2) { edge(-xs[0], xs[1], reason); edge(-xs[1], xs[0], reason); }
    }
    function add(f, reason) {
      const xs = f.cells.map(c => c+1);
      if (f.kind === 'exclude') return clause(xs.map((x,i) => f.mask & (1 << i) ? -x : x), reason);
      if (f.kind === 'same') { clause([-xs[0],xs[1]],reason); clause([xs[0],-xs[1]],reason); return; }
      if (f.lo >= 1) clause(xs, reason);
      if (f.hi < xs.length) clause(xs.map(x => -x), reason);
      for (let i=0; i<xs.length; i++) for (let j=0; j<i; j++) {
        if (f.hi <= 1) clause([-xs[i],-xs[j]], reason);
        if (f.lo >= xs.length-1) clause([xs[i],xs[j]], reason);
      }
    }
    for (const f of facts) add(f);
    for (const whole of facts) for (const part of facts) {
      if (whole.kind !== 'count' || part.kind !== 'count' || part.cells.length >= whole.cells.length ||
          !part.cells.every(c => whole.cells.includes(c))) continue;
      const cells = whole.cells.filter(c => !part.cells.includes(c));
      const lo = Math.max(0, whole.lo-part.hi), hi = Math.min(cells.length, whole.hi-part.lo);
      if (lo === 0 && hi === cells.length) continue;
      const f = { kind: 'count', cells, lo, hi };
      const desc = () => '扣去' + part.cells.map(name).join('、') + ' 的雷数，' +
        (whole.lo === whole.hi && part.lo === part.hi ? '剩余 '+whole.lo+' − '+part.lo+' = '+lo+' 雷，故' : '得到') + wallFact(f,name) + '。';
      add(f, desc);
    }
    function path(a,b) {
      const q = [[a]], seen = new Set([a]);
      for (const p of q) {
        const last = p.at(-1);
        if (last === b) return p;
        for (const v of graph.get(last)?.keys() || []) if (!seen.has(v)) { seen.add(v); q.push([...p,v]); }
      }
    }
    function show(p) {
      for (let i=1; i<p.length; i++) debits.push(graph.get(p[i-1]).get(p[i]));
      return p.map(word).join(' → ');
    }
    function argument(to, given) {
      const direct = given && path(given,to);
      if (direct) return show(direct) + '。';
      let best;
      for (const {xs,reason} of covers) {
        const ps = xs.map(x => path(x,to) || (given && path(x,-given)));
        if (!ps.every(Boolean)) continue;
        const cost = ps.reduce((n,p) => n+p.length,0);
        if (!best || cost < best.cost) best = {xs,ps,cost,reason};
      }
      if (!best) return '';
const {xs,ps,reason} = best;
      debits.push(reason);
      const allPositive = xs.every(x => x > 0), allNegative = xs.every(x => x < 0);
      const need = allPositive || allNegative ? xs.map(x => name(Math.abs(x)-1)).join('、') +
        (allPositive ? '中至少有一颗雷' : '中至少有一格为空') : xs.map(word).join('、')+'至少成立一项';
      if (given && xs.includes(to)) {
        const exclusions = xs.filter(x => x !== to).map(x => path(given,-x));
        if (exclusions.length && exclusions.every(Boolean)) return need+'。'+exclusions.map(show).join('；')+
          '。因此，当'+word(given)+'时，'+word(to)+'。';
      }
      const trails = ps.filter(p => p.length > 1).map(show);
      return need + '。' + (trails.length ? trails.join('；') + '。' : '') +
        (given ? '所以' + word(given) + '要求' + word(to) : '因此' + word(to)) + '。';
    }
    const [a,b] = result.cells.map(c => c+1);
    const args = result.kind === 'same' ? [argument(b,a), argument(a,b)] : [argument(result.lo ? a : -a)];
    if (args.some(s => !s)) return '';
    return [...new Set(debits.filter(Boolean).map(describe => describe()))].join('') + args.join('');
  }
  function chainArcs(ring, keep) {
    const gap = ring.findIndex(c => !keep(c));
    if (gap < 0) return [ring];
    const arcs = []; let arc = [];
    for (let i=1; i<=8; i++) {
      const c = ring[(gap+i)&7];
      if (keep(c)) arc.push(c);
      else if (arc.length) { arcs.push(arc); arc = []; }
    }
    return arcs;
  }
  // At a cut end, a prefix longer than every short run pins the whole long
  // run. Its immediate successor cannot also be a mine. Apply that same cap
  // to the requested group and/or its complement, without picking a layout.
  function endRunProjection(arcs, lengths, total, flags, unknown, f, show) {
    const cells=f.cells, rest=unknown.filter(c=>!cells.includes(c)), need=total-flags.length;
    const long=lengths.at(-1), prefix=1+Math.max(0,...lengths.filter(n=>n<long));
    if (prefix>=long || !cells.every(c=>unknown.includes(c))) return '';
    function witness(group) {
      const filled=c=>group.includes(c)||flags.includes(c);
      for (const arc of arcs) if (arc.length<8 && arc.length>long) {
        for (const end of [arc,arc.slice().reverse()]) {
          const sites=[...end.slice(0,prefix),end[long]];
          if (sites.every(filled) && sites.some(c=>group.includes(c))) return {arc,sites,group};
        }
      }
    }
    const upper=Math.min(need,cells.length)>f.hi && witness(cells);
    const other=Math.max(0,need-rest.length)<f.lo && witness(rest);
    const cap=cells.length-Number(!!upper), restCap=rest.length-Number(!!other);
    const lower=Math.max(0,need-restCap), higher=Math.min(need,cap);
    if ((!upper && !other) || lower>higher || lower<f.lo || higher>f.hi) return '';
    const ws=[upper,other].filter(Boolean), ls=g=>g.map(show).join('、');
    const used=[...new Set(ws.map(w=>w.arc))].map(a=>a.map(show).join('–')).join(' 和 ');
    const lines=['可用弧 '+used+' 的端点外是空位。从端点起，'+
      (prefix===1?'第一格有雷':'前 '+prefix+' 格同雷')+'就只能属于长 '+long+
      ' 段，必须占满前 '+long+' 格，第 '+(long+1)+' 格必空。'];
    if (upper && other && upper.arc===other.arc && sameWallSet(upper.sites,cells) && sameWallSet(other.sites,rest)) {
      lines.push('从两端各取前 '+prefix+' 格和第 '+(long+1)+' 格，得到〔'+ls(upper.sites)+'〕与〔'+ls(other.sites)+
        '〕，每组至多 '+cap+' 雷。');
    } else for (const {sites,group} of ws) lines.push('从'+show(sites[0])+'端看，'+ls(sites.slice(0,-1))+
      '与第 '+(long+1)+' 格'+show(sites.at(-1))+'不能全雷，故'+(sameWallSet(sites,group)?'这组':ls(group))+
      '至多有 '+(group.length-1)+' 雷。');
    if (!f.lo && cap<=f.hi) return lines.join('').slice(0,-1);
    const budget=flags.length?'全环 '+total+' 雷扣去已知雷'+ls(flags)+'，两组还需 '+need+' 雷':'两组合计必须有 '+need+' 雷';
    if (cap+restCap===need) return lines.join('')+budget+'，正好等于两组上限 '+cap+' + '+restCap+
      '，两组都要取满，所以'+ls(cells)+'恰有 '+cap+' 雷';
    return lines.join('')+budget+'，另一组最多占 '+restCap+' 雷，所以'+ls(cells)+'至少有 '+need+' − '+restCap+' = '+lower+
      ' 雷'+(f.hi<cells.length && !upper?'，也不能超过未定格总雷数 '+need:'');
  }
  // Just this ring and the visible state. Geometry witnesses are chosen before
  // naming sites, so a failed explanation never creates a stray figure badge.
  function localWallReasons(proof, state, clue, facts, name, fallback) {
    const ring = E.wallRing(proof.N,proof.N,clue.cell);
    const open = c => c >= 0 && state[c] !== SAFE, flag = c => c >= 0 && state[c] === MINE;
    const unknown = ring.filter(c => state[c] === UNK), flags = ring.filter(flag);
    const arcs = chainArcs(ring,open), ns = [...String(clue.value)].map(Number).sort((a,b) => a-b);
    const total = E.wallCount(clue.value), need = total-flags.length, longest = ns.at(-1);
    const show = c => (flag(c) ? proof.rows[Math.floor(c/proof.N)][c%proof.N] === 'F' ? '旗' : '已知雷' : '')+name(c);
    const ls = cs => cs.map(show).join('、');
    const path = cs => cs.map(show).join('–'), near = (c,d) => ring[(ring.indexOf(c)+8+d)&7];
    const said = new Set(), once = (key, fn) => {
      if (said.has(key)) return '';
      said.add(key); return fn();
    };
    const arcIntro = () => once('arcs', () => (ring.includes(-1) ? '空位和盘边' : '已知空位')+'把可用位置隔成'+arcs.map(path).join(' 和 ')+'。');
    const blocks = chainArcs(ring,flag);
    // A flag block too long for the short run, one short of the long run.
    const block = ns.length === 2 && ns[0] === 1 && blocks.length === 1 &&
      flags.length === longest-1 && flags.length > 1 ? blocks[0] : null;
    const ends = block ? [near(block[0],-1),near(block.at(-1),1)] : [];
    const outer = unknown.filter(c => !ends.includes(c));
    const anchored = block && ends.every(c => unknown.includes(c)) && ends[0] !== ends[1];
    const anchorIntro = () => once('anchor', () => path(block)+' 已经连成 '+block.length+
      ' 雷，不能作单雷。长 '+longest+' 段必须向'+ls(ends)+'中的一端延一格，另一端必空。');
    function localWallReason(f) {
      const cs = f.cells, rest = unknown.filter(c => !cs.includes(c));
      const out = () => wallFact(f,name);
      const implies = f.kind === 'exclude' && cs.length === 2 && [1,2].includes(f.mask);
      const [x,y] = f.mask === 2 ? [cs[1],cs[0]] : cs;
      const lower = f.kind === 'count' && f.lo === 1 && f.hi === cs.length;
      if (f.kind === 'count' && Math.max(0,need-rest.length) >= f.lo && Math.min(need,cs.length) <= f.hi) {
        const budget = flags.length ? '扣去'+ls(flags)+'，未定格还需 '+total+'−'+flags.length+'='+need+' 雷' :
          '全环共 '+total+' 雷';
        if (!rest.length) return '未定邻格只剩'+ls(cs)+'，'+(flags.length ? budget : '合计 '+need+' 雷');
        return budget+(f.lo ? '，组外只有'+ls(rest)+'，至多占 '+rest.length+' 雷' : '')+'，所以'+out();
      }
      if (anchored) {
        if (f.kind === 'count' && f.lo === 1 && f.hi === 1 && sameWallSet(cs,outer))
          return anchorIntro()+'扣掉长段，剩下的单雷只能在'+ls(outer)+'中，恰取一格';
        for (let i=0; i<2; i++) {
          const extend = ends[i], opposite = ends[1-i], next = near(extend,i ? 1 : -1);
          if (!outer.includes(next)) continue;
          if (implies && x === next && y === opposite)
            return anchorIntro()+'若'+name(x)+'有雷，再向'+name(extend)+'延就会连成 '+(longest+1)+
              ' 雷；只能向'+name(opposite)+'延，故'+name(y)+'也有雷';
          const spare = outer.filter(c => c !== next);
          if (lower && cs.includes(opposite) && spare.length && spare.every(c => cs.includes(c)))
            return anchorIntro()+'若'+name(opposite)+'为空，长段必须向'+name(extend)+'延，紧接它的'+
              name(next)+'必空；剩下的单雷只能在'+ls(spare)+'。所以'+out();
        }
      }
      if (implies && ns.length === 2 && ns[0] === 1 && longest === 2) for (const d of [-1,1]) {
        const between = near(x,d), fixed = near(x,2*d);
        if (near(x,-d) !== y || !unknown.includes(between) || !flag(fixed) || open(near(fixed,d))) continue;
        const far = near(fixed,d);
        return '若'+name(x)+'有雷，'+name(between)+'必空，否则'+path([x,between,fixed])+
          '会三连。'+show(fixed)+'另一侧'+(far < 0 ? '在盘外' : cellName(proof.N,far)+'已空')+'，已占了唯一的单雷段。'+name(x)+
          '只能在长 2 段里，一侧已空，另一侧的'+name(y)+'必有雷';
      }
      if (f.kind === 'count' && f.lo === 0 && f.hi === cs.length-1) {
        const long = chainArcs(ring,c => flag(c) || cs.includes(c)).find(a => a.length > longest);
        if (long) return '若'+ls(cs)+'都为雷，'+path(long)+'就会连成 '+long.length+' 雷，超过最长的 '+longest+' 格。所以'+out();
      }
      if (lower) {
        const remain = chainArcs(ring,c => open(c) && !cs.includes(c));
        const all = remain.find(a => a.length > longest);
        if (need === rest.length && all) return '若'+ls(cs)+'全空，余下的'+ls(rest)+'必须全雷才够数，'+
          path(all)+'会连成 '+all.length+' 雷，超过最长的 '+longest+' 格。所以'+out();
        const minSpace = total+ns.length-1;
        if (remain.length === 1 && remain[0].length < minSpace && ns.length > 1) {
          const endsOnly = arcs.length === 1 && arcs[0].length < 8 && sameWallSet(cs,[arcs[0][0],arcs[0].at(-1)]);
          return (endsOnly ? '可用的 '+arcs[0].length+' 格弧两端正是'+ls(cs)+'。' : '')+
            '若'+ls(cs)+'全空，只剩一条 '+remain[0].length+' 格弧；'+total+' 颗雷分成 '+ns.length+
            ' 段，段间至少留 '+(ns.length-1)+' 空，至少需 '+minSpace+' 格。所以'+out();
        }
        // A longest run must fit inside a single available arc. Exhibit which
        // members of this group meet every window in each eligible arc.
        const fits = arcs.filter(a => a.length >= longest);
        if (longest > 1 && arcs[0]?.length < 8 && fits.length && remain.every(a => a.length < longest))
          return arcIntro()+'长 '+longest+' 段'+fits.map(a => {
            const hit = a.filter(c => cs.includes(c));
            return '在'+path(a)+'上必经过'+ls(hit)+(hit.length > 1 ? '中的至少一格' : '');
          }).join('；')+'，所以'+out();
        const other = chainArcs(ring,c => rest.includes(c));
        const maxOther = other.reduce((s,a) => s+a.length-Math.floor(a.length/(longest+1)),0);
        if (other.length === 1 && maxOther < rest.length && need-maxOther >= f.lo)
          return '组外的'+path(other[0])+'在环上相连，最长段只有 '+longest+' 格，这里至多放 '+maxOther+
            ' 雷。未定格共需 '+need+' 雷，所以'+out();
      }
      // As many open arcs as runs, with no arc long enough to hold two
      // runs plus their separating empty. Each arc then contains exactly one.
      if (f.kind === 'count' && !f.lo && ns.length >= 2 && arcs.length === ns.length &&
          arcs.every(a => a.length < ns[0]+1+ns[1])) {
        const used = arcs.map(a => a.filter(c => cs.includes(c))).filter(a => a.length);
        if (used.length <= f.hi && arcs.every(a => a.every((c,i) => !cs.includes(c) ||
            !a.slice(i+1,i+longest).some(t => cs.includes(t)))))
          return arcIntro()+'同一弧放两段至少要 '+(ns[0]+1+ns[1])+' 格（含段间一空），故每弧各占一段。'+
            used.map(a => a.length === 1 ? name(a[0])+'至多一雷' : ls(a)+'不在同一个连续 '+longest+' 格内，至多取一格').join('；')+
            '，所以'+out();
      }
      if (f.kind === 'count') {
        const gap = 8-total-(ns.length-1);
        if (lower && total > 0 && cs.length > gap && chainArcs(ring,c => cs.includes(c)).length === 1)
          return '段间各要留空，最长空隙只有 '+gap+' 格；'+ls(cs)+'在环上相连，不能全空。所以'+out();
        // Independent necessary start conditions, not a table of complete
        // layouts. Adding the per-run extrema only weakens the bound.
        const pieces = [...new Set(ns)].filter(n => n > 0).map(n => {
          const hits = [];
          for (let i=0; i<8; i++) {
            const span = Array.from({length:n},(_,j) => ring[(i+j)&7]);
            if (span.every(open) && (n === 8 || !flag(ring[(i+7)&7]) && !flag(ring[(i+n)&7])))
              hits.push({ i, count:span.filter(c => cs.includes(c)).length });
          }
          return { n, hits, copies:ns.filter(v => v === n).length };
        });
        if (pieces.length && pieces.every(p => p.hits.length)) {
          const bound = fn => pieces.reduce((v,p) => v+p.copies*fn(...p.hits.map(h => h.count)),0);
          if (bound(Math.min) >= f.lo && bound(Math.max) <= f.hi && pieces.every(p => p.hits.length <= 4)) {
            return '各段不能跨空位，两端外也不能紧贴旗。'+pieces.map(p => {
              const hits = p.hits.map(h => h.count);
              return '长 '+p.n+' 段顺时针可从'+p.hits.map(h => compass[h.i]).join('、')+'起，在'+ls(cs)+
                '中每段占 '+(Math.min(...hits) === Math.max(...hits) ? hits[0] : Math.min(...hits)+' 至 '+Math.max(...hits))+' 格';
            }).join('；')+'。按各段相加，'+out();
          }
        }
      }
      // For a forbidden pattern (or unequal pair), try to point at the
      // actual impossible stretch, without listing satisfying assignments.
      if (f.kind === 'exclude' || f.kind === 'same') {
        const tries = (f.kind === 'same' ? [1,2] : [f.mask]).map(mask => {
          const mines = cs.filter((_,i) => mask & (1 << i)), empties = cs.filter(c => !mines.includes(c));
          const yes = c => flag(c) || mines.includes(c), can = c => open(c) && !empties.includes(c);
          const runs = chainArcs(ring,yes), room = chainArcs(ring,can);
          const long = runs.find(a => a.length > longest);
          if (long) return () => path(long)+'会连成 '+long.length+' 雷，超过最长的 '+longest+' 格';
          if (room.every(a => a.length < longest)) return () => '剩下的连续位置都不足 '+longest+' 格，放不下长段';
          const closed = runs.filter(a => !can(near(a[0],-1)) && !can(near(a.at(-1),1)));
          const excess = closed.find(a => closed.filter(b => b.length === a.length).length > ns.filter(n => n === a.length).length);
          if (excess) return () => '两侧都没有空余位置可延长，'+closed.filter(a => a.length === excess.length).map(path).join(' 和 ')+
            '已各自成段，超过线索允许的长 '+excess.length+' 段数';
        });
        if (tries.every(Boolean)) {
          const masks = f.kind === 'same' ? [1,2] : [f.mask];
          return tries.map((why,i) => '若'+cs.map((c,j) => name(c)+(masks[i] & (1 << j) ? '有雷' : '为空')).join('、')+'，'+why()).join('；')+
            '。所以'+out();
        }
      }
      return fallback?.() || (f.kind==='count' && (singleMineCapacity(f) ||
        endRunProjection(arcs,ns,total,flags,unknown,f,show))) || out();
    }
    // Cover each side of the projection by disjoint adjacent pairs and
    // leftover singletons. No pair needs to be isolated from other pairs.
    function singleMineCapacity(f) {
      if (!ns.every(n=>n===1) || !f.cells.every(c=>unknown.includes(c))) return '';
      const chunks=cs=>chainArcs(ring,c=>cs.includes(c)).flatMap(a=>{
        const out=[]; for (let i=0;i<a.length;i+=2) out.push(a.slice(i,i+2)); return out;
      });
      const rest=unknown.filter(c=>!f.cells.includes(c)), left=chunks(f.cells), right=chunks(rest);
      const lo=Math.max(0,need-right.length), hi=Math.min(need,left.length);
      if (lo>hi || lo<f.lo || hi>f.hi || !left.concat(right).some(a=>a.length===2)) return '';
      const budget=flags.length?'扣去'+ls(flags)+'后，未定格还需 '+need+' 雷':'未定格共需 '+need+' 雷';
      if (left.length===1 && right.length===1 && left[0].length===2 && right[0].length===2 && need===2)
        return '未定格分为 '+path(left[0])+' 和 '+path(right[0])+' 两对；每对都沿环相邻，单雷不能相连，故每对至多一雷。'+
          budget+'，两对只好各占一雷';
      const limit=g=>g.map(a=>'〔'+path(a)+'〕').join('、')+'合计至多 '+g.length+' 雷';
      const lines=['沿环把相邻候选格两两配对，每对至多放一颗单雷，余下单格也至多一雷。'];
      if (hi<f.cells.length) lines.push(limit(left)+'。');
      if (lo>0) lines.push(limit(right)+'；'+budget+'，扣掉这部分，'+ls(f.cells)+'至少有 '+need+' − '+right.length+' = '+lo+' 雷。');
      return lines.join('')+'所以'+wallFact(f,name);
    }
    const exactOuter = f => anchored && f.kind === 'count' && f.lo === 1 && f.hi === 1 && sameWallSet(f.cells,outer);
    return facts.slice().sort((a,b) => Number(exactOuter(b))-Number(exactOuter(a))).map(localWallReason);
  }
  function quotaLanguage(proof,state,fact,name) {
    const site=c=>c<0?'界外':state[c]===MINE ? (proof.rows[Math.floor(c/proof.N)][c%proof.N]==='F'?'旗':'已知雷')+name(c) : name(c);
    const list=a=>a.map(site).join('、'), path=a=>a.map(site).join('–'), group=list(fact.cells);
    const outline=arcs=>arcs.map(a=>path(a)+(a.length===8?'（首尾相接）':'')).join('；');
    const reading=b=>{
      const {lower,bound}=b, side=lower?'共有区外':'共有区内', cmp=lower?'至少':'至多';
      const result='共有区'+cmp+'有 '+bound+' 雷。';
      if(b.kind==='short-arcs'){
        return '每段至少长 '+b.n+' 格。盘边或空格截出的 '+outline(b.short)+' 都短于 '+b.n+' 格，里面不能放雷。'+
          side+'原有 '+b.available.length+' 个可用位置，扣掉 '+list(b.lost)+'，至多可放 '+b.cap+' 雷。'+
          (lower?'所以共有区至少有 '+b.total+' − '+b.cap+' = '+bound+' 雷。':result);
      }
      if(b.kind==='pair-budget'){
        const {pairs,singles,allowance,fixed,ns}=b;
        const two=pairs.map(p=>'〔'+list(p)+'〕').join('、');
        const why=ns.filter(n=>n>=2).map(n=>'长 '+n+' 的段最多包住 '+Math.floor(n/2)+' 对').join('；');
        return '沿环取不重叠的相邻对 '+two+'。每对先算一个位置；要再放一雷，这一对就都在同一雷段里。'+
          (why?why+'；':'')+'单雷段不能包住整对，所以最多有 '+allowance+' 对可以双占。'+
          (singles.length?'另外的 '+list(singles)+' 最多放 '+singles.length+' 雷。':'')+
          (fixed.length?'这些位置还包括必须有雷但不在所数一侧的 '+list(fixed)+'，须扣回。':'')+
          side+'至多放 '+pairs.length+' + '+allowance+(singles.length?' + '+singles.length:'')+
          (fixed.length?' − '+fixed.length:'')+' = '+b.cap+' 雷。'+
          (lower?'所以共有区至少有 '+b.total+' − '+b.cap+' = '+bound+' 雷。':'');
      }
      if(b.kind==='mine-footprint'){
        const part=lower?'共有区内':'共有区外',inPart=c=>fact.cells.includes(c)===lower;
        const hits=p=>[...new Set([...b.fixed,...p.filter(inPart)])];
        const pieces=b.paths.map(p=>path(p)+'（'+part+'占 '+list(hits(p))+'）');
        return site(b.mine)+' 所在的雷段至少长 '+b.n+' 格，必含一段经过它的连续 '+b.n+' 格。'+
          (b.fixed.some(c=>c!==b.mine)?part+'还须计入其他必须有雷的格 '+list(b.fixed.filter(c=>c!==b.mine))+'，同格只算一次。':'')+
          (pieces.length===1?'这小段只能是 ':'沿环的小段可以是 ')+pieces.join(' 或 ')+'。'+part+'至少需要 '+b.required+' 雷。'+
          (lower?result:'因此共有区至多有 '+b.total+' − '+b.required+' = '+bound+' 雷。');
      }
      if(b.kind==='last-run-tip'){
        return '已有 '+list(b.flags)+' 这 '+b.flags.length+' 雷，只余一雷。现有雷还没有连成 '+b.longest+
          ' 格，最后一雷必须补出这个长段。沿环找已有雷旁只差一格的长 '+b.longest+' 段：'+
          b.spans.map(path).join(' 或 ')+'；可补的位置只有 '+list(b.tips)+'，全在'+(lower?'共有区内':'共有区外')+'。'+
          (b.fixed.length?'这里原已有 '+b.fixed.length+' 雷。':'')+result;
      }
      if(b.kind==='isolated-capacity'){
        const {anchors,span,singleFlags,free,places,used,cap}=b;
        return '相邻的雷 '+anchors.map(path).join('、')+' 只能在唯一的长 '+span.length+' 段里。'+
          '沿环避开空位、两端不紧贴雷，能盖住这些雷的长段只有 '+path(span)+'。其余都是单雷。'+
          (singleFlags.length?list(singleFlags)+' 已占去 '+singleFlags.length+' 个单雷名额。':'')+
          (free?'还需 '+free+' 颗单雷，不能紧邻长段或已有雷。'+side+(places.length?'可供它们用的只有 '+list(places):'没有这样的位置')+'。':'单雷名额已用完。')+
          side+(used.length?'已占 '+list(used)+' 共 '+used.length+' 格':'尚未占格')+'，至多放 '+
          used.length+' + '+Math.min(free,places.length)+' = '+cap+' 雷。'+
          (lower?'所以共有区至少有 '+b.total+' − '+cap+' = '+bound+' 雷。':'');
      }
      if (b.kind==='closed-flanks'||b.kind==='closed-quota') {
        const assumed=b.kind==='closed-quota';
        const start=assumed?'若'+list(b.side)+'全为雷，':'';
        const blocks=b.runs.map(path).join('、');
        const stop=(assumed?'则':'')+blocks+' 已占满长 '+b.longest+' 的雷段，紧邻的 '+list(b.ends)+' 必须留空。';
        const why=assumed?'全环原有 '+b.room+' 个可放雷的位置，去掉这 '+b.ends.length+' 格就放不够 '+b.total+' 雷，所以这边不能全雷。':'';
        return start+stop+why+(lower?'共有区外至多放 '+b.cap+' 雷，共有区至少分得 '+b.total+' − '+b.cap+' = '+bound+' 雷。':result);
      }
      if (b.kind==='fixed') return (!b.flags.length?'全环总共只有 '+b.total+' 雷，':lower?list(b.flags)+' 必须有雷；':'全环 '+b.total+' 雷先扣去已知雷 '+list(b.flags)+'，')+result;
      if (b.kind==='capacity') {
        const sites=b.arcs.flat(), long=b.arcs.find(a=>a.length>b.longest);
        if (lower && bound===1 && b.total===sites.length && long) return '若共有区 '+group+' 全空，余下只有 '+list(sites)+'，必须全为雷。'+
          path(long)+' 沿环相连，会形成长 '+long.length+' 的雷段，超过最长的 '+b.longest+' 格。所以共有区至少有一雷。';
        if (!lower && b.longest===1 && b.arcs.length && b.arcs.every(a=>a.length===2))
          return b.arcs.length===1 ? list(sites)+' 在环上相邻，不能同时是单雷，所以共有区至多有 1 雷。' :
            '沿环把共有格分成 '+b.arcs.map(a=>'〔'+list(a)+'〕').join('、')+'。每对的两格相邻，至多放 1 颗单雷，所以共有区至多有 '+bound+' 雷。';
        if (!lower && b.arcs.length===1 && sites.length===b.longest+1)
          return path(sites)+' 在环上连续。最长雷段只有 '+b.longest+' 格，这 '+sites.length+' 格不能全雷，所以'+result;
        return side+(sites.length?'可用的位置沿环为 '+outline(b.arcs):'没有可用位置')+'。'+
          (long?'每连续 '+(b.longest+1)+' 格至少留一空，从弧端分组，':'')+'这里合计至多放 '+b.cap+' 雷。'+
          (lower?'所以共有区至少分得 '+b.total+' − '+b.cap+' = '+bound+' 雷。':'这就是共有区的上界。');
      }
      if (b.kind==='stretches') {
        const why=lower?'环上共 '+(8-b.total)+' 个空位'+(b.runs>1?'，另 '+(b.runs-1)+' 处段间空隙各要留一空':'')+
          '，所以连续空位最多 '+b.stretch+' 格':'雷段最长只有 '+b.stretch+' 格';
        return why+'。'+b.blocks.map(path).join('；')+(b.blocks.length>1?' 这些互不重叠的连续位置各':' 这段连续位置')+
          '必须有一'+(lower?'雷':'空')+'，其中不属共有区的位置'+(lower?'都不能有雷':'都必须有雷')+'，所以'+result;
      }
      if (b.kind==='period') return '环上的空位刚好够在每两段之间各隔一格。每段一样长，沿环每走 '+b.period+
        ' 格就回到相同的雷或空。'+b.pairs.map(([c,m])=>c===m?site(c)+'按前提为'+valText(lower?1:0):
          site(c)+'与'+site(m)+'同为'+valText(lower?1:0)).join('；')+'。所以'+result;
      if (b.kind==='apart') {
        const fixed=b.apart.filter(c=>fact.cells.includes(c)===lower);
        return list(b.apart)+' 中任意两格都不能由同一雷段覆盖（最长 '+b.longest+' 格）。每段最多占其中一格，至少 '+
          b.empty+' 格要空着。'+(fixed.length?list(fixed)+' 必须有雷，':'')+'这些空位只能落在'+side+
          '的 '+b.arcs.flat().length+' 个可用位置中。这里最多放 '+b.cap+' 雷，所以'+result;
      }
      if (b.kind==='packed') {
        const used=b.parts.filter(p=>p.k), cmpHits=p=>p.hits.reduce((s,n)=>s+n,0);
        return '每段长 '+b.n+'，段间至少隔一空。'+b.parts.map(p=>path(p.arc)+' 最多容 '+p.k+' 段').join('；')+
          '。正好要这么多段，每条弧都得放足。'+used.map(p=>{
            if(!p.slack) return '在 '+path(p.arc)+' 上从弧端起，每 '+b.n+' 雷后隔一空（末段除外），共有区占 '+cmpHits(p)+' 格';
            return '在 '+path(p.arc)+' 上还可挪 '+p.slack+' 格，'+p.hits.map((hit,j)=>{
              const start=j*(b.n+1);
              return '第 '+(j+1)+' 段只能从 '+list(p.arc.slice(start,start+p.slack+1))+' 之一起步，'+cmp+'碰到共有区 '+hit+' 格';
            }).join('，');
          }).join('；')+'。所以'+result;
      }
      if (b.kind==='spill') return side+(b.arcs.length?'的可用弧是 '+outline(b.arcs):'没有可用位置')+'。'+
        (b.spills.some(p=>p.copies>1)?'两段之间至少留一空，':'')+
        b.spills.map(p=>'长 '+p.n+' 的 '+p.copies+' 段中，最多 '+p.fit+' 段能完整放在这里，至少 '+p.spill+' 段要伸到'+
          (lower?'共有区内':'共有区外')).join('；')+'。伸过去的每段至少占一格，所以'+result;
      // A zero contribution cannot weaken a lower bound. Keep zero upper
      // bounds: saying that a particular run cannot touch the group matters.
      const pieces=lower?b.pieces.filter(p=>p.each>0):b.pieces;
      return '可用位置沿环为 '+outline(b.room)+'。'+(b.single&&b.flags.length?'唯一的雷段须盖住 '+list(b.flags)+'。':
        b.flags.length?'雷段两端外不能紧贴必须有雷的格。':'')+
        pieces.map(p=>{
          if(p.onlySpan && p.copies===1){
            const hit=p.onlySpan.filter(c=>fact.cells.includes(c));
            return '长 '+p.n+' 段只能占 '+path(p.onlySpan)+(hit.length?'，其中 '+list(hit)+' 在共有区':'，完全在共有区外');
          }
          return '沿弧看连续 '+p.n+' 格，在共有区 '+group+' 中'+(p.copies>1?'每段':'')+cmp+'占 '+p.each+' 格'+
            (p.copies>1?'（共 '+p.copies+' 段）':'');
        }).join('；')+'。因此'+result;
    };
    return {list,path,group,outline,reading};
  }
  function runQuotaText(proof,state,w,op,i,first,clue,name) {
    const {path,group,outline,reading}=quotaLanguage(proof,state,w.fact,name);
    const local=proof.clues.find(c=>c.cell===op.clues[0]), intro=clue+wallClueWords(local)+'，共 '+E.wallCount(local.value)+' 雷。';
    if (!i) return intro+(w.subset?'只取两环共有格中的 '+group+' 为计数区，下文的共有区仅指这组格。':'两环共有的未定格是 '+group+'。')+
      (w.source.kind==='capacity' && w.below && !w.source.arcs.length?
        '区外没有位置可放雷，所以这 '+w.source.total+' 雷全在共有区内。':reading(w.source));
    const ref='结论 '+first+' 要求这里'+(w.below?'至少有 '+w.fact.lo:'至多有 '+w.fact.hi)+' 雷，两者不相容，所以'+
      name(op.fact.cells[0])+'必为'+valText(op.fact.lo)+'。';
    if(w.focus){
      const region=w.subset?'仍只数上卡的 '+group+'。':'';
      if(w.remainder){
        const {flags,outside,rest}=w.remainder,{runs,ends,longest,total}=w.focus,ls=a=>a.map(name).join('、');
        return intro+'结论 '+first+' 要求 '+group+' 全为雷。'+runs.map(path).join('、')+' 已占满长 '+longest+
          ' 的雷段，紧邻的 '+ls(ends)+' 必须留空。扣去这组的 '+w.fact.lo+' 雷'+(flags.length?'和已知雷 '+ls(flags):'')+
          '，区外还要放 '+total+' − '+w.fact.lo+(flags.length?' − '+flags.length:'')+' = '+rest.length+' 雷。'+
          '区外 '+outside.length+' 个未定格去掉这 '+ends.length+' 格，只剩 '+ls(rest)+'，必须全部填满，其中'+name(op.fact.cells[0])+'必为雷。';
      }
      if(w.subset && w.fact.lo===w.fact.cells.length && op.fact.lo===SAFE && w.focus.kind==='stretches'){
        const c=op.fact.cells[0], block=w.focus.blocks.find(p=>p.includes(c)&&p.every(x=>x===c||w.fact.cells.includes(x)||state[x]===MINE));
        if(block)return intro+'结论 '+first+' 要求 '+group+' 全为雷。若'+name(c)+'也有雷，'+path(block)+
          ' 就沿环连成 '+block.length+' 雷，超过最长的 '+w.focus.stretch+' 格。因此'+name(c)+'必为空。';
      }
      if(w.focus.kind==='mine-footprint'&&w.focus.mine===op.fact.cells[0]&&op.fact.lo===SAFE&&w.below){
        const f=w.focus,where=name(f.mine),outside=f.total-w.fact.lo;
        const budget='结论 '+first+' 要求共有区至少有 '+w.fact.lo+' 雷，区外至多有 '+f.total+' − '+w.fact.lo+' = '+outside+' 雷。';
        if(f.n===2 && f.fixed.length===1 && f.fixed[0]===f.mine && f.paths.every(p=>p.every(c=>!w.fact.cells.includes(c)))){
          const mates=[...new Set(f.paths.flat().filter(c=>c!==f.mine))].map(name).join('、');
          return intro+region+budget+'若'+where+'有雷，至少还要一颗沿环相邻的雷才能成段。能和它相接的只有 '+mates+
            '，也在区外，至少要占 2 雷，超过余量。因此'+where+'必为空。';
        }
        return intro+region+budget+'若'+where+'有雷，'+reading(f)+'超出区外余量，所以'+where+'必为空。';
      }
      return intro+region+'若'+name(op.fact.cells[0])+'为'+valText(1-op.fact.lo)+'，'+reading(w.focus)+ref;
    }
    const cell=op.fact.cells[0], mine=op.fact.lo===SAFE, orient=a=>a.at(-1)===cell?a.slice().reverse():a;
    const windows=w.windows.map(orient), arcs=w.arcs.map(orient);
    const hit=w.below ? (!w.limit?'完全碰不到共有区 '+group:'在共有区 '+group+' 中至多占 '+w.limit+' 格') :
      '在共有区 '+group+' 中至少占 '+w.limit+' 格';
    const end=mine && w.length>1 && arcs.some(a=>a.length<8 && a[0]===cell);
    return clue+'只有一段长 '+w.length+' 的雷。可用位置沿环'+(arcs.length===1?'排成 ':'分成 ')+outline(arcs)+'。'+
      (mine?'要覆盖':'要避开')+name(cell)+'，'+(end?'它在弧端，雷段只能向内延 '+(w.length-1)+' 格，':
        w.arcs.some(a=>a.some(c=>state[c]===MINE))?'雷段还须盖住环上的已知雷，':'')+
      (windows.length===1?'只可能占 '+path(windows[0])+'，':windows.length<=3?'符合这个条件的连续段是 '+windows.map(path).join(' 或 ')+'，':
        '满足条件的起点是 '+w.windows.map(a=>name(a[0])).join('、')+'；各自沿原环顺时针取 '+w.length+' 格，')+hit+'。'+ref;
  }
  function wallOverlapFillCards(proof,state,rule,first,opts,label=labeler([])) {
    const w=Core.inspectWallOverlapFill(proof,state,rule), upper=w.limit==='upper', shared=w.fact.cells;
    // Match the ordinary two-ring diagram's letters without exposing other
    // deductions from the joint layouts. Only these two cards publish facts.
    for(const {cell} of Core.wallConclusions(state,w.joint.layouts))label.of(cell);
    for(const c of shared)label.of(c);
    const marks=new Set(), name=c=>{marks.add(c);return opts?label.of(c):cellName(proof.N,c);};
    const names=cs=>cs.map(name).join('、'), after=state.slice();
    for(const g of w.conclusions)after[g.cell]=g.val;
    const card=(i,title,text)=>{
      if(!opts)return {outcome:title,text};
      const id=i?rule.receiver:rule.source;
      const colors=new Map(shared.map(c=>[c,'shared']));if(i)for(const c of w.outside)colors.set(c,'blue');
      const fig=renderFigure(proof,i?after:state,{...opts,newCells:new Set(i?w.outside:[]),
        letters:new Map([...marks].map(c=>[c,label.of(c)])),insetClueBadges:true,
        useCells:new Set([id]),clueBadges:new Map([[id,caseBadge(i)]]),regionColors:colors});
      marks.clear();return conclusionCard(fig,first+i,title,text);
    };
    const labelClue=(c,i)=>'线索'+(opts?caseBadge(i):' '+cellName(proof.N,c.cell));
    const {group,reading}=quotaLanguage(proof,state,w.fact,name);
    const limit=upper?'至多':'至少', title='共有区'+limit+'有 '+w.bound+' 颗雷';
    const one=card(0,title,labelClue(w.src.clue,0)+wallClueWords(w.src.clue)+'。'+(opts?'条纹标出两环共有的未定格：':'两环共有的未定格是 ')+group+'。'+reading(w.source));
    const r=names(w.outside), targetTitle=assignmentTitle(w.conclusions,names);
    const debit=w.flags.length?'扣去已知雷 '+names(w.flags)+'，还需 '+w.total+' − '+w.flags.length+' = '+w.need+' 雷。':'';
    const reason=upper?'据结论 '+first+'，共有区至多有 '+w.bound+' 雷，其余未定邻格至少要放 '+w.need+' − '+w.bound+' = '+w.outside.length+
      ' 雷。只剩 '+r+' 这 '+w.outside.length+' 格，必须全部填满。':
      '据结论 '+first+'，共有区至少有 '+w.bound+' 雷，已用完这 '+w.need+' 颗的余量。其余未定邻格 '+r+' 只能为空。';
    // Retain the shared letters on the receiving card even when the prose
    // refers to the group by name.
    shared.forEach(name);
    return [one,card(1,targetTitle,labelClue(w.dst.clue,1)+'的各段合计 '+w.total+' 雷。'+debit+reason)];
  }
  function wallRunTransferCards(proof,state,rule,first,opts,label=labeler([])) {
    const w=Core.inspectWallRunTransfer(proof,state,rule), {cells,lo,hi}=w.fact, extended=!!w.goal;
    for(const {cell} of Core.wallConclusions(state,w.joint.layouts))label.of(cell);
    for(const c of cells)label.of(c);
    const marked=new Set(),name=c=>{marked.add(c);return opts?label.of(c):cellName(proof.N,c);};
    const site=c=>(state[c]===MINE?(proof.rows[c/proof.N|0][c%proof.N]==='F'?'旗':'已知雷'):'')+name(c);
    const list=cs=>cs.map(name).join('、'), path=a=>(a[0]>a.at(-1)?a.slice().reverse():a).map(site).join('–');
    const early=lo===cells.length||hi===0?cells:[], end=w.conclusions.map(v=>v.cell),mid=state.slice();
    early.forEach(c=>mid[c]=hi===0?SAFE:MINE);
    const after=mid.slice();
    for(const g of w.conclusions)after[g.cell]=g.val;
    const card=(i,title,text)=>{
      if(!opts)return {outcome:title,text};
      const colors=new Map(cells.map(c=>[c,'shared']));
      if(i&&extended)for(const c of w.eligible.flat())if(!colors.has(c))colors.set(c,'mint');
      if(i)for(const c of end)colors.set(c,'blue');
      const id=i?rule.receiver:rule.source;
      const fig=renderFigure(proof,i?after:mid,{...opts,newCells:new Set(i?end.filter(c=>!early.includes(c)):early),
        letters:new Map([...marked].map(c=>[c,label.of(c)])),regionColors:colors,insetClueBadges:true,
        useCells:new Set([id]),clueBadges:new Map([[id,caseBadge(i)]])});
      marked.clear();return conclusionCard(fig,first+i,title,text);
    };
    const clue=(c,i)=>'线索'+(opts?caseBadge(i):' '+cellName(proof.N,c.cell));
    const group=list(cells), quantity=(l,h,k)=>l===h?'恰有 '+l:l===0?'至多有 '+h:h===k?'至少有 '+l:'有 '+l+' 至 '+h;
    const claim=early.length?group+(cells.length===1?' 必为':' 全为')+(hi===0?'空':'雷'):group+' 中'+quantity(lo,hi,cells.length)+' 颗雷';
    const src=w.src.clue, reasonText=reason=>{
      if(reason.kind==='must-hit'){
        const arcs=reason.left,remaining=arcs.length?'只剩 '+arcs.map(path).join('、'):'没有可用位置';
        return '若 '+group+(cells.length===1?' 为空，':' 全空，')+remaining+
          (arcs.length?'，最长只有 '+Math.max(...arcs.map(a=>a.length))+' 格':'')+'，放不下所需的长 '+reason.n+' 段。所以'+
          (extended?'这些格至少有一雷':claim)+'。';
      }
      if(reason.kind==='forced-sites'){
        const {lower,max,blocks,total,runs}=reason, safePath=a=>a.map(c=>c<0?'界外':site(c)).join('–');
        const why=lower?'环上只有 '+(8-total)+' 个空位'+(runs>1?'，要分隔 '+runs+' 个雷段':'')+'，连续空格最多 '+max+' 个':
          '连续雷格最多 '+max+' 个';
        return why+'。'+blocks.map(({cell,arc})=>'若 '+name(cell)+' 为'+(lower?'空':'雷')+'，'+safePath(arc)+' 就全'+(lower?'空':'雷')).join('；')+
          '，均会超长。所以 '+list(blocks.map(b=>b.cell))+' 必为'+(lower?'雷':'空')+'。';
      }
      return quotaLanguage(proof,state,w.fact,name).reading(reason);
    };
    const reasons=extended?[w.source.lower,w.source.upper].filter(Boolean):[w.source];
    const firstWhy=(reasons.length===1&&reasons[0].kind==='must-hit'?'':(opts?'条纹标出本步用到的共有格 ':'本步用到的共有格是 ')+group+'。')+
      reasons.map(reasonText).join('');
    const one=card(0,claim,clue(src,0)+wallClueWords(src)+'。'+firstWhy);
    if(extended){
      const dst=w.dst.clue,k=w.length, endTitle=assignmentTitle(w.conclusions,list);
      const sealed=w.completed.map(a=>path(a)+' 两端已空，扣去这个长 '+a.length+' 段。').join('');
      const other=w.others.filter(p=>lo>0||p.min>0).map(p=>{
        const lower=lo>0,upper=hi<cells.length, cap=Math.min(p.length,cells.length);
        const inspect=lower&&p.max<cap || upper&&p.min>0;
        return (p.copies===1?'另一个':'另有 '+p.copies+' 个')+'长 '+p.length+' 段'+(inspect?'，沿环可取 '+p.windows.map(path).join(' 或 '):'')+
          (p.copies===1?'，':'，每段')+'在这组中'+(p.min===p.max||lower&&upper?quantity(p.min,p.max,cap):lower?'至多有 '+p.max:'至少有 '+p.min)+' 雷。';
      }).join('');
      const occupancy=(l,h)=>l===h?'恰占 '+l:!l?'至多占 '+h:h>=Math.min(cells.length,k)?'至少占 '+l:'占 '+l+' 至 '+h;
      const credits=(other?'因此':'所以')+'长 '+k+' 段在这组中'+occupancy(w.min,w.max)+' 格。';
      const ref='据结论 '+first+'，'+list(cells)+' 中'+quantity(lo,hi,cells.length)+' 雷。';
      const flags=w.flags.length?(w.others.length?'段端外不能紧贴已知雷 ':'这段须盖住已知雷 ')+w.flags.map(site).join('、')+'。':'';
      const hits=a=>a.filter(c=>cells.includes(c)).length, rejects=w.windows.filter(a=>!w.eligible.includes(a));
      const excluded=rejects.length<=3?'排除 '+rejects.map(a=>path(a)+'（占 '+hits(a)+' 格）').join('、')+'。':'';
      const kept=w.eligible.length<=3?w.eligible.map(path).join(' 或 '):'顺时针从 '+list(w.eligible.map(a=>a[0]))+' 之一起的连续 '+k+' 格';
      const result=name(w.goal.cell)+(w.goal.value===MINE?(w.eligible.length>1?' 在每个保留窗内':' 在段内')+'，必为雷。':
        w.outsideLast?' 不在任何保留窗内，而剩下的雷都在这一段中，必为空。':
        (w.eligible.length>1?' 在每个保留窗中都紧邻段端':' 紧邻段端')+'，再放雷就会接长，必为空。');
      const tint=opts&&w.eligible.some(a=>a.some(c=>!cells.includes(c)&&c!==w.goal.cell))?'淡绿标出这些窗口经过的其它非条纹格。':'';
      return [one,card(1,endTitle,clue(dst,1)+wallClueWords(dst)+'。'+sealed+ref+other+credits+flags+excluded+'只保留 '+kept+'。'+tint+result)];
    }
    const fin=assignmentTitle(w.conclusions,list),dst=w.dst.clue,k=w.length;
    const begin=clue(dst,1)+(w.completed.length?wallClueWords(dst)+'。'+w.completed.map(a=>path(a)+' 两端都已空，已是完整的长 '+a.length+' 段').join('；')+
      '。扣去后只剩一段长 '+k+' 的雷。':'只要求一段长 '+k+' 的雷。');
    const flag=w.flags.length?'这段还必须盖住 '+w.flags.map(site).join('、')+'。':'';
    const ref='据结论 '+first+'，这段'+(early.length?'必须盖住 '+list(cells):'在 '+list(cells)+' 中至少要占 '+lo+' 格')+'。';
    let detail;
    const rejected=w.windows.filter(a=>!w.eligible.includes(a));
    const fits=w.arcs.filter(a=>a.length>=k),oneArc=w.eligible.length===1&&fits.find(a=>a.length===k&&w.eligible[0].every(c=>a.includes(c)));
    const others=fits.filter(a=>a!==oneArc);
    if(oneArc && others.length && others.every(a=>a.filter(c=>cells.includes(c)).length<lo)){
      detail=ref+'能容下长 '+k+' 段的弧有 '+fits.map(path).join('、')+'。'+
        (others.every(a=>a.every(c=>!cells.includes(c)))?'只有 '+path(oneArc)+' 碰到这些共有格':'只有 '+path(oneArc)+' 含有足够多的共有格')+
        '，这 '+k+' 格必须全部为雷。';
    }else if(w.eligible.length===1 && w.windows.length<=3){
      const keep=w.eligible[0];
      const missed=rejected.map(a=>{const n=a.filter(c=>cells.includes(c)).length;return path(a)+(n?' 只占其中 '+n+' 格':' 不碰其中任何一格');});
      detail='可放的位置是 '+w.windows.map(path).join(' 或 ')+'。'+ref+missed.join('；')+'，所以只能占 '+path(keep)+'。';
    }else{
      const long=w.arcs.filter(a=>a.length>=k);
      const possible=w.eligible.length<=3?w.eligible.map(path).join(' 或 '):
        '顺时针从 '+list(w.eligible.map(a=>a[0]))+' 之一开始的连续 '+k+' 格';
      detail='能容下这段的连续弧是 '+long.map(a=>path(a)+(a.length===8?'（首尾相接）':'')).join('、')+'。'+ref+
        '沿弧取连续 '+k+' 格，符合条件的只有 '+possible+'。'+(w.eligible.length===1?'整段位置已确定。':
          '这些放法都经过 '+list(end)+'，只标出共同覆盖的未定格。');
    }
    return [one,card(1,fin,begin+flag+detail)];
  }

  function structureLines(w,state,name,idText) {
    const {fact,cells,sides,ids,rings,clues} = w;
    const on = (m,cs) => cs.filter(c=>m&(1<<cells.indexOf(c)));
    const region = cs=>cs.map(name).join('、');
    const out = [];
    function show(prefix, a, b, k) {
      const allowed = sides.map(ms=>ms.filter(m=>a(m)===b));
      let text = prefix;
      if (Number.isInteger(k)) {
        const open = rings.map(r=>r.filter(c=>c>=0 && state[c]!==SAFE && !fact.cells.includes(c)).length);
        const counts = clues.map(c=>E.wallCount(c.value));
        const who = open.findIndex((n,i)=>n+k<counts[i]);
        if (who>=0) {
          out.push(text+idText(ids[who])+'共需 '+counts[who]+' 雷，区外至多 '+open[who]+' 雷，凑不够。');
          return;
        }
        if (k && open.every((n,i)=>n+k===counts[i])) text += '两个环各自的区外可用格都得填满。';
      }
      const impossible = allowed.findIndex(ms=>!ms.length);
      if (impossible>=0) {
        out.push(text+idText(ids[impossible])+'的段长容不下这种雷空组合。');
        return;
      }
      if (k===1) {
        const positions = allowed.map(ms=>[...new Set(ms.map(m=>on(m,fact.cells)[0]))]);
        if (positions[0].every(c=>!positions[1].includes(c))) {
          out.push(text+idText(ids[0])+'要求这颗雷落在 '+positions[0].map(name).join(' 或 ')+'，'+
            idText(ids[1])+'则要求落在 '+positions[1].map(name).join(' 或 ')+'。两边没有共同落点。');
          return;
        }
      }
      // A smaller part of the interface suffices if its two allowed
      // projections are already disjoint. Never compare just a fact's cells
      // when the incompatibility lives in OTHER shared cells.
      const masks = Array.from({length:2**cells.length-1},(_,i)=>i+1);
      masks.sort((a,b)=>on(a,cells).length-on(b,cells).length);
      const contrast = masks.find(mask=>!allowed[0].some(a=>allowed[1].some(b=>!((a^b)&mask))));
      const sites = on(contrast,cells);
      const patterns = allowed.map(ms=>[...new Set(ms.map(m=>on(m,sites).map(name).join('+')||'无雷'))].join(' 或 '));
      out.push(text+'对照 '+region(sites)+'，'+idText(ids[0])+'允许的雷格是 '+patterns[0]+'，'+
        idText(ids[1])+'允许的是 '+patterns[1]+'。两边没有共同排法。');
    }
    const area = region(fact.cells);
    if (fact.kind==='count') {
      for (let k=0;k<=fact.cells.length;k++) if (k<fact.lo || k>fact.hi)
        show('若 '+area+' 恰有 '+k+' 雷，',m=>on(m,fact.cells).length,k,k);
    } else {
      const rejects = fact.kind==='same' ? [1,2] : [fact.mask];
      const project = m=>fact.cells.reduce((r,c,i)=>r|(m&(1<<cells.indexOf(c))?1<<i:0),0);
      for (const mask of rejects) {
        const groups = [1,0].map(v=>fact.cells.filter((_,i)=>!!(mask&(1<<i))===!!v));
        show('若 '+groups.map((cs,i)=>cs.length?region(cs)+(i?' 为空':' 为雷'):'').filter(Boolean).join('、')+'，',project,mask);
      }
    }
    return out;
  }

  function contactLines(proof, w, state, name, useClue, ref) {
    const {anchor,through,escape,blocked,extension,clues}=w;
    const [a,b,c]=clues.map(useClue);
    const pair=[through,blocked].sort((x,y)=>x-y), cap={kind:'count',lo:0,hi:1,cells:pair};
    const ring=E.wallRing(proof.N,proof.N,clues[2].cell), gap=Math.abs(ring.indexOf(through)-ring.indexOf(blocked));
    const onlySingles=[...String(clues[2].value)].every(k=>k==='1') && (gap===1||gap===7);
    const capReason=onlySingles ? '该环只有单雷，'+name(through)+'和 '+name(blocked)+' 相邻，不能同为雷' :
      localWallReasons(proof,state,clues[2],[cap],name,wallFact(cap,name)).join('，');
    return [
      (ref==null?'旗 '+name(anchor)+' 已有雷':'由结论 '+ref+'，'+name(anchor)+' 有雷')+'。'+
        a+'的环没有单雷，'+name(anchor)+' 至少要和 '+name(escape)+'、'+name(through)+' 中的一格连成段。',
      '若走 '+name(through)+' 这一侧，'+name(anchor)+'–'+name(through)+' 在'+b+'的环上也相邻。'+
        '该环没有恰长 2 的段，这两格还必须接上 '+name(blocked)+' 或 '+name(extension)+'。',
      c+'：'+capReason+'。所以经过 '+name(through)+' 时只能往 '+name(extension)+' 延。'+
        '因此 '+name(escape)+'、'+name(extension)+' 至少有一颗雷。',
    ];
  }

  function wallRunWindowLines(w, fact, name, useClue, first) {
    const {clue,ring,lengths,length,room,flags,kept,removed,bound,pinRef,boundRef,pins}=w;
    const path = w => (w[0]>w.at(-1)?w.slice().reverse():w).map(name).join('–');
    const list = cs => cs.map(name).join('、');
    const refs = pins.length ? '由结论 '+(first+pinRef)+'，'+wallFact(pins[0],name)+'。' : '';
    const [cell]=fact.cells, mine=fact.lo===1, target=name(cell), span='长 '+length+' 段';
    const excluded=removed.filter(p=>mine?!p.span.includes(cell):p.span.includes(cell)||p.free.includes(cell)&&p.spare);
    const used=excluded.length?excluded:removed, lines=[];
    const i=ring.indexOf(cell), paired=bound && !mine && length>=2 && lengths.filter(k=>k>=2).length===1 ?
      [ring[(i+7)&7],ring[(i+1)&7]].find(c=>flags.includes(c)) : undefined;
    const hasPair=paired!==undefined;
    if (bound) {
      lines.push(refs+useClue(clue)+'：'+(hasPair ?
        target+' 紧挨已知雷 '+name(paired)+'，如果有雷，就必须和它一起落在'+span+'里。' :
        span+'必须沿环连续，段端不能紧贴已知雷。')+
        '用结论 '+(first+boundRef)+(hasPair&&used.length===1?' 排除唯一经过 '+target+' 的候选位置。':' 筛去不合条件的位置。'));
      for (const p of used) {
        const ends=bound.cells.filter(c=>p.ends.includes(c)), outside=p.outside.filter(c=>!bound.cells.includes(c));
        const parts=ends.length ? [list(ends)+'紧接段端，'+(ends.length===1?'必为空':'全为空')] : [];
        if (p.max<bound.lo) {
          if (outside.length && p.spare===0) parts.push('段外 '+room+' 颗雷已由 '+list(outside)+' 占满');
          else if (p.spare<p.sites.length) parts.push('段外最多还能放 '+p.spare+' 颗雷');
          else if (!ends.length) parts.push('这段和它的段外余量碰不到足够多的结论格');
          lines.push('排除 '+path(p.span)+'：'+(parts.length?parts.join('；')+'。':'')+
            list(bound.cells)+(p.max===0?' 都为空':' 中至多 '+p.max+' 雷')+'，不满足结论 '+(first+boundRef)+'。');
        } else {
          lines.push('排除 '+path(p.span)+'：光段内和已知旗就在 '+list(bound.cells)+' 中占了 '+p.hits+
            ' 雷，超过结论 '+(first+boundRef)+' 的上限。');
        }
      }
    } else {
      lines.push(refs+useClue(clue)+(flags.length?'还要容纳已知雷 '+list(flags)+'，':'，')+
        span+(kept.length===1?'只能放在 ':'只可能放在 ')+kept.map(p=>path(p.span)).join(' 或 ')+'。');
    }
    const placement=bound&&!hasPair?'其余候选位置是 '+kept.map(p=>path(p.span)).join(' 或 ')+'。':'';
    const why=mine ? (kept.length===1?target+'在段内，必为雷。':'每个保留位置都经过 '+target+'，必为雷。') :
      hasPair ? '其余候选都不经过 '+target+'，所以这格必为空。' :
      kept.every(p=>p.ends.includes(cell)) ? target+'紧接段端，必为空。' :
      kept.every(p=>p.ends.includes(cell)||p.spare===0) ?
        target+'在段外：紧接段端的格为空，段外雷数已用尽的放法也不再容纳它，故必为空。' :
        target+'在所有保留位置中都必须为空。';
    lines.push(placement+why);
    return {lines,colors:new Map([
      ...kept[0].span.filter(c=>kept.every(p=>p.span.includes(c))).map(c=>[c,'mint']),
      ...(used.length===1?used[0].span.map(c=>[c,'orange']):[]),
      ...(bound?bound.cells.map(c=>[c,'shared']):[]),
    ])};
  }

  // ===== Local arrangement cards for two-op [W] wall-chain relays =====
  // Generic proposition: for a two-step local wall-chain relay in which the
  // first step bounds a small cell group and the second deduces one target
  // cell from that bound and one or two clues, the local ring domains of the
  // used clues determine finitely many arrangements. Drawing those local
  // arrangements (or the minimal excluded categories) in cropped boards lets
  // a reader verify each step without a full-board search. Clue values/run
  // lengths, flag runs, group sizes, arrangement counts and branch counts all
  // vary; no level, absolute coordinate, fixed clue count or fixed board
  // layout is matched.
  const ARR_MAX_LOCAL_CELLS = 36;
  const ARR_MAX_BOARDS = 12;
  const ARR_MAX_PREMISE = 6;
  const ARR_GROUP_COLORS = { shared: 'blue', lower: 'orange', other: 'mint', excluded: 'rose' };
  const ARR_STYLE = '<style>' +
    '.pwall-local-card .pfig{gap:5px;padding:5px;border-radius:5px}' +
    '.pwall-local-card .pfig .pc{width:38px;height:38px;font-size:15px;border-radius:3px}' +
    '.pwall-local-card .pfig .pc.wall-segments{font-size:13px;line-height:1.05}' +
    '.pwall-local-card .pfig .pc.wall-stacked{font-size:12px}' +
    '.pwall-local-card .pfig .pc .pbadge{top:-7px;left:-7px;font-size:10px;line-height:1;padding:2px 4px}' +
    '.pwall-local-card .pfig .pc .pbadge.c{left:auto;right:-7px}' +
    '.pwall-local-card .pfig .pc .pbadge.c.pinset{top:-7px;right:-7px;left:auto}' +
    '.pwall-local-card .pfig .pc.wall-stacked:has(.pinset){padding-top:7px}' +
    '.pwall-local-card .pfig .pc.target{box-shadow:inset 0 0 0 3px #00c853}' +
    '.pwall-local-board-cap{font-size:11px!important;line-height:1.4!important}' +
    '</style>';

  const arrPop = mask => { let n = 0; for (; mask; mask &= mask - 1) n++; return n; };
  const arrStripHtml = s => String(s).replace(/<br\s*\/?>/gi, ' ')
    .replace(/<[^>]*>/g, '').replace(/&amp;/g, '&').replace(/&lt;/g, '<')
    .replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&#39;/g, "'");
  const arrReadingLengths = value => [...String(value)].map(Number).sort((a, b) => a - b);
  const arrReadingText = value => E.wallLabel(value);

  function arrLocalDomain(proof, state, clue) {
    const ring = E.wallRing(proof.N, proof.N, clue.cell);
    const cells = [...new Set(ring.filter(c => c >= 0 && state[c] === UNK))].sort((a, b) => a - b);
    const bits = cells.map(c => ring.includes(c) ? 1 << ring.indexOf(c) : 0);
    const masks = [...new Set(E.wallDomain(ring, clue.value, state).map(m => {
      let out = 0;
      bits.forEach((b, i) => { if (b && (m & b)) out |= 1 << i; });
      return out;
    }))].sort((a, b) => a - b);
    return { clue, ring, cells, masks };
  }

  function arrJoin(a, b) {
    const cells = [...new Set([...a.cells, ...b.cells])].sort((x, y) => x - y);
    const out = new Set();
    for (const ma of a.masks) for (const mb of b.masks) {
      let ok = true, m = 0;
      for (let i = 0; i < cells.length; i++) {
        const c = cells[i];
        const va = a.cells.includes(c) ? ((ma >> a.cells.indexOf(c)) & 1) : undefined;
        const vb = b.cells.includes(c) ? ((mb >> b.cells.indexOf(c)) & 1) : undefined;
        if (va !== undefined && vb !== undefined && va !== vb) { ok = false; break; }
        if ((va !== undefined ? va : vb)) m |= 1 << i;
      }
      if (ok) out.add(m);
    }
    return { cells, masks: [...out].sort((x, y) => x - y) };
  }

  function arrProject(cells, mask, subset) {
    let out = 0;
    subset.forEach((c, i) => {
      if (cells.includes(c) && (mask & (1 << cells.indexOf(c)))) out |= 1 << i;
    });
    return out;
  }

  function arrMaskAllows(fact, cells, mask) {
    const value = c => cells.includes(c) && (mask & (1 << cells.indexOf(c))) ? 1 : 0;
    if (fact.kind === 'count') {
      const n = fact.cells.reduce((s, c) => s + value(c), 0);
      return fact.lo <= n && n <= fact.hi;
    }
    if (fact.kind === 'same') {
      const n = fact.cells.reduce((s, c) => s + value(c), 0);
      return n === 0 || n === fact.cells.length;
    }
    if (fact.kind === 'exclude') {
      let sub = 0;
      fact.cells.forEach((c, i) => { if (value(c)) sub |= 1 << i; });
      return sub !== fact.mask;
    }
    return false;
  }

  function arrFactValue(fact, valueOf) {
    const vals = fact.cells.map(c => valueOf(c));
    if (vals.some(v => v < 0)) return null;
    const n = vals.reduce((s, v) => s + v, 0);
    if (fact.kind === 'count') return fact.lo <= n && n <= fact.hi;
    if (fact.kind === 'same') return n === 0 || n === fact.cells.length;
    if (fact.kind === 'exclude') {
      let sub = 0;
      vals.forEach((v, i) => { if (v) sub |= 1 << i; });
      return sub !== fact.mask;
    }
    return null;
  }

  function arrFactOnClueMask(fact, state, domain, mask) {
    return arrFactValue(fact, c => {
      const i = domain.cells.indexOf(c);
      if (i >= 0) return (mask >> i) & 1;
      if (state[c] === MINE) return 1;
      if (state[c] === SAFE) return 0;
      return -1;
    });
  }

  function arrCyclicRuns(ring, pred) {
    const n = ring.length, truth = ring.map((c, i) => c >= 0 && pred(c, i));
    if (!n) return [];
    if (truth.every(Boolean)) return [ring.slice()];
    const start = truth.findIndex(v => !v);
    const runs = [];
    for (let step = 1; step <= n; step++) {
      const i = (start + step) % n;
      if (!truth[i]) continue;
      const cells = [];
      let j = i;
      while (truth[j] && cells.length < n) { cells.push(ring[j]); j = (j + 1) % n; }
      runs.push(cells);
      step += cells.length - 1;
    }
    return runs;
  }

  function arrCropFor(proof, cells) {
    const N = proof.N;
    let r0 = N, c0 = N, r1 = -1, c1 = -1;
    for (const c of cells) {
      if (!Number.isInteger(c) || c < 0 || c >= N * N) continue;
      const r = Math.floor(c / N), col = c % N;
      if (r < r0) r0 = r; if (r > r1) r1 = r;
      if (col < c0) c0 = col; if (col > c1) c1 = col;
    }
    if (r1 < 0) return null;
    if ((r1 - r0 + 1) * (c1 - c0 + 1) > ARR_MAX_LOCAL_CELLS) return null;
    return { r0, c0, r1, c1 };
  }

  function arrState(base, opts = {}) {
    const state = base.slice();
    for (const c of opts.mines || []) state[c] = MINE;
    for (const c of opts.empties || []) state[c] = SAFE;
    return state;
  }

  function arrTextApi(proof) {
    const N = proof.N, target = proof.target;
    const name = c => cellName(N, c);
    const clueOf = c => proof.clues.find(x => x.cell === c);
    return {
      cell: c => (c === target.cell ? '绿框目标 ' : '') + name(c),
      letter: c => name(c),
      group: cells => cells.length ? cells.map(name).join('、') : '空区域',
      clue: c => {
        const clue = clueOf(c);
        return '线索 ' + name(c);
      },
      count: fact => {
        const g = fact.cells.map(name).join('、');
        if (fact.side === 'max') {
          if (fact.value === 0) return g + (fact.cells.length === 1 ? '为空' : '均为空');
          return g + '至多有 ' + fact.value + ' 颗雷';
        }
        if (fact.side === 'min') {
          if (fact.value === fact.cells.length) return g + (fact.cells.length === 1 ? '有雷' : '全为雷');
          return g + '至少有 ' + fact.value + ' 颗雷';
        }
        if (fact.value === 0) return g + (fact.cells.length === 1 ? '为空' : '均为空');
        if (fact.value === fact.cells.length) return g + (fact.cells.length === 1 ? '有雷' : '全为雷');
        return g + '恰有 ' + fact.value + ' 颗雷';
      },
    };
  }

  function arrFactPhrase(api, fact) {
    if (fact.kind === 'count') {
      if (fact.lo === fact.hi) return api.count({ cells: fact.cells, side: 'exact', value: fact.lo });
      if (fact.lo === 0) return api.count({ cells: fact.cells, side: 'max', value: fact.hi });
      if (fact.hi === fact.cells.length) return api.count({ cells: fact.cells, side: 'min', value: fact.lo });
      return api.group(fact.cells) + '中有 ' + fact.lo + ' 至 ' + fact.hi + ' 颗雷';
    }
    if (fact.kind === 'same') return api.group(fact.cells) + '两格同为雷或同为空';
    if (fact.kind === 'exclude') {
      const mines = fact.cells.filter((_, i) => fact.mask & (1 << i));
      const empties = fact.cells.filter((_, i) => !(fact.mask & (1 << i)));
      return '不能出现' + mines.map(c => api.letter(c)).join('、') + '有雷且' +
        empties.map(c => api.letter(c)).join('、') + '为空';
    }
    return api.group(fact.cells);
  }

  function arrClueName(api, proof, cell) {
    const clue = proof.clues.find(c => c.cell === cell);
    return clue ? api.clue(cell) + '「' + arrReadingText(clue.value) + '」' : api.clue(cell);
  }

  function arrKnownFlag(proof, cell) {
    const N = proof?.N;
    if (!Number.isInteger(N) || cell < 0) return false;
    return proof.rows?.[Math.floor(cell / N)]?.[cell % N] === 'F';
  }

  function arrCoordName(proof, cell) {
    return `(${Math.floor(cell / proof.N) + 1},${cell % proof.N + 1})`;
  }

  function arrConflictCellName(proof, card, cell, html) {
    const letter = card?.opts?.letters?.get(cell);
    if (letter) return html ? `<b>${escHtml(letter)}</b>` : letter;
    const text = arrCoordName(proof, cell) + (arrKnownFlag(proof, cell) ? '⚑' : '');
    return html ? escHtml(text) : text;
  }

  function arrBoardCaptionHtml(rec, card, proof) {
    if (typeof rec.caption === 'function') {
      const name = c => {
        const letter = card.opts.letters?.get(c);
        if (letter) return `<b>${escHtml(letter)}</b>`;
        const color = card.opts.regionColors?.get(c) || rec.regionColors?.get(c);
        return color ? regionToken(color) : '';
      };
      const conflictName = c => arrConflictCellName(proof, card, c, true);
      const clue = cell => {
        const badge = card.opts.clueBadges?.get(cell);
        return '线索' + (badge ? badge : '');
      };
      return rec.caption({ mode: 'html', card, name, conflictName, clue });
    }
    const name = c => {
      const letter = card.opts.letters?.get(c);
      if (letter) return `<b>${escHtml(letter)}</b>`;
      const color = card.opts.regionColors?.get(c) || rec.regionColors?.get(c);
      return color ? regionToken(color) : '';
    };
    const conflictName = c => arrConflictCellName(proof, card, c, true);
    const names = cells => [...new Set(cells.map(name).filter(Boolean))].join('、');
    if (rec.kind === 'excluded' || rec.kind === 'window-excluded') {
      const cells = [...new Set((rec.conflictCells || []).map(c => conflictName(c)).filter(Boolean))].join('、');
      return `${escHtml(rec.label)}：${escHtml(rec.reasonHtml || '')}${cells ? '（红框：' + cells + '）' : ''}`;
    }
    if (rec.kind === 'kept' || rec.kind === 'window-kept' || rec.kind === 'implication-kept') {
      const extra = rec.keyCells ? names(rec.keyCells) : '';
      return `${escHtml(rec.label)}${extra ? '：' + extra : ''}${rec.noteHtml ? '；' + rec.noteHtml : ''}`;
    }
    return escHtml(rec.label || '');
  }

  function arrBoardCaptionText(rec, api, proof) {
    if (typeof rec.caption === 'function') {
      return rec.caption({ mode: 'text', api, name: c => api.letter(c),
        conflictName: c => api.letter(c) + (arrKnownFlag(proof, c) ? '⚑' : ''),
        clue: cell => api.clue(cell) });
    }
    const coords = cells => (cells || []).map(c => api.letter(c)).join('、');
    const mines = coords(rec.mines || []);
    const empties = coords(rec.empties || []);
    const conflict = (rec.conflictCells || []).map(c => api.letter(c) + (arrKnownFlag(proof, c) ? '⚑' : '')).join('、');
    if (rec.kind === 'excluded' || rec.kind === 'window-excluded')
      return `${rec.label}：雷 ${mines || '无'}；${rec.reasonText || ''}${conflict ? '；冲突格 ' + conflict : ''}。`;
    if (rec.kind === 'window-kept')
      return `${rec.label}：长段占 ${mines || '无'}；${rec.noteText || ''}。`;
    if (rec.kind === 'kept' || rec.kind === 'implication-kept')
      return `${rec.label}：雷 ${mines || '无'}；空 ${empties || '无'}${rec.noteText ? '；' + rec.noteText : ''}。`;
    return rec.label || '';
  }

  function arrFigureHtml(proof, rec, card, extraColors) {
    const colors = new Map([...(card.opts.regionColors || new Map()), ...(rec.regionColors || new Map()), ...(extraColors || new Map())]);
    // Local cards carry their own explicit before/assignment states. Do not
    // let step-wide displayFacts paint a later conclusion into an earlier
    // context or excluded board.
    const localProof = proof.displayFacts?.size ? { ...proof, displayFacts: new Map() } : proof;
    return View.renderFigure(localProof, rec.state, {
      crop: rec.crop,
      localClues: new Set(rec.localClues),
      letters: card.opts.letters,
      clueBadges: card.opts.clueBadges,
      useCells: card.opts.useCells,
      insetClueBadges: true,
      targetCell: rec.targetCell ?? proof.target.cell,
      regionColors: colors,
      newCells: new Set(rec.newCells || []),
      badCells: new Set(rec.badCells || []),
      assumedCells: rec.assumedCells || [],
      outlineUnmarkedLetters: false,
    });
  }

  function arrBoardHtml(proof, rec, card) {
    return `<div class="pwall-local-board" data-arrangement-status="${rec.status || ''}" style="display:flex;flex-direction:column;gap:4px;align-items:center;max-width:220px">` +
      `<div class="pwall-local-board-fig">${arrFigureHtml(proof, rec, card)}</div>` +
      `<div class="pwall-local-board-cap" style="font-size:10.5px;line-height:1.35;color:#c8c8c8;text-align:center">${arrBoardCaptionHtml(rec, card, proof)}</div></div>`;
  }

  function arrGroupHtml(title, boards) {
    return `<div class="pwall-local-group" style="flex:1 1 100%;min-width:0;border-top:1px solid #2a2a2a;padding-top:6px;margin-top:6px">` +
      `<div class="pwall-local-group-title" style="font-weight:600;margin-bottom:4px">${title}</div>` +
      `<div class="pwall-local-boards" style="display:flex;flex-wrap:wrap;gap:10px;align-items:flex-start">${boards}</div></div>`;
  }

  function arrLegendHtml() {
    return `<div class="pwall-local-legend" style="margin-top:6px;font-size:10.5px;line-height:1.45;color:#9aa4ad">` +
      `空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；绿框=目标；黄框=本步推出；蓝虚线=本步假设；红框=冲突。</div>`;
  }

  function arrEmitCards(proof, state, specs, first, opts) {
    const writer = opts ? View.createProofWriter({ N: proof.N, clues: proof.clues, target: proof.target }) : null;
    const out = [];
    specs.forEach((spec, index) => {
      const number = first + index;
      if (opts) {
        const card = writer.card({
          number, before: state, conclusions: spec.conclusions || [], reserved: spec.reserved || [],
          describe(api) {
            const res = spec.describe(api, 'html');
            return { title: res.title, text: res.lines };
          },
        });
        const contextFig = spec.context ? arrFigureHtml(proof, spec.context, card) : '';
        const groups = (spec.groups || []).map(g =>
          arrGroupHtml(g.titleHtml || g.title, g.boards.map(b => arrBoardHtml(proof, b, card)).join(''))).join('');
        const body = `<div class="pwall-local-layout" style="display:flex;gap:12px;flex-wrap:wrap;align-items:flex-start">` +
          (contextFig ? `<div class="pwall-local-context" style="flex:0 0 auto">${contextFig}</div>` : '') +
          `<div class="pwall-local-prose" style="flex:1 1 320px;min-width:0">${card.text}</div></div>` +
          groups + arrLegendHtml();
        const html = View.localCardHtml(number, card.title, body, spec.css || '', spec.textStyle || '');
        out.push(out.length === 0 ? ARR_STYLE + html : html);
      } else {
        const api = arrTextApi(proof);
        const res = spec.describe(api, 'text');
        const lines = res.lines.slice();
        for (const g of (spec.groups || [])) {
          lines.push(g.titleText || arrStripHtml(g.titleHtml || g.title || ''));
          for (const b of g.boards) lines.push(arrBoardCaptionText(b, api, proof));
        }
        if (spec.legendText) lines.push(spec.legendText);
        out.push({ outcome: arrStripHtml(res.title), text: lines.map(arrStripHtml).join(' ') });
      }
    });
    return out;
  }

  function arrConflict(proof, state, clue, forcedMines, forcedEmpties) {
    const ring = E.wallRing(proof.N, proof.N, clue.cell);
    const knownMines = new Set(ring.filter(c => c >= 0 && state[c] === MINE));
    const knownSafe = new Set(ring.filter(c => c >= 0 && state[c] === SAFE));
    const mines = new Set([...knownMines, ...forcedMines].filter(c => ring.includes(c)));
    const empties = new Set([...knownSafe, ...forcedEmpties].filter(c => ring.includes(c)));
    for (const c of mines) if (empties.has(c))
      return { kind: 'contradiction', clue, cells: [c], reasons: [{ kind: 'contradiction', cells: [c] }] };
    const domain = arrLocalDomain(proof, state, clue);
    const consistent = domain.masks.some(m => domain.cells.every(c => {
      const v = (m >> domain.cells.indexOf(c)) & 1;
      if (forcedMines.has(c) && !v) return false;
      if (forcedEmpties.has(c) && v) return false;
      return true;
    }));
    if (consistent) return null;
    const total = E.wallCount(clue.value), need = total - knownMines.size;
    const forcedUnknown = [...mines].filter(c => !knownMines.has(c));
    const ringUnknown = ring.filter(c => c >= 0 && state[c] === UNK && !forcedEmpties.has(c) && !forcedMines.has(c));
    const allowed = arrReadingLengths(clue.value), maxLen = Math.max(...allowed);
    const allOtherEmpty = forcedUnknown.length === need;
    const reasons = [];
    const runs = arrCyclicRuns(ring, c => mines.has(c));
    for (const run of runs) {
      if (run.length > maxLen) {
        reasons.push({ kind: 'too-long', cells: run.slice(), length: run.length });
        continue;
      }
      const i0 = ring.indexOf(run[0]), i1 = ring.indexOf(run[run.length - 1]);
      const before = ring[(i0 + 7) & 7], after = ring[(i1 + 1) & 7];
      const closed = c => c < 0 || state[c] === SAFE || forcedEmpties.has(c) ||
        (allOtherEmpty && state[c] === UNK && !forcedMines.has(c));
      if (closed(before) && closed(after) && !allowed.includes(run.length))
        reasons.push({ kind: 'bad-length', cells: run.slice(), length: run.length });
    }
    if (forcedUnknown.length > need)
      reasons.push({ kind: 'too-many', cells: forcedUnknown.slice(), count: forcedUnknown.length, need });
    if (forcedUnknown.length + ringUnknown.length < need)
      reasons.push({ kind: 'not-enough-room', cells: ring.filter(c => c >= 0 && state[c] === UNK && forcedEmpties.has(c)),
        missing: need - forcedUnknown.length });
    for (const L of [...new Set(allowed)]) {
      const canBeMine = c => c >= 0 && state[c] !== SAFE && !forcedEmpties.has(c) &&
        (!allOtherEmpty || mines.has(c));
      const hasWindow = ring.some((_, i) => Array.from({ length: L }, (_, k) => ring[(i + k) & 7]).every(canBeMine));
      if (!hasWindow)
        reasons.push({ kind: 'no-room', cells: ring.filter(c => c >= 0 && state[c] === UNK && forcedEmpties.has(c)), length: L });
    }
    if (!reasons.length)
      reasons.push({ kind: 'mismatch', cells: [...new Set([...forcedMines, ...forcedEmpties])].filter(c => ring.includes(c)) });
    const order = ['too-long', 'bad-length', 'too-many', 'not-enough-room', 'no-room', 'mismatch'];
    reasons.sort((a, b) => order.indexOf(a.kind) - order.indexOf(b.kind));
    const unique = [];
    for (const r of reasons) if (!unique.some(x => x.kind === r.kind && x.length === r.length && x.count === r.count))
      unique.push(r);
    const cells = [...new Set(unique.flatMap(r => r.cells))].filter(c => ring.includes(c));
    return { kind: unique[0].kind, clue, cells, reasons: unique.slice(0, 2),
      reading: arrReadingText(clue.value), lengths: allowed, maxLen, total, need };
  }

  function arrConflictSentence(conflict, name, clueLabel) {
    const parts = conflict.reasons.map(r => {
      const cs = [...new Set(r.cells.map(name).filter(Boolean))].join('、') || '相关格';
      if (r.kind === 'too-long') return `${cs} 连成长 ${r.length} 雷段，超过读数最长 ${conflict.maxLen} 格`;
      if (r.kind === 'bad-length') return `${cs} 已连成长 ${r.length} 雷段，读数里没有长 ${r.length} 的段`;
      if (r.kind === 'too-many') return `这里已有 ${r.count} 颗雷，超过还需要的 ${r.need} 颗`;
      if (r.kind === 'not-enough-room') return `还差 ${r.missing} 颗雷，但其余未定格都为空`;
      if (r.kind === 'no-room') return `没有连续 ${r.length} 格能放长 ${r.length} 段`;
      if (r.kind === 'contradiction') return `${cs} 同时被定为雷和空`;
      return `与读数「${conflict.reading}」不相容`;
    });
    return `${clueLabel}：${parts.join('；')}`;
  }

  function arrBoardRecord(baseState, opts) {
    return {
      kind: opts.kind,
      status: opts.kind === 'excluded' || opts.kind === 'window-excluded' ? 'excluded' : 'kept',
      label: opts.label || '',
      state: opts.state || baseState.slice(),
      crop: opts.crop,
      localClues: [...opts.localClues],
      scope: [...(opts.scope || [])],
      mines: [...(opts.mines || [])].sort((a, b) => a - b),
      empties: [...(opts.empties || [])].sort((a, b) => a - b),
      assumedCells: [...(opts.assumedCells || [])],
      newCells: [...(opts.newCells || [])],
      badCells: [...(opts.badCells || [])],
      conflictCells: [...(opts.conflictCells || [])],
      regionColors: opts.regionColors || null,
      targetCell: opts.targetCell,
      conflict: opts.conflict || null,
      priorConflict: opts.priorConflict || null,
      caption: opts.caption || null,
    };
  }

  function arrClueRuns(proof, state, clue, mines) {
    const ring = E.wallRing(proof.N, proof.N, clue.cell);
    const isMine = c => c >= 0 && (state[c] === MINE || mines.has(c));
    return arrCyclicRuns(ring, c => isMine(c)).map(cells => ({ cells, length: cells.length }));
  }

  function arrRunsLabel(runs, ctx, clueCell, reading) {
    if (!runs.length) return '';
    return ctx.clue(clueCell) + (reading ? '「' + reading + '」' : '') + '的雷段：' +
      runs.map(run => {
        const names = run.cells.map(c => ctx.name(c)).filter(Boolean);
        return names.length ? `${[...new Set(names)].join('–')}（长 ${run.length}）` : `长 ${run.length}`;
      }).join('、');
  }

  function arrSingleUpperBoundSpec(proof, state, clue, fact, crop, localClues) {
    const domain = arrLocalDomain(proof, state, clue);
    if (!domain.masks.length) return null;
    const localCrop = arrCropFor(proof, [clue.cell, ...domain.ring.filter(c => c >= 0), ...fact.cells]);
    if (!localCrop) return null;
    if (!fact.cells.every(c => domain.cells.includes(c) || state[c] !== UNK)) return null;
    if (!domain.masks.every(m => arrMaskAllows(fact, domain.cells, m))) return null;
    const lengths = arrReadingLengths(clue.value), maxLen = Math.max(...lengths);
    const total = E.wallCount(clue.value);
    const flags = domain.ring.filter(c => c >= 0 && state[c] === MINE);
    const need = total - flags.length;
    const over = [];
    const choose = (start, picked) => {
      if (picked.length === fact.hi + 1) { over.push(picked.slice()); return; }
      for (let i = start; i < fact.cells.length; i++) { picked.push(fact.cells[i]); choose(i + 1, picked); picked.pop(); }
    };
    choose(0, []);
    if (!over.length || over.length > ARR_MAX_BOARDS) return null;
    const boards = [];
    for (const pattern of over) {
      const forced = new Set(pattern);
      const conflict = arrConflict(proof, state, clue, forced, new Set());
      if (!conflict) return null;
      const st = state.slice();
      for (const c of pattern) st[c] = MINE;
      const assumed = pattern.filter(c => !conflict.cells.includes(c));
      boards.push(arrBoardRecord(state, {
        kind: 'excluded', label: '排除', state: st, crop: localCrop, localClues,
        scope: pattern, mines: pattern, assumedCells: assumed,
        badCells: conflict.cells, conflictCells: conflict.cells, targetCell: proof.target.cell,
        conflict: { clueCell: clue.cell, conflict },
        caption: ctx => {
          const clueLabel = ctx.clue(clue.cell) + '「' + arrReadingText(clue.value) + '」';
          const reason = arrConflictSentence(conflict, ctx.conflictName, clueLabel);
          const red = [...new Set(conflict.cells.map(c => ctx.conflictName(c)))].join('、');
          if (ctx.mode === 'html') return `排除：${reason}；红框：${red}`;
          return `排除：雷 ${pattern.map(c => ctx.conflictName(c)).join('、')}；${reason}；红框：${red}`;
        },
      }));
    }
    const factPhrase = api => arrFactPhrase(api, fact);
    const spec = {
      arrangementKind: 'upper-bound',
      reserved: [{ cells: fact.cells, color: ARR_GROUP_COLORS.shared }],
      describe(api, mode) {
        const lines = [];
        const clueLabel = arrClueName(api, proof, clue.cell);
        lines.push(`${clueLabel}：读数里最长雷段是 ${maxLen} 格。`);
        if (need <= fact.hi) {
          lines.push(`这条线索周围一共只有 ${total} 颗雷` +
            (flags.length ? `（其中 ${flags.length} 颗是已知旗）` : '') + '。');
        } else {
          lines.push(`这条线索要求${factPhrase(api)}；否则多出的雷会违反读数。`);
        }
        if (boards.length === 1) {
          const b = boards[0], conflict = b.conflict.conflict;
          lines.push(`小盘红框标出 ${conflict.cells.map(c => api.letter(c)).join('、')}。` +
            arrConflictSentence(conflict, c => api.letter(c), clueLabel) + '。');
        } else {
          lines.push('小盘逐一列出所有超过上限的类别；每张下方写明具体线索、实际雷段/冲突原因与全部红框格。');
        }
        lines.push(`所以${factPhrase(api)}。`);
        if (mode === 'text')
          lines.push('小盘只列与这条线索和这个上界有关的局部格；空白格是未枚举未知，没有当作空。');
        return { title: factPhrase(api), lines };
      },
      context: {
        kind: 'context', status: 'context', state, crop: localCrop, localClues: [...localClues],
        targetCell: proof.target.cell,
      },
      groups: [{ title: '排除的类别（红框为冲突格）', titleHtml: '排除的类别（红框为冲突格）', titleText: '排除的类别：', boards }],
      legendText: '空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；绿框=目标；黄框=本步推出；蓝虚线=本步假设；红框=冲突。',
    };
    return spec;
  }

  function arrWindowSpec(proof, state, op, clue, priorFact, priorRef, crop, localClues) {
    const domain = arrLocalDomain(proof, state, clue);
    const lengths = arrReadingLengths(clue.value);
    const maxLen = Math.max(...lengths);
    // The window card explains a multi-run reading with one strictly longest
    // run: that long run can be enumerated while the shorter runs stay
    // unenumerated. Single-run readings keep the existing run-quota cards.
    if (lengths.length < 2) return null;
    if (lengths.filter(x => x === maxLen).length !== 1) return null;
    const total = E.wallCount(clue.value);
    const ring = domain.ring;
    const localCrop = arrCropFor(proof, [clue.cell, ...ring.filter(c => c >= 0), ...priorFact.cells]);
    if (!localCrop) return null;
    const target = proof.target.cell, targetVal = op.fact.lo;
    if (!domain.cells.includes(target)) return null;
    const flagCount = ring.filter(c => c >= 0 && state[c] === MINE).length;
    const windows = [], seen = new Set();
    for (let i = 0; i < 8; i++) {
      if (maxLen === 8 && i > 0) break;
      const span = Array.from({ length: maxLen }, (_, k) => ring[(i + k) & 7]);
      if (span.some(c => c < 0 || state[c] === SAFE)) continue;
      const before = ring[(i + 7) & 7], after = ring[(i + maxLen) & 7];
      const isMine = (mask, c) => c >= 0 && (state[c] === MINE ||
        (domain.cells.includes(c) && (mask & (1 << domain.cells.indexOf(c)))));
      const completions = domain.masks.filter(m => span.every(c => isMine(m, c)) &&
        (before < 0 || state[before] === SAFE || !isMine(m, before)) &&
        (after < 0 || state[after] === SAFE || !isMine(m, after)));
      if (!completions.length) continue;
      const key = span.slice().sort((a, b) => a - b).join(',');
      if (seen.has(key)) continue;
      seen.add(key);
      const keptCompletions = completions.filter(m => arrFactOnClueMask(priorFact, state, domain, m) === true);
      windows.push({ span, completions, keptCompletions, kept: keptCompletions.length > 0 });
    }
    if (!windows.length || windows.length > ARR_MAX_BOARDS) return null;
    if (!windows.some(w => w.kept)) return null;
    for (const w of windows) if (w.kept) for (const m of w.keptCompletions) {
      const v = (m >> domain.cells.indexOf(target)) & 1;
      if (v !== targetVal) return null;
    }
    // Direct prior-fact conflict for excluded windows.
    for (const w of windows) {
      if (w.kept) continue;
      const spanSet = new Set(w.span);
      const forcedInFact = priorFact.cells.filter(c => spanSet.has(c) || state[c] === MINE);
      if (priorFact.kind === 'count' && forcedInFact.length > priorFact.hi)
        w.priorConflict = { ref: priorRef, fact: priorFact, cells: forcedInFact,
          count: forcedInFact.length, hi: priorFact.hi };
      else return null;
    }
    const groupColor = ARR_GROUP_COLORS.shared;
    const priorCells = new Set(priorFact.cells);
    const keptBoards = [], excludedBoards = [];
    const makeWindow = (w, index, kept) => {
      const span = w.span, spanSet = new Set(span);
      const st = state.slice();
      for (const c of span) if (st[c] !== MINE) st[c] = MINE;
      const colors = new Map();
      const windowColor = kept ? ARR_GROUP_COLORS.other : ARR_GROUP_COLORS.excluded;
      for (const c of span) if (!priorCells.has(c) && c !== target) colors.set(c, windowColor);
      let assumed, newCells = [], empties = [], mines = span.slice();
      let note = null;
      if (kept) {
        const inSpan = spanSet.has(target);
        const forcedCount = new Set([...ring.filter(c => c >= 0 && state[c] === MINE), ...span]).size;
        if (inSpan) {
          newCells = [target];
          assumed = span.filter(c => c !== target && state[c] === UNK);
          note = 'target-in-window';
        } else if (targetVal === 0) {
          st[target] = SAFE;
          newCells = [target];
          empties = [target];
          assumed = span.filter(c => state[c] === UNK);
          note = forcedCount === total ? 'target-empty-full' : 'target-empty-all';
        } else {
          st[target] = MINE;
          newCells = [target];
          mines = [...new Set([...mines, target])];
          assumed = span.filter(c => state[c] === UNK);
          note = 'target-forced-mine';
        }
      } else {
        assumed = span.filter(c => state[c] === UNK && !w.priorConflict.cells.includes(c) && c !== target);
      }
      const rec = arrBoardRecord(state, {
        kind: kept ? 'window-kept' : 'window-excluded',
        label: (kept ? '保留窗口 ' : '排除窗口 ') + (index + 1),
        state: st, crop: localCrop, localClues, scope: span, mines, empties,
        assumedCells: assumed, newCells,
        badCells: kept ? [] : w.priorConflict.cells,
        conflictCells: kept ? [] : w.priorConflict.cells,
        regionColors: colors, targetCell: target,
        priorConflict: kept ? null : w.priorConflict,
        caption: ctx => {
          const spanNames = [...new Set(span.map(c => ctx.name(c)).filter(Boolean))].join('、');
          if (kept) {
            const tn = ctx.name(target) || (ctx.mode === 'text' ? ctx.api.letter(target) : '目标');
            if (note === 'target-in-window') return `保留：长段占 ${spanNames}；目标 ${tn} 在长段内，必为雷`;
            if (note === 'target-empty-full') return `保留：长段占 ${spanNames}；长段和已知旗已占满读数 ${total} 颗雷，目标 ${tn} 必为空`;
            if (note === 'target-empty-all') return `保留：长段占 ${spanNames}；这一窗口的全部补法里目标 ${tn} 都为空`;
            return `保留：长段占 ${spanNames}；目标 ${tn} 在全部补法里都是雷`;
          }
          const group = ctx.mode === 'html' ? View.regionToken(groupColor)
            : priorFact.cells.map(c => ctx.name(c)).join('、');
          const conflictNames = [...new Set(w.priorConflict.cells.map(c => ctx.conflictName(c)))].join('、');
          const factPhrase = priorFact.lo === 0 && priorFact.hi === 0
            ? `${group}均为空`
            : priorFact.lo === priorFact.hi
              ? `${group}中恰有 ${priorFact.lo} 颗雷`
              : `${group}至多有 ${priorFact.hi} 颗雷`;
          return `排除：长段占 ${spanNames}；结论 ${w.priorConflict.ref} 说${factPhrase}，这里红框 ${conflictNames} ` +
            `${w.priorConflict.count === 1 ? '是雷' : '都是雷'}（${w.priorConflict.count} 颗），超过上限`;
        },
      });
      return rec;
    };
    windows.forEach((w, i) => (w.kept ? keptBoards : excludedBoards).push(makeWindow(w, i, w.kept)));
    if (!keptBoards.length) return null;
    const kept = windows.filter(w => w.kept).length, excluded = windows.length - kept;
    const fullReason = windows.some(w => w.kept && !w.span.includes(target) && targetVal === 0 &&
      new Set([...ring.filter(c => c >= 0 && state[c] === MINE), ...w.span]).size === total);
    const spec = {
      arrangementKind: 'window',
      reserved: [{ cells: priorFact.cells, color: groupColor }],
      conclusions: [{ cell: target, val: targetVal }],
      describe(api, mode) {
        const lines = [];
        const clueLabel = arrClueName(api, proof, clue.cell);
        const targetName = api.cell(target);
        lines.push(`${clueLabel}只有一段长 ${maxLen} 的雷；长 ${maxLen} 段只能占它在环上的连续 ${maxLen} 格窗口之一` +
          `（共 ${windows.length} 个，下面逐一列出）。`);
        lines.push(`前面结论 ${priorRef} 说${arrFactPhrase(api, priorFact)}。`);
        if (excluded) {
          const conflictCells = [...new Set(excludedBoards.flatMap(b => b.conflictCells))];
          lines.push(`其中 ${excluded} 个窗口让${api.group(priorFact.cells)}中的雷数超过上限` +
            `（红框格：${conflictCells.map(c => api.letter(c)).join('、')}），排除。`);
        }
        const targetLetter = api.letter(target);
        if (targetVal === 1)
          lines.push(`其余 ${kept} 个窗口都${keptBoards.every(b => b.mines.includes(target)) ? '经过' : '在全部补法里都推出'}目标 ${targetLetter}，所以 ${targetLetter} 必为雷。`);
        else
          lines.push(`其余 ${kept} 个窗口都不含目标 ${targetLetter}，而且在这些窗口的全部补法里 ${targetLetter} 都是空` +
            (fullReason ? `（长段和已知旗已占满读数 ${total} 颗雷）` : '') + `，所以 ${targetLetter} 必为空。`);
        lines.push(`小盘只固定长 ${maxLen} 段的窗口；窗口外的未知格仍是未知（空白），没有当作空。`);
        return { title: `${targetName} 必为${valText(targetVal)}`, lines };
      },
      context: {
        kind: 'context', status: 'context', state, crop: localCrop, localClues: [...localClues],
        targetCell: target,
      },
      groups: [
        { title: `保留的窗口（青区=长 ${maxLen} 段）`, titleHtml: `保留的窗口（${View.regionToken('mint')}=长 ${maxLen} 段）`,
          titleText: `保留的窗口：`, boards: keptBoards },
        ...(excludedBoards.length ? [{ title: `排除的窗口（粉区=长 ${maxLen} 段，红框=冲突格）`,
          titleHtml: `排除的窗口（${View.regionToken('rose')}=长 ${maxLen} 段，红框=冲突格）`,
          titleText: `排除的窗口：`, boards: excludedBoards }] : []),
      ],
      legendText: `空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；绿框=目标；青区=保留窗口长段；粉区=排除窗口长段；黄框=本步推出；蓝虚线=本步假设；红框=冲突。`,
    };
    return spec;
  }

  function arrArcSpec(proof, state, clue, reasonFact, crop, localClues) {
    if (!reasonFact || reasonFact.kind !== 'count' || reasonFact.lo <= 0) return null;
    const domain = arrLocalDomain(proof, state, clue);
    const ring = domain.ring;
    const localCrop = arrCropFor(proof, [clue.cell, ...ring.filter(c => c >= 0), ...reasonFact.cells]);
    if (!localCrop) return null;
    const lengths = arrReadingLengths(clue.value), maxLen = Math.max(...lengths);
    const total = E.wallCount(clue.value);
    const G = reasonFact.cells.slice().sort((a, b) => a - b);
    if (!G.length || !G.every(c => domain.cells.includes(c))) return null;
    if (G.length !== maxLen + 1) return null;
    const idx = G.map(c => ring.indexOf(c));
    if (idx.some(i => i < 0)) return null;
    const sorted = idx.slice().sort((a, b) => a - b);
    let contiguous = true;
    for (let i = 1; i < sorted.length; i++) if (sorted[i] !== sorted[i - 1] + 1) contiguous = false;
    if (!contiguous && !(sorted[0] === 0 && sorted[sorted.length - 1] === 7 && sorted.length === 8)) return null;
    // The complementary arc must also have exactly maxLen+1 positions so
    // that "all of it is mines" is one run of maxLen+1, which is impossible.
    const H = ring.filter(c => c >= 0 && !G.includes(c));
    if (H.length !== maxLen + 1) return null;
    if (H.some(c => state[c] === SAFE)) return null;
    const bound = total - maxLen;
    if (bound <= 0 || reasonFact.lo > bound) return null;
    if (!domain.masks.every(m => arrPop(arrProject(domain.cells, m, G)) >= bound)) return null;
    const boards = [];
    for (const [label, arc] of [['橙区', G], ['青区', H]]) {
      const forced = new Set(arc);
      const conflict = arrConflict(proof, state, clue, forced, new Set());
      if (!conflict) return null;
      const st = state.slice();
      for (const c of arc) if (st[c] !== MINE) st[c] = MINE;
      boards.push(arrBoardRecord(state, {
        kind: 'excluded', label: '假设' + label + '全为雷', state: st, crop: localCrop, localClues,
        scope: arc, mines: arc,
        assumedCells: arc.filter(c => state[c] === UNK && !conflict.cells.includes(c)),
        badCells: conflict.cells, conflictCells: conflict.cells,
        targetCell: proof.target.cell,
        conflict: { clueCell: clue.cell, conflict },
        caption: ctx => {
          const arcNames = [...new Set(arc.map(c => ctx.name(c)).filter(Boolean))].join('、');
          const reason = arrConflictSentence(conflict, ctx.conflictName,
            ctx.clue(clue.cell) + '「' + arrReadingText(clue.value) + '」');
          const red = [...new Set(conflict.cells.map(c => ctx.conflictName(c)))].join('、');
          if (ctx.mode === 'html')
            return `假设${label}这 ${arc.length} 格全为雷 → ${reason}；红框：${red}`;
          return `假设${arcNames}这 ${arc.length} 格全为雷 → ${reason}；红框：${red}`;
        },
      }));
    }
    const spec = {
      arrangementKind: 'arc',
      reserved: [
        { cells: G, color: ARR_GROUP_COLORS.lower },
        { cells: H, color: ARR_GROUP_COLORS.other },
      ],
      describe(api, mode) {
        const lines = [];
        const clueLabel = arrClueName(api, proof, clue.cell);
        const gName = api.group(G), hName = api.group(H);
        lines.push(`${clueLabel}的最长雷段是 ${maxLen} 格。${gName}和${hName}都是环上连续 ${maxLen + 1} 格；` +
          `任意一组全为雷都会连成长 ${maxLen + 1} 雷段，超过最长 ${maxLen} 格，所以每组至多有 ${maxLen} 颗雷。`);
        lines.push(`这条线索一共 ${total} 颗雷；${hName}至多只能放 ${maxLen} 颗，所以${gName}至少还有 ${bound} 颗雷。`);
        lines.push(`小盘红框标出两组各自全为雷时的冲突；空白格是未枚举未知，没有当作空。`);
        return { title: `${gName}中至少有 ${bound} 颗雷`, lines };
      },
      context: {
        kind: 'context', status: 'context', state, crop: localCrop, localClues: [...localClues],
        targetCell: proof.target.cell,
      },
      groups: [{ title: '排除：整组全为雷的冲突（红框为冲突格）',
        titleHtml: `排除：${View.regionToken('orange')}或${View.regionToken('mint')}整组全为雷的冲突（红框为冲突格）`,
        titleText: '排除：整组全为雷的冲突：', boards }],
      legendText: `空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；橙区/青区=环上两段连续 ${maxLen + 1} 格；红框=冲突；绿框=目标。`,
    };
    return { spec, fact: { cells: G, lo: bound, hi: G.length } };
  }

  function arrPairSpec(proof, state, op1, priorFact, priorRef, arcFact, arcRef, usedClues, crop) {
    if (!priorFact || priorFact.kind !== 'count' || priorFact.lo !== 0) return null;
    if (!arcFact || arcFact.lo <= 0) return null;
    const G0 = priorFact.cells.slice().sort((a, b) => a - b);
    const G = arcFact.cells.slice().sort((a, b) => a - b);
    if (!G0.every(c => G.includes(c))) return null;
    const G2 = G.filter(c => !G0.includes(c)).sort((a, b) => a - b);
    if (G2.length < 2) return null;
    const bound = arcFact.lo - priorFact.hi;
    if (bound <= 0) return null;
    const clues = op1.clues.map(id => proof.clues.find(c => c.cell === id)).filter(Boolean);
    if (!clues.length) return null;
    const doms = clues.map(c => arrLocalDomain(proof, state, c));
    let joint = doms[0];
    for (let i = 1; i < doms.length; i++) joint = arrJoin(joint, doms[i]);
    const kept = joint.masks.filter(m => arrMaskAllows(priorFact, joint.cells, m));
    if (!kept.length || !kept.every(m => arrMaskAllows(op1.fact, joint.cells, m))) return null;
    if (!kept.every(m => arrPop(arrProject(joint.cells, m, G2)) >= bound)) return null;
    const cropCells = [...G0, ...G2];
    for (const cell of usedClues) {
      const clue = proof.clues.find(c => c.cell === cell);
      if (clue) cropCells.push(cell, ...E.wallRing(proof.N, proof.N, cell).filter(c => c >= 0));
    }
    const localCrop = arrCropFor(proof, cropCells);
    if (!localCrop) return null;
    const spec = {
      arrangementKind: 'pair',
      reserved: [
        { cells: G0, color: ARR_GROUP_COLORS.shared },
        { cells: G2, color: ARR_GROUP_COLORS.lower },
      ],
      describe(api) {
        const g0 = api.group(G0), g2 = api.group(G2);
        const lines = [
          `前面结论 ${priorRef} 说${arrFactPhrase(api, priorFact)}。`,
          `前面结论 ${arcRef} 说${g0}和${g2}合起来至少有 ${arcFact.lo} 颗雷。`,
          `${g0}至多占 ${priorFact.hi} 颗，所以${g2}至少还有 ${bound} 颗雷。`,
        ];
        return { title: `${g2}中至少有 ${bound} 颗雷`, lines };
      },
      context: {
        kind: 'context', status: 'context', state, crop: localCrop,
        localClues: [...new Set(usedClues)], targetCell: proof.target.cell,
      },
      groups: [],
      legendText: `空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；${View.regionToken('blue')}=上界格组；${View.regionToken('orange')}=还要雷的格组；绿框=目标。`,
    };
    return { spec, fact: { cells: G2, lo: bound, hi: G2.length } };
  }

  function arrImplicationSpec(proof, state, clue, excludeFact, crop, localClues) {
    if (!excludeFact || excludeFact.kind !== 'exclude' || excludeFact.cells.length !== 2) return null;
    if (excludeFact.mask !== 1 && excludeFact.mask !== 2) return null;
    const [a, b] = excludeFact.cells;
    const P = excludeFact.mask === 1 ? a : b;
    const Q = excludeFact.mask === 1 ? b : a;
    const domain = arrLocalDomain(proof, state, clue);
    const localCrop = arrCropFor(proof, [clue.cell, ...domain.ring.filter(c => c >= 0), ...excludeFact.cells]);
    if (!localCrop) return null;
    if (!domain.cells.includes(P) || !domain.cells.includes(Q)) return null;
    const premise = domain.masks.filter(m => (m >> domain.cells.indexOf(P)) & 1);
    if (!premise.length || premise.length > ARR_MAX_PREMISE) return null;
    if (!premise.every(m => (m >> domain.cells.indexOf(Q)) & 1)) return null;
    const boards = premise.map((mask, index) => {
      const mines = new Set(domain.cells.filter((_, i) => (mask >> i) & 1));
      const st = arrState(state, { mines: [...mines], empties: domain.cells.filter(c => !mines.has(c)) });
      const knownFlags = domain.ring.filter(c => c >= 0 && state[c] === MINE).sort((a, b) => a - b);
      return arrBoardRecord(state, {
        kind: 'implication-kept', label: `摆法 ${index + 1}`, state: st, crop: localCrop, localClues,
        scope: domain.cells, mines: [...mines], empties: domain.cells.filter(c => !mines.has(c)),
        assumedCells: [P], newCells: [Q], targetCell: proof.target.cell,
        caption: ctx => {
          const p = ctx.name(P) || '前提格', q = ctx.name(Q) || '结论格';
          if (ctx.mode === 'html')
            return `假设 ${p} 是雷：这一摆法中 ${q} 也是雷`;
          return `假设 ${p} 是雷：雷 ${[...mines].sort((x, y) => x - y).map(c => ctx.name(c)).join('、')}；` +
            `空 ${domain.cells.filter(c => !mines.has(c)).map(c => ctx.name(c)).join('、')}` +
            (knownFlags.length ? `；已知旗 ${knownFlags.map(c => ctx.name(c)).join('、')}` : '') +
            `；${q} 也是雷`;
        },
      });
    });
    const spec = {
      arrangementKind: 'implication',
      describe(api, mode) {
        const p = api.letter(P), q = api.letter(Q);
        const clueLabel = arrClueName(api, proof, clue.cell);
        const lines = [
          `${clueLabel}的局部摆法里，把 ${p} 设为雷后共有 ${premise.length} 种可行摆法（小盘全部列出）；每一种里 ${q} 都是雷。`,
          `所以若 ${p} 是雷，${q} 也是雷。这里只列 ${p} 为雷这一类，共 ${premise.length} 种，全部列出。`,
        ];
        return { title: `若 ${p} 是雷，${q} 也是雷`, lines };
      },
      context: {
        kind: 'context', status: 'context', state, crop: localCrop, localClues: [...localClues],
        targetCell: proof.target.cell,
      },
      groups: [{ title: `若前提格是雷时的全部局部摆法（共 ${premise.length} 种）`,
        titleHtml: `若前提格是雷时的全部局部摆法（共 ${premise.length} 种）`,
        titleText: '若前提格是雷时的全部局部摆法：', boards }],
      legendText: '空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；绿框=目标；黄框=本步推出；蓝虚线=本步假设；红框=冲突。',
    };
    return { spec, premise: P, conclusion: Q, count: premise.length };
  }

  function arrFinalTargetSpec(proof, state, op1, pairFact, pairRef, imp, impRef, reservedGroups, crop, localClues) {
    const target = proof.target.cell;
    if (!imp || imp.conclusion !== target || imp.premise === target) return null;
    if (!pairFact || pairFact.cells.length !== 2 || !pairFact.cells.includes(imp.premise) ||
        !pairFact.cells.includes(target)) return null;
    if (op1.fact.cells[0] !== target || op1.fact.lo !== 1 || op1.fact.hi !== 1) return null;
    const st = arrState(state, { mines: [target] });
    const P = imp.premise, Q = imp.conclusion;
    const cropCells = [target, ...pairFact.cells];
    for (const cell of localClues) {
      const clue = proof.clues.find(c => c.cell === cell);
      if (clue) cropCells.push(cell, ...E.wallRing(proof.N, proof.N, cell).filter(c => c >= 0));
    }
    const localCrop = arrCropFor(proof, cropCells);
    if (!localCrop) return null;
    const spec = {
      arrangementKind: 'final-target',
      reserved: reservedGroups || [],
      conclusions: [{ cell: target, val: 1 }],
      describe(api) {
        const p = api.letter(P), q = api.letter(Q);
        const lines = [
          `前面结论 ${pairRef} 说 ${p}、${q} 中至少有 1 颗雷；前面结论 ${impRef} 说 ${p} 是雷时 ${q} 也是雷。`,
          `若 ${p} 是雷，${q} 是雷；若 ${p} 为空，${p}、${q} 中至少一颗雷就只能是 ${q}。两种可能都推出 ${q} 是雷，所以 ${q} 必为雷。`,
        ];
        return { title: `${api.cell(target)} 必为雷`, lines };
      },
      context: {
        kind: 'context', status: 'context', state: st, crop: localCrop, localClues: [...localClues],
        targetCell: target, newCells: [target],
      },
      groups: [],
      legendText: '空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；绿框=目标；黄框=本步推出。',
    };
    return spec;
  }

  function arrBranchMismatch(sharedCells, xmask, xdom, ymasks, ydom) {
    const bit = (dom, m, c) => dom.cells.includes(c) ? ((m >> dom.cells.indexOf(c)) & 1) : 0;
    const xBits = sharedCells.map(c => bit(xdom, xmask, c));
    const yBits = ymasks.map(m => sharedCells.map(c => bit(ydom, m, c)));
    if (yBits.some(b => b.every((v, i) => v === xBits[i]))) return null;
    const constant = [];
    for (let i = 0; i < sharedCells.length; i++) {
      const vals = new Set(yBits.map(b => b[i]));
      if (vals.size === 1 && yBits[0][i] !== xBits[i])
        constant.push({ cell: sharedCells[i], yVal: yBits[0][i], xVal: xBits[i] });
    }
    if (constant.length) return { kind: 'constant', cells: constant };
    const varying = sharedCells.filter((_, i) => new Set(yBits.map(b => b[i])).size > 1);
    const vIdx = varying.map(c => sharedCells.indexOf(c));
    const yCounts = yBits.map(b => vIdx.reduce((s, i) => s + b[i], 0));
    const xCount = vIdx.reduce((s, i) => s + xBits[i], 0);
    if (varying.length && new Set(yCounts).size === 1 && yCounts[0] !== xCount)
      return { kind: 'count', cells: varying, yCount: yCounts[0], xCount };
    if (varying.length && varying.length <= 3) {
      const patterns = [...new Set(yBits.map(b => vIdx.map(i => b[i]).join('')))];
      return { kind: 'patterns', cells: varying, yPatterns: patterns,
        xPattern: vIdx.map(i => xBits[i]).join('') };
    }
    return { kind: 'mismatch', cells: sharedCells };
  }

  function arrMismatchText(m, ctx, yLabel) {
    if (m.kind === 'constant')
      return `${yLabel}在这一支的摆法要求 ` + m.cells.map(d =>
        `${ctx.name(d.cell) || '该格'} ${d.yVal ? '为雷' : '为空'}，这里${d.xVal ? '是雷' : '是空'}`).join('；');
    if (m.kind === 'count') {
      const cells = m.cells.map(c => ctx.name(c)).filter(Boolean).join('、') || '这组格';
      return `${yLabel}在这一支的摆法里，${cells}中总是恰有 ${m.yCount} 颗雷；这里却有 ${m.xCount} 颗`;
    }
    if (m.kind === 'patterns') {
      const cells = m.cells.map(c => ctx.name(c)).join('、');
      const allowed = m.yPatterns.map(p => {
        const mines = m.cells.filter((_, i) => p[i] === '1').map(c => ctx.name(c));
        return mines.length ? mines.join('+') : '都空';
      }).join(' 或 ');
      const xm = m.cells.filter((_, i) => m.xPattern[i] === '1').map(c => ctx.name(c));
      return `${yLabel}在这一支的摆法里，${cells}的雷位只能是 ${allowed}；这里却是 ${xm.length ? xm.join('+') : '都空'}`;
    }
    return `与${yLabel}在这一支的摆法不一致`;
  }

  function arrSharedBranchSpecs(proof, state, op0, op1, first, crop, localClues) {
    const clues = op0.clues.map(id => proof.clues.find(c => c.cell === id));
    if (clues.length !== 2 || clues.some(c => !c)) return null;
    const fact = op0.fact;
    let info = null;
    for (const R of clues) {
      const O = clues.find(c => c !== R);
      const domR = arrLocalDomain(proof, state, R);
      const domO = arrLocalDomain(proof, state, O);
      const lengths = arrReadingLengths(R.value);
      const flagRuns = arrCyclicRuns(domR.ring, c => state[c] === MINE);
      for (const block of flagRuns) {
        const L = block.length;
        if (!L || lengths.includes(L)) continue;
        const longer = lengths.filter(x => x >= L).sort((a, b) => a - b);
        if (longer.length !== 1 || longer[0] !== L + 1) continue;
        const T = longer[0];
        const i0 = domR.ring.indexOf(block[0]), i1 = domR.ring.indexOf(block[block.length - 1]);
        const ends = [domR.ring[(i0 + 7) & 7], domR.ring[(i1 + 1) & 7]];
        if (ends.some(c => c < 0 || state[c] !== UNK)) continue;
        const [e0, e1] = ends;
        if (!domR.cells.includes(e0) || !domR.cells.includes(e1)) continue;
        const patterns = new Set(domR.masks.map(m =>
          `${(m >> domR.cells.indexOf(e0)) & 1}${(m >> domR.cells.indexOf(e1)) & 1}`));
        if (patterns.size !== 2 || !patterns.has('10') || !patterns.has('01')) continue;
        const oRing = E.wallRing(proof.N, proof.N, O.cell);
        const shared = ends.filter(e => oRing.includes(e));
        if (!shared.length) continue;
        const factSet = new Set(fact.cells);
        const targetRing = E.wallRing(proof.N, proof.N, proof.target.cell);
        shared.sort((a, b) => {
          const score = e => (factSet.has(e) ? 2 : 0) + (targetRing.includes(e) ? 1 : 0);
          return score(b) - score(a) || a - b;
        });
        const e = shared[0], eOther = ends.find(x => x !== e);
        info = { R, O, domR, domO, block, L, T, e, eOther, lengths };
        break;
      }
      if (info) break;
    }
    if (!info) return null;
    const { R, O, domR, domO, block, L, T, e, eOther } = info;
    const branchCrop = arrCropFor(proof, [
      R.cell, O.cell,
      ...E.wallRing(proof.N, proof.N, R.cell).filter(c => c >= 0),
      ...E.wallRing(proof.N, proof.N, O.cell).filter(c => c >= 0),
    ]);
    if (!branchCrop) return null;
    if (op1.clues.length !== 1 || op1.clues[0] !== O.cell) return null;
    const target = proof.target.cell, targetVal = op1.fact.lo;
    if (!E.wallRing(proof.N, proof.N, O.cell).includes(target)) return null;
    const sharedCells = domR.cells.filter(c => domO.cells.includes(c)).sort((a, b) => a - b);
    if (!sharedCells.includes(e)) return null;
    const knownFlags = [...new Set([
      ...E.wallRing(proof.N, proof.N, R.cell),
      ...E.wallRing(proof.N, proof.N, O.cell),
    ].filter(c => c >= 0 && state[c] === MINE))].sort((a, b) => a - b);
    const key = (dom, m) => sharedCells.map(c => (m >> dom.cells.indexOf(c)) & 1).join('');
    const branches = [];
    for (const val of [1, 0]) {
      const Rmasks = domR.masks.filter(m => ((m >> domR.cells.indexOf(e)) & 1) === val);
      if (!Rmasks.length || Rmasks.some(m => ((m >> domR.cells.indexOf(eOther)) & 1) === val)) return null;
      const Omasks = domO.masks.filter(m => {
        if (domO.cells.includes(e) && ((m >> domO.cells.indexOf(e)) & 1) !== val) return false;
        if (domO.cells.includes(eOther) && ((m >> domO.cells.indexOf(eOther)) & 1) !== 1 - val) return false;
        return true;
      });
      if (!Omasks.length) return null;
      const joint = arrJoin({ cells: domR.cells, masks: Rmasks }, { cells: domO.cells, masks: Omasks });
      const keptJoint = joint.masks.filter(m => arrMaskAllows(fact, joint.cells, m));
      if (!keptJoint.length) return null;
      const Rkeys = new Set(Rmasks.map(m => key(domR, m)));
      const Okeys = new Set(Omasks.map(m => key(domO, m)));
      const keptValues = keptJoint.map(m => joint.cells.includes(target)
        ? ((m >> joint.cells.indexOf(target)) & 1)
        : (state[target] === MINE ? 1 : state[target] === SAFE ? 0 : null));
      if (keptValues.some(v => v !== targetVal)) return null;
      const sharedCounts = keptJoint.map(m => fact.cells.reduce((s, c) => s +
        (joint.cells.includes(c) ? ((m >> joint.cells.indexOf(c)) & 1) : (state[c] === MINE ? 1 : 0)), 0));
      if (sharedCounts.some(n => n > fact.hi)) return null;
      branches.push({ val, Rmasks, Omasks, joint, keptJoint, Rkeys, Okeys, sharedCounts });
    }
    const specs = [];
    const branchSummaries = [];
    for (const br of branches) {
      const val = br.val;
      const assumed = val === 1 ? e : eOther;
      const longRun = [...block, assumed];
      const multiKept = br.keptJoint.length > 1;
      // A cell is a derived fact of this branch only when every kept joint
      // arrangement gives it the same value. Cells that vary between kept
      // arrangements are this board's feasible choice, not a derived fact.
      const jointConstant = new Map();
      for (const c of br.joint.cells) {
        const vals = new Set(br.keptJoint.map(m => (m >> br.joint.cells.indexOf(c)) & 1));
        if (vals.size === 1) jointConstant.set(c, [...vals][0]);
      }
      const keptRecords = br.keptJoint.map((m, idx) => {
        const mines = new Set(br.joint.cells.filter((_, i) => (m >> i) & 1));
        const st = arrState(state, {
          mines: [...mines], empties: br.joint.cells.filter(c => !mines.has(c)),
        });
        const runsR = arrClueRuns(proof, st, R, mines);
        const runsO = arrClueRuns(proof, st, O, mines);
        const targetHere = br.joint.cells.includes(target) ? ((m >> br.joint.cells.indexOf(target)) & 1) : targetVal;
        if (st[target] === UNK && (targetHere === 0 || targetHere === 1))
          st[target] = targetHere ? MINE : SAFE;
        const newCells = [], assumedCells = [e];
        for (const c of br.joint.cells) {
          if (c === e || state[c] !== UNK) continue;
          if (jointConstant.has(c)) newCells.push(c);
          else assumedCells.push(c);
        }
        if (target !== e && state[target] === UNK && (targetHere === 0 || targetHere === 1) &&
            !newCells.includes(target)) newCells.push(target);
        const rec = arrBoardRecord(state, {
          kind: 'kept', label: `保留摆法 ${idx + 1}`, state: st, crop: branchCrop, localClues,
          scope: br.joint.cells, mines: [...mines],
          empties: br.joint.cells.filter(c => !mines.has(c)),
          assumedCells, newCells,
          targetCell: target,
          caption: ctx => ctx.mode === 'html'
            ? `保留摆法 ${idx + 1}（黄框=${multiKept ? '各摆法共同推出' : '推出'}，蓝虚线=${multiKept ? '假设/本图取法' : '假设'}）`
            : `保留摆法 ${idx + 1}${multiKept ? '（本图取法）' : ''}`,
        });
        rec.detail = ctx => {
            const rr = arrRunsLabel(runsR, ctx, R.cell, arrReadingText(R.value));
            const ro = arrRunsLabel(runsO, ctx, O.cell, arrReadingText(O.value));
            const tn = ctx.name(target) || (ctx.mode === 'text' ? ctx.api.letter(target) : '目标');
            if (ctx.mode === 'html')
              return `保留：${rr}；${ro}；目标 ${tn} 为${valText(targetHere)}`;
            return `保留：雷 ${[...mines].sort((a, b) => a - b).map(c => ctx.name(c)).join('、')}；` +
              `空 ${br.joint.cells.filter(c => !mines.has(c)).map(c => ctx.name(c)).join('、')}；` +
              (knownFlags.length ? `已知旗 ${knownFlags.map(c => ctx.name(c)).join('、')}；` : '') +
              `${rr}；${ro}；目标 ${tn} 为${valText(targetHere)}`;
          };
        return rec;
      });
      const sideO = br.Omasks.length >= br.Rmasks.length;
      const xSide = sideO ? 'O' : 'R', ySide = sideO ? 'R' : 'O';
      const xClue = xSide === 'O' ? O : R, yClue = ySide === 'O' ? O : R;
      const xDom = xSide === 'O' ? domO : domR, yDom = ySide === 'O' ? domO : domR;
      const xMasks = xSide === 'O' ? br.Omasks : br.Rmasks;
      const yMasks = ySide === 'O' ? br.Omasks : br.Rmasks;
      const xKeptKeys = ySide === 'O' ? br.Okeys : br.Rkeys;
      const otherKeptKeys = xSide === 'O' ? br.Okeys : br.Rkeys;
      const yConstants = new Map();
      for (const c of yDom.cells) {
        const vals = new Set(yMasks.map(m => (m >> yDom.cells.indexOf(c)) & 1));
        if (vals.size === 1) yConstants.set(c, [...vals][0]);
      }
      const xConstants = new Map();
      for (const c of xDom.cells) {
        const vals = new Set(xMasks.map(m => (m >> xDom.cells.indexOf(c)) & 1));
        if (vals.size === 1) xConstants.set(c, [...vals][0]);
      }
      const excludedRecords = [];
      const buildExcluded = (sideDom, sideMask, otherDom, otherMasks, otherConstants, otherClue, label) => {
        const mismatch = arrBranchMismatch(sharedCells, sideMask, sideDom, otherMasks, otherDom);
        if (!mismatch) return null;
        const st = state.slice();
        for (const c of sideDom.cells)
          st[c] = (sideMask >> sideDom.cells.indexOf(c)) & 1 ? MINE : SAFE;
        const derived = [];
        for (const [c, v] of otherConstants) {
          if (sideDom.cells.includes(c)) continue;
          if (st[c] === UNK) { st[c] = v ? MINE : SAFE; derived.push(c); }
        }
        const conflictCells = mismatch.kind === 'constant' ? mismatch.cells.map(d => d.cell)
          : mismatch.cells.slice();
        const assumedCells = [e].filter(c => st[c] !== UNK && !conflictCells.includes(c));
        const rec = arrBoardRecord(state, {
          kind: 'excluded', label, state: st, crop: branchCrop, localClues,
          scope: sideDom.cells, mines: sideDom.cells.filter((_, i) => (sideMask >> i) & 1),
          empties: sideDom.cells.filter((_, i) => !((sideMask >> i) & 1)),
          assumedCells, newCells: derived,
          badCells: conflictCells, conflictCells, targetCell: target,
          caption: ctx => {
            const otherLabel = ctx.clue(otherClue.cell) + '「' + arrReadingText(otherClue.value) + '」';
            const reason = arrMismatchText(mismatch, { ...ctx, name: ctx.conflictName }, otherLabel);
            const red = [...new Set(conflictCells.map(c => ctx.conflictName(c)))].join('、');
            if (ctx.mode === 'html') return `${label}：${reason}；红框：${red}`;
            const mines = sideDom.cells.filter((_, i) => (sideMask >> i) & 1).map(c => ctx.conflictName(c)).join('、');
            const empties = sideDom.cells.filter((_, i) => !((sideMask >> i) & 1)).map(c => ctx.conflictName(c)).join('、');
            const flags = knownFlags.length ? `已知旗 ${knownFlags.map(c => ctx.conflictName(c)).join('、')}；` : '';
            return `${label}：雷 ${mines}；空 ${empties}；${flags}${reason}；红框：${red}`;
          },
        });
        rec.detail = ctx => {
            const otherLabel = ctx.clue(otherClue.cell) + '「' + arrReadingText(otherClue.value) + '」';
            const reason = arrMismatchText(mismatch, ctx, otherLabel);
            if (ctx.mode === 'html') return `排除：${reason}`;
            return `排除：雷 ${sideDom.cells.filter((_, i) => (sideMask >> i) & 1).map(c => ctx.name(c)).join('、')}；` +
              `空 ${sideDom.cells.filter((_, i) => !((sideMask >> i) & 1)).map(c => ctx.name(c)).join('、')}；` +
              (knownFlags.length ? `已知旗 ${knownFlags.map(c => ctx.name(c)).join('、')}；` : '') + reason;
          };
        return rec;
      };
      let exIdx = 0;
      for (const m of xMasks) {
        if (xKeptKeys.has(key(xDom, m))) continue;
        const rec = buildExcluded(xDom, m, yDom, yMasks, yConstants, yClue, `排除摆法 ${++exIdx}`);
        if (!rec) return null;
        excludedRecords.push(rec);
      }
      for (const m of yMasks) {
        if (otherKeptKeys.has(key(yDom, m))) continue;
        const rec = buildExcluded(yDom, m, xDom, xMasks, xConstants, xClue, `排除摆法 ${++exIdx}`);
        if (!rec) continue;
        excludedRecords.push(rec);
      }
      const sharedExact = br.sharedCounts.every(n => n === br.sharedCounts[0]) ? br.sharedCounts[0] : null;
      const longRunSet = new Set(longRun);
      const remainingRCells = [...new Set(br.Rmasks.flatMap(m =>
        domR.cells.filter((c, i) => ((m >> i) & 1) && !longRunSet.has(c))))].sort((a, b) => a - b);
      const sharedPhrase = api => sharedExact != null
        ? `${api.group(fact.cells)}中恰有 ${sharedExact} 颗雷`
        : `${api.group(fact.cells)}中至多有 ${fact.hi} 颗雷`;
      const targetPhrase = api => `${api.cell(target)} 必为${valText(targetVal)}`;
      const spec = {
        arrangementKind: 'shared-branch',
        reserved: [{ cells: fact.cells, color: ARR_GROUP_COLORS.shared }],
        describe(api, mode) {
          const lines = [];
          const rLabel = arrClueName(api, proof, R.cell);
          const oLabel = arrClueName(api, proof, O.cell);
          const blockNames = block.map(c => api.letter(c)).join('、');
          const runNames = longRun.map(c => api.letter(c)).join('、');
          lines.push(`${rLabel}的环上，已知旗 ${blockNames} 已连成 ${L} 雷段；读数的长段是 ${T}，只差 1 格。` +
            `这段只能从两端 ${api.letter(e)}、${api.letter(eOther)} 各补一格：补两端会连成 ${T + 1}，补零端仍是 ${L}，都不合读数。` +
            `所以两端恰有一格是雷。这一支假设 ${api.letter(e)} 是${val ? '雷' : '空'}，则 ${api.letter(eOther)} 必为${val ? '空' : '雷'}，` +
            `长 ${T} 段固定在 ${runNames}。` +
            (remainingRCells.length ? `这条线索其余的雷只能落在 ${remainingRCells.map(c => api.letter(c)).join('、')} 中。` : ''));
          lines.push(`${oLabel}在这一支共有 ${br.Omasks.length} 种局部摆法；逐一与${rLabel}的长段和单雷位置核对：` +
            `${rLabel}有 ${br.Rmasks.length} 种局部摆法，两边对得上的保留摆法共 ${keptRecords.length} 种，` +
            `其余 ${excludedRecords.length} 种排除。`);
          for (const rec of keptRecords) {
            const ctx = { mode, api, name: c => api.letter(c),
              conflictName: c => api.letter(c) + (arrKnownFlag(proof, c) ? '⚑' : ''),
              clue: c => api.clue(c) };
            const text = rec.detail(ctx);
            lines.push(text);
          }
          for (const rec of excludedRecords) {
            const ctx = { mode, api, name: c => api.letter(c),
              conflictName: c => api.letter(c) + (arrKnownFlag(proof, c) ? '⚑' : ''),
              clue: c => api.clue(c) };
            lines.push(rec.detail(ctx));
          }
          lines.push(`这一支保留下来的局部摆法里，${sharedPhrase(api)}，${targetPhrase(api)}。`);
          return {
            title: `${api.letter(e)} 是${val ? '雷' : '空'}时，${targetPhrase(api)}，${sharedPhrase(api)}`,
            lines,
          };
        },
        context: {
          kind: 'context', status: 'context', state, crop: branchCrop, localClues: [...localClues],
          targetCell: target,
        },
        groups: [
          { title: multiKept ? '保留的摆法（黄框=各摆法共同推出，蓝虚线=分支假设/本图取法）'
              : '保留的摆法（黄框=由这一支推出，蓝虚线=分支假设）',
            titleHtml: multiKept
              ? `保留的摆法（${View.regionToken('blue')}=共有区；黄框=各摆法共同推出；蓝虚线=分支假设/本图取法）`
              : `保留的摆法（${View.regionToken('blue')}=共有区；黄框=由这一支推出；蓝虚线=分支假设）`,
            titleText: '保留的摆法：', boards: keptRecords },
          ...(excludedRecords.length ? [{ title: '排除的摆法（红框=与另一线索冲突的格）',
            titleHtml: `排除的摆法（红框=与另一线索冲突的格）`,
            titleText: '排除的摆法：', boards: excludedRecords }] : []),
        ],
        legendText: '空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；绿框=目标；黄框=所有保留摆法共同推出；蓝虚线=分支假设或本图取法；红框=冲突。',
      };
      specs.push(spec);
      branchSummaries.push({ val, sharedExact, targetVal });
    }
    // Shared-structure conclusion (certificate op0).
    const sharedExactAll = branchSummaries.every(b => b.sharedExact === branchSummaries[0].sharedExact)
      ? branchSummaries[0].sharedExact : null;
    if (branchSummaries.some(b => b.sharedExact != null && b.sharedExact > fact.hi)) return null;
    const sharedSpec = {
      arrangementKind: 'shared-conclusion',
      reserved: [{ cells: fact.cells, color: ARR_GROUP_COLORS.shared }],
      describe(api, mode) {
        const lines = [];
        const rLabel = arrClueName(api, proof, R.cell);
        const blockNames = block.map(c => api.letter(c)).join('、');
        lines.push(`${rLabel}的环上，已知旗 ${blockNames} 已连成 ${L} 雷段；读数的长段是 ${T}，只差 1 格，` +
          `只能从两端 ${api.letter(e)}、${api.letter(eOther)} 中补一格。${api.letter(e)} 也同时被${arrClueName(api, proof, O.cell)}看到。`);
        lines.push(`按 ${api.letter(e)} 是雷、是空两类讨论（见前面两张卡），两类覆盖全部可能；` +
          `每一类保留下来的局部摆法里，${sharedExactAll != null
            ? api.group(fact.cells) + '中都恰有 ' + sharedExactAll + ' 颗雷'
            : api.group(fact.cells) + '中至多有 ' + fact.hi + ' 颗雷'}。`);
        lines.push(`所以${arrFactPhrase(api, fact)}。`);
        return { title: arrFactPhrase(api, fact), lines };
      },
      context: {
        kind: 'context', status: 'context', state, crop: branchCrop, localClues: [...localClues],
        targetCell: target,
      },
      groups: [],
      legendText: '空白格=未枚举未知（不当空）；?=已翻开安全格；⚑=已知雷；蓝区=共有区；绿框=目标。',
    };
    specs.push(sharedSpec);
    const op1Spec = arrWindowSpec(proof, state, op1, O, fact, first + 2, null, [O.cell]);
    if (!op1Spec) return null;
    specs.push(op1Spec);
    return specs;
  }

  function arrangementWallChainSpecs(proof, state, rule, first, opts, label) {
    if (!proof || proof.mode !== 'direct' || proof.root?.steps?.length !== 1 ||
        proof.total != null || proof.wall !== true) return null;
    if (!rule || rule.type !== 'wall-chain' || !Array.isArray(rule.ops) || rule.ops.length !== 2) return null;
    const [op0, op1] = rule.ops;
    const op0Kind = op0.kind;
    const op0Ok = (op0Kind === undefined || op0Kind === 'shared-structure' || op0Kind === 'shared-middle') &&
      Array.isArray(op0.from) && op0.from.length === 0 && op0.fact?.kind === 'count' &&
      op0.fact.lo === 0 && op0.fact.hi < op0.fact.cells.length && op0.fact.cells.length >= 2 &&
      Array.isArray(op0.clues) && op0.clues.length >= 1 && op0.clues.length <= 2;
    if (!op0Ok) return null;
    if (op0.clues.length === 1 && op0Kind !== undefined) return null;
    if (op0.clues.length === 2 && op0Kind === undefined) return null;
    const op1Ok = op1.kind === undefined && Array.isArray(op1.clues) &&
      op1.clues.length >= 1 && op1.clues.length <= 2 &&
      Array.isArray(op1.from) && op1.from.length === 1 && op1.from[0] === 0 &&
      op1.fact?.kind === 'count' && op1.fact.cells.length === 1 && op1.fact.lo === op1.fact.hi &&
      op1.fact.cells[0] === proof.target.cell && op1.fact.lo === proof.target.value;
    if (!op1Ok) return null;
    const checked = Core.WallChain.inspect(proof, state, rule);
    if (!checked || !checked.log || checked.log.length !== 2) return null;
    if (checked.log[0].run || checked.log[0].contact || checked.log[0].window ||
        checked.log[1].run || checked.log[1].contact || checked.log[1].window) return null;
    if (op0.clues.length === 2 && !checked.log[0].structure) return null;
    if (op0.clues.length === 1 && checked.log[0].structure) return null;
    const clues0 = op0.clues.map(id => proof.clues.find(c => c.cell === id));
    const clues1 = op1.clues.map(id => proof.clues.find(c => c.cell === id));
    if ([...clues0, ...clues1].some(c => !c)) return null;
    const allClueCells = [...new Set([...op0.clues, ...op1.clues])];
    const cropCells = [];
    for (const clue of [...clues0, ...clues1]) {
      const ring = E.wallRing(proof.N, proof.N, clue.cell);
      cropCells.push(clue.cell, ...ring.filter(c => c >= 0));
    }
    cropCells.push(...op0.fact.cells, ...op1.fact.cells);
    const crop = arrCropFor(proof, cropCells);
    if (!crop) return null;
    const specs = [];
    if (op0.clues.length === 1) {
      const clue0 = clues0[0];
      const upper = arrSingleUpperBoundSpec(proof, state, clue0, op0.fact, crop, [clue0.cell]);
      if (!upper) return null;
      specs.push(upper);
      if (op1.clues.length === 1) {
        const clue1 = clues1[0];
        const win = arrWindowSpec(proof, state, op1, clue1, op0.fact, first, crop, [clue1.cell]);
        if (!win) return null;
        specs.push(win);
      } else {
        const reasons = Core.WallChain.reasons(proof, state, op1, [op0.fact]);
        if (!reasons || reasons.length !== 2) return null;
        let arcInfo = null, impInfo = null;
        for (let i = 0; i < op1.clues.length; i++) {
          const clue = clues1[i];
          if (!clue) return null;
          for (const fact of reasons[i] || []) {
            if (!arcInfo && fact.kind === 'count' && fact.lo > 0) {
              const arc = arrArcSpec(proof, state, clue, fact, crop, [clue.cell]);
              if (arc) arcInfo = { ...arc, clue };
            }
            if (!impInfo && fact.kind === 'exclude') {
              const imp = arrImplicationSpec(proof, state, clue, fact, crop, [clue.cell]);
              if (imp) impInfo = { ...imp, clue };
            }
          }
        }
        if (!arcInfo || !impInfo) return null;
        specs.push(arcInfo.spec);
        const usedPairClues = [clue0.cell, arcInfo.clue.cell];
        const pair = arrPairSpec(proof, state, op1, op0.fact, first, arcInfo.fact, first + 1, usedPairClues, crop);
        if (!pair) return null;
        specs.push(pair.spec);
        specs.push(impInfo.spec);
        const reservedGroups = [
          { cells: op0.fact.cells, color: ARR_GROUP_COLORS.shared },
          { cells: pair.fact.cells, color: ARR_GROUP_COLORS.lower },
        ];
        const finalSpec = arrFinalTargetSpec(proof, state, op1, pair.fact, first + 2, impInfo,
          first + 3, reservedGroups, crop, op1.clues);
        if (!finalSpec) return null;
        specs.push(finalSpec);
      }
    } else {
      const shared = arrSharedBranchSpecs(proof, state, op0, op1, first, crop, allClueCells);
      if (!shared) return null;
      specs.push(...shared);
    }
    return specs;
  }

  function arrangementWallChainCards(proof, state, rule, first, opts, label) {
    const specs = arrangementWallChainSpecs(proof, state, rule, first, opts, label);
    if (!specs) return null;
    return arrEmitCards(proof, state, specs, first, opts);
  }

  // Shared presentation metadata from the actual local-arrangement specs.
  // Cases/refutation/implication come from the rendered card groups/boards
  // (implication only from an intermediate implication card), never from
  // branch-assumption wording or formal certificate branch counts.
  function inspectWallArrangementPresentation(proof, state) {
    if (!proof || !state) return null;
    const rule = proof.root?.steps?.[0]?.rule;
    let specs = null;
    try { specs = arrangementWallChainSpecs(proof, state, rule, 1, null, null); }
    catch (_) { specs = null; }
    if (!specs || !specs.length) return null;
    let boards = 0, kept = 0, excluded = 0, branchSpecs = 0;
    let implication = false, implicationCards = 0;
    const kinds = [];
    for (const spec of specs) {
      const kind = spec.arrangementKind || '';
      if (kind) kinds.push(kind);
      if (kind === 'shared-branch') branchSpecs++;
      if (kind === 'implication') { implication = true; implicationCards++; }
      for (const group of spec.groups || []) {
        for (const board of group.boards || []) {
          boards++;
          if (board.kind === 'excluded' || board.status === 'excluded') excluded++;
          else kept++;
        }
      }
    }
    return {
      enumeration: boards > 1 || branchSpecs > 1,
      cases: boards > 1 || branchSpecs > 1,
      refutation: excluded > 0,
      implication,
      arithmetic: false,
      attention: false,
      specCount: specs.length,
      boardCount: boards,
      keptBoards: kept,
      excludedBoards: excluded,
      branchSpecs,
      implicationCards,
      kinds,
    };
  }

  function wallChainCards(proof, state, rule, first, opts, label = labeler([])) {
    const arranged = arrangementWallChainCards(proof, state, rule, first, opts, label);
    if (arranged) return arranged;
    const checked = Core.WallChain.inspect(proof, state, rule);
    const clueMap = new Map(proof.clues.map(c => [c.cell, c]));
    [...new Set(rule.ops.flatMap(op => op.fact.cells))].sort((a,b) => a-b).forEach(c => label.of(c));
    const clueIds = [...new Set(rule.ops.flatMap(op => op.clues))];
    const runQuota = Core.inspectWallRunQuota(proof,state,rule);
    if (!runQuota) clueIds.sort((a,b)=>a-b);
    const reasons = checked.log.map(op => runQuota || op.kind === 'remainder' || op.structure || op.window || op.contact || op.run ? null :
      Core.WallChain.reasons(proof,state,op,op.from.map(j => rule.ops[j].fact)));
    // Reserve the original premise labels before introducing extra geometry.
    checked.log.forEach((op,i) => (op.account?.groups || reasons[i]?.flat() || []).forEach(f => f.cells.forEach(c => label.of(c))));
    return checked.log.map((op, i) => {
      const mentioned = new Set(), name = c => {
        mentioned.add(c);
        return opts ? (c === proof.target.cell ? '绿框' : label.of(c)) : cellName(proof.N, c);
      };
      const prev = op.from.map(j => rule.ops[j].fact);
      const quota = op.kind === 'remainder';
      const why = reasons[i];
      const structure = op.structure, use = op.window, contact=op.contact, run=op.run, lines = [];
      const title = (structure||contact?'子结构 · ':'')+wallFact(op.fact,name);
      let colors, insetClueBadges;
      const idText = id => opts ? '线索' + caseBadge(clueIds.indexOf(id)) : '线索 ' + cellName(proof.N, id);
      const useClue = clue => idText(clue.cell)+'「'+E.wallLabel(clue.value)+'」';
      if (contact) {
        lines.push(...contactLines(proof,contact,state,name,useClue,op.from.length?first+op.from[0]:null));
        colors=new Map([[contact.anchor,'mint'],[contact.through,'orange'],[contact.blocked,'orange'],
          ...op.fact.cells.map(c=>[c,'shared'])]);
        insetClueBadges=true;
      } else if (run) {
        const detail=wallRunWindowLines(run,op.fact,name,useClue,first);
        lines.push(...detail.lines);
        colors=detail.colors;
        insetClueBadges=true;
      } else if (structure) {
        lines.push('两条线索在共有格上的雷空必须一致。' +
          (structure.known.length?'已知旗计入各自的环，结论只数未定格。':''),
          ...structureLines(structure,state,name,idText));
        colors = new Map(op.fact.cells.map(c=>[c,'shared']));
        insetClueBadges = true;
      } else if (use) {
        const { id, length, kept, cap, room, flags, stages: [outside, overCap], limits:[limit] } = use;
        const target = name(op.fact.cells[0]), path = w => (w[0]>w.at(-1)?w.slice().reverse():w).map(name).join('–');
        const span = '长 '+length+' 段', list = cs=>cs.map(name).join('、');
        const quantity = limit.lo===limit.hi?'恰占 '+limit.lo:!limit.lo?'至多占 '+limit.hi:
          limit.hi===length?'至少占 '+limit.lo:'占 '+limit.lo+' 至 '+limit.hi;
        lines.push(idText(id)+'的'+span+'沿环取连续 '+length+' 格，避开已知空格，'+
          (use.only?'并盖住该环所有已知雷。':'段端不能紧贴已知雷。'),
          '用结论 '+(first+op.from[0])+'，'+(flags.length?'加上共有区的旗 '+list(flags)+'。':'')+
          (room && limit.lo?'其余段合计至多贡献 '+room+' 雷，':'')+
          span+'在 '+list(limit.cells)+' 中'+quantity+' 格。排除 '+
          outside.map(r=>path(r.span)+'（占 '+r.hits+' 格）').join('、')+'。');
        if (cap) {
          const group = (opts?'橙色的 ':'')+cap.cells.map(name).join('、');
          lines.push(idText(cap.id)+'全环共 '+cap.count+' 雷，'+(cap.known?'扣去 '+cap.known+' 颗已知雷，':'')+
            group+'中至多有 '+cap.need+' 雷。排除 '+overCap.map(r=>path(r.span)+'（占 '+r.hits+' 格）').join('、')+'。');
        }
        lines.push('保留 '+kept.map(path).join(' 或 ')+'。'+
          (op.fact.lo ? '每个保留窗都经过'+target+'，必为雷。' : use.ends.includes(op.fact.cells[0]) ?
            target+'在每个保留窗中都紧邻段端，必为空。' : target+'不在任何保留窗内，而所有雷都在这一段中，所以必为空。'));
        colors = new Map([...kept.flat().map(c=>[c,'mint']), ...(cap?.cells||[]).map(c=>[c,'orange'])]);
        insetClueBadges = true;
      } else if (quota) {
        const { flags, groups, rest, left } = op.account;
        groups.forEach(g => lines.push(idText(g.id) + '各段合计 ' + g.count + ' 颗雷，' +
          (g.known ? '扣掉 ' + g.known + ' 颗已知雷，' : '') + g.cells.map(name).join('、') +
          (g.known ? ' 中还需 ' : ' 中恰有 ') + g.need + ' 颗。'));
        lines.push('这些未定邻格互不重叠。从全盘 ' + proof.total + ' 颗扣去 ' + flags +
' 面旗和上述雷数，剩余 ' + rest.length + ' 格' + (rest.length <= 6 ? '（'+rest.map(name).join('、')+'）' : '') +
          '共有 ' + [proof.total,flags,...groups.map(g=>g.need)].join(' − ')+
          ' = ' + left + ' 颗雷。');
        if (left === rest.length || left === 0) lines.push('因此剩余格' + (left ? '必须全为雷。' : '全部为空。'));
        else if (op.fact.lo > 0 && op.fact.cells.length < rest.length)
          lines.push('其余 ' + (rest.length-op.fact.cells.length) + ' 格最多各放一颗，故' + title + '。');
        else lines.push('其中' + title + '。');
      } else if (runQuota) lines.push(runQuotaText(proof,state,runQuota,op,i,first,idText(op.clues[0]),name));
      else op.clues.forEach((id, k) => {
        const clause = idText(id) + wallClueWords(clueMap.get(id));
        const parts = localWallReasons(proof,state,clueMap.get(id),why?.[k] || [],name);
        lines.push(clause + (parts.length ? '：'+parts[0] : '')+'。', ...parts.slice(1).map(s => s+'。'));
      });
      const arithmetic = why && combineWallFacts([...why.flat(), ...prev], op.fact, name);
      if (arithmetic) {
        const ref = op.from.length > 1 ? op.from.map(j => '结论 '+(first+j)+'：'+wallFact(rule.ops[j].fact,name)+'。').join('') :
          op.from.length ? '用结论 '+(first+op.from[0])+(prev[0].kind === 'exclude' ? '：'+wallFact(prev[0],name)+'。所以' : '，') : '';
        lines.push(...(ref+arithmetic).split('\n'));
      }
      if (op.from.length && !arithmetic && !runQuota && !use && !contact && !run) {
        const refs = op.from.map(j => first + j);
        lines.push('结合结论 ' + refs.join('、') + '，' + title + '。');
      } else if (!quota && !structure && !use && !contact && !run && op.clues.length > 1 && !arithmetic) lines.push('合用这两个限制，' + title + '。');
      if (!opts) return { outcome: title, text: lines.join(' ') };
      // References keep the same letters from card to card; only the cells read
      // on this card get a badge. Only exact assignments paint a cell as solved.
      const after = state.slice(), end = i === rule.ops.length - 1;
      if (contact) after[contact.anchor]=MINE;
      if (run) for (const f of run.pins) after[f.cells[0]]=f.lo;
      const solved=end || !!run || checked.log.some(q=>q.contact && q.from.includes(i));
      if (solved) after[op.fact.cells[0]] = op.fact.lo;
      if (!use) prev.forEach(f => f.cells.forEach(c => mentioned.add(c)));
      const fig = renderFigure(proof, after, { ...opts, targetCell: proof.target.cell,
        newCells: solved ? new Set(op.fact.cells) : new Set(), useCells: new Set(op.clues),
        letters: new Map([...mentioned].filter(c => c !== proof.target.cell).map(c => [c, label.of(c)])),
        clueBadges: new Map(op.clues.map(c => [c, caseBadge(clueIds.indexOf(c))])),
        regionColors: colors || new Map(op.fact.cells.map(c => [c, 'blue'])), insetClueBadges,
        outlineUnmarkedLetters: true });
      return conclusionCard(fig, first + i, title, lines);
    });
  }

  const compass = ['左上','上','右上','右','右下','下','左下','左'];
  function wallPositionCards(proof,state,rule,first,opts) {
    const d=Positions.inspect(proof,state,rule),{s,r,locals,cells,target,log}=d;
    const lab=labeler([...cells,...log.flatMap(c=>c.steps.flatMap(({op:w})=>w.via==='support-set'?w.cells:w.via==='support-run'?[w.cell]:[]))]);
    const shown=new Set(), ids=locals.map(l=>l.clue.cell), usedClue=l=>'线索'+caseBadge(ids.indexOf(l.clue.cell))+'「'+E.wallLabel(l.clue.value)+'」'+
      (opts?'':' '+cellName(proof.N,l.clue.cell));
    const name=c=>{if(c<0)return '盘外';shown.add(c);
      return c===target.cell?(opts?'目标格 !':cellName(proof.N,c)):opts?lab.of(c):cellName(proof.N,c);};
    const site=c=>(c>=0&&state[c]===MINE?(proof.rows[c/proof.N|0][c%proof.N]==='F'?'旗 ':'已知雷 '):'')+name(c),list=cs=>cs.map(site).join('、'),path=cs=>cs.map(site).join('–');
    const openState=(c,st)=>c<0?SAFE:st[c];
    const barrier=c=>c<0?'盘边':c===s.clue.cell?'已翻开的「'+E.wallLabel(s.clue.value)+'」':
      (state[c]===SAFE?'已知空格 ':'本支的空格 ')+name(c);
    const side=c=>compass[s.ring.indexOf(c)]+'方', caseName=c=>side(c)+' '+name(c);
    const segmentIntro=(l,run)=>usedClue(l)+(run.completed.length?'扣去两端已空的 '+run.completed.map(path).join('、')+' 后，只剩':'要放')+'一段长 '+run.length+' 的雷。';
    // Explain why no contiguous interval fits, without listing layouts.
    function noRoom(l,room,flags,n){
      if(!flags.length)return '空位把环隔开，'+(room.length?'最长可用弧 '+path(room.reduce((a,b)=>a.length>=b.length?a:b))+' 也只有 '+Math.max(...room.map(p=>p.length))+' 格':'已没有可用格')+'，放不下长 '+n+' 段';
      const p=room.find(p=>flags.every(c=>p.includes(c)));
      if(!p)return '必须同段的 '+list(flags)+' 被空位隔在不同的弧上';
      if(p.length<n)return '含 '+list(flags)+' 的可用弧 '+path(p)+' 只有 '+p.length+' 格，放不下长 '+n+' 段';
      if(p.length===8){
        const gap=Math.max(0,...l.ring.map((_,i)=>{let k=0;while(k<8&&!flags.includes(l.ring[(i+k)&7]))k++;return k;}));
        return '要把 '+list(flags)+' 连在一段，环上最多只能绕开连续 '+gap+' 格，至少要占 '+(8-gap)+' 格，超过段长 '+n;
      }
      const i=Math.min(...flags.map(c=>p.indexOf(c))),j=Math.max(...flags.map(c=>p.indexOf(c)));
      return '必须同段的 '+name(p[i])+' 和 '+name(p[j])+' 之间只能走 '+path(p.slice(i,j+1))+'，需要 '+(j-i+1)+' 格，超过段长 '+n;
    }
    function covered(l,run,cell,val,st){
      const x=name(cell),lead=segmentIntro(l,run);
      if(run.length===1&&!run.completed.length&&run.flags.length&&!val)
        return usedClue(l)+'只需一雷，'+list(run.flags)+' 已占满，因此 '+x+' 为空。';
      if(run.windows.length===1){
        const p=run.windows[0],arc=run.room.find(a=>p.every(c=>a.includes(c)));
        if(run.length===1&&!run.flags.length){
          const ruled=l.ring.filter(c=>c>=0&&state[c]===UNK&&st[c]===SAFE);
          return lead+(ruled.length?'本支已知 '+list(ruled)+' 为空。':'')+'环上只剩 '+path(p)+' 能放雷，'+x+' 必为'+valText(val)+'。';
        }
        const why=run.flags.length?'沿环避开空格且盖住 '+list(run.flags):'在空格之间找连续 '+run.length+' 格';
        return lead+why+(arc&&arc.length===p.length?'，只有整条可用弧 ':'，能放的只有 ') +path(p)+'。'+x+(val?' 在段内，必为雷。':' 在段外，必为空。');
      }
      const room=[];
      for(const p of run.room){
        if(!val||!p.includes(cell)){room.push(p);continue;}
        const k=p.indexOf(cell);
        if(p.length===8)room.push([...p.slice(k+1),...p.slice(0,k)]);
        else room.push(...[p.slice(0,k),p.slice(k+1)].filter(a=>a.length));
      }
      const flags=val?run.flags:[...run.flags,cell];
      return lead+'雷段不必唯一定位。若 '+x+' 为'+valText(1-val)+'，'+noRoom(l,room,flags,run.length)+'。所以 '+x+' 必为'+valText(val)+'。';
    }
    function obstruction(l,g){
      if(g.kind==='long')return path(g.block)+' 已连成 '+g.block.length+' 雷，超过最长的 '+g.max+' 格';
      if(g.kind==='sealed')return path(g.sealed)+' 两端都已封住，只能是长 '+g.sealed.length+' 段，线索却没有这个段长';
      if(g.kind==='short')return noRoom(l,g.room,[],g.max);
      if(g.kind==='separated')return '可用的弧是 '+g.room.map(path).join('、')+'。每段至少占 '+g.n+' 格，同弧两段之间还要留一格空位；这些弧合计最多容纳 '+g.capacity+' 段这样的雷，但线索需要 '+g.need+' 段';
      if(g.kind==='no-window')return segmentIntro(l,g.open)+noRoom(l,g.open.room,g.open.flags,g.open.length);
      const req='共需 '+g.total+' 雷。',fixed=g.fixed.length?list(g.fixed):'没有已知雷';
      if(g.kind==='quota')return req+(g.need<0?fixed+' 已有 '+g.fixed.length+' 雷，超过总数':
        fixed+'，即使填满余下的 '+g.free.length+' 格也放不够');
      const ns=[...String(l.clue.value)].map(Number),max=Math.max(...ns),tooLong=g.runs.find(a=>a.length>max);
      const ink=g.fill?'可放雷的只剩 '+list([...g.fixed,...g.free])+'，必须全为雷。':
        fixed+' 已占满雷数，其余位置只能为空。';
      return req+ink+(tooLong?path(tooLong)+' 会连成 '+tooLong.length+' 雷，超过最长的 '+max+' 格':
        '沿环实际是 '+(g.runs.length?g.runs.map(a=>path(a)+'（长 '+a.length+'）').join('、'):'零段')+'，与要求的 '+ns.join('、')+' 不符');
    }
    const cards=[];
    function add(title,text,st,clues,focus,assumed=[],style='',bad=[]){
      if(!opts){cards.push({outcome:title,text});return;}
      const fig=renderFigure(proof,st,{...opts,newCells:new Set(style==='merge'?[target.cell]:[]),
        assumedCells:[...(opts.assumedCells||[]),...assumed],useCells:new Set(clues.map(l=>l.clue.cell)),
        clueBadges:new Map(clues.map(l=>[l.clue.cell,caseBadge(ids.indexOf(l.clue.cell))])),
        letters:new Map([...shown].filter(c=>c>=0&&c!==target.cell&&lab.map.has(c)).map(c=>[c,lab.of(c)])),
        regionColors:new Map(focus.filter(c=>c>=0).map(c=>[c,'blue'])),badCells:new Set(bad),insetClueBadges:true});
      shown.clear();
      const heading='第 '+(first+cards.length)+' 步：'+title,cond=style==='case';
      cards.push(cardHtml(fig,'<b class="pstep-title'+(cond?' pcase-title':'')+'">'+heading+'</b><br>'+text,cond?'pcase':''));
    }
    const clueTotal=E.wallCount(s.clue.value);
    add('按唯一余雷的位置分类',usedClue(s)+(d.flags.length?'共需 '+clueTotal+' 雷，扣去 '+list(d.flags)+' 后还差一雷':'只需一颗雷')+
      '。候选是'+cells.map(caseName).join('、')+'，恰有一格为雷。',state,[s],cells);
    for(const [i,c] of log.entries()){
      const st=state.slice(),conditional=new Set(cells);for(const cell of cells)st[cell]=Number(cell===c.key);
      const tag='情况'+caseBadge(i),cond=tag+'（假设）：雷在'+caseName(c.key);
      for(const [j,rec] of c.steps.entries()){
        const w=rec.op, l=locals.find(v=>v.clue.cell===w.clue);
        let title,text,focus=[],bad=[];
        if(w.via==='support-set'){
          const {run}=rec;
          const lead=segmentIntro(l,run),xs=list(w.cells);
          if(run.windows.length===1)text=lead+(run.flags.length?'必须盖住 '+list(run.flags)+'，':'避开本支空位，')+
            '这段只能在 '+path(run.windows[0])+'，所以 '+xs+' 都为'+valText(w.val)+'。';
          else text=w.cells.map(cell=>covered(l,run,cell,w.val,st)).join('');
          title=xs+' 都为'+valText(w.val);focus=w.cells;
          for(const cell of w.cells){st[cell]=w.val;conditional.add(cell);}
        }else if(w.via==='support-run'){
          const run=rec.run,k=l.ring.indexOf(c.key),x=name(w.cell),has=run.flags.includes(c.key);
          const lead=segmentIntro(l,run);
          const neighbors=k<0?[]:[l.ring[(k+7)&7],l.ring[(k+1)&7]],blocked=neighbors.find(c=>openState(c,st)===SAFE);
          if(has&&run.length===2&&!w.val&&!neighbors.includes(w.cell))
            text=lead+caseName(c.key)+' 已有雷，另一颗只能紧挨它。'+x+' 与它在这个环上不相邻，所以 '+x+' 为空。';
          else if(has&&run.length===2&&w.val&&neighbors.includes(w.cell)&&blocked!==undefined)
            text=lead+caseName(c.key)+' 的一侧被'+barrier(blocked)+'挡住，另一颗只能在 '+x+'。';
          else text=covered(l,run,w.cell,w.val,st);
          title=x+' 为'+valText(w.val);st[w.cell]=w.val;conditional.add(w.cell);focus=rec.kept.length===1?rec.kept[0]:[w.cell];
        }else if(w.via==='conflict'){
          const g=rec.why;
          text=usedClue(l)+'：'+obstruction(l,g)+'，所以雷不能在'+caseName(c.key)+'。';
          bad=g.block||g.runs?.find(a=>a.length>Math.max(...String(l.clue.value).split('').map(Number)))||[];
          focus=g.kind==='shape'?g.free:[];
          title='排除'+caseName(c.key);
        }else if(w.via==='run-cover'||w.via==='opposite-conflict'){
          text=rec.run?covered(l,rec.run,w.cell,w.val,st):usedClue(l)+'：若 '+name(w.cell)+' 为'+valText(1-w.val)+'，'+obstruction(l,rec.why)+'。因此 '+name(w.cell)+' 必为'+valText(w.val)+'。';
          title=name(w.cell)+' 必为'+valText(w.val);
          st[w.cell]=w.val;conditional.add(w.cell);focus=[w.cell];
        }else{
          const n=w.length,block=openState(rec.right,st)===SAFE?rec.block.slice().reverse():rec.block;
          const flip=block[0]!==rec.block[0],seg=flip?rec.path.slice().reverse():rec.path,stop=flip?rec.right:rec.left;
          const sizes=[...String(r.clue.value)].map(Number),tight=sizes.some(v=>v>=block.length&&v>rec.room.length);
          const why=path(block)+' 在'+usedClue(r)+'的环上相邻，'+(block.length===2&&sizes.includes(1)?'已经连成两雷，不能作单雷。':'已经连成 '+block.length+' 雷。')+
            (tight?'可用弧只有 '+rec.room.length+' 格，':'')+'它们只能属于长 '+n+' 段。';
          const where=block.length===n?'这段已经占满。':openState(stop,st)===SAFE?
            '一端被'+barrier(stop)+'挡住，只能向另一端延成 '+path(seg)+'。':
            '避开空位、两端不紧接其他雷，覆盖 '+list(block)+' 的长 '+n+' 段只能占 '+path(seg)+'。';
          text=why+where+(rec.reason==='separator'?name(target.cell)+' 紧接这段的端点，必须留空。':
            rec.reason==='spent'?'段内 '+n+' 雷加上 '+list(rec.used)+'，已用满 '+rec.total+' 雷，'+name(target.cell)+' 必空。':
            name(target.cell)+' 就在这段内，所以必为雷。');
          title=name(target.cell)+' 必为'+valText(target.value);
          for(const v of seg)if(state[v]===UNK){st[v]=MINE;conditional.add(v);}
          st[target.cell]=target.value;conditional.add(target.cell);focus=seg;
        }
        add(j?tag+'：'+title:cond,text,st,j?[l]:[s,l].filter((v,i,a)=>a.indexOf(v)===i),focus,[...conditional],j?'':'case',bad);
      }
    }
    const after=state.slice();after[target.cell]=target.value;
    const excluded=log.filter(c=>c.outcome==='conflict').map(c=>caseName(c.key));
    const live=log.filter(c=>c.outcome==='goal').map(c=>caseName(c.key));
    add('合并各情况：'+name(target.cell)+' 必为'+valText(target.value),(excluded.length?'先排除了'+excluded.join('、')+'。':'')+
      (live.length===1?'只剩'+live[0]+'，因此目标格为': '无论余雷在'+live.join('还是')+'，目标格都为')+valText(target.value)+'。',after,locals,[],[],'merge');
    return cards;
  }
  function wallFlagRelayCards(proof,state,rule,first,opts){
    if(rule.trailKind==='local-bounds')return wallLayoutCards(proof,state,rule,first,opts,Core.inspectWallFlagRelay(proof,state,rule));
    const {src,recv,cap,flag,target,log}=Core.inspectWallFlagRelay(proof,state,rule);
    const long=log.find(c=>c.steps[0].op.via==='anchor-cell'), via=log.find(c=>c.steps[0].op.via==='remaining-core');
    const bridge=via.steps[0].op.cell,strip=via.steps[0].strip,shared=via.steps.find(s=>s.op.via==='shared-run').path;
    const label=labeler([target.cell,long.steps[0].op.cell,bridge,flag,...strip.filter(c=>!shared.includes(c)),...shared]);
    const marks=new Set(), ids=[cap,recv,src].map(l=>l.clue.cell);
    const name=c=>{
      if(c<0)return '越界位';
      marks.add(c);
      if(c===target.cell)return opts?'目标格 !':'目标格 '+cellName(proof.N,c);
      const role=label.map.get(c);
      return role?(opts?role:role+cellName(proof.N,c)):cellName(proof.N,c);
    };
    const list=(cs,join='、')=>cs.map(name).join(join),clue=l=>'线索'+caseBadge(ids.indexOf(l.clue.cell))+
      (opts?'':' '+cellName(proof.N,l.clue.cell));
    const bits=(l,mask)=>l.ring.filter((c,k)=>c>=0 && mask&(1<<k));
    const rooted=(cs,at)=>cs.at(-1)===at?cs.slice().reverse():cs;
    const cards=[];
    function add(title,text,picture,used,colored,assumed,branch=null,kind=''){
      const number=first+cards.length;
      if(!opts){cards.push({outcome:title,text});return;}
      const colors=new Map(colored.filter(c=>c>=0).map(c=>[c,'blue']));
      if(branch){
        bits(src,branch.windows.inside).forEach(c=>colors.set(c,'blue'));
        bits(src,branch.windows.possible&~branch.windows.inside).forEach(c=>colors.set(c,'violet'));
      }
      const fig=renderFigure(proof,picture,{...opts,newCells:new Set(kind==='merge'?[target.cell]:[]),
        assumedCells:[...(opts.assumedCells||[]),...assumed],regionColors:colors,
        useCells:new Set(used.map(l=>l.clue.cell)),clueBadges:new Map(used.map(l=>[l.clue.cell,caseBadge(ids.indexOf(l.clue.cell))])),
        letters:new Map([...label.map].filter(([c])=>c!==target.cell&&(marks.has(c)||colors.has(c)))),
        ...(branch?{caseMarks:true,regionMarks:new Map([[flag,'长'+branch.key]])}:{})});
      const condition=kind==='case';
      cards.push(cardHtml(fig,'<b class="pstep-title'+(condition?' pcase-title':'')+'">第 '+number+' 步：'+title+'</b><br>'+text,condition?'pcase':''));
      marks.clear();
    }
    add('按旗 '+name(flag)+' 所在的雷段分类',clue(src)+'的段长是 '+src.lengths.join('、')+'。旗 '+name(flag)+
      ' 在环上只属于一段，因此它所在的段长只能是 '+log.map(c=>c.key).join(' 或 ')+'。分支图不落子。',state,[src],[flag],[]);
    for(const [i,c] of log.entries()){
      const picture=state.slice(),dashed=new Set(),tag='情况'+caseBadge(i);
      const condition=tag+'（假设）：旗 '+name(flag)+' 属于长 '+c.key+' 的雷段';
      function put(cell,val){if(state[cell]===UNK){picture[cell]=val;dashed.add(cell);}}
      c.fixed.forEach(f=>put(f.cell,f.val));
      for(const [j,s] of c.steps.entries()){
        const w=s.op, l=[src,recv,cap].find(l=>l.clue.cell===w.clue);
        let title,why,cs=[],used=[l];
        if(w.via==='anchor-cell'){
          const k=src.ring.indexOf(flag),neighbors=[src.ring[(k+7)&7],src.ring[(k+1)&7]];
          const closedSide=neighbors.find(v=>v<0||state[v]===SAFE);
          if(w.val===MINE&&neighbors.includes(w.cell)&&closedSide!==undefined)
            why=clue(src)+'的环上，旗 '+name(flag)+' 一侧是 '+name(closedSide)+'（空位），只能向 '+name(w.cell)+' 延伸。';
          else why=clue(src)+'的长 '+c.key+' 段须经过旗 '+name(flag)+'、避开空位，且两端不能接雷。顺时针只能从 '+
            list(c.windows.spans.map(p=>src.ring[p.start]))+' 起步；'+name(w.cell)+(w.val?'在这些段内。':'总在段端外。');
          title=name(w.cell)+' 为'+valText(w.val);cs=[w.cell,flag];put(w.cell,w.val);
        }else if(w.via==='remaining-core'){
          const flank=bits(src,c.windows.ends).filter(v=>state[v]===UNK);
          const arm=s.strip.filter(x=>!shared.includes(x));
          const arc=shared.includes(s.strip[0])&&arm.includes(s.strip.at(-1))?s.strip.slice().reverse():s.strip;
          const ix=arc.indexOf(w.cell);
          why=clue(src)+'中，'+(c.key===1?'旗 '+name(flag)+' 是单雷':list(s.closed,'–')+' 是旗所在的完整雷段')+
            '，两端留空'+(flank.length?'（'+list(flank)+' 为空）':'')+'。'+
            (s.completed.length>1?'还要扣去两端已空的 '+s.completed.filter(a=>!a.includes(flag)).map(a=>list(a,'–')).join('、')+'。':'')+'剩下长 '+w.length+' 的段只能放在 '+list(arc,'–')+
            '。'+(arc.length===w.length?'整条弧都要填满。':arc.length===w.length+1?'两种放法都经过 '+name(w.cell)+'。':
              '在 '+name(w.cell)+' 的两边分别只有 '+ix+' 和 '+(arc.length-ix-1)+' 格，不经过它就放不下。');
          title=name(w.cell)+' 为雷';cs=arc;put(w.cell,MINE);
        }else if(w.via==='closed-run'){
          const single=s.closed.length===1, block=list(s.closed,'–');
          const side=x=>name(x)+(x<0?'':ids.includes(x)?'（已翻开的线索格）':state[x]===SAFE?'（盘面已空）':'（本支为空）');
          why='换到'+clue(recv)+'的环上，'+block+(single?' 两侧':' 这段已知雷的两端外')+'是 '+s.ends.map(side).join(' 和 ')+
            '。两边都不能再接雷，因此 '+block+(single?(c.key===1&&s.closed[0]===flag?' 在这里也是单雷。':' 在这里是单雷。'):' 在这里已是完整的长 '+s.closed.length+' 段。');
          title=block+' 在'+clue(recv)+'中'+(single?'是单雷':'构成完整雷段');cs=[...s.closed,...s.ends];
        }else if(w.via==='shared-run'){
          const run=rooted(s.path,bridge),k=recv.ring.indexOf(bridge);
          const stop=[recv.ring[(k+7)&7],recv.ring[(k+1)&7]].find(v=>v<0||picture[v]===SAFE);
          const closed=s.completed.map(cs=>list(cs,'–')).join('、');
          why=clue(recv)+(closed?'扣掉完整雷段 '+closed+' 后，只剩':'只要求')+'一段长 '+s.length+' 的雷，必须盖住 '+list(s.flags)+'。'+
            (run[0]===bridge&&stop!==undefined?
              name(bridge)+' 的一端被 '+name(stop)+' 这个空位堵住，只能往另一端连放。':
              '沿 '+list(s.arc,'–')+' 取连续 '+s.length+' 格，要同时经过 '+list(s.flags)+'，起点只能是 '+name(s.arc[s.start])+'。');
          why+='逐格放回'+clue(src)+'：'+list(rooted(s.twin,bridge),'–')+' 在它的环上也连续，不属于已扣去的段，恰好占满剩下的长 '+s.length+' 段。';
          title='两环共用整段 '+list(run,'–');cs=run;used=[recv,src];run.forEach(v=>put(v,MINE));
        }else if(w.via==='cap-window'){
          const {run,eligible,condition}=s, pos=ws=>ws.length<=3?ws.map(p=>'〔'+list(p,'–')+'〕').join('、'):
            '从 '+list(ws.map(p=>p[0]))+' 之一顺时针起步';
          const single=eligible.length===1;
          why=clue(l)+(run.completed.length?'扣掉两端已空的 '+run.completed.map(p=>list(p,'–')).join('、')+' 后，只剩':'只要求')+
            '一段连续的 '+run.length+' 颗雷。避开空位'+(run.flags.length?'并盖住 '+list(run.flags)+' 上的已知雷':'')+
            '，可放的位置有：'+pos(run.windows)+'。本支 '+name(condition.cell)+' 为'+valText(condition.val)+
            '，所以这段雷必须'+(condition.val?'经过':'避开')+'该格，只剩 '+pos(eligible)+'。'+
            (single?'这一段'+(w.val?'经过':'不经过'):'这些位置全都'+(w.val?'覆盖':'避开'))+name(w.cell)+'。';
          title=name(w.cell)+' 必为'+valText(w.val);cs=single?eligible[0]:[condition.cell];put(w.cell,w.val);
        }else{
          const q=s.quota;
          why=clue(l)+'各段合计 '+l.total+' 颗雷。'+(q.mines.length?list(q.mines)+' 已占 '+q.mines.length+' 颗。':'')+
            (w.val?'还缺 '+q.need+' 颗，只剩 '+q.free.length+' 格未定，必须填满。':'雷数已满，其余邻格都为空。');
          title=name(w.cell)+' 必为'+valText(w.val);cs=q.mines;put(w.cell,w.val);
        }
        const head=j?tag+'的小结论：'+title:condition;
        if(!j)why+=title+'。'+(c.windows.spans.length>1?'紫区只是旗段可能延伸的位置。':'');
        add(head,why,picture,used,cs,[...dashed],c,j?'':'case');
      }
    }
    const after=state.slice();after[target.cell]=target.value;
    add('合并各情况：'+name(target.cell)+' 必为'+valText(target.value),'各支对目标格的结论相同，只确定这一格。',
      after,[src,recv,cap],[],[],null,'merge');
    return cards;
  }

  function wallLayoutCards(proof,state,rule,first,opts,relayInfo) {
    const info=relayInfo||Core.inspectWallCases(proof,state,rule), {a,b,part,log,conclusions}=info;
    const ax=rule.axis, flagAxis=ax.kind==='flag-length', mentioned=new Set();
    function flagLabels(){
      // Keep the goal, switching neighbor, anchor and relays stable under
      // rotation. Name incidental arc endpoints only after those proof roles.
      const trails=log.map(c=>c.steps.map(s=>s.w).filter(w=>w.cell!==undefined));
      const flip=trails.flat().find(w=>trails.some(ws=>ws.some(v=>v.cell===w.cell&&v.val!==w.val)));
      const relay=flip || trails[0].find(w=>w.cell!==rule.target.cell);
      return [rule.target.cell,relay?.cell,ax.flag,...trails.flat().map(w=>w.cell),
        ...log.flatMap(c=>c.steps.flatMap(s=>s.b?.geometry?.strip||[]))].filter(c=>c!=null);
    }
    const label=labeler(flagAxis?flagLabels():[...new Set([...a.ring,...(b?.ring||[])])].filter(c=>state[c]===UNK).sort((x,y)=>x-y));
    const name=c=>{if(flagAxis)mentioned.add(c);return opts&&label.map.has(c)?label.of(c):cellName(proof.N,c);};
    const cells=cs=>cs.map(name).join('、'), ks=m=>Array.from({length:8},(_,i)=>i).filter(i=>m & 1<<i);
    const pos=(l,k)=>l.ring[k]<0?compass[k]+'越界位':name(l.ring[k]);
    const positions=(l,mask)=>ks(mask).map(k=>pos(l,k)).join('、');
    const clues=[a,b,info.extra].filter(Boolean), clue=l=>'线索'+caseBadge(clues.indexOf(l))+
      (opts?'':' '+cellName(proof.N,l.clue.cell));
    const flags=ks(a.flag).map(k=>a.ring[k]);
    const rest=ks(a.free).map(k=>a.ring[k]), need=a.total-flags.length;
    const sector=ax.kind==='arc'?Array.from({length:ax.size},(_,j)=>a.ring[(ax.start+j)&7]):[];
    const title=(key)=>flagAxis?`${name(ax.flag)} 属于长 ${key} 的雷段`:ax.kind==='start'?`长 ${ax.length} 的雷段从${pos(a,key)}起`:
      ax.kind==='arc'?`${cells(sector)} 中有 ${key} 颗雷`:
        '其余雷位是'+positions(a,key&a.free);
    const cards=[],axisCells=flagAxis?[ax.flag]:ax.kind==='start'?[...part.groups.keys()].map(k=>a.ring[k]):ax.kind==='arc'?sector:rest;
    const add=(heading,body,picture,marked,used,assumed=[],published=[],conditional=false,branchView=null)=>{
      const slot=first+cards.length;
      if(!opts){cards.push({outcome:heading,text:body});return;}
      const colors=new Map(marked.map(c=>[c,'blue']));
      if(branchView?.optional)for(const cell of branchView.optional)colors.set(cell,'violet');
      const fig=renderFigure(proof,picture,{...opts,newCells:new Set(published),assumedCells:[...(opts.assumedCells||[]),...assumed],
        useCells:new Set(used.map(l=>l.clue.cell)),clueBadges:new Map(used.map(l=>[l.clue.cell,caseBadge(clues.indexOf(l))])),
        ...(branchView?{caseMarks:true,regionMarks:new Map([branchView.mark])}:{}),
        letters:new Map([...label.map].filter(([c])=>used.some(l=>l.ring.includes(c)) &&
          (!flagAxis||mentioned.has(c)||marked.includes(c)))),regionColors:colors});
      mentioned.clear();
      const head='第 '+slot+' 步：'+heading;
      cards.push(cardHtml(fig,'<b class="pstep-title'+(conditional?' pcase-title':'')+'">'+head+'</b><br>'+body,
        conditional?'pcase':''));
    };
    const quota=flagAxis?'':clue(a)+'的段长为 '+a.lengths.join('、')+'，合计 '+a.total+' 颗雷。'+
      (flags.length?cells(flags)+' 已插旗，':'')+cells(rest)+' 中还需 '+need+' 颗。';
    let split;
    if(flagAxis){
      split=clue(a)+'要求的雷段长度是 '+a.lengths.join('、')+'。'+name(ax.flag)+' 已知是雷，在这条线索的环上只属于一段，所以它所在段的长度只能是 '+
        [...part.groups.keys()].join(' 或 ')+'。';
    }else if(ax.kind==='start'){
      const open=a.free|a.flag, strips=[];
      for(let k=0;k<8;k++)if((open & 1<<k) && !(open & 1<<((k+7)&7))){
        const s=[];for(let j=k;open & 1<<(j&7);j++)s.push(pos(a,j&7));strips.push(s.join('、'));
      }
      const beside=ax.length===1?ks(open).filter(k=>a.flag & ((1<<((k+7)&7))|(1<<((k+1)&7)))):[];
      split=(strips.length?'被空位或边界隔开的连续可用格是'+strips.map(s=>'〔'+s+'〕').join('和')+'。':'八个环位首尾相连。')+
        (beside.length?'单雷两侧都要留空；'+beside.map(k=>pos(a,k)).join('、')+'紧邻已知雷，不能作单雷。':'')+
        '顺时针取连续 '+ax.length+' 格，两端必须留空，也不能把旗子当空位。只有'+
        [...part.groups.keys()].map(k=>pos(a,k)).join('、')+'能作起点；这个长度的雷段只有一段。';
    }else if(ax.kind==='arc'){
      const outside=rest.length-sector.length;
      split='取环上相连的 '+cells(sector)+'。区外还有 '+outside+' 个未定格，各至多一雷；区内有 '+sector.length+
        ' 格'+(sector.length>a.maxRun?'，长过最长雷段，不能全是雷':'')+
        (sector.length>a.maxGap?'，长过最长空隙（共 '+(8-a.total)+' 个空位，段间各须留一空），不能全空':'')+'。'+
        '结合还需的 '+need+' 颗，区内只能有 '+[...part.groups.keys()].join('、')+' 颗。';
    }else if(part.placements){
      const n=a.maxRun,s=Math.min(...a.lengths);
      const touching=[];
      for(let k=0;k<8;k++){
        const block=Array.from({length:n},(_,i)=>(k+i)&7);
        const beside=[(k+7)&7,(k+n)&7].filter(i=>a.flag&(1<<i));
        if(beside.length && block.every(i=>(a.flag|a.free)&(1<<i)))
          touching.push('〔'+block.map(i=>pos(a,i)).join('、')+'〕会接上旗 '+pos(a,beside[0]));
      }
      split='先沿环找能连放 '+n+' 颗雷的位置，两端留空；再在余下的位置连放 '+s+' 颗，并盖住尚未用到的旗子。'+
        (touching.length && touching.length<=2 ? touching.join('；')+'，至少连成 '+(n+1)+' 雷，不能作长 '+n+' 段。' : '')+
        part.placements.map(({run,choices})=>'长段占〔'+positions(a,run)+'〕时，短段只能占'+
          choices.map(m=>'〔'+positions(a,m)+'〕').join('或')+'。').join('');
    }else{
      const rejected=new Map();
      for(const {mask,lengths} of part.omit){
        const sig=lengths.join('、');if(!rejected.has(sig))rejected.set(sig,[]);
        rejected.get(sig).push('〔'+positions(a,mask&a.free)+'〕');
      }
      split='从这 '+rest.length+' 格选 '+need+' 格，顺着环读相连的雷（旗子也算）。'+
        [...rejected].map(([sig,choices])=>choices.join('或')+'会读成 '+sig+'，与线索不符。').join('')+
        '余下只有'+[...part.groups.keys()].map(key=>'〔'+positions(a,key&a.free)+'〕').join('、')+'。';
    }
    add('分尽情况：'+(flagAxis?'按已知雷 '+name(ax.flag)+' 所属的段长':ax.kind==='start'?'按长 '+ax.length+' 的雷段起点':ax.kind==='arc'?'按连续区域的雷数':'按剩余雷的位置'),
      quota+split+(flagAxis?'分支图不落子。':'以下各支仅是假设，不是落子。'),state,axisCells,[a]);

    function witness({w,b:bound,r},key,current){
      if(w.via==='condition')return '在该条件下，'+name(rule.target.cell)+'已由'+
        (ax.kind==='start'?'雷段及其两端的位置': '这一组雷位')+'确定为'+valText(rule.target.value)+'。';
      const {l,id}=bound, complement=id.endsWith('-rest'),base=id.replace(/-rest$/,'');
      const lead=clue(l), k=Number(base.split(':')[1]);
      if(flagAxis && id.startsWith('span:')){
        const g=bound.geometry,n=g.length,path=w=>Array.from({length:n},(_,i)=>l.ring[(w.start+i)&7]);
        const describe=ws=>ws.length<=2?ws.map(w=>'〔'+cells(path(w))+'〕').join(' 或 '):
          '从 '+ws.map(w=>pos(l,w.start)).join('、')+' 之一顺时针取 '+n+' 格';
        const why=g.role==='anchor'?'这段必须经过旗 '+name(ax.flag)+'。':
          g.role==='last'?(g.completed.length?'扣掉两端已空的 '+g.completed.map(cs=>'〔'+cells(cs)+'〕').join('、')+' 后，':'')+
            '只剩这一段'+(g.must.length?'，须覆盖 '+cells(g.must):'')+'。':
            (g.must.length?'已有相连雷块中的 '+cells(g.must)+' 放不进任何其他长度的段，必须被它覆盖。':'');
        let msg=lead+'要求长 '+n+' 的雷段。'+why+'顺环避开空位，两端不得接已有雷。';
        if(!g.windows.length)return msg+'没有位置容得下这段，本支排除。';
        msg+='候选位置：'+describe(g.windows)+'。';
        if(g.peer){
          const peer=clue(g.peer);
          for(const {w,mines,open} of g.rejected)msg+='若从 '+pos(l,w.start)+' 起，按这些物理格把段内记雷、两端记空，'+
            peer+(mines.length>g.peer.total?'中 '+cells(mines)+' 已有 '+mines.length+' 雷':'最多只有 '+open.length+' 个可用格'+(open.length?'（'+cells(open)+'）':''))+
            '，与合计 '+g.peer.total+' 雷矛盾。';
          if(!g.kept.length)return msg+'所有起点都不行，本支排除。';
          msg+='余下 '+describe(g.kept)+'。';
        }
        return msg+name(w.cell)+(w.val?' 在每个保留位置的段内，必为雷。':g.role==='last'?
          ' 不在任何余段内，必为空。':' 总紧接段端，必为空。');
      }
      if(flagAxis && bound.geometry){
        const g=bound.geometry, anchor=name(ax.flag), result=w.cells?cells(w.cells):name(w.cell);
        if(id==='other-core:'+g.length){
          const {length,strip}=g,n=strip.length;
          const j=strip.indexOf(w.cell);
          const flank=ks(g.span.ends).filter(k=>l.ring[k]>=0 && current[l.ring[k]]===UNK);
          const edge=flank.length?'（'+flank.map(k=>pos(l,k)).join('、')+' 须空）':'';
          const premise=key===1?anchor+' 是单雷，两侧留空'+edge:
            '经过 '+anchor+' 的长 '+key+' 雷段避开空位、两端不接雷，只能从'+pos(l,g.span.start)+'起，两端留空'+edge;
          if(w.cells){
            const starts=strip.slice(0,n-length+1);
            return lead+'中，'+premise+'。余下长 '+length+' 段只能沿 '+cells(strip)+' 放置。'+
              (starts.length===1?'整条弧都要填满':'能从 '+cells(starts)+' 起步；逐个起点数 '+length+' 格，每次都经过 '+result)+'，所以 '+result+' 都是雷。';
          }
          return lead+'中，'+premise+'。另一段长 '+length+' 的雷只能放在 '+cells(strip)+' 这 '+n+' 格中。'+
            (n===length?'整段必须填满':n===length+1?'从任一端放都经过 '+result:
              result+'两侧分别只有 '+j+' 格和 '+(n-1-j)+' 格，不经过它便放不下整段')+'，所以 '+result+' 是雷。';
        }
        if(id.startsWith('last-extension:')){
          return lead+'共需 '+l.total+' 颗雷，'+cells(g.mines)+' 已占 '+g.mines.length+' 颗，只剩一颗。'+
            (g.runs.every(cs=>cs.length===1)?'这些雷在环上都不相连':'已有雷尚未连成长 '+g.length+' 的段')+
            '；要凑出长 '+g.length+' 的雷段，最后一颗必须紧邻已有雷。'+result+'在这个环上与'+
            cells(g.mines)+'均不相邻，所以 '+result+' 为空。';
        }
        const f=l.ring.indexOf(ax.flag), sides=[(f+7)&7,(f+1)&7];
        if(id==='flag-end' && key===1) return lead+'中，'+anchor+'是单雷，环上紧邻它的格必须留空。'+
          result+'与它相邻，所以 '+result+' 为空。';
        const blocked=sides.find(i=>l.ring[i]<0||current[l.ring[i]]===SAFE);
        if(id==='flag-inside' && blocked!==undefined && sides.includes(l.ring.indexOf(w.cell)))
          return lead+'的环上，'+anchor+'两侧是 '+pos(l,blocked)+'（空位）和 '+result+'。长 '+key+
            ' 的雷段不能只占 '+anchor+'，只剩 '+result+' 这一侧可接，所以 '+result+' 是雷。';
        return '绕'+lead+'顺时针放长 '+key+' 的段，必须经过 '+anchor+'、避开空位，两端也不能是已知雷。起点只能在 '+
          g.spans.map(s=>pos(l,s.start)).join('、')+'；从这些起点数 '+key+' 格，'+result+
          (w.val?'始终在段内，所以是雷。':'始终紧接段端，所以为空。');
      }
      if(flagAxis && /^run:\d+$/.test(id) && !w.conflict && w.val===SAFE){
        const strip=Array.from({length:l.maxRun+1},(_,j)=>l.ring[(k+j)&7]);
        return lead+'环上 '+cells(strip)+' 是连续的 '+strip.length+' 格。'+cells(strip.filter(c=>current[c]===MINE))+
          ' 已是雷，最长雷段只有 '+l.maxRun+' 格，不能再接上 '+name(w.cell)+'，所以它为空。';
      }
      let why;
      if(base==='total')why=lead+'共需 '+l.total+' 颗雷。';
      else {
        const mask=complement?255^bound.mask:bound.mask, area=base==='arc'?cells(sector):
          Array.from({length:ks(mask).length},(_,j)=>pos(l,(k+j)&7)).join('、');
        if(base==='arc')why='本支在 '+area+' 中恰放 '+key+' 颗雷。';
        else if(base.startsWith('run:'))why=lead+'最长雷段只有 '+l.maxRun+' 格，从'+pos(l,k)+'起的连续 '+(l.maxRun+1)+
          ' 格（'+area+'）至多有 '+l.maxRun+' 颗雷。';
        else why=lead+'的 '+l.lengths.length+' 段雷之间各须留空，最多连续空 '+l.maxGap+' 格；'+
          area+' 连续 '+(l.maxGap+1)+' 格，至少有一颗雷。';
        if(complement)why+=lead+'共需 '+l.total+' 颗，因此这组之外'+
          (bound.lo===bound.hi?'恰需 '+bound.lo:w.conflict?r.max<bound.lo?'至少需 '+bound.lo:'至多容 '+bound.hi:
            w.val?'至少需 '+bound.lo:'至多容 '+bound.hi)+' 颗。';
      }
      const prefix=complement?'外侧':base==='total'?'环上':'这组内';
      // r is the reading BEFORE this inference; include conditional mines,
      // not just original flags, so capacity can be checked from the picture.
      const avail=r.free.length?'待定格只有 '+cells(r.free):'没有待定格';
      const counted=ks(bound.mask).map(k=>l.ring[k]).filter(c=>c>=0 && current[c]===MINE);
      const got=prefix+(counted.length?cells(counted)+' 已占 '+counted.length+' 颗':'已占 0 颗')+'，'+avail+'。';
      if(w.conflict)return why+got+(r.min>bound.hi?'已超过上限 '+bound.hi:'最多只能放 '+r.max+' 颗，达不到 '+bound.lo+' 颗')+'，本支排除。';
      return why+got+(w.val?'要达到 '+bound.lo+' 颗，待定格必须填满':'已达到上限 '+bound.hi+'，不能再放雷')+
        '，所以本支内'+name(w.cell)+'为'+valText(w.val)+'。';
    }
    function flagPicture(c,current,assumed,focus,eligible){
      const {inside,ends,possible}=c.windows, picture=current.slice(),dashed=new Set(assumed);
      for(const [mask,val] of [[inside,MINE],[ends,SAFE]])for(const k of ks(mask)){
        const cell=a.ring[k];
        if(cell>=0 && picture[cell]===UNK){picture[cell]=val;dashed.add(cell);}
      }
      const sites=mask=>ks(mask).map(k=>a.ring[k]);
      const active=eligible?eligible.reduce((m,w)=>m|w.run,0):possible;
      return {picture,dashed:[...dashed],marked:[...sites(inside),...focus],
        view:{mark:[ax.flag,'长'+c.key],optional:sites(active&~inside).filter(cell=>!relayInfo||picture[cell]===UNK)}};
    }
    for(const [j,c] of log.entries()){
      const current=state.slice(),assumed=[];let eligible=null;
      for(const {cell,val} of c.fixed){current[cell]=val;assumed.push(cell);}
      for(const [i,s] of c.steps.entries()){
        const w=s.w, head='情况'+caseBadge(j)+(i?'的小结论：'+(w.conflict?'本支排除':(w.cells?cells(w.cells):name(w.cell))+'为'+valText(w.val)):'（假设）：'+title(c.key));
        const pre=i?(flagAxis?'':'承接本支第 '+(first+cards.length-1)+' 步。'):ax.kind==='start'?
          '段内 '+cells(Array.from({length:ax.length},(_,d)=>a.ring[(c.key+d)&7]))+' 按此起点放雷'+
          (c.fixed.some(f=>!f.val)?'，两端的待定格 '+cells(c.fixed.filter(f=>!f.val).map(f=>f.cell))+' 留空':'')+'。':
          ax.kind==='layout'?'本支只在指定的位置放余雷，其他未定邻格留空。':'';
        const body=pre+witness(s,c.key,current)+(flagAxis && i===0 && c.windows.spans.length>1?
          '紫区仅标出这段雷可能延伸的位置，不代表整片有雷。':'');
        for(const cell of w.cells||(w.cell==null?[]:[w.cell])){current[cell]=w.val;assumed.push(cell);}
        if(s.b?.geometry?.role==='anchor')eligible=s.b.geometry.kept;
        const {picture,dashed,marked,view}=flagAxis?flagPicture(c,current,assumed,s.b?.geometry?.strip || (w.cell==null?[]:[w.cell]),eligible):
          {picture:current,dashed:assumed,marked:ax.kind==='arc'?sector:c.fixed.map(f=>f.cell),
            view:ax.kind==='arc'?{mark:[sector[0],'合'+c.key]}:null};
        const used=s.b?.geometry?.peer?[s.b.l,s.b.geometry.peer]:relayInfo?[s.b.l]:s.b&&s.b.l!==a?[a,s.b.l]:[a];
        add(head,body,picture,marked,used,dashed,[],i===0,view);
      }
    }
    const last=state.slice();for(const {cell,val} of conclusions)last[cell]=val;
    const result=assignmentTitle(conclusions,cells), surviving=log.flatMap((c,j)=>c.outcome==='goal'?[caseBadge(j)]:[]);
    const merged=flagAxis?(surviving.length===log.length?'各支结论一致。':'排除冲突支，保留情况'+surviving.join('、')+'。')+
      '只确定目标格。':'上述情况互斥且穷尽。未被排除的是情况'+
      surviving.join('、')+'；图上只标出这些分支共同确定的雷格、空格。';
    add('合并各情况：'+result,merged,last,[],clues,[],conclusions.map(f=>f.cell));
    return cards;
  }
  function wallPlanClaim(f,name) {
    if (f.kind==='run') return '长 '+f.length+' 的雷段在 '+f.cells.map(name).join('–')+' 内';
    if (f.kind!=='count' || f.cells.length===1) return wallFact(f,name);
    const sum=f.cells.map(name).join('+');
    return f.lo===f.hi ? sum+' = '+f.lo : !f.lo ? sum+' ≤ '+f.hi : f.hi===f.cells.length ? sum+' ≥ '+f.lo :
      f.lo+' ≤ '+sum+' ≤ '+f.hi;
  }
  function saturatedShapeReason(w,cs,name) {
    if (!w) return '';
    const ls=cells=>cells.map(name).join('、');
    const quota='若'+ls(cs)+(cs.length>1?'都':'')+'有雷，'+(w.known.length?'加上已知雷'+ls(w.known)+'，':'')+
      '全环 '+w.total+' 颗雷就已用满，其余环位必空。';
    if (w.runs.every(r=>r.length===1)) return quota+ls(w.runs.flat())+'沿环两两不相邻，凑不出要求的长 '+Math.max(...w.wanted)+' 雷段';
    return quota+'沿环只有'+w.runs.map(r=>r.map(name).join('–')+'（长 '+r.length+'）').join('、')+
      '，与要求的段长 '+w.wanted.join('、')+' 不符';
  }
  function wallPlanReason(proof,state,card,prev,name,clue) {
    const {fact:f,reason:r}=card, {cells}=f, [l]=card.clues.map(id=>proof.clues.find(c=>c.cell===id));
    const ls=cs=>cs.map(name).join('、'), strip=prev[0]?.cells, nm=()=>name(cells[0]);
    switch (r.kind) {
      case 'single-center': {
        const slack=r.arc.length-r.k;
        return clue(l)+'要求一段长 '+r.k+' 的雷，'+(r.otherMax?'其他连续弧最多只有 '+r.otherMax+' 格，':'')+
          '只有 '+r.arc.map(name).join('–')+' 这条连续弧容得下。'+
          (slack?'起点从弧端最多移动 '+slack+' 格，每种放法都经过 ':'整条弧都要填满，因此一定经过 ')+ls(cells)+'。';
      }
      case 'extend-block': return clue(l)+'要求的段长是 '+r.lengths.join('、')+'。'+ls(r.block)+' 已经占了连续 '+r.block.length+
        ' 格，只能属于长 '+r.length+' 段。一端'+(r.back<0?'已到盘边':name(r.back)+' 已空')+
        '，只能向另一端接成 '+r.line.map(name).join('–')+'，所以 '+ls(cells)+' 必为雷。';
      case 'stop-block': return r.line.map(name).join('–')+' 已凑满长 '+r.length+' 段，紧接它的 '+nm()+' 必须留空。';
      case 'fill-remainder': return clue(l)+'合计 '+r.total+' 雷，原有 '+ls(r.flags)+'，又确定 '+ls(r.grow)+' 有雷。'+
        (r.remaining===0?'雷数已满，所以 '+ls(cells)+' 全为空。':
          '还缺 '+r.remaining+' 雷，只剩 '+ls(cells)+' 未定，必须全部填满。');
      case 'outside-run': {
        const start=clue(l)+'只有一段长 '+r.k+' 的雷，'+name(r.anchor)+' 已知有雷。';
        return start+(r.k===2?'另一颗必须紧挨它，能接的环位只有 '+ls(r.near):
          '从它沿环向任一侧最多走 '+(r.k-1)+' 格，碰到空位或盘边就停；能到的其他位置只有 '+ls(r.near))+
          '。'+ls(cells)+' 不在这些位置中，因此'+(cells.length===1?'必':'全')+'为空。';
      }
      case 'no-neighbors': return clue(l)+'的雷都是单雷。'+ls(cells)+'在它的环上相邻，不能同时有雷。';
      case 'only-arc': {
        const ring=E.wallRing(proof.N,proof.N,l.cell);
        const outside=r.outside.map(g=>{
          if (g.length!==1) return ls(g)+'只有 '+g.length+' 格';
          const c=g[0], k=ring.indexOf(c), ns=[ring[(k+7)&7],ring[(k+1)&7]].filter(d=>d>=0&&state[d]!==SAFE);
          return name(c)+(ns.length===1?'一侧是空位，另一侧与'+ls(ns)+'之间的边已排除':
            ns.length?'与'+ls(ns)+'之间的边都已排除':'两侧都是空位');
        });
        return '沿'+clue(l)+'的环跳过空位（盘外也算空），雷段不能跨过前面排除的边。'+
          (outside.length?outside.join('；')+'。':'')+'只有连续的 '+ls(cells)+' 放得下长 '+f.length+' 段。';
      }
      case 'center': {
        const i=strip.indexOf(cells[0]);
        return nm()+'两侧分别只有 '+i+' 格和 '+(strip.length-i-1)+' 格，都放不下长 '+prev[0].length+
          ' 段，因此它必经过'+nm()+(strip.length===3&&i===1?'这个中间格':'')+'。';
      }
      case 'one-run': return clue(l)+'还要求一段长 '+r.short+' 的雷，两段间至少隔一空，一起放需要 '+
        (r.short+f.lo+1)+' 格。这条弧只有 '+cells.length+' 格，装下长段后不能再装另一段，因此弧内恰有 '+f.lo+' 雷。';
      case 'hits-edge': {
        const ring=E.wallRing(proof.N,proof.N,l.cell), isolated=ring.filter(c=>c>=0&&state[c]!==SAFE&&!r.edges.some(e=>e.includes(c)));
        return clue(l)+'要放单雷和两连雷。'+(isolated.length?ls(isolated)+'两侧都是空位。':'')+
          '能放两连雷的边只有 '+r.edges.map(e=>e.map(name).join('–')).join('、')+'，每条都经过'+ls(cells)+'中的至少一格。'+
          name(r.flag)+'已有雷，'+r.strip.map(name).join('–')+'又不能三连，所以这两格至多取一格。';
      }
      case 'independent': return ls([r.flag,...cells])+'在'+clue(l)+'的环上两两不相邻。单雷、两连雷各最多覆盖其中一格；'+
        name(r.flag)+'已占一格，余下两格合计至多一雷。';
      case 'complement': return clue(l)+'各段合计 '+r.total+' 雷，扣去弧内 '+prev[0].lo+' 雷，只剩'+ls(cells)+
        '分得 '+r.total+' − '+prev[0].lo+' = '+f.lo+' 雷。';
      case 'debit': return clue(l)+'共 '+r.total+' 雷，'+(r.flags.length?'扣去已知雷 '+ls(r.flags)+'，再':'')+
        '扣去'+ls(strip)+'的 '+prev[0].lo+' 雷，剩余未定格 '+ls(cells)+' 分得 '+
        [r.total,...(r.flags.length?[r.flags.length]:[]),prev[0].lo].join(' − ')+' = '+f.lo+' 雷。';
      case 'neighbor-quota': return wallFact(prev[0],name)+'。'+nm()+'在'+clue(l)+'的环上紧挨其中每一格，不能和任何一格同雷，所以必空。';
      case 'residual': return f.hi===0 ? '上限是 '+prev[0].hi+' 雷，已由'+ls(prev[1].cells)+'占满，'+ls(cells)+'只能为空。' :
        '组内需要 '+prev[0].lo+' 雷，'+ls(prev.slice(1).flatMap(p=>p.cells))+'已空，余下的'+ls(cells)+'必须全为雷。';
      case 'shared-limit': return clue(l)+(r.adjacentRun?'的每段雷都至少有两颗。'+nm()+'前后相邻的两格都在'+ls(strip)+'中，':'的环上，')+
        nm()+'为'+valText(1-f.lo)+'时，这组'+(r.upper?'至少':'至多')+'有 '+r.limit+' 雷，与前步界限矛盾。';
      case 'local': return clue(l)+wallClueWords(l)+'。'+localWallReasons(proof,state,l,[f],name,
        ()=>saturatedShapeReason(r.saturation,cells,name))[0]+'。';
      case 'single': return describeWall(proof,state,{cells:card.clues},clue,ls,name,cells.map(cell=>({cell,val:Number(f.lo>0)})));
      case 'combine': return combineWallFacts(prev,f,name) || '将前述限制按同一批格逐格对齐，'+nm()+
        '为'+valText(1-f.lo)+'时无法同时满足这些限制。';
      case 'agreement': return '两环在'+ls(r.shared)+'上的雷空必须逐格相同，相符的排布都给出此结论。';
      default: throw new Error('未知数墙展示理由 '+r.kind);
    }
  }
  function wallUnitCards(proof,state,step,cards,first,opts,label=labeler([])) {
    const writer=View.createProofWriter(proof),
      shown=WallReadable.render(proof,state,{...step,kind:'derive'},{first,writer})||
        WallEnumeration.render(proof,state,{...step,kind:'derive'},{first,writer});
    if(shown)return shown.cards.map(card=>opts
      ? writer.html(proof,[card],opts.assumedCells)
      : {outcome:card.title.replace(/<[^>]*>/g,''),text:card.text.replace(/<br\s*\/?>/g,' ').replace(/<[^>]*>/g,'')});
    const current=state.slice(), info=Core.inspectWall(proof,state,step.rule);
    // Seed with certified results, then shared cells, independently of which
    // card first mentions an extra site. Only the local subset gets a badge.
    for (const c of [...step.conclusions.map(g=>g.cell),...info.shared.slice().sort((a,b)=>a-b)]) label.of(c);
    const ids=proof.clues.map(c=>c.cell).sort((a,b)=>a-b);
    return cards.map((card,k)=>{
      const mentioned=new Set(), name=c=>{ mentioned.add(c); return opts?label.of(c):cellName(proof.N,c); };
      const clue=c=>opts?'线索'+caseBadge(ids.indexOf(c.cell)):'线索 '+cellName(proof.N,c.cell);
      const prev=card.from.map(i=>cards[i].fact), f=card.fact, outcome=wallPlanClaim(f,name);
      const refs=card.from.map((j,i)=>'结论 '+(first+j)+'（'+wallPlanClaim(prev[i],name)+'）');
      const text=(refs.length?'由'+refs.join('、')+'：':'')+wallPlanReason(proof,state,card,prev,name,clue);
      if (!opts) return {outcome,text};
      const news=new Set();
      if (f.kind==='count' && (f.hi===0 || f.lo===f.cells.length)) for (const c of f.cells) {
        const val=Number(f.lo>0);
        if (current[c]===UNK && step.conclusions.some(g=>g.cell===c && g.val===val)) { current[c]=val; news.add(c); }
      }
      const figure=renderFigure(proof,current,{...opts,newCells:news,insetClueBadges:true,
        useCells:new Set(card.clues),clueBadges:new Map(card.clues.map(id=>[id,caseBadge(ids.indexOf(id))])),
        letters:new Map([...mentioned].map(c=>[c,label.of(c)])),outlineUnmarkedLetters:true,
        regionColors:new Map([...(card.reason.kind==='outside-run'?card.reason.near.map(c=>[c,'mint']):[]),
          ...f.cells.map(c=>[c,'blue'])])});
      return conclusionCard(figure,first+k,outcome,text);
    });
  }
  function wallWindows(clue, ring, state, conclusions, name) {
    const lengths = [...String(clue.value)].map(Number), count = E.wallCount(clue.value);
    const maxGap = 8-count-(lengths.length-1);
    const at = k => ring[k & 7] < 0 ? SAFE : state[ring[k & 7]];
    const parts = [], stated = new Set();
    for (const {cell,val} of conclusions) {
      const k = ring.indexOf(cell), opposite = 1-val;
      const limit = val ? maxGap : Math.max(...lengths), min = val ? Math.min(...lengths) : 1;
      const what = val ? '空' : '雷', enter = val ? '雷段' : '空隙';
      const bound = val ? `共 ${8-count} 个空位，${lengths.length} 段雷之间各至少留一空，故最多连续空 ${limit} 格` :
        `最长雷段只有 ${limit} 格`;
      let line;
      for (let d=0; d<=limit && !line; d++) {
        const a = k-d, n = limit+1;
        if (Array.from({length:n},(_,i)=>i).every(i => i===d || at(a+i)===opposite))
          line = `从${compass[a & 7]}起顺时针 ${n} 格，除${name(cell)}外都已知为${what}，故${name(cell)}必为${valText(val)}。`;
      }
      // Starting anywhere in a gap, the next run starts at distance 1..limit.
      // Its first min cells overlap at every distance in [limit,min].
      for (let d=limit; d<=min && !line; d++) for (const dir of [1,-1]) {
        const a = (k-dir*d)&7;
        if (at(a)!==opposite) continue;
        line = `从${compass[a]}的${what}位${dir===1?'顺':'逆'}时针走，最迟第 ${limit} 格进入${enter}；${enter}至少长 ${min} 格，必覆盖第 ${d} 格，即${name(cell)}。`;
        break;
      }
      if (!line) return '';
      if (!stated.has(bound)) { parts.push(bound+'。'); stated.add(bound); }
      parts.push(line);
    }
    return parts.join('');
  }
  // Project the one-ring layouts onto starts of a required LENGTH, rather than
  // asking the reader to compare several full placements. Repeated lengths
  // must use distinct starts, so their multiplicity matters.
  function segmentWitness(clue, ring, masks, conclusions, name) {
    const lengths = [...String(clue.value)].map(Number), groups = [];
    for (const n of new Set(lengths)) {
      const starts = new Map(), copies = lengths.filter(v => v === n).length;
      for (let k=0; k<8; k++) {
        const bit = j => 1 << (j & 7);
        let run = 0; for (let j=0; j<n; j++) run |= bit(k+j);
        const sides = bit(k-1) | bit(k+n);
        if (masks.some(m => (m & run) === run && !(m & sides))) starts.set(k,run);
      }
      groups.push({ n, starts, copies });
    }
    const used = new Set(), lines = [];
    for (const {cell,val} of conclusions) {
      const b = 1 << ring.indexOf(cell);
      if (val === SAFE) {
        if (groups.some(g => [...g.starts.values()].some(m => m & b))) return '';
        groups.forEach(g => used.add(g));
      } else {
        const g = groups.find(g => [...g.starts.values()].filter(m => !(m & b)).length < g.copies);
        if (!g) return '';
        used.add(g);
      }
    }
    for (const {n,starts,copies} of used) lines.push('长 ' + n + ' 的' + (copies === 1 ? '雷段' : copies + ' 段雷') +
      '只能从' + [...starts.keys()].map(k => compass[k]).join('、') + (copies > 1 ? '中选 ' + copies + ' 个不同起点' : '起步') + '。');
    return '让各段避开空位、段间留空并覆盖旗子，沿环顺时针找起点：' + lines.join('') +
      ['都不在雷段的覆盖范围内','必被其中一段覆盖'].map((s,v) => {
        const cs = conclusions.filter(c => c.val === v);
        return cs.length ? cs.map(c => name(c.cell)).join('、') + s + '。' : '';
      }).join('');
  }
  function describeWall(proof, state, rule, nameClue, shared, name, conclusions) {
    const info = Core.inspectWall(proof, state, rule);
    const { layouts } = info;
    const clueText = layouts.map(({ clue }) => {
      const lengths = [...String(clue.value)];
      return lengths[0] === '0' ? `${nameClue(clue)}周围没有雷`
        : `${nameClue(clue)}周围有 ${lengths.length} 段雷${lengths.length === 1 ? '，长度为 ' + lengths[0]
          : '，长度分别为 ' + lengths.join('、')}`;
    }).join('；') + '。';
    if (layouts.some(l => !l.masks.length)) {
      return '矛盾：' + clueText + (layouts.length === 1 ? '当前盘面排不出这些雷段。'
        : `两条线索在${shared(info.shared)}找不到一致的雷位。`);
    }
    const [{ clue, ring, masks }] = layouts;
    const count = E.wallCount(clue.value), known = ring.filter(i => state[i] === MINE).length;
    const unknown = ring.filter(i => state[i] === UNK);
    if (count === known || count - known === unknown.length)
      return clueText + (count === known ? (known ? '周围的旗子已经占满雷数。' : '')
        : `还缺 ${count-known} 颗雷，只剩 ${unknown.length} 个未定邻格，必须全部填满。`) + describeCellConclusions(conclusions, name);
    if (clue.value >= 1 && clue.value <= 7) {
      const starts = masks.map(mask => compass.find((_, k) => mask & (1 << k) && !(mask & (1 << ((k+7)%8)))));
      return clueText + '沿环顺时针读，能放下整段雷' + (known ? '并盖住已知雷' : '') +
        '的起点只有' + starts.join('、') + '。' + describeCellConclusions(conclusions, name);
    }
    const minGaps = [...String(clue.value)].length;
    const cut = conclusions.every(c => c.val === SAFE) && [...String(clue.value)].every(d => d === '1') &&
      conclusions.map(c => {
        const i = ring.indexOf(c.cell);
        return [ring[(i+7)%8],ring[(i+1)%8]].find(j => state[j] === MINE);
      });
    if (cut && cut.every(c => c !== undefined))
      return clueText + '每颗都必须是单雷。' + [...new Set(cut)].map(name).join('、') +
        ' 已有雷，紧邻的环位不能再放雷。' + describeCellConclusions(conclusions, name);
    let text = clueText;
    const windows = wallWindows(clue, ring, state, conclusions, name);
    if (windows) return text + windows;
    if (count + minGaps === 8)
      text += `八个邻位恰好放 ${count} 颗雷和 ${minGaps} 个空位，沿环相邻两段之间恰好隔一格。`;
    const witness = masks.length > 1 && segmentWitness(clue, ring, masks, conclusions, name);
    if (witness) return text + witness;
    text += wallSpan(ring, state);
    const positions = masks.map(m => unknown.filter(c => m & (1 << ring.indexOf(c))));
    if (positions.length <= 3) {
      const locations = positions.map(cs => cs.map(name).join('、'));
      text += positions.length === 1 ? '余下的雷只能放在 ' + locations[0] + '。' :
        '余下的雷只能占据' + locations.map(s => '〔' + s + '〕').join('或') + '。';
    } else {
      const movable = unknown.filter(c => !conclusions.some(x => x.cell === c));
      text += `共有 ${masks.length} 种排法` + (movable.length ? '，雷位会变化的只有 ' + movable.map(name).join('、') : '') + '。';
      for (const val of [SAFE,MINE]) {
        const group = conclusions.filter(c => c.val === val).map(c => name(c.cell));
        if (group.length) text += group.join('、') + (val ? ' 每次都被雷段覆盖。' : ' 没有一次被雷段覆盖。');
      }
      return text;
    }
    return text + describeCellConclusions(conclusions, name);
  }

  function describePathQuota(rule, { source, clue, group, rest, ends, target, line }) {
    const { exact, remaining, m } = rule;
    const miss = remaining === 1 ? `避开${rest}` : `在${rest}中经过不足 ${remaining} 格`;
    const hit = remaining === 1 ? `经过${rest}中的一格` : `在${rest}中经过至少 ${remaining} 格`;
    const exceed = exact + 1 === rule.group.length ? `走遍${group}` : `在${group}中经过至少 ${exact + 1} 格`;
    return {
      intro: `由线索${source}，${group}恰有 ${exact} 颗雷。线索${clue}扣掉已知的 ${m} 颗雷和这 ${exact} 颗雷，${rest}与 ${target} 合计只剩 ${remaining} 颗雷。${line}由 [C] 八连通，${ends}之间必有雷路。下面按雷路经过蓝框区域的格数分类：`,
      cases: [
        `若${miss}，就必须${exceed}，超过线索${source}允许的雷数。`,
        `否则雷路${hit}，用完线索${clue}的余量。`,
      ],
      merge: `第一种情况不可能，第二种用完了线索${clue}的余量，因此 ${target} 必为空。`,
    };
  }

  function describeCluePathConflict(cf, ends, group, clue) {
    return `矛盾：由 [C] 八连通，${ends}之间必须有雷路。只数${group}，最省的雷路也至少要经过 ${cf.min} 格；但${clue}最多还容许 ${cf.clue.value - cf.m} 颗雷。`;
  }

  function pathSplitFrontier(N, state, reached) {
    const adj = buildAdj(N), frontier = new Set();
    for (const v of reached) {
      for (const u of adj[v]) if (state[u] !== SAFE && !reached.has(u)) frontier.add(u);
    }
    return frontier;
  }

  function pathSplitCaps(clues) {
    return clues.every(rc => rc.need === clues[0].need)
      ? `每组至多经过 ${clues[0].need - 1} 格`
      : clues.map((rc, i) => `组${caseBadge(i)}至多经过 ${rc.need - 1} 格`).join('、');
  }

  const hasPathCases = rule => isPathCaseSplit(rule) && (rule.type === 'path-quota' || rule.clues.length > 1);
  function hasExplicitCases(proof) {
    const steps=proof.root.steps;
    if (steps.some(s=>hasPathCases(s.rule) || s.rule?.type==='clue-layout-cases'&&!Count.layoutDecidesTarget(s.rule) || ['triple-pivot-cases','group-switch','clue-overlap-cases','group-count-cases','cell-count-cases','wall-layout-cases','wall-flag-relay-cases','wall-position-cases'].includes(s.rule?.type) ||
        (s.rule?.type==='liar-pair-quota' && s.rule.cases.length>1))) return true;
    return steps.some(s=>s.rule?.type==='liar-count-chain'||s.rule?.type==='resolve') && proofComplexity(proof).branches>0;
  }

  function minePairRef(a, b, assumedCells, name, targetCell) {
    if (!assumedCells.includes(a) && !assumedCells.includes(b)) return `已知雷 ${name([a])} 与 ${name([b])}`;
    const desc = c => (!assumedCells.includes(c) ? '已知雷'
      : c === targetCell ? '反设为雷的' : '假设为雷的') + ' ' + name([c]);
    return `${desc(a)} 与 ${desc(b)}`;
  }

  function mineSides(N, state, pair, skip = -1) {
    const comp = connComps(state, skip, buildAdj(N), state.length);
    const cells = [...state.keys()];
    return pair.map(end => cells.filter(i => comp[i] === comp[end]));
  }

  function renderDeriveCard(proof, step, stateBefore, assumedCells, regions, number, wallCards, wallLab) {
    const rule = step.rule, concl = step.conclusions;
    const stateAfter = stateBefore.slice();
    applyAssignments(stateAfter, step);
    const opts = {
      newCells: new Set(concl.map(c => c.cell)),
      assumedCells,
      targetCell: proof.target.cell,
      cutsetRegions: (regions || []).slice(),
    };
    const result = concl.map(c => c.cell);
    const outcome = nameGroup => assignmentTitle(concl, nameGroup);
    const numbered = (groups, describe, palette) =>
      groupedProofCard(proof, stateAfter, opts, number, groups, describe, palette, undefined, outcome);
    let text = '';
    if (rule.type === 'wall-position-cases') return wallPositionCards(proof,stateBefore,rule,number,opts).join('');
    if (rule.type === 'wall-flag-relay-cases') return wallFlagRelayCards(proof,stateBefore,rule,number,opts).join('');
    if (rule.type === 'wall-layout-cases') return wallLayoutCards(proof,stateBefore,rule,number,opts).join('');
    if (rule.type === 'wall-group-cover') return GroupCover.cards(proof,stateBefore,rule,number,opts,View).join('');
    if (rule.type === 'wall-overlap-fill') return wallOverlapFillCards(proof,stateBefore,rule,number,opts,wallLab).join('');
    if (rule.type === 'wall-run-transfer') return wallRunTransferCards(proof,stateBefore,rule,number,opts,wallLab).join('');
    if (rule.type === 'wall-chain') {
      return wallChainCards(proof, stateBefore, rule, number, opts, wallLab).join('');
    } else if (rule.type === 'wall-unit') {
      return wallUnitCards(proof,stateBefore,step,wallCards,number,opts,wallLab).join('');
    } else if (rule.type === 'liar-clue-unit') {
      const lab = labeler(concl.map(c => c.cell));
      opts.letters = lab.map;
      opts.useCells = new Set([rule.clue.cell]);
      const ctx = { N: proof.N, multi: proof.multi, liar: true, adj: buildAdj(proof.N) };
      text = describeLiarClue(ctx, rule.clue, Count.numericClueInfo(ctx, stateBefore, rule.clue), '圈出的线索') +
        '。' + describeCellConclusions(concl, c => `<b>${escHtml(lab.of(c))}</b>`);
    } else if (rule.type === 'liar-pair-unit') {
      text = renderLiarPair(proof, stateBefore, rule, opts);
    } else if (rule.type === 'liar-pair-quota') {
      const ctx = { N: proof.N, clues: proof.clues, multi: proof.multi, liar: proof.liar, adj: buildAdj(proof.N) };
      const info = Liar.inspectQuota(ctx, stateBefore, rule);
      const lab = labeler(info.covered.concat(info.projection?.rest ?? concl.map(c => c.cell)));
      opts.letters = lab.map;
      opts.clueBadges = new Map([rule.c1, rule.c2, rule.cap].map((c, i) => [c.cell, caseBadge(i)]));
      opts.insetClueBadges = true;
      opts.useCells = new Set(opts.clueBadges.keys());
      const colors = ['shared', 'orange', 'violet'];
      opts.regionColors = new Map([info.pair.shared, info.pair.a, info.pair.b]
        .flatMap((cells, i) => cells.map(c => [c, colors[i]])));
      const { title, intro, branches, close } = describeLiarPairQuota(ctx, info, ['线索①', '线索②', '线索③'],
        [regionToken('shared', '灰框'), regionToken('orange'), regionToken('violet')],
        cells => lettersList(cells, lab), '<br>');
      const sourceClues = new Map([...opts.clueBadges].filter(([cell]) => cell !== rule.cap.cell));
      const before = { ...opts, newCells: null, sharedCells: new Set(info.pair.shared), clueBadges: sourceClues,
        useCells: new Set(sourceClues.keys()) };
      const sourceFig = renderFigure(proof, stateBefore, before);
      const start = branches.length ? caseCard(sourceFig,number,'按公共区计数分类',[title,intro],'pquota') :
        conclusionCard(sourceFig, number, title, intro, 'pquota');
      const options = branches.length ? '<ol class="pcases">' + branches.map(({ title, text },i) => {
        const q=info.cases[i].shared, tags=caseRegion(info.pair.shared,'Σ='+q,proof.target.cell);
        const fig=renderFigure(proof,stateBefore,{...before,...tags});
        return '<li>'+caseCard(fig,number+i+1,'情况'+caseBadge(i)+'：'+title,
          '蓝框整区合计 '+q+(ctx.multi?' 点':' 颗雷')+'。<br>'+text,'pquota pcase')+'</li>';
      }).join('') + '</ol>' : '';
      const finish = renderFigure(proof, stateAfter, { ...opts, clueBadges: new Map([[rule.cap.cell, '③']]),
        useCells: new Set([rule.cap.cell]),
        regionColors: new Map(info.covered.map(c => [c, branches.length ? 'blue' : opts.regionColors.get(c)])) });
      return start + options + conclusionCard(finish, number + cardCount(step) - 1,
        outcome(cells => lettersList(cells, lab)), close, 'pquota');
    } else if (rule.type === 'liar-count-chain' || rule.type === 'liar-overlap-bound') {
      const ctx = { N: proof.N, clues: proof.clues, multi: proof.multi, liar: proof.liar, adj: buildAdj(proof.N) };
      return renderLiarCountChain(proof, ctx, rule, stateBefore, stateAfter, opts, number);
    } else if (rule.type === 'total-partition') {
      const ctx = { N: proof.N, multi: proof.multi, liar: proof.liar, wall: proof.wall, total: proof.total, adj: buildAdj(proof.N) };
      const info = totalPartitionInfo(ctx, stateBefore, rule.clue);
      opts.useCells = new Set([rule.clue.cell]);
      const groups = [info.local.cells, info.outside];
      return numbered(groups, name => describeTotalPartition(ctx, info, `圈出的线索 ${proof.wall ? E.wallLabel(rule.clue.value) : rule.clue.value}`, ...groups.map(name)) + '<br>' +
        groups.filter(g => result.includes(g[0])).map(g => `${name(g)}${g.length === 1 ? '必' : '全'}为${valText(stateAfter[g[0]])}。`).join(''));
    } else if (rule.type === 'weighted-clue-unit') {
      const readable=AlgebraView.weightedCapacityCard(proof,stateBefore,{kind:'derive',rule,conclusions:concl},number);
      if(readable)return readable.writer.html(proof,[readable.card],assumedCells);
      const [x] = concl;
      opts.letters = labeler([x.cell]).map;
      opts.useCells = new Set([rule.clue.cell]);
      const info = weightedInfo(proof.N, stateBefore, rule.clue, buildAdj(proof.N), { cell: x.cell, val: 1 - x.val });
      text = `若 <b>A</b> 为${valText(1 - x.val)}，${weightedReason(rule.clue, info)}，所以 <b>A</b> 必为${valText(x.val)}。`;
    } else if (rule.type === 'clue-unit') {
      const { m, u } = basicCounts(proof.N, stateBefore, rule.clue);
      opts.useCells = new Set([rule.clue.cell]);
      const rest = rule.clue.value - m;
      if (rule.partial) return numbered([result], name => `线索 ${rule.clue.value} 扣掉 ${m} 颗当前确定的雷，还需 ${rest} 颗雷，剩余有 ${u} 个未知邻格。<br>` +
        (rest ? `雷数恰好填满这些邻格，因此其中的${name(result)}有雷。` : `雷数已满足，因此其中的${name(result)}无雷。`));
      return numbered([result], name => `线索 ${rule.clue.value} 扣掉 ${m} 颗已知雷，还需 ${rest} 颗雷。<br>` +
        `${name(result)} 是剩下的 ${u} 个未知邻格${rest ? '，这 ' + rest + ' 颗雷恰好填满' : '，余量已用完'}，所以${rest ? '全为雷' : '全为空'}。`);
    } else if (rule.type === 'triple-unit') {
      opts.focusCells = new Set(rule.cells);
      opts.letters = labeler(rule.cells).map;
      text = `按 [T] 无三连，圈出的 ${cellsName(proof.N, rule.cells)} 不能全为雷。其中两格已知为雷，所以 ${cellName(proof.N, concl[0].cell)} 必为空。`;
    } else if (rule.type === 'quad-unit') {
      opts.quadTops = [rule.top];
      return numbered([result], name => `按 [Q]，方块 [1] 至少有一颗雷。另三格已知为空，所以 ${name(result)} 必为雷。`);
    } else if (rule.type === 'quad-diff-cover') {
      const cell = concl[0].cell;
      const info = quadDiffCoverInfo(proof.N, stateBefore, rule.c1, rule.c2, cell, rule.tops, buildAdj(proof.N));
      const { d, groups } = info;
      const lab = labeler([...d.A, cell, ...d.B, ...d.S]);
      const [first, second] = describeQuadDiffCover(info, cell, c => `<b>${escHtml(lab.of(c))}</b>`, '线索①', '线索②', '<br>');
      const clueBadges = new Map([[rule.c1.cell, '①'], [rule.c2.cell, '②']]);
      const sharedCells = new Set(d.S);
      const firstOpts = { ...opts, newCells: null, clueBadges, useCells: new Set(clueBadges.keys()) };
      const secondOpts = { ...opts, clueBadges: new Map([[rule.c1.cell, '①']]),
        useCells: new Set([rule.c1.cell]), quadTops: rule.tops };
      const details = { letters: lab.map, sharedCells, outlineUnmarkedLetters: true };
      const region = formulaRegions([d.A, d.B, d.S, [cell], ...groups].map(unitTerms), cell);
      const targetName = region.sum([cell]);
      const [firstColor, secondColor] = describeQuadDiffCover(info, cell, () => targetName,
        '线索①', '线索②', '<br>', region);
      const card = (state, base, id, title, text, oldText) => conclusionCard(renderFigure(proof, state, { ...base, ...region.figure }),
        id, title, text, 'pformula', formulaDetails(renderFigure(proof, state, { ...base, ...details }), oldText));
      return card(stateBefore, firstOpts, number, `${targetName} ≥ ${region.sum(d.A)}`, firstColor, first) +
        card(stateAfter, secondOpts, number + 1, `${targetName} 必为雷`, secondColor, second);
    } else if (rule.type === 'quad-quota') {
      const info = quadPackingInfo(proof.N, stateBefore, rule.clue, rule.tops, buildAdj(proof.N));
      opts.useCells = new Set([rule.clue.cell]);
      opts.quadTops = rule.tops;
      return numbered([...info.groups, result], name => `按 [Q]，编号方块的候选格 ${info.groups.map(name).join('、')} 各需要一颗雷。<br>` +
        `各组互不重叠，恰好用完线索 ${rule.clue.value} 剩下的 ${info.need} 颗雷，所以其余未知邻格 ${name(result)} 全为空。`);
    } else if (rule.type === 'quad-overlap-quota') {
      const info = quadOverlapInfo(proof.N, stateBefore, rule.source, rule.clue, rule.tops, buildAdj(proof.N));
      opts.useCells = new Set([rule.source.cell, rule.clue.cell]);
      opts.clueBadges = new Map([[rule.source.cell, '①'], [rule.clue.cell, '②']]);
      opts.quadTops = rule.tops;
      return numbered([info.shared, info.rest, ...info.groups], name =>
        `按 [Q]，编号方块的候选格 ${info.groups.map(name).join('、')} 各需一颗雷，先占掉线索①的 ${info.groups.length} 颗。<br>` +
        `两条线索的共有格 ${name(info.shared)} 至多还有 ${info.need} − ${info.groups.length} = ${info.limit} 颗雷。线索②还需 ${info.r2} 颗雷，所以它的独有格 ${name(info.rest)} 全为雷。`,
        ['shared', ...FORMULA_COLORS.filter(c => c !== 'shared')]);
    } else if (rule.type === 'quad-joint-quota') {
      const { first, second, p, q } = quadJointInfo(proof.N, stateBefore, rule.source, rule.clue, rule, buildAdj(proof.N));
      const firstOpts = { ...opts, newCells: null, useCells: new Set([rule.source.cell]),
        clueBadges: new Map([[rule.source.cell, '①']]), groupRegions: p.groups, routeSets: first.groups };
      const secondOpts = { ...opts, useCells: new Set([rule.clue.cell]),
        clueBadges: new Map([[rule.clue.cell, '②']]), groupRegions: [first.shared, ...q.groups], routeSets: second.groups };
      const pUsed = p.groups.length ? `，紫框合计至少占 ${p.groups.length} 颗` : '';
      const qUsed = q.groups.length ? `，另外的紫框合计至少占 ${q.groups.length} 颗` : '';
      const palette = ['shared', ...FORMULA_COLORS.filter(c => c !== 'shared')];
      return groupedProofCard(proof, stateBefore, firstOpts, number, [first.shared, ...first.groups], name =>
        `按 [Q]，蓝框和橙框各是一组需要一雷的候选格。<br>线索①还需 ${p.need} 颗雷${pUsed}，两组独有格合计至多一雷，所以共有格 ${name(first.shared)} 至少有一颗雷。`,
        palette, undefined, name => `${name(first.shared)} 至少有 1 颗雷`) +
        groupedProofCard(proof, stateAfter, secondOpts, number + 1, [first.shared, second.shared, second.wings, ...second.groups], name =>
          `线索②还需 ${q.need} 颗雷；结论 ${number} 的 ${name(first.shared)} 至少占一颗${qUsed}。<br>这一步的蓝框和橙框合计至多一雷，但各需一雷。这颗雷只能在共有格 ${name(second.shared)}，独有格 ${name(second.wings)} 全为空。`,
          palette, undefined, outcome);
    } else if (rule.type === 'total-unit') {
      const { m, u } = basicCounts(proof.N, stateBefore);
      const rest = rule.total - m;
      return numbered([result], name => `按 [R]，全盘 ${rule.total} 颗雷，扣掉 ${m} 颗已知雷，还剩 ${rest} 颗。<br>` +
        `${name(result)} 是剩下的 ${u} 个未知格，所以${rest ? '全为雷' : '全为空'}。`);
    } else if (rule.type === 'conn-cut') {
      const { cell, pair: [a, b] } = rule;
      const sides = mineSides(proof.N, stateBefore, [a, b], cell);
      opts.focusCells = new Set([a, b]);
      return numbered([...sides, result], name => {
        const end = c => `${assumedCells.includes(c) ? '含假设雷' : '含已知雷'}的 ${name(sides[c === a ? 0 : 1])}`;
        return `若 ${name(result)} 为空，${end(a)} 与 ${end(b)} 就没有通路。<br>按 [C]，两边的雷必须连通，所以 ${name(result)} 必为雷。`;
      });
    } else if (rule.type === 'clue-cut') {
      const { cell: x, S, anchor } = rule;
      opts.useCells = new Set([rule.clue.cell]);
      opts.groupRegions = (opts.groupRegions || []).concat([S]);
      if (anchor != null) opts.focusCells = new Set([anchor]);
      const need = rule.clue.value - rule.m;
      const outside = rule.u - S.length;
      return numbered([S, result, anchor == null ? [] : [anchor]], name => {
        const dest = anchor == null ? '其他已知雷' : `${assumedCells.includes(anchor) ? '假设为雷的' : '已知雷'} ${name([anchor])}`;
        const gate = name(result);
        const route = S.includes(x) ? `若这颗雷不在 ${gate}，它要连到` : '这颗雷要连到';
        return `线索 ${rule.clue.value} 还需 ${need} 颗雷。组外只有 ${outside} 个未知邻格，所以 ${name(S)} 至少有一颗雷。<br>` +
          `${route}${dest}，必须经过 ${gate}。按 [C]，${gate} 必为雷。`;
      });
    } else if (rule.type === 'clue-overlap-unit') {
      opts.useCells = new Set([rule.source.cell, rule.clue.cell]);
      opts.clueBadges = new Map([[rule.source.cell, '①'], [rule.clue.cell, '②']]);
      if (rule.need === 1) opts.groupRegions = [rule.S];
      return numbered([rule.S, result], name =>
        `由线索①，共有格 ${name(rule.S)} 至少有 ${rule.need} 颗雷。<br>这恰好用完线索②扣掉 ${rule.m} 颗已知雷后的余量，所以其余未知邻格 ${name(result)} 全为空。`,
        ['shared', ...FORMULA_COLORS.filter(c => c !== 'shared')]);
    } else if (rule.type === 'path-quota') {
      const [a, b] = rule.pair;
      opts.useCells = new Set([rule.source.cell, rule.clue.cell]);
      opts.clueBadges = new Map([[rule.source.cell, '①'], [rule.clue.cell, '②']]);
      opts.routeSets = [rule.group, rule.rest];
      opts.newCells = null;
      return groupedProofCard(proof, stateBefore, opts, number, [rule.group, rule.rest, result, [a], [b]], name =>
        describePathQuota(rule, {
          source: '①', clue: '②', group: name(rule.group), rest: name(rule.rest), target: name(result),
          ends: minePairRef(a, b, assumedCells, name, proof.target.cell), line: '<br>',
        }), undefined, '逐格核对路径', outcome, {after:stateAfter,
          cases:[{...caseRegion(rule.rest,'路<'+rule.remaining,proof.target.cell),routeSets:[rule.group],
            useCells:new Set([rule.source.cell]),clueBadges:new Map([[rule.source.cell,'①']])},
          {...caseRegion(rule.rest,'路≥'+rule.remaining,proof.target.cell),routeSets:[[],rule.rest],
            useCells:new Set([rule.clue.cell]),clueBadges:new Map([[rule.clue.cell,'②']])}],
          merge:{assumedCells,targetCell:proof.target.cell,newCells:new Set(result)}});
    } else if (rule.type === 'path-split') {
      const [a, b] = rule.pair;
      opts.useCells = new Set(rule.clues.map(rc => rc.cell));
      opts.clueBadges = new Map(rule.clues.map((rc, i) => [rc.cell, caseBadge(i)]));
      opts.routeSets = rule.clues.map(rc => rc.outside || []);
      if (rule.reachable) {
        opts.pathReached = new Set(rule.reachable);
        opts.pathFrontier = pathSplitFrontier(proof.N, stateBefore, opts.pathReached);
      }
      const split = hasPathCases(rule);
      if (split) opts.newCells = null;
      return groupedProofCard(proof, split ? stateBefore : stateAfter, opts, number, [...opts.routeSets, result, [a], [b]], name => {
        const target = name(result);
        const cover = rule.reachable ? `若${pathSplitCaps(rule.clues)}，从 ${name([a])} 只能到带蓝顶线的格子，抵达不了 ${name([b])}。白色虚线标出边界。<br>` : '';
        if (rule.clues.length === 1) {
          const [rc] = rule.clues;
          return `按 [C]，${minePairRef(a, b, assumedCells, name, proof.target.cell)} 之间必有雷路。<br>${cover}` +
            `雷路因此必须在 ${name(rc.outside)} 经过至少 ${rc.need} 格，用完线索①的余量，故 ${target} 必为空。`;
        }
        return {
          intro: `按 [C]，${minePairRef(a, b, assumedCells, name, proof.target.cell)} 之间必有雷路。各组是线索除 ${target} 外的未知邻格，重合格仍计入各组。<br>${cover}至少有一种情况成立；分支图中的“路”是经过蓝框区域的格数。`,
          cases: rule.clues.map((rc, i) =>
            `雷路在 ${name(rc.outside)} 经过至少 ${rc.need} 格，用完线索${caseBadge(i)}的余量。`),
          merge: `每种情况都用完了一条线索的余量，因此 ${target} 必为空。`,
        };
      }, undefined, '逐格核对路径', outcome, split && {after:stateAfter,
        cases:rule.clues.map((rc,i)=>({...caseRegion(rc.outside,'路≥'+rc.need,proof.target.cell),
          routeSets:rule.clues.map((g,j)=>i===j?g.outside:[]),useCells:new Set([rc.cell]),
          clueBadges:new Map([[rc.cell,caseBadge(i)]])})),
        merge:{assumedCells,targetCell:proof.target.cell,newCells:new Set(result)}});
    } else if (rule.type === 'conn-gate-quota') {
      if (Array.isArray(rule.quotas)) {
        const coreG = rule.core;
        const residuesG = rule.gates.map(g => g.residual);
        const clueIndexG = new Map((proof.clues || []).map((c, i) => [c.cell, i]));
        const badgeForCellG = cell => {
          const i = clueIndexG.get(cell);
          return Number.isInteger(i) ? caseBadge(i) : '';
        };
        const clueNameG = c => `线索${badgeForCellG(c.cell) || ' ' + cellName(proof.N, c.cell)}`;
        const witnessClueRefsG = w => w?.kind === 'clue-clue'
          ? [w.clue1, w.clue2]
          : w?.clue ? [w.clue] : [];
        const refCellsG = new Set([
          ...rule.quotas.map(q => q.cell),
          ...(rule.pins || []).map(p => p.clue && p.clue.cell),
          ...rule.gates.flatMap(g => witnessClueRefsG(g.witness).map(c => c && c.cell)),
        ].filter(Number.isInteger));
        opts.useCells = refCellsG;
        opts.clueBadges = new Map([...refCellsG].map(cell => [cell, badgeForCellG(cell)]).filter(([, badge]) => badge));
        opts.focusCells = opts.focusCells || new Set();
        opts.groupRegions = (opts.groupRegions || []).concat(residuesG);
        for (const g of rule.gates) {
          const w = g.witness || {};
          if (w.kind === 'known') { opts.focusCells.add(w.a); opts.focusCells.add(w.b); }
          else if (w.kind === 'clue') { opts.focusCells.add(w.b); opts.groupRegions.push(w.cells); }
          else if (w.kind === 'clue-clue') { opts.groupRegions.push(w.cells1, w.cells2); }
        }
        const witnessGroupsG = rule.gates.flatMap(g => {
          const w = g.witness || {};
          if (w.kind === 'known') return [[w.a], [w.b]];
          if (w.kind === 'clue') return [w.cells || [], [w.b]];
          if (w.kind === 'clue-clue') return [w.cells1 || [], w.cells2 || []];
          return [];
        }).filter(cells => cells.length);
        const targetCellG = Number.isInteger(rule.target) ? rule.target : coreG[coreG.length - 1];
        // 多格核拆成单格组注册，正文才能单独点名被钉空的核格与目标格。
        const coreGroupsG = coreG.map(c => [c]);
        return numbered([...coreGroupsG, ...residuesG, ...witnessGroupsG], name => {
          const firstGateWord = '<a class="proof-wiki-link" href="proof-wiki.html#conn-gate-quota" target="_blank" rel="noopener noreferrer">窄口</a>';
          const gateWord = i => i === 0 ? firstGateWord : '窄口';
          const gatesHtml = rule.gates.map((g, i) => `${gateWord(i)}${caseBadge(i)} ${name(g.cells)}`).join('；');
          const witnessesHtml = rule.gates.map((g, i) => {
            const w = g.witness || {};
            const title = `窄口${caseBadge(i)}（${name(g.cells)}）`;
            if (w.kind === 'known') return `${title}隔开两颗已知雷 ${name([w.a])}、${name([w.b])}，而 [C] 要求它们连通，所以这个窄口含雷。`;
            if (w.kind === 'clue') {
              const cnt = resolveWitnessCounts(proof.N, stateBefore, w.clue, w.cells, g.cells, w.need, w.outside);
              return `${title}把候选区 ${name(w.cells)} 与已知雷 ${name([w.b])} 分开；${clueNameG(w.clue)}还需 ${cnt.need} 雷，差额雷只能在候选区或窄口，而候选区的雷要连到已知雷也必须经过窄口，所以窄口含雷。`;
            }
            if (w.kind === 'clue-clue') {
              const cnt1 = resolveWitnessCounts(proof.N, stateBefore, w.clue1, w.cells1, g.cells, w.need1, w.outside1);
              const cnt2 = resolveWitnessCounts(proof.N, stateBefore, w.clue2, w.cells2, g.cells, w.need2, w.outside2);
              const sidePhrase = (clue, cells, cnt) =>
                `${clueNameG(clue)}还需 ${cnt.need} 雷，候选区 ${name(cells)} 与窄口之外只剩 ${cnt.outside} 个邻格，故窄口为空时该区必出雷`;
              return `${title}两侧候选区 ${name(w.cells1)}、${name(w.cells2)}：${sidePhrase(w.clue1, w.cells1, cnt1)}；` +
                `${sidePhrase(w.clue2, w.cells2, cnt2)}。[C] 要求这两颗雷连通，而删掉该窄口后两侧互不连通，雷路只能经过窄口，所以窄口含雷。`;
            }
            return `${title}是图上的分隔组。`;
          }).join('<br>');
          const quotaNames = rule.quotas.map(clueNameG).join('、');
          const k = rule.gates.length, cap = rule.cap;
          let pinHtml = '';
          if (Array.isArray(rule.pins) && rule.pins.length) {
            const parts = rule.pins.map(p => {
              const cc = (proof.clues || []).find(c => c.cell === p.clue?.cell && c.value === p.clue?.value) || p.clue;
              const cnt = basicCounts(proof.N, stateBefore, cc);
              return `${clueNameG(p.clue)}读数 ${cc.value}，邻格已有 ${cnt.m} 颗旗雷、线索已满，故其未知邻格 ${name([p.cell])} 安全`;
            });
            pinHtml = `${parts.join('；')}；这些正是公共部分中除 ${name([targetCellG])} 外的格子，因此公共部分里的雷只能是 ${name([targetCellG])}。<br>`;
          }
          return `先看纯图结构：${gatesHtml} 都是删除后会切断两侧的分隔组。<br>${witnessesHtml}<br>于是每个窄口至少含一颗雷。<br>` +
            `这 ${k} 个窄口的公共部分是 ${name(coreG)}。若公共部分没有雷，每个窄口就只能依靠自己的独有残组；这些残组互不重叠，因此 ${k} 个窄口需要 ${k} 颗不同的雷。<br>` +
            `但所有残组都落在${quotaNames}的未知邻格中，联立各线索的剩余名额与邻格重叠后，残组并集至多容纳 ${cap} 颗雷，立刻放不下 ${k} 颗。这个分支马上矛盾，所以公共部分至少有一颗雷。<br>` +
            pinHtml +
            `所以 ${name([targetCellG])} 必为雷。 <a class="proof-wiki-link" href="proof-wiki.html#conn-gate-quota" target="_blank" rel="noopener noreferrer">什么是窄口？</a>`;
        });
      }
      const core = rule.core;
      const residues = rule.gates.map(g => g.residual);
      const clueIndex = new Map((proof.clues || []).map((c, i) => [c.cell, i]));
      const badgeForCell = cell => {
        const i = clueIndex.get(cell);
        return Number.isInteger(i) ? caseBadge(i) : '';
      };
      const clueName = c => `线索${badgeForCell(c.cell) || ' ' + cellName(proof.N, c.cell)}`;
      const clueCells = new Set([rule.quota.cell, ...rule.gates.map(g => g.witness?.clue?.cell).filter(Boolean)]);
      opts.useCells = clueCells;
      opts.clueBadges = new Map([...clueCells].map(cell => [cell, badgeForCell(cell)]).filter(([, badge]) => badge));
      opts.focusCells = opts.focusCells || new Set();
      opts.groupRegions = (opts.groupRegions || []).concat(residues);
      for (const g of rule.gates) {
        const w = g.witness || {};
        if (w.kind === 'known') {
          opts.focusCells.add(w.a);
          opts.focusCells.add(w.b);
        } else if (w.kind === 'clue') {
          opts.focusCells.add(w.b);
          opts.groupRegions.push(w.cells);
        }
      }
      const witnessGroups = rule.gates.flatMap(g => {
        const w = g.witness || {};
        if (w.kind === 'known') return [[w.a], [w.b]];
        if (w.kind === 'clue') return [w.cells || [], [w.b]];
        return [];
      }).filter(cells => cells.length);
      return numbered([core, ...residues, ...witnessGroups], name => {
        const firstGateWord = '<a class="proof-wiki-link" href="proof-wiki.html#conn-gate-quota" target="_blank" rel="noopener noreferrer">窄口</a>';
        const gateWord = i => i === 0 ? firstGateWord : '窄口';
        const gates = rule.gates.map((g, i) => `${gateWord(i)}${caseBadge(i)} ${name(g.cells)}`).join('；');
        const witnesses = rule.gates.map((g, i) => {
          const w = g.witness || {};
          const title = `窄口${caseBadge(i)}（${name(g.cells)}）`;
          if (w.kind === 'known') return `${title}隔开两颗已知雷 ${name([w.a])}、${name([w.b])}，而 [C] 要求它们连通，所以这个窄口含雷。`;
          if (w.kind === 'clue') {
            const cnt = resolveWitnessCounts(proof.N, stateBefore, w.clue, w.cells, g.cells, w.need, w.outside);
            return `${title}把候选区 ${name(w.cells)} 与已知雷 ${name([w.b])} 分开；${clueName(w.clue)}还需 ${cnt.need} 雷，候选区和窄口之外只剩 ${cnt.outside} 个邻格，差额雷只能在候选区或窄口，而候选区的雷要连到已知雷也必须经过窄口，所以窄口含雷。`;
          }
          return `${title}是图上的分隔组。`;
        }).join('<br>');
        return `先看纯图结构：${gates} 都是删除后会切断两侧的分隔组。<br>${witnesses}<br>于是每个窄口至少含一颗雷。<br>` +
          `这 ${rule.gates.length} 个窄口唯一的公共点就是 ${name(core)}，所以最自然的核对是先看它是否有雷。若 ${name(core)} 没有雷，每个窄口就只能依靠自己的独有残组；这些残组互不重叠，因此 ${rule.gates.length} 个窄口需要 ${rule.gates.length} 颗不同的雷。<br>` +
          `但所有残组都在${clueName(rule.quota)}的未知邻格内，而这条线索只剩 ${rule.cap} 颗雷，立刻放不下 ${rule.gates.length} 颗。这个分支马上矛盾，所以 ${name(core)} 必为雷。` +
          ` <a class="proof-wiki-link" href="proof-wiki.html#conn-gate-quota" target="_blank" rel="noopener noreferrer">什么是窄口？</a>`;
      });
    } else if (rule.type === 'corridor-unit') {
      const S = rule.S, a = rule.pair[0], b = rule.pair[1];
      opts.useCells = new Set([rule.clue.cell]);
      opts.cutsetRegions = (regions || []).concat([S]);
      return numbered([S, result, [a], [b]], name =>
        `按 [C]，${minePairRef(a, b, assumedCells, name, proof.target.cell)} 之间的雷路必须经过 ${name(S)}，所以这组至少有一颗雷。<br>` +
        `线索 ${rule.clue.value} 已有 ${rule.m} 颗雷，剩下的一颗被这组用完，所以它的其余未知邻格 ${name(result)} 全为空。`);
    } else if (rule.type === 'clue-diff') {
      const readable = readableClueDiffCard(proof, step, stateBefore, number);
      if (readable) return readable.writer.html(proof, [readable.card], assumedCells);
      const info = diffInfo(stateBefore, rule.c1, rule.c2, buildAdj(proof.N));
      opts.clueBadges = new Map([[rule.c1.cell, '①'], [rule.c2.cell, '②']]);
      opts.useCells = new Set([rule.c1.cell, rule.c2.cell]);
      const lab = labeler([...info.A, ...info.B, ...info.S]);
      const nameCell = c => `<b>${escHtml(lab.of(c))}</b>`;
      const detailText = describeClueDiff(info, nameCell,
        cells => lettersList(cells, lab), '线索①', '线索②', '<br>');
      const detail = renderFigure(proof, stateAfter, {
        ...opts, letters: lab.map, sharedCells: new Set(info.S), outlineUnmarkedLetters: true,
      });
      const groups = [[info.A, 'blue'], [info.B, 'orange'], [info.S, 'shared']].filter(([cells]) => cells.length);
      const region = formulaRegions(groups.map(([cells]) => unitTerms(cells)), proof.target.cell, groups.map(([, color]) => color));
      const figure = renderFigure(proof, stateAfter, { ...opts, ...region.figure });
      text = describeClueDiff(info, nameCell, region.group, '线索①', '线索②', '<br>', region);
      if (!proof.multi&&!proof.wall&&!proof.liar&&buildAdj(proof.N)[rule.c1.cell].includes(rule.c2.cell))
        text = '<a class="proof-wiki-link" href="proof-wiki.html#vanilla-adjacent-difference" target="_blank" rel="noopener noreferrer">相邻作差</a>：'+text;
      return conclusionCard(figure, number, outcome(region.group), text, 'pformula', formulaDetails(detail, detailText));
    } else if (rule.type === 'n-clue-fill' || rule.type === 'n-pair-cancel' || rule.type === 'n-total-quota' || rule.type === 'n-network-cancel') {
      return cancellationCardHtml(proof, step, stateBefore, stateAfter, opts, number, outcome);
    } else if (rule.type === 'x-clue-fill' || rule.type === 'x-network') {
      return crossCardHtml(proof, step, stateBefore, stateAfter, opts, number, outcome);
    } else {
      text = '（未知推导规则）';
    }
    const title = outcome(cells => cells.map(c => c === proof.target.cell ? '绿框' : `${escHtml(opts.letters.get(c))} 格`).join('、'));
    return conclusionCard(renderFigure(proof, stateAfter, opts), number, title, text);
  }

  // [N] 相消算子图卡：浅/深颜色组上色，共有格描边，正文为容量/相消叙述。
  function cancellationCardHtml(proof, step, stateBefore, stateAfter, opts, number, outcome) {
    const rule = step.rule;
    const ctx = { N: proof.N, clues: proof.clues || [], total: proof.total, adj: buildAdj(proof.N), cancellation: true, targetCell: proof.target ? proof.target.cell : null };
    const model = Cancellation.narration(rule, ctx, stateBefore, step.conclusions);
    const regionColors = new Map();
    for (const reg of model.regions) for (const c of reg.cells) regionColors.set(c, reg.color);
    const clueBadges = new Map(model.clues.map((cell, i) => [cell, ['①', '②', '③', '④', '⑤', '⑥'][i] || String(i + 1)]));
    const letters = labeler(step.conclusions.map(c => c.cell));
    const cardOpts = {
      ...opts,
      regionColors,
      clueBadges,
      useCells: new Set(model.clues),
      sharedCells: new Set(model.shared || []),
      letters: opts.letters || letters.map,
      newCells: new Set(step.conclusions.map(c => c.cell)),
    };
    const figure = renderFigure(proof, stateAfter, cardOpts);
    const title = outcome(cells => cells.length === 1 ? cellName(proof.N, cells[0]) : cellsName(proof.N, cells));
    let body = model.lines.map(l => escHtml(l)).join('<br>');
    if (model.wiki && model.wiki.anchor) {
      body += `<br><a class="proof-wiki-link" href="proof-wiki.html#${escHtml(model.wiki.anchor)}" target="_blank" rel="noopener noreferrer">${escHtml(model.wiki.label || '推理 Wiki')}</a>`;
    }
    return conclusionCard(figure, number, title, body, 'pcancel');
  }

  // [X] 十字线算子图卡：共享掩码组上色，共有臂段描边，正文为容量/共有臂叙述。
  function crossCardHtml(proof, step, stateBefore, stateAfter, opts, number, outcome) {
    const rule = step.rule;
    const ctx = { N: proof.N, clues: proof.clues || [], total: proof.total, adj: buildAdj(proof.N),
      cross: true, reach: proof.reach || 2, targetCell: proof.target ? proof.target.cell : null };
    const model = Cross.narration(rule, ctx, stateBefore, step.conclusions);
    const regionColors = new Map();
    for (const reg of model.regions) for (const c of reg.cells) regionColors.set(c, reg.color);
    const clueBadges = new Map(model.clues.map((cell, i) => [cell, ['①', '②', '③', '④', '⑤', '⑥', '⑦', '⑧'][i] || String(i + 1)]));
    // 故事字母表按“组”共享字母；无故事时退回结论格逐格字母。
    const letters = new Map(model.letters || labeler(step.conclusions.map(c => c.cell)).map);
    if (model.letters) {
      let next = 0;
      const used = new Set(letters.values());
      for (const c of step.conclusions.map(x => x.cell)) {
        if (letters.has(c)) continue;
        while (used.has(String.fromCharCode(65 + (next % 26)) + (next >= 26 ? String(Math.floor(next / 26)) : ''))) next++;
        const lab = String.fromCharCode(65 + (next % 26)) + (next >= 26 ? String(Math.floor(next / 26)) : '');
        used.add(lab); letters.set(c, lab); next++;
      }
    }
    const cardOpts = {
      ...opts,
      regionColors,
      clueBadges,
      useCells: new Set(model.clues),
      sharedCells: new Set(model.shared || []),
      letters,
      newCells: new Set(step.conclusions.map(c => c.cell)),
    };
    const figure = renderFigure(proof, stateAfter, cardOpts);
    const coordTitle = outcome(cells => cells.length === 1 ? cellName(proof.N, cells[0]) : cellsName(proof.N, cells));
    // 配额/星簇故事卡：标题直接用棋盘字母写结论，避免在标题里堆单格坐标。
    let title = coordTitle;
    if (model.letters) {
      const byVal = new Map();
      for (const c of step.conclusions) {
        const lab = letters.get(c.cell);
        if (lab == null) continue;
        if (!byVal.has(c.val)) byVal.set(c.val, []);
        const arr = byVal.get(c.val);
        if (!arr.includes(lab)) arr.push(lab);
      }
      const letterTitle = [SAFE, MINE].map(val => {
        const labs = byVal.get(val);
        if (!labs || !labs.length) return null;
        return `${labs.join('、')} ${labs.length > 1 ? '全' : '必'}为${val === MINE ? '雷' : '空'}`;
      }).filter(Boolean).join('；');
      if (letterTitle) title = letterTitle;
    }
    let body = model.lines.map(l => escHtml(l)).join('<br>');
    if (model.wiki && model.wiki.anchor) {
      body += `<br><a class="proof-wiki-link" href="proof-wiki.html#${escHtml(model.wiki.anchor)}" target="_blank" rel="noopener noreferrer">${escHtml(model.wiki.label || '推理 Wiki')}</a>`;
    }
    return conclusionCard(figure, number, title, body, 'pcross');
  }

  function describeTotalPartition(ctx, info, clue, inside, outside) {
    const { local, localCounts, known, remaining, insideCount, outsideCount } = info;
    const unit = ctx.multi ? '点' : '颗雷', size = info.outside.length;
    const exact = localCounts.length === 1;
    const reason = ctx.liar
      ? `按 [L]，${clue}实际计数为 ${local.allowed.join(' 或 ')} ${unit}`
      : `${clue}${ctx.wall ? '的各段长度相加，' : '要求'}邻域合计 ${local.allowed[0]} ${unit}`;
    const adjust = local.known ? `扣去邻域已知的 ${local.known} ${unit}，` : '';
    return `${reason}；${adjust}${ctx.multi ? '按格子权重换算，' : ''}${inside}${exact ? '恰有' : '可有'} ${localCounts.join(' 或 ')} 颗雷。` +
      `由 [R]，${inside}与${outside}合计 ${ctx.total} − ${known} = ${remaining} 颗雷。` +
      (exact
        ? `所以${outside}的 ${size} 格合计 ${outsideCount} 颗雷。`
        : `${outside}只有 ${size} 格，可行分配只有${inside} ${insideCount} 颗、${outside} ${outsideCount} 颗。`);
  }

  function renderConflictCard(proof, cf, state, assumedCells, regions, number) {
    if (cf.type === 'count-capacity-conflict') return AlgebraView.renderCountConflictCard(proof, cf, state, assumedCells, number);
    const N = proof.N;
    const opts = { assumedCells, targetCell: proof.target.cell, cutsetRegions: (regions || []).slice() };
    const grouped = (groups, describe, palette) =>
      groupedProofCard(proof, state, opts, null, groups, describe, palette, '逐格核对矛盾');
    let text = '';
    if (cf.type === 'wall-conflict') {
      const lab = new Map(cf.cells.map((c, i) => [c, i === 0 ? '①' : '②']));
      opts.clueBadges = lab;
      opts.badCells = new Set(cf.cells);
      opts.sharedCells = new Set(Core.inspectWall(proof, state, cf).shared);
      opts.regionColors = new Map([...opts.sharedCells].map(i => [i, 'shared']));
      text = describeWall(proof, state, cf, c => `线索${lab.get(c.cell)}`, () => '灰区');
    } else if (cf.type === 'liar-clue-conflict') {
      opts.badCells = new Set([cf.clue.cell]);
      const ctx = { N, multi: proof.multi, liar: true, adj: buildAdj(N) };
      text = `矛盾：${describeLiarClue(ctx, cf.clue, Count.numericClueInfo(ctx, state, cf.clue), '圈出的线索')}。`;
    } else if (cf.type === 'liar-pair-conflict') {
      text = renderLiarPair(proof, state, cf, opts);
    } else if (cf.type === 'weighted-clue-conflict') {
      opts.badCells = new Set([cf.clue.cell]);
      text = `矛盾：${weightedReason(cf.clue, weightedInfo(N, state, cf.clue, buildAdj(N)))}。`;
    } else if (cf.type === 'clue-conflict') {
      const { m, u } = basicCounts(proof.N, state, cf.clue);
      opts.badCells = new Set([cf.clue.cell]);
      const cl = `圈出的线索 ${cf.clue.value}`;
      if (cf.kind === 'too-many') text = `矛盾：${cl} 的邻格中已确定有 ${m} 颗雷，超过线索值 ${cf.clue.value}。`;
      else text = `矛盾：${cl} 最多只能有 ${m + u} 颗雷（${m} 颗已知 + ${u} 个未知邻格），达不到线索值 ${cf.clue.value}。`;
    } else if (cf.type === 'triple-conflict') {
      opts.badCells = new Set(cf.cells);
      text = '矛盾：圈出的三格连续且全为雷，违反 [T] 无三连。';
    } else if (cf.type === 'quad-conflict') {
      opts.badCells = new Set(E.quadBlock(N, cf.top));
      text = '矛盾：红框内的 2×2 区域四格全空，违反 [Q] 无方。';
    } else if (cf.type === 'quad-quota-conflict') {
      const info = quadPackingInfo(N, state, cf.clue, cf.tops, buildAdj(N));
      const lab = labeler(info.groups.flat());
      opts.quadTops = cf.tops;
      opts.badCells = new Set([cf.clue.cell]);
      const nameCell = c => `<b>${escHtml(lab.of(c))}</b>`;
      const clue = `线索 ${cf.clue.value}`;
      const region = formulaRegions(info.groups.map(unitTerms), proof.target.cell);
      const figure = renderFigure(proof, state, { ...opts, ...region.figure });
      const detail = renderFigure(proof, state, { ...opts, letters: lab.map });
      const detailText = describeQuadQuotaConflict(info, cf.clue, nameCell, clue, '<br>');
      text = describeQuadQuotaConflict(info, cf.clue, nameCell, clue, '<br>', region);
      return cardHtml(figure, text, 'pconflict pformula', formulaDetails(detail, detailText));
    } else if (cf.type === 'conn-conflict') {
      opts.badCells = new Set(cf.pair);
      const sides = mineSides(N, state, cf.pair);
      return grouped(sides, name => `矛盾：${sides.map(name).join(' 与 ')} 各有雷。<br>` +
        '排除已确定为空的格子后，两区已无通路，违反 [C] 八连通。');
    } else if (cf.type === 'path-clue-conflict') {
      const [a, b] = cf.pair;
      const remaining = cf.clue.value - cf.m;
      const dist = cluePathDistances(state, a, cf.group, buildAdj(N));
      opts.useCells = new Set([cf.clue.cell]);
      opts.routeSets = [[], cf.group];
      opts.pathReached = new Set(reachableCells(dist.map(d => Number(d >= 0 && d <= remaining))));
      opts.pathFrontier = pathSplitFrontier(N, state, opts.pathReached);
      return grouped([cf.group, [a], [b]], name =>
        describeCluePathConflict(cf, minePairRef(a, b, assumedCells, name, proof.target.cell), name(cf.group), `线索 ${cf.clue.value}`) +
        `<br>按这条线索的上限，从 ${name([a])} 只能到带蓝顶线的格子，连不到 ${name([b])}。`, ['orange', 'blue', 'violet']);
    } else if (cf.type === 'total-conflict') {
      const { m, u } = basicCounts(proof.N, state);
      const cl = `[R] 总雷数=${cf.total}`;
      if (cf.kind === 'too-many') text = `矛盾：由 ${cl}，盘面已确定有 ${m} 颗雷，超过总雷数。`;
      else text = `矛盾：由 ${cl}，盘面最多只能有 ${m + u} 颗雷（${m} 颗已知 + ${u} 个未知格），达不到总雷数。`;
    } else if (cf.type === 'corridor-conflict') {
      const S = cf.S, a = cf.pair[0], b = cf.pair[1];
      opts.useCells = new Set([cf.clue.cell]);
      opts.cutsetRegions = (regions || []).concat([S]);
      opts.badCells = new Set([a, b]);
      return grouped([S, [a], [b]], name => `矛盾：按 [C]，${minePairRef(a, b, assumedCells, name, proof.target.cell)} 之间的雷路必须经过 ${name(S)}，这组至少有一颗雷。<br>` +
        `线索 ${cf.clue.value} 的邻格已有 ${cf.m} 颗雷，${name(S)} 中却不能再有雷。`, ['violet', 'blue', 'orange']);
    } else if (cf.type === 'clue-diff-conflict') {
      opts.clueBadges = new Map([[cf.c1.cell, '①'], [cf.c2.cell, '②']]);
      opts.badCells = new Set([cf.c1.cell, cf.c2.cell]);
      text = `矛盾：线索①与②联立后，两线索共有格所需雷数同时要求 ≥ ${cf.info.sMin} 且 ≤ ${cf.info.sMax}，无解。`;
    } else if (cf.type === 'assume-conflict') {
      opts.badCells = new Set([cf.cell]);
      text = '矛盾：反设与已有赋值直接矛盾。';
    } else {
      text = '矛盾。';
    }
    return cardHtml(renderFigure(proof, state, opts), text, 'pconflict');
  }

  function renderPivotCards(proof,step,st,assumed,ctx,bounds,number,reference) {
    const rule=step.rule,group=Count.read(rule.from,ctx,st,bounds),lab=labeler(proof.displayLabelCells);
    const name=cells=>cells.map(c=>c===rule.target.cell?'绿框':`<b>${escHtml(lab.of(c))}</b>`).join('、');
    const badges=new Map(ctx.clues.map((c,i)=>[c.cell,caseBadge(i)])),palette=[['蓝','#3b82f6'],['橙','#f97316'],['紫','#8b5cf6'],['青','#14b8a6']];
    let html='';
    rule.cases.forEach((item,index)=>{
      const state=st.slice(),prior=new Map(bounds);state[rule.pivot]=item.value;
      const traces=[...item.steps.flatMap(s=>s.rule.trace||s.rule.exclusion?.trace||[]),...item.finish],refs=item.steps.flatMap(s=>s.rule.from);
      const lines=[...new Map([...refs.filter(r=>r.kind==='triple').map(r=>r.cells),...traces.filter(t=>t.ref.kind==='triple').map(t=>t.ref.cells),...item.steps.filter(s=>s.rule.exclusion?.conflict.kind==='triple').map(s=>s.rule.exclusion.conflict.cells)].map(c=>[c.join(','),c])).values()];
      const source=r=>r.kind==='clue'?`线索${badges.get(r.cell)}`:r.kind==='triple'?(()=>{const i=lines.findIndex(l=>l.join(',')===r.cells.join(',')),p=palette[i%palette.length];return `<span style="color:${p[1]}">${p[0]}色无三连</span>`;})():r.kind==='capacity'?'格数上界':r.id===rule.from.id?`结论 ${reference(r.id)}`:'刚才的局部结论';
      const trace=ts=>ts.map(t=>`由${source(t.ref)}，${name(t.cells)}${t.val?'有雷':'为空'}`).join('；');
      const texts=[],areas=[];
      if(!item.value)texts.push(`由结论 ${reference(rule.from.id)}，${name(group.cells)}至少有 ${group.value} 颗雷；${name([rule.pivot])}为空，剩下 ${group.cells.length-1} 格必须全为雷。`);
      for(const s of item.steps){
        if(s.rule.type==='implication-cap')texts.push(`${name([s.rule.start])}有雷时，${trace(s.rule.trace)}。因此${name(s.bound.cells)}不能同时有雷，至多一雷。`);
        else if(s.rule.type==='joint-cap')texts.push(`若${name(s.bound.cells)}同时有雷：${trace(s.rule.exclusion.trace)}；`+
          (s.rule.exclusion.conflict.kind==='triple'?`${name(s.rule.exclusion.conflict.cells)}全为雷，违反${source(s.rule.exclusion.conflict)}。`:`${source(s.rule.exclusion.conflict)}容不下所需雷数。`)+
          `所以${name(s.bound.cells)}不能同时有雷，至多一雷。`);
        else if(s.rule.type==='remainder') {
          const parents=s.rule.from.map(r=>Count.read(r,ctx,state,prior));
          texts.push(parents.slice(1).map((p,i)=>`由${source(s.rule.from[i+1])}，${name(p.cells)}${s.bound.side==='max'?'至少':'至多'}有 ${p.value} 颗雷`).join('；')+'。');
          texts.push(`${source(s.rule.from[0])}给出${name(parents[0].cells)}${s.bound.side==='max'?'至多':'至少'}有 ${parents[0].value} 颗雷，`+
            `扣掉其他区域${s.bound.side==='max'?'至少占用':'至多容纳'}的 ${parents.slice(1).reduce((n,p)=>n+p.value,0)} 颗雷，`+
            `因此${name(s.bound.cells)}${s.conclusions?.length?'有雷':(s.bound.side==='max'?'至多':'至少')+'有 '+s.bound.value+' 颗雷'}。`);
          parents.slice(1).forEach((p,i)=>{if(p.cells.length>1)areas.push({cells:p.cells,color:palette[i%palette.length][1],label:`局部区域 ${i+1}`});});
        }
        else if(s.rule.type==='sum') {
          const parents=s.rule.from.map(r=>Count.read(r,ctx,state,prior));
          texts.push(parents.map((p,i)=>`由${source(s.rule.from[i])}，${name(p.cells)}至多有 ${p.value} 颗雷`).join('；')+`。这些区域互不重叠，相加得${name(s.bound.cells)}至多有 ${s.bound.value} 颗雷。`);
        }
        prior.set(s.id,s.bound);for(const x of s.conclusions||[])state[x.cell]=x.val;
      }
      texts.push(trace(item.finish)+'。');state[rule.target.cell]=0;
      const figure=renderFigure({...proof,displayFacts:new Map()},state,{targetCell:rule.target.cell,letters:lab.map,assumedCells:[...assumed,rule.pivot],clueBadges:badges,
        countRegions:areas,lineSets:lines,lineColors:lines.map((_,i)=>palette[i%palette.length][1]),newCells:new Set([rule.target.cell])});
      html+=conclusionCard(figure,number+index,`${name([rule.pivot])}${item.value?'有雷':'为空'}时，绿框为空`,texts.join('<br>'),'ppivot-case');
    });
    const after=st.slice();after[rule.target.cell]=0;
    return html+conclusionCard(renderFigure(proof,after,{targetCell:rule.target.cell,letters:lab.map,clueBadges:badges,newCells:new Set([rule.target.cell])}),number+2,'绿框必为空',
      `${name([rule.pivot])}有雷、为空两种情况都已证明绿框为空。`,'ppivot-merge');
  }

  const renderStep = {
    'mine-fact': (step, v, n, ref) =>
      renderMineFactCard(v.proof, step, v.st, v.assumed, v.ctx, v.family(step.kind), v.mineLab, ref, n),
    'linear-bound': (step, v, n, ref) => renderLinearCard(v.proof, step, v.st, v.assumed,
      v.ctx, v.family(step.kind), v.linearLab, v.linearClueLabels, n, ref),
    'weighted-count': (step, v, n, ref) => {
      const readable=WeightedDifference.card(v.ctx,v.st,step,{number:n});
      return readable?readable.writer.html(v.proof,[readable.card],v.assumed):
        renderWeightedCard(v.proof,step,v.st,v.assumed,v.ctx,v.family(step.kind),v.weightedLab,v.clueLabels,n,ref);
    },
    'weighted-overlap': (step, v, n) =>
      renderWeightedOverlapCard(v.proof, step, v.st, v.assumed, v.ctx, v.weightedLab, v.clueLabels, n),
    'weighted-parity': (step, v, n, ref) => renderParityCard(v.proof, step, v.st, v.assumed,
      Weighted.inspectParity(step, v.ctx, v.st, v.family(step.kind)), v.parityLab, v.clueLabels, n, ref),
    bound: (step, v, n, ref) => renderCountCard(v.proof, step, v.st, v.assumed, v.ctx, v.family('bound'), n, ref),
    derive: (step, v, n) => step.rule.type==='clue-difference-capacity'
      ? View.createProofWriter(v.ctx).html(v.proof,AlgebraView.differenceCapacityCards(v.proof,step,v.st,v.ctx,n),v.assumed)
      : ['domino-partner-mine','domino-partner-safe','domino-run-cap',
        'domino-no-partner-safe','domino-shared-partner-safe','domino-reverse-shared-partner-safe','domino-path-shield-safe','domino-run-two-seal-safe','domino-corner-support-safe','domino-pair-clue-cap','domino-partner-set-cap','domino-unique-exit-mine',
        'domino-partner-subset-safe','domino-residual-run-fill',
        'domino-elbow-anchor','domino-l-corner-safe','domino-channel-mine','domino-l-spill-safe',
        'domino-run-spill-safe','domino-chain-saturation','domino-partner-quota-fill',
        'domino-block-cap-fill','domino-anchor-partner-fill','domino-diff-l-spill-safe','domino-partner-cover-cap',
        'domino-ladder-edge-safe','domino-total-region-fill','domino-clue-cap-mine','domino-partner-cap-mine','domino-quota-overflow','domino-local-network-fill'].includes(step.rule.type)
      ? View.createProofWriter(v.ctx).html(v.proof,AlgebraView.dominoClosureCards(v.proof,step,v.st,v.ctx,n),v.assumed)
      : step.rule.type==='clue-exclusive-counts'
      ? AlgebraView.renderExclusiveCounts(v.proof,step,v.st,v.assumed,v.ctx,n)
      : step.rule.type==='exact-group-cover'
      ? AlgebraView.renderExactGroupCover(v.proof,step,v.st,v.assumed,v.ctx,n)
      : step.rule.type==='triple-partition-pack'
      ? AlgebraView.renderPartitionPack(v.proof,step,v.st,v.assumed,v.ctx,n)
      : step.rule.type==='total-triple-capacity'
      ? AlgebraView.renderTotalCapacity(v.proof,step,v.st,v.assumed,v.ctx,n)
      : step.rule.type==='clue-layout-cases'
      ? AlgebraView.renderLayoutCases(v.proof,step,v.st,v.assumed,v.ctx,n)
      : step.rule.type === 'triple-pivot-cases'
      ? renderPivotCards(v.proof,step,v.st,v.assumed,v.ctx,v.family('bound'),n,id=>v.number('bound',id))
      : ['clue-overlap-cases','group-count-cases','cell-count-cases'].includes(step.rule.type)
      ? AlgebraView.renderOverlapCases(v.proof, step, v.st, v.assumed, v.ctx, n)
      : step.rule.type === 'triple-batch'
      ? AlgebraView.renderTripleBatchCard(v.proof, step, v.st, v.assumed, n)
      : step.rule.type === 'triple-local-relay'
      ? AlgebraView.renderLocalRelayCard(v.proof, step, v.st, v.assumed, v.ctx, n)
      : step.rule.type === 'triple-pair-cover'
      ? View.createProofWriter(v.ctx).html(v.proof,AlgebraView.pairCoverCards(v.proof,step,v.st,v.ctx,n),v.assumed)
      : step.rule.type === 'triple-deficit-cover'
      ? AlgebraView.renderDeficitCoverCard(v.proof, step, v.st, v.assumed, v.ctx, v.family('bound'), n)
      : step.rule.type === 'triple-forward-exclusion'
      ? AlgebraView.renderTripleForwardCard(v.proof, step, v.st, v.assumed, v.ctx, v.family('bound'), n, id => v.number('bound', id))
      : step.rule.type === 'triple-clique-exclusion'
      ? AlgebraView.renderTripleCliqueCard(v.proof, step, v.st, v.assumed, v.ctx, v.family('bound'), n, id => v.number('bound', id))
      : step.rule.type === 'triple-pack-exclusion'
      ? AlgebraView.renderTriplePackCard(v.proof, step, v.st, v.assumed, v.ctx, v.family('bound'), n, id => v.number('bound', id))
      : step.rule.type === 'triple-group-exclusion'
      ? AlgebraView.renderTripleCoverCard(v.proof, step, v.st, v.assumed, v.ctx, v.family('bound'), n, id => v.number('bound', id))
      : step.rule.type === 'count-fill'
      ? renderCountCard(v.proof, step, v.st, v.assumed, v.ctx, v.family('bound'), n, id => v.number('bound', id))
      : renderDeriveCard(v.proof, step, v.st, v.assumed, v.regs, n, v.wallCards, v.wallLab),
    lemma: (step, v) => renderLemmaCard(v.proof, step, v.st, v.assumed, v.regs, v.wallLab),
  };

  function renderNodeCards(proof, node, stateBefore, assumedCells, regions, wallLab=labeler([])) {
    if(node.steps.some(s=>s.rule?.type==='triple-pivot-cases')) {
      const cells=node.steps.flatMap(s=>[...(s.bound?.cells||[]),...(s.rule?.cases||[]).flatMap(c=>c.steps.flatMap(t=>t.bound.cells)),
        ...(s.rule?.cases||[]).flatMap(c=>[...c.steps.flatMap(t=>t.rule.from.filter(r=>r.kind==='triple').flatMap(r=>r.cells)),...c.steps.flatMap(t=>(t.rule.trace||t.rule.exclusion?.trace||[]).flatMap(x=>x.ref.kind==='triple'?x.ref.cells:x.cells)),...c.finish.flatMap(x=>x.ref.kind==='triple'?x.ref.cells:x.cells)])]);
      proof={...proof,displayLabelCells:[...new Set(cells.filter(c=>stateBefore[c]===UNK&&c!==proof.target.cell))]};
    }
    const branch = createBranch(stateBefore), { st } = branch;
    const assume = node.assume;
    const assumed = assumedCells.slice();
    const regs = (regions || []).slice();
    const regKey = (arr) => arr.slice().sort((a, b) => a - b).join(',');
    const regSeen = new Set(regs.map(regKey));
    const addRegion = (S) => {
      const k = regKey(S);
      if (!regSeen.has(k)) { regSeen.add(k); regs.push(S.slice()); }
    };
    if (assume) {
      if (st[assume.cell] === UNK) st[assume.cell] = assume.val;
      if (assumed.indexOf(assume.cell) < 0) assumed.push(assume.cell);
    }
    if (node.conflict && node.conflict.type === 'assume-conflict') {
      return renderConflictCard(proof, node.conflict, st, assumed, regs);
    }
    let html = '';
    const countCtx = { ...proof, adj: buildAdj(proof.N) };
    const linearRefs = node.steps.filter(s => s.kind === 'linear-bound').flatMap(s => s.rule.from);
    const linearClues = [...new Set(linearRefs.filter(p => p.kind === 'clue').map(p => p.cell))].sort((a, b) => a - b);
    const linearCells = linearClues.flatMap(c => countCtx.adj[c]).concat(linearRefs
      .filter(p => p.kind === 'quad').flatMap(p => E.quadBlock(proof.N, p.top)));
    const linearLab = labeler([proof.target.cell, ...linearCells.filter(c => st[c] === UNK).sort((a, b) => a - b)]);
    const linearClueLabels = new Map(linearClues.map((c, i) => [c, caseBadge(i)]));
    const weightedClues = [...new Set(node.steps.filter(s => isWeightedStep(s) || isParityStep(s))
      .flatMap(s => s.rule.clues ?? [s.rule.clue, s.rule.minus, s.rule.source].filter(c => c != null)))].sort((a, b) => a - b);
    const weightedCells = weightedClues.flatMap(c => countCtx.adj[c]);
    const clueLabels = new Map(weightedClues.map((c, i) => [c, i < 20 ? caseBadge(i) : String(i + 1)]));
    const weightedLab = labeler([proof.target.cell, ...weightedCells.filter(c => st[c] === UNK).sort((a, b) => a - b)]);
    const view = { ...branch, proof, ctx: countCtx, assumed, regs, linearLab, linearClueLabels, weightedLab, clueLabels,
      mineLab: labeler([]), parityLab: labeler([]), wallLab };
    let number = 0;
    const displayFacts = new Map(proof.displayFacts || []);
    const countCards = Certificate.planCountCards(node.steps);
    for (const step of node.steps) {
      const first = number + 1;
      const reference = id => branch.number(step.kind==='derive'?'bound':step.kind, id);
      const planned = countCards.get(step);
      // A count at either capacity boundary fixes every cell in the region,
      // even when the certificate retains it as a count rather than assignments.
      const b = step.kind === 'bound' && step.bound;
      if (b && b.side !== 'min' && b.value === 0) b.cells.forEach(c => displayFacts.set(c, SAFE));
      if (b && b.side !== 'max' && b.value === b.cells.length) b.cells.forEach(c => displayFacts.set(c, MINE));
      for (const x of step.conclusions || []) displayFacts.set(x.cell, x.val);
      view.proof = { ...proof, displayFacts: new Map(displayFacts) };
      view.wallCards = Certificate.wallCardPlan(proof,st,step);
      if (planned && !planned.hidden) {
        const {card,writer}=AlgebraView.countDerivationCard(view.proof,step,st,countCtx,branch.family('bound'),first,planned.steps,reference,assumed);
        html += writer.html(view.proof,[card],assumed);
      } else if (!planned && !step.presentation?.hidden) html += renderStep[step.kind](step, view, first, reference);
      number += planned ? Number(!planned.hidden) : view.wallCards?.length ?? cardCount(step,countCtx,st,branch);
      branch.apply(step, step.kind==='mine-fact' ? number : first);
      if (step.rule?.type === 'corridor-unit') addRegion(step.rule.S);
    }
    if (node.conflict) html += renderConflictCard({ ...proof, displayFacts }, node.conflict, st, assumed, regs, number + 1);
    return html;
  }

  function renderLemmaCard(proof, step, stateBefore, assumedCells, regions, wallLab) {
    const cell = step.cell, val = step.val;
    const lab = proof.wall ? wallLab : labeler([cell]);
    const L = lab.of(cell);
    const locOpts = {
      letters: new Map([[cell,L]]),
      focusCells: new Set([cell]),
      assumedCells,
      targetCell: proof.target.cell,
      cutsetRegions: (regions || []).slice(),
    };
    const locFig = renderFigure(proof, stateBefore, locOpts);
    const subCards = renderNodeCards(proof, step.subproof, stateBefore, assumedCells, regions, wallLab);
    const headText = `<b>引理（分情况证明：先反证该格取另一值，再在主分支继续）</b>：<b>${escHtml(L)}</b> 格必为${valText(val)}。<br>` +
      `证明（反证）：假设 <b>${escHtml(L)}</b> 格为${valText(1 - val)}（虚线蓝框；${proof.wall?'数墙卡沿用同一套字母':'字母按各步配图读取'}）：`;
    return `<div class="pstep plemma"><div class="pstep-fig">${locFig}</div><div class="pstep-text">${headText}</div></div>` +
      `<div class="pl-sub">${subCards}<div class="pl-subend">上述反设推出矛盾，故 <b>${escHtml(L)}</b> 格必为${valText(val)}，引理得证。</div></div>`;
  }

  function readableSingleStepProof(proof) {
    if (proof?.version !== 1 || proof.mode !== 'direct' ||
        proof.root?.steps?.length !== 1 ||
        !['clue-overlap-unit','conn-gate-quota'].includes(proof.root.steps[0].rule?.type)) return null;
    const checked = Certificate.verifyProof(proof);
    if (!checked.ok || checked.trace.steps.length !== 1) return null;
    try {
      const view = proof.root.steps[0].rule.type === 'conn-gate-quota' ? ConnGateSingleView : ClueOverlapUnitView;
      return view?.render(proof, checked.trace);
    }
    catch (_) { return null; }
  }

  // The narrow N view independently replays the complete proof and accepts
  // only visible, disjoint zero-clue pairs; every other chain keeps its renderer.
  function readableZeroPairs(proof){
    if(proof?.version!==1||proof.mode!=='direct'||proof.cancellation!==true)return null;
    try{
      const checked=Certificate.verifyProof(proof);
      return checked.ok?NZeroPairsView?.render(proof,checked.trace):null;
    }catch(_){return null;}
  }

  function readableNoMineNeighbor(proof){
    if(proof?.version!==1||proof.mode!=='direct')return null;
    try{
      const checked=Certificate.verifyProof(proof);
      return checked.ok?NoMineNeighborView?.render(proof,checked.trace):null;
    }catch(_){return null;}
  }

  function readableCountRelay(proof, input){
    if(proof?.version!==1||proof.mode!=='direct')return null;
    try{
      const checked=Certificate.verifyProof(proof);
      return checked.ok?CountRelayView?.render(proof,checked.trace,input===undefined?undefined:{input}):null;
    }catch(error){
      if(input!==undefined&&error?.inputBinding===true)throw error;
      return null;
    }
  }

  function readableCrossDisjointGroups(proof){
    if(proof?.version!==1||proof.mode!=='direct'||proof.cross!==true)return null;
    try{
      const checked=Certificate.verifyProof(proof);
      return checked.ok?CrossDisjointGroupsView?.render(proof,checked.trace):null;
    }catch(_){return null;}
  }

  // The projected small-enumeration presentation is selected only by the
  // selection metadata marker, and only after the shared hook re-verifies the
  // raw proof, original input, claims containers and complete View coverage.
  // A selected-but-invalid presentation returns empty output instead of
  // silently falling back to the ordinary conditional wall-chain cards.
  function projectedEnumerationOutput(proof, input, kind) {
    const presentation = proof && proof.selection && proof.selection.presentation;
    if (presentation === undefined) return null;
    if (!presentation || typeof presentation !== 'object' ||
        presentation.type !== 'projected-wall-enumeration') return '';
    if (!input || typeof input !== 'object' || Array.isArray(input)) return '';
    if (!ProofSearch || typeof ProofSearch.completeWallProjectedEnumeration !== 'function')
      return '';
    const shown = ProofSearch.completeWallProjectedEnumeration(proof, input);
    if (!shown) return '';
    return kind === 'html' ? shown.html : shown.text;
  }

  function renderProofHtml(proof, input) {
    const projected = projectedEnumerationOutput(proof, input, 'html');
    if (projected !== null) return projected;
    if (proof && Object.prototype.hasOwnProperty.call(proof, 'version') && proof.version !== 1) {
      if (LocalClueView?.handles?.(proof)) return LocalClueView.html(proof, input);
      return AlgebraView.renderUnifiedProofHtml(proof, input);
    }
    const noNeighbor=readableNoMineNeighbor(proof);
    if(noNeighbor)return noNeighbor.html;
    const relay=readableCountRelay(proof,input);
    if(relay)return relay.html;
    const zeroPairs=readableZeroPairs(proof);
    if(zeroPairs)return zeroPairs.html;
    const overlap = readableSingleStepProof(proof);
    if (overlap) return overlap.html;
    const crossDisjoint=readableCrossDisjointGroups(proof);
    if(crossDisjoint)return crossDisjoint.html;
    const triple=TripleFillGroupsView.render(proof);
    if(triple)return triple.html;
    const facts = Int8Array.from(proof.facts);
    const target = proof.target;
    const direct = proof.mode === 'direct' || (proof.root && proof.root.direct);
    const rootAssume = direct ? null : proof.root.assume;
    const evParts = [];
    if (proof.clues.length) evParts.push('图中橄榄底的证据线索格');
    if (proof.conn) evParts.push('[C] 八连通');
    if (proof.quad) evParts.push('[Q] 无方');
    if (proof.triple) evParts.push('[T] 无三连');
    if (proof.domino) evParts.push('[D] 多米诺');
    if (proof.total != null) evParts.push(`[R] 总雷数=${proof.total}`);
    let html = '<div class="phtml">';
    html += `<div class="ptheorem"><b>定理</b>：在提示证据 [ ${evParts.join(' + ') || '无'} ] 与盘面已知事实（⚑=已知雷；已翻开的数字格与 ? 格=已知安全格）下，${target.value === MINE ? '<b>绿框目标格必为雷</b>' : '<b>绿框目标格必为空</b>'}。</div>`;
    if (proof.multi) html += '<p>[M] 多雷：灰底或灰色顶边标出染色格，里面的雷在线索中计 2；[R] 总雷数按雷格计。</p>';
    if (proof.liar) html += '<p>[L] 误差：每条线索允许的实际值是显示值减 1 或加 1。</p>';
    if (proof.wall) html += '<p>[W] 数墙：沿八个邻位围成的环读数，每个数字是一段连续雷的长度；越界视为空。</p>';
    const initFig = renderFigure(proof, facts, { targetCell: target.cell });
    const hasPathSplit = direct && proof.root.steps.some(s => isPathCaseSplit(s.rule));
    const hasCaseAnalysis = direct && hasExplicitCases(proof);
    const subsetOnly = direct && proof.root.steps.length && (() => {
      const before = facts.slice();
      return proof.root.steps.every(step => {
        if (!inspectReadableClueDiff(proof, step, before)) return false;
        for (const x of step.conclusions) before[x.cell] = x.val;
        return true;
      });
    })();
    const capacityOnly=direct&&proof.root.steps.length&&(()=>{
      const before=facts.slice();
      return proof.root.steps.every(step=>{
        const readable=AlgebraView.inspectWeightedCapacity(proof,before,step);
        if(!readable)return false;
        for(const x of step.conclusions)before[x.cell]=x.val;
        return true;
      });
    })();
    const differenceOnly=direct&&proof.root.steps.length&&(()=>{
      const before=facts.slice();
      return proof.root.steps.every(step=>{
        if(!WeightedDifference.inspect(proof,before,step))return false;
        for(const x of step.conclusions)before[x.cell]=x.val;
        return true;
      });
    })();
    const hasWeightedCounts = !capacityOnly&&!differenceOnly&&proof.root.steps.some(isWeightedStep);
    const hasLinearBounds = proof.root.steps.some(s => s.kind === 'linear-bound');
    const hasOverlapBound = proof.root.steps.some(s => ['liar-count-chain', 'liar-overlap-bound'].includes(s.rule?.type));
    const hasRegionalProjection = proof.root.steps.some(s =>
      s.rule?.type === 'liar-count-chain' && s.rule.ops.some(op => op.kind === 'project-count'));
    const hasRegionFormulas = !subsetOnly && (hasLinearBounds || hasWeightedCounts || proof.root.steps.some(s =>
      ['clue-diff', 'quad-diff-cover', 'intersection'].includes(s.rule?.type)));
    const hasBounds = hasWeightedCounts || proof.root.steps.some(s => s.kind === 'bound');
    const hasQuadCover = proof.root.steps.some(s => s.rule?.type === 'quad-diff-cover');
    const hasLocalCover = proof.root.steps.some(s => s.kind === 'mine-fact' && s.rule.type === 'cover');
    const smallEnumeration=direct&&proof.wall&&proof.root.steps.length===1&&
      WallEnumeration.inspect(proof,facts,proof.root.steps[0]);
    const compactEnumeration = smallEnumeration?.mode === 'compact-window-min-gap';
    const modeText = direct ? (smallEnumeration?'下面逐一核对少量完整雷位。':hasCaseAnalysis ? '下面用分类讨论直接证明。' : hasLocalCover ? '下面分步推导。' : '下面直接证明。')
      : '下面用反证法证明。';
    const legendTail = smallEnumeration
      ? '字母按本步图中的标记读取，颜色区分需要比较的格组。'
      : direct
      ? '白色描边=这一步引用的线索，紫色框 ≥1=至少有一雷的格组。' +
        (hasBounds
          ? '蓝色细框标出本步算出的其他格组雷数界限，框内的「雷」或「空」表示该格已确定。其余新推出的格子用黄色描边。'
          : '黄色描边=这一步新推出的格子。' +
            (hasPathSplit ? '图中细框=各分类情况涉及的线索邻格。'
              : hasQuadCover ? '编号紫框=参与计数的 2×2 方块。' : ''))
      : '黄色描边=这一步新推出的格子，白色描边=这一步引用的线索，紫框 ≥1=至少有一雷的格组，编号紫框=参与计数的 2×2 方块，红色描边=冲突所在，虚线蓝框=反证假设格。';
    const onlyWeighted = direct && proof.root.steps.length && proof.root.steps.every(s => isWeightedStep(s) || isParityStep(s));
    const onlyMineFacts = direct && proof.root.steps.length && proof.root.steps.every(s => s.kind === 'mine-fact');
    const guide = subsetOnly||differenceOnly ? '条纹区是两条线索共同看到的未知格，色区是它们各自多看到的未知格。白框标出本步引用的线索，黄色描边标出本步推出的雷或空格。'
      : capacityOnly ? '白框标出本步引用的线索，字母指向本步比较的格子。染色格的雷计 2 点，未染色格的雷计 1 点。'
      : hasOverlapBound ? '白框标出本步引用的线索。每张图按本步重新划区，色区表示整片区域的' +
      (proof.multi ? '总点数（染色雷计 2 点）' : '总雷数') + (hasRegionalProjection && proof.multi
        ? '。目标格按点数计时遵循同样的权重；算式里若把它写成格子状态，空为 0、雷为 1。'
        : '；单独写「目标格」时，空为 0、雷为 1。')
      : onlyMineFacts ? '步骤图中，白框标出本步用到的线索，编号紫框标出用到的 2×2 方块；各步的同一字母代表同一格。'
      : onlyWeighted ? '步骤图中，白框标出本步用到的线索。' +
        (proof.root.steps.some(isParityStep) ? '各步的同一字母代表同一格。' : '')
      : compactEnumeration ? legendTail
        : `${legendTail}若有字母，按本步图中的标记读；算式中有雷为 1，无雷为 0。`;
    const regionGuide = hasRegionFormulas
      ? `算式里的色区只对应本步盘面，表示该区的雷数${proof.multi ? '；加权时按点计' : ''}。需要时可展开「逐格算式」。` : '';
    const branchGuide=proof.root.steps.some(s=>['wall-layout-cases','wall-flag-relay-cases','wall-position-cases'].includes(s.rule?.type))
      ? '每个情况单独画图。青色虚线里的雷或空只在本支成立，合并后才是正式结论。' : '';
    html += cardHtml(initFig, `<b>提示局面</b>：橄榄底=提示证据线索，绿框 <b>!</b> = 目标格。${modeText}${branchGuide}${regionGuide}${guide}`, 'poverview');
    if (!direct) {
      const st = facts.slice();
      st[rootAssume.cell] = rootAssume.val;
      const assumeFig = renderFigure(proof, st, { assumedCells: [rootAssume.cell], targetCell: target.cell });
      html += cardHtml(assumeFig, `<b>反证假设</b>：绿框目标格为${valText(rootAssume.val)}（虚线蓝框）。`, 'passumption');
    }
    html += renderNodeCards(proof, proof.root, facts, []);
    if (direct) {
      html += `<div class="pconclude">综上，绿框目标格必为${valText(target.value)}。 ∎</div>`;
    } else {
      html += `<div class="pconclude">因此反设不成立，故绿框目标格必为${valText(target.value)}。 ∎</div>`;
    }
    html += '</div>';
    return html;
  }

  // ---------- legacy coordinate-only text proof (debugging aid) ----------
  function renderProofText(proof, input) {
    const projected = projectedEnumerationOutput(proof, input, 'text');
    if (projected !== null) return projected;
    if (proof && Object.prototype.hasOwnProperty.call(proof, 'version') && proof.version !== 1) {
      if (LocalClueView?.handles?.(proof)) return LocalClueView.text(proof, input);
      return AlgebraView.renderUnifiedProofText(proof, input);
    }
    if (proof && proof.wall === true && proof.mode === 'direct' &&
        proof.root?.steps?.length === 1 &&
        proof.root.steps[0]?.kind === 'derive' &&
        proof.root.steps[0]?.rule?.type === 'wall-unit') {
      const compact = WallEnumeration.render(
        proof, proof.facts, { ...proof.root.steps[0], kind: 'derive' }, { first: 1 });
      if (compact?.analysis?.mode === 'compact-window-min-gap') return compact.text;
    }
    const noNeighbor=readableNoMineNeighbor(proof);
    if(noNeighbor)return noNeighbor.text;
    const relay=readableCountRelay(proof,input);
    if(relay)return relay.text;
    const zeroPairs=readableZeroPairs(proof);
    if(zeroPairs)return zeroPairs.text;
    const overlap = readableSingleStepProof(proof);
    if (overlap) return overlap.text;
    const crossDisjoint=readableCrossDisjointGroups(proof);
    if(crossDisjoint)return crossDisjoint.text;
    const triple=TripleFillGroupsView.render(proof);
    if(triple)return triple.text;
    const N = proof.N;
    const cn = (i) => cellName(N, i);
    const target = proof.target;
    const evParts = [];
    const clueValue = c => proof.wall ? E.wallLabel(c.value) : c.value;
    for (const c of proof.clues) evParts.push(`${cn(c.cell)}=${clueValue(c)}`);
    if (proof.conn) evParts.push('[C] 八连通');
    if (proof.quad) evParts.push('[Q] 无方');
    if (proof.triple) evParts.push('[T] 无三连');
    if (proof.domino) evParts.push('[D] 多米诺');
    if (proof.total != null) evParts.push(`[R] 总雷数=${proof.total}`);
    if (proof.multi) evParts.push('[M] 染色格在线索中计 2，[R] 仍按雷格计');
    if (proof.liar) evParts.push('[L] 每条线索的实际值为显示值减 1 或加 1');
    if (proof.wall) evParts.push('[W] 每个数字是环上一段连续雷的长度，越界视为空');
    const clueRef = (c) => `${cn(c.cell)}=${clueValue(c)}`;
    const liarCtx = { N, clues: proof.clues, multi: proof.multi, liar: proof.liar, wall: proof.wall, total: proof.total, adj: buildAdj(N) };
    const textLiarClue = (clue, state) => describeLiarClue(liarCtx, clue, Count.numericClueInfo(liarCtx, state, clue), cn(clue.cell)) + '。';
    const textLiarPair = (rule, state) => {
      const info = Liar.inspectPair(liarCtx, state, rule);
      const diff = Liar.pairDifference(liarCtx, info);
      const conclusions = describeCellConclusions(info.conclusions, cn);
      if (diff) return describeLiarDifference(info, diff, proof.multi, [`线索 ${cn(rule.c1.cell)}`, `线索 ${cn(rule.c2.cell)}`,
        cellsName(N, info.a), cellsName(N, info.b)], conclusions);
      return describeLiarPair(liarCtx, info, [`线索 ${clueRef(rule.c1)}`, `线索 ${clueRef(rule.c2)}`,
        '公共区 ' + cellsName(N, info.shared), cellsName(N, info.a), cellsName(N, info.b)]) + conclusions;
    };
    function textDerive(rule, concl, stateBefore, firstNumber, wallCards) {
      if (rule.type === 'wall-group-cover') return GroupCover.cards(proof,stateBefore,rule,firstNumber,null,View);
      if (rule.type === 'wall-overlap-fill') return wallOverlapFillCards(proof,stateBefore,rule,firstNumber);
      if (rule.type === 'wall-run-transfer') return wallRunTransferCards(proof,stateBefore,rule,firstNumber);
      if (rule.type === 'wall-chain') return wallChainCards(proof, stateBefore, rule, firstNumber);
      if (rule.type === 'wall-unit') return wallUnitCards(proof,stateBefore,{rule,conclusions:concl},wallCards,firstNumber);
      if (rule.type === 'liar-clue-unit') return textLiarClue(rule.clue, stateBefore) + describeCellConclusions(concl, cn);
      if (rule.type === 'liar-pair-unit') return textLiarPair(rule, stateBefore);
      if (rule.type === 'total-partition') {
        const info = totalPartitionInfo(liarCtx, stateBefore, rule.clue);
        return describeTotalPartition(liarCtx, info, `线索 ${clueRef(rule.clue)}`, '未知邻格', '其余未知格') + describeCellConclusions(concl, cn);
      }
      if (rule.type === 'weighted-clue-unit') {
        const [x] = concl;
        const info = weightedInfo(N, stateBefore, rule.clue, buildAdj(N), { cell: x.cell, val: 1 - x.val });
        return `若 ${cn(x.cell)} 为${valText(1 - x.val)}，${weightedReason(rule.clue, info)}，故该格必为${valText(x.val)}。`;
      }
      if (rule.type === 'quad-unit') {
        return `由 [Q] 无方：以 ${cn(rule.top)} 为左上角的 2×2 区域中，其余三格都已知为空，故 ${cn(concl[0].cell)} 必为雷。`;
      }
      if (rule.type === 'triple-unit') return `由 [T] 无三连：连续三格 ${cellsName(N, rule.cells)} 中已有两颗雷，故 ${cn(concl[0].cell)} 必为空。`;
      if (rule.type === 'quad-diff-cover') {
        const cell = concl[0].cell;
        const info = quadDiffCoverInfo(N, stateBefore, rule.c1, rule.c2, cell, rule.tops, buildAdj(N));
        const [compare, fill] = describeQuadDiffCover(info, cell, cn, `线索 ${clueRef(rule.c1)}`, `线索 ${clueRef(rule.c2)}`, ' ');
        return [{ outcome: `${cn(cell)} ≥ ${sumOf(info.d.A, cn)}`, text: compare },
          { outcome: assignmentTitle(concl, cells => cellsName(N, cells)), text: fill }];
      }
      if (rule.type === 'quad-quota') {
        const info = quadPackingInfo(N, stateBefore, rule.clue, rule.tops, buildAdj(N));
        const groups = info.groups.map(g => `{${cellsName(N, g)}}`).join('、');
        return `由 [Q] 无方：互不重叠的 ${groups} 各至少有一颗雷，恰好用完线索 ${clueRef(rule.clue)} 剩下的 ${info.need} 颗雷，故 ${cellsName(N, info.outside)} 全为空。`;
      }
      if (rule.type === 'quad-overlap-quota') {
        const info = quadOverlapInfo(N, stateBefore, rule.source, rule.clue, rule.tops, buildAdj(N));
        const groups = info.groups.map(g => `{${cellsName(N, g)}}`).join('、');
        return `由 [Q] 无方，${info.groups.length === 1 ? '格组' : '各格组'} ${groups} 至少有一颗雷，且只属于线索 ${clueRef(rule.source)} 的邻格。因此两条线索的共有格 ${cellsName(N, info.shared)} 至多有 ${info.limit} 颗雷。线索 ${clueRef(rule.clue)} 还需 ${info.r2} 颗雷，故其独有邻格 ${cellsName(N, info.rest)} 全为雷。`;
      }
      if (rule.type === 'quad-joint-quota') {
        const { first, second, p, q } = quadJointInfo(N, stateBefore, rule.source, rule.clue, rule, buildAdj(N));
        const groups = arr => arr.map(g => `{${cellsName(N, g)}}`).join('、');
        const carry = cellsName(N, first.shared), meet = cellsName(N, second.shared);
        const pUsed = p.groups.length ? `，先扣除 ${groups(p.groups)} 各至少一雷` : '';
        const qUsed = q.groups.length ? `，再扣除 ${groups(q.groups)} 各至少一雷` : '';
        return [{ outcome: `${carry} 至少有 1 颗雷`,
          text: `由 [Q]，${groups(first.groups)} 各需要一雷。线索 ${clueRef(rule.source)} 还需 ${p.need} 颗雷${pUsed}，两组独有格 ${cellsName(N, first.wings)} 合计至多一雷，因此共有格 ${carry} 至少有一雷。` },
        { outcome: assignmentTitle(concl, cells => cellsName(N, cells)),
          text: `线索 ${clueRef(rule.clue)} 还需 ${q.need} 颗雷，扣掉结论 ${firstNumber} 的 ${carry} 中至少一雷${qUsed}，给 ${groups(second.groups)} 合计至多留一雷。两组各需一雷，这颗雷就在共有格 ${meet}${second.shared.length === 1 ? '（该格必为雷）' : ' 中'}，独有格 ${cellsName(N, second.wings)} 全为空。` }];
      }
      if (rule.type === 'clue-unit') {
        const { m, u } = basicCounts(proof.N, stateBefore, rule.clue);
        const cells = cellsName(N, concl.map(x => x.cell));
        if (rule.mode === 'all-safe') {
          if (rule.partial) return `由线索 ${clueRef(rule.clue)}，邻格已有 ${m} 颗雷，恰好满足线索，因此其中的 ${cells} 为空。`;
          return `由线索 ${clueRef(rule.clue)}：邻格已有 ${m} 颗雷，恰好满足线索，故其余 ${u} 个未知邻格 ${cells} 全为空。`;
        }
        return `由线索 ${clueRef(rule.clue)}：邻格已有 ${m} 颗雷，还需 ${rule.clue.value - m} 颗但只剩 ${u} 个未知邻格，故 ${cells} 全为雷。`;
      }
      if (rule.type === 'total-unit') {
        const { m, u } = basicCounts(proof.N, stateBefore);
        const cells = cellsName(N, concl.map(x => x.cell));
        if (rule.mode === 'all-safe') {
          return `由 [R] 总雷数=${rule.total}：盘面已有 ${m} 颗雷，恰好达到总雷数，故其余 ${u} 个未知格 ${cells} 全为空。`;
        }
        return `由 [R] 总雷数=${rule.total}：盘面已有 ${m} 颗雷，还差 ${rule.total - m} 颗但只剩 ${u} 个未知格，故 ${cells} 全为雷。`;
      }
      if (rule.type === 'conn-cut') {
        const v = rule.cell, a = rule.pair[0], b = rule.pair[1];
        return `由 [C] 八连通：若 ${cn(v)} 为空，${cn(a)} 与 ${cn(b)} 两颗雷将分属两个互不连通的非安全连通块（所有连通路径必经 ${cn(v)}），故 ${cn(v)} 必为雷。`;
      }
      if (rule.type === 'clue-cut') {
        const { cell: x, S, anchor } = rule;
        const route = S.includes(x) ? `若组里的雷不在 ${cn(x)}，它要连到` : '组里的雷要连到';
        const dest = anchor == null ? '其他已知雷' : `雷 ${cn(anchor)}`;
        const need = rule.clue.value - rule.m;
        const outside = rule.u - S.length;
        return `由线索 ${clueRef(rule.clue)}：邻格还需 ${need} 颗雷，组外只有 ${outside} 个未知邻格，故 ${cellsName(N, S)} 中至少有一格是雷。${route}${dest}，必须经过 ${cn(x)}。所以由 [C] 八连通，${cn(x)} 必为雷。`;
      }
      if (rule.type === 'clue-overlap-unit') {
        const cells = cellsName(N, concl.map(c => c.cell));
        return `由线索 ${clueRef(rule.source)}，${cellsName(N, rule.S)} 中至少有 ${rule.need} 颗雷。这些格也在线索 ${clueRef(rule.clue)} 的邻格中，加上已知的 ${rule.m} 颗雷，恰好达到线索要求的 ${rule.clue.value} 颗。因此其余未知邻格 ${cells} 全为空。`;
      }
      if (rule.type === 'path-quota') {
        const [a, b] = rule.pair;
        return describePathQuota(rule, {
          source: ` ${clueRef(rule.source)}`, clue: ` ${clueRef(rule.clue)}`,
          group: cellsName(N, rule.group), rest: cellsName(N, rule.rest),
          ends: `雷 ${cn(a)} 与 ${cn(b)}`, target: cn(concl[0].cell), line: '',
        });
      }
      if (rule.type === 'path-split') {
        const x = concl[0].cell, a = rule.pair[0], b = rule.pair[1];
        const parts = rule.clues.map(rc => {
          return `在线索 ${clueRef(rc)} 的未知邻格（除 ${cn(x)} 外）中经过至少 ${rc.need} 个不同格，用完这条线索的余量。`;
        });
        let cover = '';
        if (rule.reachable) {
          const frontier = [...pathSplitFrontier(N, stateBefore, new Set(rule.reachable))].sort((a, b) => a - b);
          cover = `若${pathSplitCaps(rule.clues)}，从 ${cn(a)} 可到的 ${rule.reachable.length} 格不含 ${cn(b)}。` +
            (frontier.length && frontier.length <= 8 ? `离开该区域须经过 ${cellsName(N, frontier)} 中的一格。` : '');
        }
        if (rule.clues.length === 1) {
          const [rc] = rule.clues;
          return `按 [C]，已知雷 ${cn(a)} 与 ${cn(b)} 之间必有雷路。${cover}` +
            `雷路因此必须在 ${cellsName(N, rc.outside)} 经过至少 ${rc.need} 格，用完线索 ${clueRef(rc)} 的余量，故 ${cn(x)} 必为空。`;
        }
        return {
          intro: `分类讨论（按 [C] 连通路径）：已知雷 ${cn(a)} 与 ${cn(b)} 之间必有一条雷路。${cover}至少有一种情况成立：`,
          cases: parts, merge: `每种情况都用完了一条线索的余量，因此 ${cn(x)} 必为空。`,
        };
      }
      if (rule.type === 'conn-gate-quota') {
        if (Array.isArray(rule.quotas)) {
          const targetCellG = Number.isInteger(rule.target) ? rule.target : rule.core[0];
          const clueIndexG = new Map((proof.clues || []).map((c, i) => [c.cell, i]));
          const clueNameG = c => {
            const i = clueIndexG.get(c.cell);
            return Number.isInteger(i) ? `线索${caseBadge(i)}（${cn(c.cell)}=${c.value}）` : `线索 ${clueRef(c)}`;
          };
          const gateTextG = rule.gates.map((g, i) => `窄口${caseBadge(i)}${cellsName(N, g.cells)}`).join('、');
          const witnessTextG = rule.gates.map((g, i) => {
            const w = g.witness || {};
            const title = `窄口${caseBadge(i)}（${cellsName(N, g.cells)}）`;
            if (w.kind === 'known') return `${title}隔开两颗已知雷 ${cn(w.a)}、${cn(w.b)}，[C] 要求连通，故这个窄口含雷。`;
            if (w.kind === 'clue') {
              const cnt = resolveWitnessCounts(N, stateBefore, w.clue, w.cells, g.cells, w.need, w.outside);
              const outsidePhrase = Number.isInteger(cnt.outside) ? `候选区和窄口之外只剩 ${cnt.outside} 个邻格，` : '';
              return `${title}把候选区 ${cellsName(N, w.cells)} 与已知雷 ${cn(w.b)} 分开；${clueNameG(w.clue)}还需 ${cnt.need} 雷，${outsidePhrase}差额雷只能在候选区或窄口，而候选区的雷要连到已知雷也必须经过窄口，所以窄口含雷。`;
            }
            if (w.kind === 'clue-clue') {
              const cnt1 = resolveWitnessCounts(N, stateBefore, w.clue1, w.cells1, g.cells, w.need1, w.outside1);
              const cnt2 = resolveWitnessCounts(N, stateBefore, w.clue2, w.cells2, g.cells, w.need2, w.outside2);
              const side = (clue, cells, cnt) =>
                `${clueNameG(clue)}还需 ${cnt.need} 雷，候选区 ${cellsName(N, cells)} 与窄口之外只剩 ${cnt.outside} 个邻格，窄口为空时该区必出雷`;
              return `${title}两侧候选区 ${cellsName(N, w.cells1)}、${cellsName(N, w.cells2)}：${side(w.clue1, w.cells1, cnt1)}；${side(w.clue2, w.cells2, cnt2)}。[C] 要求这两颗雷连通，删掉窄口后两侧分离，雷路只能经过窄口，所以窄口含雷。`;
            }
            return `${title}是图上的分隔组。`;
          }).join('\n');
          const quotaNamesG = rule.quotas.map(clueNameG).join('、');
          let pinTextG = '';
          if (Array.isArray(rule.pins) && rule.pins.length) {
            pinTextG = rule.pins.map(p => {
              const cc = (proof.clues || []).find(c => c.cell === p.clue?.cell && c.value === p.clue?.value) || p.clue;
              const cnt = basicCounts(N, stateBefore, cc);
              return `${clueNameG(p.clue)}读数 ${cc.value}，邻格已有 ${cnt.m} 颗旗雷、线索已满，故其未知邻格 ${cn(p.cell)} 安全`;
            }).join('；') + '；';
          }
          return `先看纯图结构：${gateTextG} 都是删除后会切断两侧的分隔组。\n${witnessTextG}\n所以每个窄口至少含一颗雷。这 ${rule.gates.length} 个窄口的公共部分是 ${cellsName(N, rule.core)}。若公共部分没有雷，每个窄口就只能依靠自己的独有残组；这些残组互不重叠，因此 ${rule.gates.length} 个窄口需要 ${rule.gates.length} 颗不同的雷。但所有残组都落在${quotaNamesG}的未知邻格中，联立各线索的剩余名额与邻格重叠后，残组并集至多容纳 ${rule.cap} 颗雷，立刻放不下 ${rule.gates.length} 颗。这个分支马上矛盾，所以公共部分至少有一颗雷。${pinTextG}因此 ${cn(targetCellG)} 必为雷。`;
        }
        const targetCell = rule.core[0];
        const clueIndex = new Map((proof.clues || []).map((c, i) => [c.cell, i]));
        const clueName = c => {
          const i = clueIndex.get(c.cell);
          return Number.isInteger(i) ? `线索${caseBadge(i)}（${cn(c.cell)}=${clueValue(c)}）` : `线索 ${clueRef(c)}`;
        };
        const gateText = rule.gates.map((g, i) => `窄口${caseBadge(i)}${cellsName(N, g.cells)}`).join('、');
        const witnessText = rule.gates.map((g, i) => {
          const w = g.witness || {};
          const title = `窄口${caseBadge(i)}（${cellsName(N, g.cells)}）`;
          if (w.kind === 'known') return `${title}隔开两颗已知雷 ${cn(w.a)}、${cn(w.b)}，[C] 要求连通，故这个窄口含雷。`;
          if (w.kind === 'clue') {
            const cnt = resolveWitnessCounts(N, stateBefore, w.clue, w.cells, g.cells, w.need, w.outside);
            return `${title}把候选区 ${cellsName(N, w.cells)} 与已知雷 ${cn(w.b)} 分开；${clueName(w.clue)}还需 ${cnt.need} 雷，候选区和窄口之外只剩 ${cnt.outside} 个邻格，差额雷只能在候选区或窄口，候选区的雷连到已知雷也必经窄口，故窄口含雷。`;
          }
          return `${title}是图上的分隔组。`;
        }).join('\n');
        return `先看纯图结构：${gateText} 都是删除后会切断两侧的分隔组。\n${witnessText}\n所以每个窄口至少含一颗雷。这 ${rule.gates.length} 个窄口唯一的公共点就是 ${cn(targetCell)}，所以最自然的核对是先看它是否有雷。若 ${cn(targetCell)} 没有雷，每个窄口就只能依靠自己的独有残组；这些残组互不重叠，因此 ${rule.gates.length} 个窄口需要 ${rule.gates.length} 颗不同的雷。但残组都属于${clueName(rule.quota)}的未知邻格，该线索只剩 ${rule.cap} 颗雷，立刻放不下 ${rule.gates.length} 颗。这个分支马上矛盾，所以 ${cn(targetCell)} 必为雷。`;
      }
      if (rule.type === 'corridor-unit') {
        const S = rule.S, a = rule.pair[0], b = rule.pair[1];
        return `由 [C] 八连通：若瓶颈组 ${cellsName(N, S)} 全为空，${cn(a)} 与 ${cn(b)} 两颗雷将分属两个互不连通的非安全连通块（路径必经这组格子），故瓶颈组中至少有一格是雷；再由线索 ${clueRef(rule.clue)}：邻格已有 ${rule.m} 颗雷，恰好只剩 1 颗可放，必落在瓶颈组里，故其余 ${concl.length} 个未知邻格 ${cellsName(N, concl.map(x => x.cell))} 全为空。`;
      }
      if (rule.type === 'clue-diff') {
        const info = diffInfo(stateBefore, rule.c1, rule.c2, buildAdj(N));
        return describeClueDiff(info, cn, cells => cellsName(N, cells), `线索 ${clueRef(rule.c1)}`, `线索 ${clueRef(rule.c2)}`, ' ');
      }
      if (rule.type === 'n-clue-fill' || rule.type === 'n-pair-cancel' || rule.type === 'n-total-quota' || rule.type === 'n-network-cancel') {
        const nctx = { N, clues: proof.clues || [], total: proof.total, adj: buildAdj(N), cancellation: true, targetCell: target ? target.cell : null };
        const model = Cancellation.narration(rule, nctx, stateBefore, concl);
        return model.lines.join(' ');
      }
      if (rule.type === 'x-clue-fill' || rule.type === 'x-network') {
        const xctx = { N, clues: proof.clues || [], total: proof.total, adj: buildAdj(N), cross: true, reach: proof.reach || 2, targetCell: target ? target.cell : null };
        const model = Cross.narration(rule, xctx, stateBefore, concl);
        let out = model.lines.join(' ');
        if (Array.isArray(model.legend) && model.legend.length) {
          out += ' 字母对照：' + model.legend.map(e => `${e.label}＝${e.cells.map(c => cn(c)).join('、')}`).join('；') + '。';
        }
        return out;
      }
      return '（未知推导规则）';
    }
    function textConflict(cf, state) {
      if (cf.type === 'wall-conflict') return describeWall(proof, state, cf, c => '线索 ' + clueRef(c),
        cells => '公共区 ' + cellsName(N, cells));
      if (cf.type === 'liar-clue-conflict') return '矛盾：' + textLiarClue(cf.clue, state);
      if (cf.type === 'liar-pair-conflict') return textLiarPair(cf, state);
      if (cf.type === 'weighted-clue-conflict') return `矛盾：${weightedReason(cf.clue, weightedInfo(N, state, cf.clue, buildAdj(N)))}。`;
      if (cf.type === 'triple-conflict') return `矛盾：连续三格 ${cellsName(N, cf.cells)} 全为雷，违反 [T] 无三连。`;
      if (cf.type === 'quad-conflict') return `矛盾：以 ${cn(cf.top)} 为左上角的 2×2 区域四格全空，违反 [Q] 无方。`;
      if (cf.type === 'quad-quota-conflict') {
        const info = quadPackingInfo(N, state, cf.clue, cf.tops, buildAdj(N));
        return describeQuadQuotaConflict(info, cf.clue, cn, `线索 ${clueRef(cf.clue)}`, ' ');
      }
      if (cf.type === 'count-capacity-conflict') {
        const info = Count.inspectCountConflict(cf, { ...proof, adj: buildAdj(N) }, state);
        return `矛盾：未定邻格至多有 ${info.cap.value} 颗雷，但线索 ${clueRef(cf.clue)} 扣去当前确定的雷后仍需 ${info.source.need} 颗雷，无法满足。`;
      }
      if (cf.type === 'clue-conflict') {
        const { m, u } = basicCounts(proof.N, state, cf.clue);
        if (cf.kind === 'too-many') return `矛盾：线索 ${clueRef(cf.clue)} 的邻格中已确定 ${m} 颗雷，超过线索值 ${cf.clue.value}。`;
        return `矛盾：线索 ${clueRef(cf.clue)} 最多只能有 ${m + u} 颗雷（${m} 颗已知 + ${u} 个未知邻格），达不到线索值 ${cf.clue.value}。`;
      }
      if (cf.type === 'total-conflict') {
        const { m, u } = basicCounts(proof.N, state);
        if (cf.kind === 'too-many') return `矛盾：由 [R] 总雷数=${cf.total}，盘面已确定有 ${m} 颗雷，超过总雷数。`;
        return `矛盾：由 [R] 总雷数=${cf.total}，盘面最多只能有 ${m + u} 颗雷（${m} 颗已知 + ${u} 个未知格），达不到总雷数。`;
      }
      if (cf.type === 'conn-conflict') {
        const a = cf.pair[0], b = cf.pair[1];
        return `矛盾：由 [C] 八连通，排除所有已确定为安全的格子后，已知雷 ${cn(a)} 与 ${cn(b)} 分属两个互不连通的区域，已无任何可用格能把它们连起来，与 [C] 矛盾。`;
      }
      if (cf.type === 'path-clue-conflict') {
        const [a, b] = cf.pair;
        return describeCluePathConflict(cf, `雷 ${cn(a)} 与 ${cn(b)} `, `经过的 ${cellsName(N, cf.group)}`, `线索 ${clueRef(cf.clue)} `);
      }
      if (cf.type === 'corridor-conflict') {
        const a = cf.pair[0], b = cf.pair[1];
        return `矛盾：由 [C] 八连通，若瓶颈组 ${cellsName(N, cf.S)} 全为空，${cn(a)} 与 ${cn(b)} 两颗雷将不连通，故瓶颈组中至少有一格是雷；但线索 ${clueRef(cf.clue)} 的邻格已有 ${cf.m} 颗雷，已达上限、无法再容纳瓶颈组里的雷，矛盾。`;
      }
      if (cf.type === 'clue-diff-conflict') {
        return `矛盾：线索 ${clueRef(cf.c1)} 与 ${clueRef(cf.c2)} 联立后，两线索共有格所需雷数同时要求 ≥ ${cf.info.sMin} 且 ≤ ${cf.info.sMax}，无解。`;
      }
      if (cf.type === 'assume-conflict') {
        return `矛盾：反设 ${cn(cf.cell)} 为${valText(cf.val)} 与已有赋值直接矛盾。`;
      }
      return '矛盾。';
    }
    const lines = [];
    const countCtx = { ...proof, adj: buildAdj(N) };
    const direct = proof.mode === 'direct' || (proof.root && proof.root.direct);
    lines.push(`定理：在提示证据 [ ${evParts.join(' + ') || '无'} ] 与盘面已知事实下，${cn(target.cell)} 必为${valText(target.value)}。`);
    if (direct) {
      const smallEnumeration=proof.wall&&proof.root.steps.length===1&&
        WallEnumeration.inspect(proof,proof.facts,proof.root.steps[0]);
      lines.push(smallEnumeration?'证明（少量枚举，逐一核对）：':
        hasExplicitCases(proof) ? '证明（分类讨论，直接证明）：' : '证明（直接证明）：');
    } else {
      lines.push(`证明（反证）：假设 ${cn(proof.root.assume.cell)} 为${valText(proof.root.assume.val)}。`);
    }
    function emitNode(node, depth, state0, assumedCells=[]) {
      const branch = createBranch(state0), { st, family } = branch;
      const assumed = node.assume ? [...assumedCells,node.assume.cell] : assumedCells;
      if (node.assume && st[node.assume.cell] === UNK) st[node.assume.cell] = node.assume.val;
      const pad = '  '.repeat(depth);
      if (node.conflict && node.conflict.type === 'assume-conflict') {
        lines.push(pad + textConflict(node.conflict, st));
        return;
      }
      let number = 0;
      const nameCells = cells => cellsName(N, cells);
      const assignment = step => assignmentTitle(step.conclusions, nameCells);
      const emitConclusion = (slot, title, body) => {
        const reason = Array.isArray(body) ? '\n' + body.map(line => pad + '   ' + line).join('\n') : body ? ' ' + body : '';
        lines.push(pad + `${slot}. 结论 ${slot}：${title}。${reason}`);
      };
      const countText = step => describeCountStep(step, countCtx, st, family('bound'),
        nameCells, c => ` ${clueRef(countCtx.clues.find(clue => clue.cell === c))} `, cells => `格组 ${nameCells(cells)} `,
        cells => sumOf(cells, cn), ' ', null, id => branch.number('bound', id));
      const countCards = Certificate.planCountCards(node.steps);
      for (const step of node.steps) {
        const first = number + 1;
        const wallCards = Certificate.wallCardPlan(proof,st,step);
        const planned = countCards.get(step);
        const width = planned ? Number(!planned.hidden) : wallCards?.length ?? cardCount(step,countCtx,st,branch);
        const reference = id => branch.number(step.kind, id);
        if (planned ? planned.hidden : step.presentation?.hidden) { branch.apply(step, first); continue; }
        const difference=WeightedDifference.card(countCtx,st,step,{number:first});
        const capacity=AlgebraView.weightedCapacityCard(countCtx,st,step,first);
        if(difference){
          lines.push(pad+difference.writer.text([difference.card]));
        } else if(capacity) {
          lines.push(pad+capacity.writer.text([capacity.card]));
        } else if(planned?.type==='count-triple-relay'||planned?.type==='determined-count') {
          const {card}=AlgebraView.countDerivationCard(proof,step,st,countCtx,family('bound'),first,planned.steps,id=>branch.number('bound',id));
          emitConclusion(first,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
        } else if (step.kind === 'mine-fact') {
          const { fact, rule } = step;
          const info = MineRules.inspect(step, countCtx, st, family(step.kind));
          const claim = fact.type === 'implication'
            ? `${cellsName(N, fact.cells)}${fact.cells.length > 1 ? ' 中任意一格' : ''} 有雷，则 ${cn(fact.target)} 有雷`
            : fact.cells.length === 1 ? `${cn(fact.cells[0])} 必为雷`
              : `${cellsName(N, fact.cells)} 中至少有一格是雷`;
          const ref = id => `结论 ${reference(id)}`;
          const sourceName = s => s.kind === 'quad' ? `[Q] 方块（左上角 ${cn(s.top)}）`
            : s.kind === 'clue' ? `线索 ${clueRef(countCtx.clues.find(c => c.cell === s.cell))}`
              : s.kind === 'total' ? '[R] 总雷数' : ref(s.id);
          let reason;
          if (rule.type === 'clue-comparison') {
            const { small, large, larger, smaller, gap } = info;
            reason = `${sourceName(large.ref)}的独有格 ${cellsName(N, larger)} 比${sourceName(small.ref)}的独有格 ${cellsName(N, smaller)} 多 ${gap} 颗雷；后者有雷就会填满前者。`;
          } else if (rule.type === 'cover') {
            const source = sourceName(info.cap.ref);
            const names = info.groups.map(g => sourceName(g.ref));
            reason = describeMineCover(info, {
              marked: fact.cells.map(cn).join('、'), names, source: ' ' + source,
              area: info.cap.ref.kind === 'total' ? '盘面上' : `${source}的邻格内`,
            });
          } else if (rule.type === 'group-source') {
            reason = `由${sourceName(info.source.ref)}。`;
          } else {
            reason = `由${ref(rule.group)}，无论哪格有雷：${info.paths.map(({ start, path }) =>
              path.length ? `${cn(start)} 经${path.map(e => ref(e.id)).join('、')}` : `${cn(start)} 本身在结论格组中`).join('；')}。`;
          }
          if (width>1 && rule.type==='resolve') {
            lines.push(pad+`第 ${first} 步 · 分类讨论：由${ref(rule.group)}，${nameCells(info.source.cells)}中至少有一雷。`);
            info.paths.forEach(({start,path},i)=>lines.push(pad+`第 ${first+i+1} 步 · 情况${caseBadge(i)}：若${cn(start)}有雷，`+
              (path.length?path.map(e=>`由${ref(e.id)}推出${cn(e.target)}有雷`).join('，再'):'这一格已在所求格组中')+'。'));
            emitConclusion(first+width-1,claim,'上述起点覆盖原格组，每条路径都到达所求格组。');
          } else emitConclusion(first, claim, reason);
        } else if (step.kind === 'linear-bound') {
          const info = Linear.inspect(step, countCtx, st, family(step.kind));
          const nameClue = c => `线索 ${clueRef(countCtx.clues.find(x => x.cell === c))}`;
          const result = step.conclusions;
          const cell = result?.length === 1 && result[0].val === MINE ? result[0].cell : null;
          const cover = cell == null ? null : Linear.regionCover(info, cell);
          const wholeMines = proof.multi && describeWholeMineQuota(countCtx, step, info, nameClue, cn, reference);
          const combination = proof.multi && describeWeightedCombination(countCtx, step, info, nameClue, ' ', cn);
          if (wholeMines) {
            emitConclusion(first, wholeMines.outcome, wholeMines.text);
          } else if (combination) {
            emitConclusion(first, combination.outcome, combination.text);
          } else if (cover) {
            const cells = coverCells(cover, cell);
            const total = cover.cap.ref.kind === 'total';
            const source = total ? '[R] 总雷数' : nameClue(cover.cap.ref.cell);
            const names = cover.groups.map(({ ref }) => `方块（左上角 ${cn(ref.top)}）`);
            const text = describeMineCover(linearCoverQuota(cover, cells, countCtx, st), {
              marked: cellsName(N, cells), names, source: ' ' + source, area: total ? '盘面上' : `${source}的邻格内`,
            });
            const prior = cover.reasons.length ? ` 这些格中至少有一雷；由结论 ${cover.reasons.map(reference).join('、')}，无论雷在哪格，都能推出 ${cn(cell)} 有雷。` : '';
            emitConclusion(first, assignment(step), text + prior);
          } else {
            const { title, text } = describeLinearStep(step, info, cn, nameClue, ' ', null, reference);
            emitConclusion(first, title, text);
          }
        } else if (step.kind === 'weighted-count') {
          const info = Weighted.inspect(step, countCtx, st, family(step.kind));
          const text = describeWeightedStep(N, step, info, cn, c => `线索 ${clueRef(countCtx.clues.find(x => x.cell === c))}`, ' ', reference);
          emitConclusion(first, step.conclusions ? assignment(step) : `${nameCells(step.count.cells)} 合计 ${step.count.value} 点`, text);
        } else if (step.kind === 'weighted-overlap') {
          const info = Weighted.inspectOverlap(step, countCtx, st);
          const nameClue = c => `线索 ${clueRef(countCtx.clues.find(x => x.cell === c))}`;
          const text = describeWeightedOverlap(N, step, info, nameClue, plainOverlapRegion, cn).join(' ');
          emitConclusion(first, assignment(step), text);
        } else if (isParityStep(step)) {
          const info = Weighted.inspectParity(step, countCtx, st, family(step.kind));
          const text = describeParityStep(step, info, cn, c => `线索 ${clueRef(c)} `, null, reference).join(' ');
          emitConclusion(first, parityOutcome(step, nameCells), text);
        } else if (step.kind === 'bound') {
          if(planned) {
            const {card}=AlgebraView.countDerivationCard(proof,step,st,countCtx,family('bound'),first,planned.steps,reference,assumed);
            emitConclusion(first,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
          } else if(step.rule.type==='joint-cap') {
            const {card}=AlgebraView.jointCountCard(proof,step,st,countCtx,first);
            emitConclusion(first,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
          } else if(proof.root.steps.some(s=>['shared-demand-conclusion','balanced-capacity'].includes(s.presentation?.type))) {
            const {card}=AlgebraView.sharedCountCard(proof,step,st,countCtx,family('bound'),first,id=>branch.number('bound',id));
            emitConclusion(first,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
          } else if (step.rule.type === 'group-switch') {
            const parts = countText(step).split('两种情况涵盖全部可能。')[0].trim().split(/(?<=。) /);
            lines.push(pad + `第 ${first} 步 · 情况一：${parts[0]}`);
            lines.push(pad + `第 ${first + 1} 步 · 情况二：${parts.slice(1).join(' ')}`);
            emitConclusion(first + 2, `格组 ${nameCells(step.bound.cells)} ${countWords(step.bound)}`, '两种情况涵盖全部可能。');
          } else if (step.presentation?.type === 'exact-partition') {
            const groups = step.presentation.regions || [Count.read(step.rule.from[1], countCtx, st, family('bound')), step.bound];
            const source = Count.read(step.rule.from[0], countCtx, st, family('bound'));
            const known = step.rule.from[0].kind === 'clue' ? countCtx.clues.find(c => c.cell === step.rule.from[0].cell).value - source.value : 0;
            const description = AlgebraView.describeExactPartition(groups, source.value, groups.map(g => nameCells(g.cells)), () => '已知计数约束', ' ', known);
            emitConclusion(first, description.title, description.text);
          } else if(step.presentation?.simple) {
            const {card}=AlgebraView.simpleRefutationCard(proof,step,st,countCtx,family('bound'),first);
            emitConclusion(first,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
          } else if (step.presentation?.type === 'count-remainder') {
            const source = Count.read(step.rule.from[0], countCtx, st, family('bound'));
            const cap = Count.read(step.rule.from[1], countCtx, st, family('bound'));
            emitConclusion(first, step.conclusions ? assignment(step) : `格组 ${nameCells(step.bound.cells)}至少有 ${step.bound.value} 颗雷`,
              `由线索与无三连，其他区域互不重叠、合计至多有 ${cap.value} 颗雷；线索 ${clueRef(countCtx.clues.find(c => c.cell === step.rule.from[0].cell))} 还需 ${source.value} 颗雷，因此剩余格组至少有 ${step.bound.value} 颗雷。`);
          } else emitConclusion(first, step.conclusions ? assignment(step) : `格组 ${nameCells(step.bound.cells)} ${countWords(step.bound)}`, countText(step));
        } else if (step.kind === 'derive') {
          const { rule, conclusions } = step;
          if(rule.type==='clue-diff') {
            const readable=readableClueDiffCard(proof,step,st,first);
            if(readable) {
              const c=readable.card;
              emitConclusion(first,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
            } else {
              const info=diffInfo(st,rule.c1,rule.c2,buildAdj(N));
              emitConclusion(first,assignment(step),describeClueDiff(info,cn,cells=>cellsName(N,cells),
                `线索 ${clueRef(rule.c1)}`,`线索 ${clueRef(rule.c2)}`,' '));
            }
          } else if(rule.type==='clue-difference-capacity') {
            AlgebraView.differenceCapacityCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if(['domino-partner-mine','domino-partner-safe','domino-run-cap',
            'domino-no-partner-safe','domino-shared-partner-safe','domino-reverse-shared-partner-safe','domino-path-shield-safe','domino-run-two-seal-safe','domino-corner-support-safe','domino-pair-clue-cap','domino-partner-set-cap','domino-unique-exit-mine',
            'domino-partner-subset-safe','domino-residual-run-fill',
            'domino-elbow-anchor','domino-l-corner-safe','domino-channel-mine','domino-l-spill-safe',
            'domino-run-spill-safe','domino-chain-saturation','domino-partner-quota-fill',
            'domino-block-cap-fill','domino-anchor-partner-fill','domino-diff-l-spill-safe','domino-partner-cover-cap',
            'domino-ladder-edge-safe','domino-total-region-fill','domino-clue-cap-mine','domino-partner-cap-mine','domino-quota-overflow','domino-local-network-fill'].includes(rule.type)) {
            AlgebraView.dominoClosureCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if(rule.type==='clue-exclusive-counts') {
            AlgebraView.exclusiveCountCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if(rule.type==='exact-group-cover') {
            AlgebraView.exactGroupCoverCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if(rule.type==='triple-partition-pack') {
            AlgebraView.partitionPackCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if(rule.type==='total-triple-capacity') {
            AlgebraView.totalCapacityCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if(rule.type==='clue-layout-cases') {
            AlgebraView.layoutCaseCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if(rule.type==='triple-pivot-cases') {
            rule.cases.forEach((item,i)=>{
              const before=st.slice(),prior=new Map(family('bound'));before[rule.pivot]=item.value;
              const trace=ts=>ts.map(t=>`由${t.ref.kind==='clue' ? '线索 '+cn(t.ref.cell) : t.ref.kind==='triple' ? '无三连 '+nameCells(t.ref.cells) : '已知区域计数'}，${nameCells(t.cells)}${t.val?'有雷':'为空'}`).join('；');
              const body=item.steps.map(s=>{
                const reason=s.rule.type==='joint-cap'?`若${nameCells(s.bound.cells)}同时有雷，${trace(s.rule.exclusion.trace)}，违反${s.rule.exclusion.conflict.kind==='triple'?'无三连 '+nameCells(s.rule.exclusion.conflict.cells):'线索 '+cn(s.rule.exclusion.conflict.cell)}；故这两格至多一雷。`
                  :s.rule.type==='implication-cap' ? `${cn(s.rule.start)}有雷时，${trace(s.rule.trace)}，故这两格至多一雷。`
                  :AlgebraView.describeCountStep(s,countCtx,before,prior,nameCells,c=>' '+clueRef(countCtx.clues.find(q=>q.cell===c))+' ',nameCells,cells=>sumOf(cells,cn),' ',null,id=>id);
                prior.set(s.id,s.bound);for(const x of s.conclusions||[])before[x.cell]=x.val;return reason;
              }).join(' ');
              emitConclusion(first+i,`${cn(rule.pivot)}${item.value?'有雷':'为空'}时，目标为空`,body+' '+trace(item.finish));
            });
            emitConclusion(first+2,assignment(step),'该格有雷、为空两种情况均推出目标为空。');
          } else if (['wall-layout-cases','wall-flag-relay-cases','wall-position-cases'].includes(rule.type)) {
            const render=rule.type==='wall-position-cases'?wallPositionCards:rule.type==='wall-flag-relay-cases'?wallFlagRelayCards:wallLayoutCards;
            render(proof,st,rule,first).forEach(({outcome,text},i)=>
              lines.push(pad+`第 ${first+i} 步：${outcome}。${text}`));
          } else if (rule.type === 'count-fill') {
            emitConclusion(first, assignment(step), countText(step));
          } else if (['clue-overlap-cases','group-count-cases','cell-count-cases'].includes(rule.type)) {
            AlgebraView.overlapCaseCards(proof, step, st, countCtx, first).forEach(c => emitConclusion(c.number,
              c.title.replace(/<[^>]*>/g, ''), c.text.replace(/<br>/g, ' ').replace(/<[^>]*>/g, '')));
          } else if(rule.type==='triple-batch'&&proof.root.steps.some(s=>s.presentation?.simple)) {
            const {card}=AlgebraView.simpleRefutationCard(proof,step,st,countCtx,family('bound'),first);
            emitConclusion(first,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
          } else if (rule.type === 'triple-batch') {
            emitConclusion(first, assignment(step), '由图中各条无三连及当前确定的雷，分别排空对应格。');
          } else if (rule.type === 'triple-local-relay') {
            AlgebraView.localRelayPanels(proof, step, st, countCtx, first, false).forEach(p => emitConclusion(p.number, p.title, p.body));
          } else if (rule.type === 'triple-pair-cover') {
            AlgebraView.pairCoverCards(proof,step,st,countCtx,first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if (rule.type === 'triple-deficit-cover') {
            AlgebraView.deficitCoverCards(proof,step,st,countCtx,family('bound'),first).forEach(c=>emitConclusion(c.number,c.title.replace(/<[^>]*>/g,''),c.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')));
          } else if (rule.type === 'triple-forward-exclusion') {
            const info = Count.inspectTripleForward(rule, countCtx, st, family('bound'));
            const {card}=AlgebraView.tripleForwardCard(proof,step,st,countCtx,family('bound'),first,id=>branch.number('bound',id));
            emitConclusion(first,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
          } else if (rule.type === 'triple-group-exclusion') {
            const info = Count.inspectTripleCover(rule, countCtx, st, family('bound'));
            emitConclusion(first, assignment(step), AlgebraView.describeTripleCover(info, nameCells, cn,
              branch.number('bound', rule.from.id)));
          } else if (rule.type === 'triple-pack-exclusion') {
            const info = Count.inspectTriplePack(rule, countCtx, st, family('bound'));
            const source = rule.from.kind === 'clue' ? `线索 ${clueRef(countCtx.clues.find(c => c.cell === rule.from.cell))} 扣去已知雷`
              : `由结论 ${branch.number('bound', rule.from.id)}`;
            emitConclusion(first, assignment(step), AlgebraView.describeTriplePack(info, source,
              cells => `〔${nameCells(cells)}〕`, cn));
          } else if (rule.type === 'triple-clique-exclusion') {
            const info = Count.inspectTripleClique(rule, countCtx, st, family('bound'));
            emitConclusion(first, assignment(step), AlgebraView.describeTripleClique(info,
              rule.from.kind === 'clue' ? `线索 ${clueRef(countCtx.clues.find(c => c.cell === rule.from.cell))} 扣去已知雷`
                : `由结论 ${branch.number('bound', rule.from.id)}`, nameCells));
          } else if (rule.type === 'liar-count-chain' || rule.type === 'liar-overlap-bound') {
            describeLiarCountChain(liarCtx, st, rule, cn, first).forEach(({ outcome, lines:body, stage }, i) => {
              if (stage) lines.push(pad+`第 ${first+i} 步 · ${stage}：`+body.join(' '));
              else emitConclusion(first+i,outcome,body);
            });
          } else if (rule.type === 'liar-pair-quota') {
            const info = Liar.inspectQuota(liarCtx, st, rule);
            const clues = [rule.c1, rule.c2, rule.cap].map(c => `线索 ${cn(c.cell)}`);
            const regions = [info.pair.shared, info.pair.a, info.pair.b].map((cells, i) =>
              `${['公共区', '甲区', '乙区'][i]}（${nameCells(cells)}）`);
            const { title, intro, branches, close } = describeLiarPairQuota(liarCtx, info, clues, regions, nameCells, ' ', '公共区', '公共区');
            if (branches.length) lines.push(pad+`第 ${first} 步 · 按公共区计数分类：`+title+'。'+intro);
            else emitConclusion(first, title, intro);
            branches.forEach((item,i)=>lines.push(pad+`第 ${first+i+1} 步 · 情况${caseBadge(i)}：`+item.title+item.text));
            emitConclusion(first + width - 1, assignment(step), close);
          } else {
            const desc = textDerive(rule, conclusions, st, first, wallCards);
            if (Array.isArray(desc)) {
              desc.forEach(({ outcome, text }, i) => emitConclusion(first + i, outcome, text));
            } else if (hasPathCases(rule)) {
              lines.push(pad + `第 ${first} 步 · 分类讨论：`+desc.intro);
              desc.cases.forEach((body, i) => lines.push(pad + `第 ${first+i+1} 步 · 情况${caseBadge(i)}：${body}`));
              emitConclusion(first+width-1, assignment(step), desc.merge);
            } else {
              emitConclusion(first, assignment(step), desc);
            }
          }
        } else if (step.kind === 'lemma') {
          lines.push(pad + `引理：先证 ${cn(step.cell)} 必为${valText(step.val)}（反证其反值）：`);
          const sa = { ...step.subproof, assume: step.subproof.assume };
          lines.push(pad + `   反证假设：假设 ${cn(sa.assume.cell)} 为${valText(sa.assume.val)}。`);
          emitNode(sa, depth + 2, st, assumed);
          lines.push(pad + `   故 ${cn(step.cell)} 必为${valText(step.val)}。`);
        }
        branch.apply(step, step.kind==='mine-fact' ? first+width-1 : first);
        number += width;
      }
      if(node.conflict?.type==='count-capacity-conflict'&&proof.root.steps.some(s=>s.presentation?.simple)) {
        const {card}=AlgebraView.simpleRefutationCard(proof,node.conflict,st,countCtx,family('bound'),number+1);
        emitConclusion(card.number,card.title.replace(/<[^>]*>/g,''),card.text.replace(/<br>/g,' ').replace(/<[^>]*>/g,''));
      } else if (node.conflict) lines.push(pad + `${number + 1}. ` + textConflict(node.conflict, st));
    }
    emitNode(proof.root, 0, Int8Array.from(proof.facts));
    if (direct) lines.push(`故 ${cn(target.cell)} 必为${valText(target.value)}。 ∎`);
    else lines.push(`因此反设不成立，故 ${cn(target.cell)} 必为${valText(target.value)}。 ∎`);
    return lines.join('\n');
  }

  return { renderProofHtml, proofComplexity, renderProofText,
    inspectWallArrangementPresentation };
});
