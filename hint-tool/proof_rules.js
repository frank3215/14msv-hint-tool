/* Validate rule-specific deductions and contradictions. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./count_bounds_core.js'), require('./liar_counts.js'),
      require('./proof_core.js'),require('./wall_position_cases.js'),require('./wall_group_cover.js'),
      require('./cancellation_proof.js'), require('./cross_proof.js'));
  } else {
    root.HintProofRules = factory(root.HintEngine, root.HintCountBoundsCore, root.HintLiarCounts, root.HintProofCore,root.HintWallPositions,root.HintWallGroupCover,root.HintCancellationProof,root.HintCrossProof);
  }
})(typeof self !== 'undefined' ? self : this, function (E, Count, Liar, Core, Positions, GroupCover, Cancellation, Cross) {
  'use strict';
  const {
    MINE, SAFE, UNK, PATH_SPLIT_BUDGET, clueInfo, weightedInfo, totalPartitionInfo, quadPackingInfo,
    quadOverlapInfo, quadJointInfo, knownMinesArr, connComps, pathSplitCase, pathQuotaInfo, pathQuotaCaps,
    cluePathDistances, pathSplitReachable, reachableCells, sameCells, diffInfo, quadDiffCoverInfo,
    overlapUnitInfo, sameCountConclusions, isPathCaseSplit, findQuadPacking, findCorridor, slimDiff,
    diffConclusions, quadGroup,
  } = Core;

  const deduction = (rule, conclusions) => ({ kind: 'derive', rule, conclusions });

  // [D-D5] 从相邻短边 P 构造封闭 3×2（或 2×3）梯。返回 {pair,middle,edge,ladder} 或 null。
  // 纯几何/定格重算：不采信任何自报字段，供生成器与 verifyDerive 共用。
  function dominoLadderGeometry(N, st, pair) {
    if (!Array.isArray(pair) || pair.length !== 2) return null;
    const [p0, p1] = pair;
    if (!Number.isInteger(p0) || !Number.isInteger(p1) || p0 === p1) return null;
    if (!E.orthNeighbors(N, p0).includes(p1)) return null;
    const [r0, c0] = [Math.floor(p0 / N), p0 % N];
    const [r1] = [Math.floor(p1 / N)];
    const dirs = (r0 === r1) ? [[-1, 0], [1, 0]] : [[0, -1], [0, 1]];
    for (const [dr, dc] of dirs) {
      const step = (cell, k) => {
        const r = Math.floor(cell / N) + dr * k, c = cell % N + dc * k;
        if (r < 0 || r >= N || c < 0 || c >= N) return -1;
        return r * N + c;
      };
      const m0 = step(p0, 1), m1 = step(p1, 1);
      const t0 = step(p0, 2), t1 = step(p1, 2);
      if ([m0, m1, t0, t1].some(x => x < 0)) continue;
      const six = [p0, p1, m0, m1, t0, t1];
      if (new Set(six).size !== 6) continue;
      if (!six.every(x => st[x] === UNK)) continue;
      if (!E.orthNeighbors(N, m0).includes(m1) || !E.orthNeighbors(N, t0).includes(t1)) continue;
      if (!E.orthNeighbors(N, p0).includes(m0) || !E.orthNeighbors(N, p1).includes(m1)) continue;
      if (!E.orthNeighbors(N, m0).includes(t0) || !E.orthNeighbors(N, m1).includes(t1)) continue;
      const set = new Set(six);
      let closed = true;
      for (const x of six) {
        for (const v of E.orthNeighbors(N, x)) {
          if (set.has(v)) continue;
          if (st[v] !== SAFE) { closed = false; break; }
        }
        if (!closed) break;
      }
      if (!closed) continue;
      return { pair: pair.slice().sort((a, b) => a - b),
        middle: [m0, m1].sort((a, b) => a - b), edge: [t0, t1].sort((a, b) => a - b),
        ladder: six.slice().sort((a, b) => a - b) };
    }
    return null;
  }

  // [D] 角格封锁：相邻底边 E/F 被一条普通线索限定“恰一雷”，且 E/F 除彼此外只有
  // 同向的 C/D 可配对；T 是 C/D 上方 3×2 梯的角格。T 若配对 B 或 C，都会封死 C/D，
  // 使 E/F 中那颗雷无搭档。纯几何重算，供生成器与校验器共用。
  function dominoCornerSupportGeometry(N, st, adj, clue) {
    if (!clue) return null;
    const info = clueInfo(st, clue, adj);
    const need = clue.value - info.m;
    if (info.m !== 0 || info.U.length !== 2 || need !== 1) return null;
    const base = info.U.slice().sort((a, b) => a - b);
    const [e, f] = base;
    if (!E.orthNeighbors(N, e).includes(f)) return null;

    const onlyUnknownPartner = (x, other) => {
      let unknown = null;
      for (const v of E.orthNeighbors(N, x)) {
        if (v === other) continue;
        if (st[v] === UNK) {
          if (unknown !== null) return null;
          unknown = v;
        } else if (st[v] !== SAFE) {
          return null;
        }
      }
      return unknown;
    };
    const c = onlyUnknownPartner(e, f);
    const d = onlyUnknownPartner(f, e);
    if (!Number.isInteger(c) || !Number.isInteger(d) || c === d) return null;
    if (!E.orthNeighbors(N, c).includes(d)) return null;

    const vec = x => [Math.floor(x / N) - Math.floor(e / N), x % N - e % N];
    const vc = vec(c);
    const vd = [Math.floor(d / N) - Math.floor(f / N), d % N - f % N];
    if (vc[0] !== vd[0] || vc[1] !== vd[1] || Math.abs(vc[0]) + Math.abs(vc[1]) !== 1) return null;
    const step = (x, v) => {
      const r = Math.floor(x / N) + v[0], col = x % N + v[1];
      if (r < 0 || r >= N || col < 0 || col >= N) return -1;
      return r * N + col;
    };
    const t = step(c, vc), b = step(d, vc);
    if (t < 0 || b < 0 || st[t] !== UNK || st[b] !== UNK) return null;
    if (!E.orthNeighbors(N, t).includes(b) || !E.orthNeighbors(N, t).includes(c)) return null;
    if (!sameCells(E.orthNeighbors(N, t).slice().sort((a, z) => a - z), [b, c].sort((a, z) => a - z))) return null;
    if (!E.orthNeighbors(N, d).includes(b)) return null;

    return { target: t, bridge: b, support: [c, d].sort((a, z) => a - z), base };
  }

  // [D-D6] 总雷数下各“配对封闭分量”的多米诺容量与恒定格。
  // 活跃顶点 = 尚未被已配对已知雷封死的未知格 + 未配对已知雷（孤旗，固定为雷）。
  // 正交连通分量之间不存在可配对的边，故各分量的最大未知雷数可相加。总需求恰等于
  // 容量和时每个分量都必须饱和，饱和配置中恒雷/恒空的格可直接定格。
  // 返回 null 表示前提不满足（存在过大分量、需求≠容量和或无恒定格）。纯重算。
  function inspectDominoTotalRegion(N, st, total) {
    if (total == null || !Number.isInteger(total)) return null;
    const nAll = N * N;
    let knownMines = 0;
    for (let i = 0; i < nAll; i++) if (st[i] === MINE) knownMines++;
    const need = total - knownMines;
    if (!Number.isInteger(need) || need < 0) return null;
    const pairedFlag = new Uint8Array(nAll);
    const loneFlags = [];
    for (let m = 0; m < nAll; m++) {
      if (st[m] !== MINE) continue;
      const mines = E.orthNeighbors(N, m).filter(u => st[u] === MINE);
      if (mines.length === 1) pairedFlag[m] = 1;
      else if (mines.length === 0) loneFlags.push(m);
      else return null; // 已知雷有 ≥2 个雷邻，本身违反 D，交给冲突处理
    }
    // 已配对雷的其余未知正交邻被封死，必为空，不进入活跃图。
    const blocked = new Set();
    for (let m = 0; m < nAll; m++) {
      if (!pairedFlag[m]) continue;
      for (const u of E.orthNeighbors(N, m)) if (st[u] === UNK) blocked.add(u);
    }
    const active = new Set();
    const unknown = [];
    for (let i = 0; i < nAll; i++) {
      if (st[i] === UNK && !blocked.has(i)) { active.add(i); unknown.push(i); }
    }
    for (const f of loneFlags) active.add(f);
    if (!unknown.length) return null;
    // 活跃图的正交连通分量（只沿活跃顶点之间的边）。
    const seen = new Set();
    const comps = [];
    for (const start of active) {
      if (seen.has(start)) continue;
      const stack = [start]; const comp = [];
      while (stack.length) {
        const x = stack.pop();
        if (seen.has(x)) continue;
        seen.add(x); comp.push(x);
        for (const v of E.orthNeighbors(N, x)) if (active.has(v) && !seen.has(v)) stack.push(v);
      }
      comps.push(comp);
    }
    const UNKNOWN_MAX = 16; // 枚举上限：超出则不属本小结构算子
    const info = [];
    let capSum = 0;
    for (const comp of comps) {
      const cells = comp.filter(x => st[x] === UNK).sort((a, b) => a - b);
      const flags = comp.filter(x => st[x] === MINE).sort((a, b) => a - b);
      if (cells.length === 0 || cells.length > UNKNOWN_MAX) return null;
      const fixed = new Set(flags);
      const configs = [];
      for (let mask = 0; mask < (1 << cells.length); mask++) {
        const M = new Set(fixed);
        for (let k = 0; k < cells.length; k++) if (mask & (1 << k)) M.add(cells[k]);
        let ok = true;
        for (const v of M) {
          let d = 0;
          for (const u of E.orthNeighbors(N, v)) if (M.has(u)) d++;
          if (d !== 1) { ok = false; break; }
        }
        if (ok) configs.push({ M, unknownMines: M.size - flags.length });
      }
      if (!configs.length) return null;
      const cap = Math.max(...configs.map(c => c.unknownMines));
      capSum += cap;
      info.push({ cells, flags, cap, configs });
    }
    if (need !== capSum) return null;
    const conclusions = [];
    const witnesses = [];
    for (const reg of info) {
      const sat = reg.configs.filter(c => c.unknownMines === reg.cap);
      const forcedMine = [], forcedSafe = [];
      for (const cell of reg.cells) {
        const vals = sat.map(c => c.M.has(cell));
        if (vals.every(Boolean)) forcedMine.push(cell);
        else if (vals.every(v => !v)) forcedSafe.push(cell);
      }
      witnesses.push({ region: reg.cells, flags: reg.flags, cap: reg.cap,
        forcedMine, forcedSafe, satCount: sat.length });
      for (const cell of forcedMine) conclusions.push({ cell, val: MINE });
      for (const cell of forcedSafe) conclusions.push({ cell, val: SAFE });
    }
    if (!conclusions.length) return null;
    conclusions.sort((a, b) => a.cell - b.cell);
    return { known: knownMines, need, capSum, regions: info.map(i => ({ cells: i.cells, flags: i.flags, cap: i.cap })),
      witnesses, conclusions };
  }

  // [D-D7] 线索未知邻 U（≤8）在多米诺下的“必要可行”容量上界。
  // 对候选雷集 M⊆U：U 内雷若有 ≥2 个 U 内雷邻则不可能；恰有 1 个则已配对；
  // 0 个则必须有一个 U 外非安全正交邻可作搭档（宽松：不检查共享/已配对，故只高估）。
  // 返回排除 exclude 后的最大可行雷数；该上界是真实容量的上界，用于“需求 > 上界 => 目标必雷”。
  function dominoClueCapMax(N, st, U, exclude) {
    const Uset = new Set(U);
    const cand = U.filter(u => u !== exclude);
    let best = 0;
    for (let mask = 0; mask < (1 << cand.length); mask++) {
      const M = new Set();
      for (let k = 0; k < cand.length; k++) if (mask & (1 << k)) M.add(cand[k]);
      let ok = true;
      for (const u of M) {
        const nb = E.orthNeighbors(N, u);
        let dIn = 0;
        for (const v of nb) if (M.has(v)) dIn++;
        if (dIn >= 2) { ok = false; break; }
        if (dIn === 0) {
          let hasOut = false;
          for (const v of nb) {
            if (Uset.has(v)) continue;
            if (st[v] !== SAFE) { hasOut = true; break; }
          }
          if (!hasOut) { ok = false; break; }
        }
      }
      if (ok && M.size > best) best = M.size;
    }
    return best;
  }

  // [D] 已知（或已定格）雷 m 的“可行搭档”：未知正交邻中，没有同时贴着另一颗已知雷的格。
  // 若候选 g 还与另一颗已知雷 m2 正交相邻，则 g 一旦为雷就至少有 m、m2 两个雷邻，
  // 不可能成为 m 的唯一搭档（它最多只能与 m2 配对），因此从 m 的可行搭档集中剔除。
  function dominoViablePartners(N, st, m) {
    const raw = E.orthNeighbors(N, m).filter(u => st[u] === UNK);
    const blocked = [];
    const viable = [];
    for (const g of raw) {
      const claimedByOther = E.orthNeighbors(N, g)
        .some(v => v !== m && st[v] === MINE);
      (claimedByOther ? blocked : viable).push(g);
    }
    return { raw: raw.sort((a, b) => a - b), blocked: blocked.sort((a, b) => a - b),
      viable: viable.sort((a, b) => a - b) };
  }

  // [D] 路径护盾（domino-path-shield-safe）。
  // 前提：某条普通线索的未知邻格 U 在正交邻接图上构成一条简单路径，且恰好需 need 雷；
  // 目标 t 紧挨路径。枚举 U 及其正交邻域内的局部摆法（外部未知格只作宽松搭档，故对
  // “t 必安全”是可靠上界），确认所有摆法都封死 t，并抽出可直接讲成两条配对路径的角色：
  //   以路径端点 A 为分叉：A 为雷时只能配 viableA 中的格（都邻接 t，已配对即封死 t）；
  //   A 安全时，枚举给出唯一的一组必雷 U 格 safeU，其中含一个已配对且邻接 t 的 pair。
  // 不按关卡/坐标匹配；旋转平移由图关系自然覆盖。返回 null 表示不满足该范式。
  function inspectPathShield(N, st, clues, adj, target) {
    if (!target || !Number.isInteger(target.cell) || st[target.cell] !== UNK) return null;
    const t = target.cell;
    const tNb = E.orthNeighbors(N, t);
    if (!tNb.length) return null;

    for (const c of clues || []) {
      const info = clueInfo(st, c, adj);
      const U = (info.U || []).slice().sort((a, b) => a - b);
      const need = c.value - info.m;
      if (!(need >= 1 && U.length >= 3 && U.length <= 8)) continue;
      const Uset = new Set(U);

      // U 的诱导正交图必须是一条简单路径。
      const adjU = new Map(U.map(u => [u, []]));
      let degOk = true;
      for (const u of U) {
        for (const v of E.orthNeighbors(N, u)) if (Uset.has(v)) adjU.get(u).push(v);
        if (adjU.get(u).length > 2) degOk = false;
      }
      if (!degOk) continue;
      const endpoints = U.filter(u => adjU.get(u).length === 1);
      if (endpoints.length !== 2) continue;
      // 连通性。
      const seen = new Set([U[0]]); const stack = [U[0]];
      while (stack.length) { const x = stack.pop(); for (const y of adjU.get(x)) if (!seen.has(y)) { seen.add(y); stack.push(y); } }
      if (seen.size !== U.length) continue;

      for (const A of endpoints) {
        const B = adjU.get(A)[0];
        if (!tNb.includes(B)) continue;
        const vp = dominoViablePartners(N, st, A);
        const viableA = vp.viable;
        if (!viableA.includes(B)) continue;
        // A 为雷时的每个可行搭档都必须邻接 t，否则该分支封不死 t。
        if (!viableA.every(g => tNb.includes(g))) continue;

        // 局部变量集：U ∪ U 的正交邻 ∪ t 的正交邻。
        const Lset = new Set(U);
        for (const u of U) for (const v of E.orthNeighbors(N, u)) if (st[v] === UNK) Lset.add(v);
        for (const v of tNb) if (st[v] === UNK) Lset.add(v);
        const L = [...Lset].sort((a, b) => a - b);
        if (L.length > 20) continue;
        const fixedMines = [];
        for (let i = 0; i < N * N; i++) if (st[i] === MINE) fixedMines.push(i);

        let tMine = 0, total = 0;
        const aSafeUSets = new Map();
        let aMine = 0;
        const assign = new Map();
        const recurse = k => {
          if (k === L.length) {
            const mines = new Set(fixedMines);
            for (const [cell, val] of assign) if (val === MINE) mines.add(cell);
            // 线索名额。
            let cnt = 0; for (const u of U) if (mines.has(u)) cnt++;
            if (cnt !== need) return;
            // 局部 D 度校验：U 格的全部正交邻都已建模，必须恰好 1 个雷邻；
            // 其他局部格允许与集合外未知格配对（宽松，只可能多算解）。
            for (const m of L) {
              if (!mines.has(m)) continue;
              const nbs = E.orthNeighbors(N, m);
              let dIn = 0; let hasOutsideUnknown = false;
              for (const v of nbs) {
                if (mines.has(v)) dIn++;
                else if (st[v] === UNK && !Lset.has(v)) hasOutsideUnknown = true;
              }
              if (dIn >= 2) return;
              if (Uset.has(m)) { if (dIn !== 1) return; }
              else if (dIn === 0 && !hasOutsideUnknown) return;
            }
            total++;
            if (mines.has(t)) { tMine++; return; }
            if (mines.has(A)) aMine++;
            else {
              const us = U.filter(u => mines.has(u)).sort((x, y) => x - y).join(',');
              aSafeUSets.set(us, (aSafeUSets.get(us) || 0) + 1);
            }
            return;
          }
          const cell = L[k];
          for (const val of [SAFE, MINE]) { assign.set(cell, val); recurse(k + 1); }
          assign.delete(cell);
        };
        recurse(0);
        if (total === 0 || tMine > 0) continue;
        // A 安全分支必须只有唯一一组 U 雷，且其中含一个与 t 相邻的已配对雷。
        if (aSafeUSets.size !== 1) continue;
        const safeUStr = [...aSafeUSets.keys()][0];
        const safeU = safeUStr.split(',').map(Number);
        if (safeU.length !== need) continue;
        // 在该组里找“邻接 t 且与同组另一格配对”的 pair。
        let shieldPair = null;
        for (const x of safeU) {
          if (!tNb.includes(x)) continue;
          const mate = E.orthNeighbors(N, x).find(y => safeU.includes(y));
          if (mate !== undefined) { shieldPair = [x, mate].sort((a, b) => a - b); break; }
        }
        if (!shieldPair) continue;
        // safeU 中若有贴着已知旗的格，记录旗-格配对，供文案说明。
        const flagMate = safeU
          .map(x => ({ x, flag: E.orthNeighbors(N, x).find(v => st[v] === MINE) }))
          .find(o => o.flag !== undefined);
        // A 安全分支里，除端点 A 外、因与已配对 safeU 雷正交相触而必须为空的 U 格。
        const pairedSafe = new Set(safeU);
        const contactSafe = U.filter(u => u !== A && !pairedSafe.has(u) &&
          E.orthNeighbors(N, u).some(v => pairedSafe.has(v)));
        return {
          clue: { cell: c.cell, value: c.value }, target: t, U, need,
          path: U.map(u => ({ u, next: adjU.get(u) })),
          A, B, viableA, blockedA: vp.blocked,
          safeU, shieldPair, contactSafe,
          flagMate: flagMate ? { cell: flagMate.x, flag: flagMate.flag } : null,
          solutions: total,
        };
      }
    }
    return null;
  }

  // [D] 三连恰二封印（domino-run-two-seal-safe）。
  // 两条线索的未知邻域为包含关系：小集合 S⊂大集合 U，故作差后独有三连 R 恰需 2 雷。
  // 目标 T 正交贴住三连中格 x，两端 e/f 与 T 的另一公共邻格 g/h 构成封印：
  //   x 雷 => e/f 中恰一雷且贴 x，占住 x 的唯一搭档，x 封 T；
  //   x 空 => e/f 皆雷，g/h 若配 T 就会同时邻接 e/f，故 T 无搭档。
  // 坐标无关；局部枚举复验“R 恰2、T 恒安全”。
  function inspectRunTwoSeal(N, st, clues, adj, target) {
    if (!target || !Number.isInteger(target.cell) || st[target.cell] !== UNK) return null;
    const T = target.cell;
    const Tnb = E.orthNeighbors(N, T);
    if (!Tnb.length) return null;
    const infos = (clues || []).map(c => ({ c, info: clueInfo(st, c, adj) }))
      .filter(x => x.info.U && x.info.U.length);

    for (let ai = 0; ai < infos.length; ai++) {
      for (let bi = 0; bi < infos.length; bi++) {
        if (ai === bi) continue;
        const big = infos[ai], small = infos[bi];
        const U = big.info.U.slice().sort((a, b) => a - b);
        const S = small.info.U.slice().sort((a, b) => a - b);
        if (!(S.length < U.length)) continue;
        const Sset = new Set(S);
        if (!S.every(x => U.includes(x))) continue;
        const needS = small.c.value - small.info.m;
        const needBig = big.c.value - big.info.m;
        const needR = needBig - needS;
        if (needS < 0 || needR !== 2) continue;
        const R = U.filter(x => !Sset.has(x));
        if (R.length !== 3) continue;
        // 必须是直线三连（横或竖、坐标连续）。
        const Rsorted = R.slice().sort((a, b) => a - b);
        const [rr0, rr1, rr2] = Rsorted;
        const at = i => [Math.floor(i / N), i % N];
        const [r0, c0] = at(rr0), [r1, c1] = at(rr1), [r2, c2] = at(rr2);
        const straight =
          (r0 === r1 && r1 === r2 && Math.abs(c1 - c0) === 1 && Math.abs(c2 - c1) === 1) ||
          (c0 === c1 && c1 === c2 && Math.abs(r1 - r0) === 1 && Math.abs(r2 - r1) === 1);
        if (!straight) continue;
        // 中格 x：与另两格都正交相邻。
        const x = R.find(z => R.filter(y => y !== z).every(y => E.orthNeighbors(N, z).includes(y)));
        if (x === undefined) continue;
        const ends = R.filter(z => z !== x);
        if (!Tnb.includes(x)) continue;
        const [e, f] = ends;
        // e/T、f/T 的另一公共正交邻（除 x 外）即 g/h。
        const common = (a, b) => E.orthNeighbors(N, a).filter(z => E.orthNeighbors(N, b).includes(z));
        const gCand = common(e, T).filter(z => z !== x);
        const hCand = common(f, T).filter(z => z !== x);
        if (gCand.length !== 1 || hCand.length !== 1) continue;
        const g = gCand[0], h = hCand[0];

        // 局部枚举复验（宽松外部搭档，对 T 安全是可靠上界）。
        const Lset = new Set([...U, ...S, T, g, h]);
        for (const u of U) E.orthNeighbors(N, u).forEach(v => { if (st[v] === UNK) Lset.add(v); });
        for (const v of Tnb) if (st[v] === UNK) Lset.add(v);
        const L = [...Lset].sort((a, b) => a - b);
        if (L.length > 20) continue;
        const fixedMines = [];
        for (let i = 0; i < N * N; i++) if (st[i] === MINE) fixedMines.push(i);
        let total = 0, tMine = 0, run2 = 0;
        const assign = new Map();
        const rec = k => {
          if (k === L.length) {
            const mines = new Set(fixedMines);
            for (const [cell, val] of assign) if (val === MINE) mines.add(cell);
            if (U.filter(u => mines.has(u)).length !== needBig) return;
            if (S.filter(u => mines.has(u)).length !== needS) return;
            for (const m of L) {
              if (!mines.has(m)) continue;
              let din = 0, outUnk = false;
              for (const v of E.orthNeighbors(N, m)) {
                if (mines.has(v)) din++;
                else if (st[v] === UNK && !Lset.has(v)) outUnk = true;
              }
              if (din >= 2) return;
              if (U.includes(m) ? din !== 1 : (din === 0 && !outUnk)) return;
            }
            total++;
            if (mines.has(T)) { tMine++; return; }
            if (R.filter(u => mines.has(u)).length === 2) run2++;
            return;
          }
          const cell = L[k];
          for (const val of [SAFE, MINE]) { assign.set(cell, val); rec(k + 1); }
          assign.delete(cell);
        };
        rec(0);
        if (total === 0 || tMine > 0 || run2 !== total) continue;
        return {
          type: 'domino-run-two-seal-safe',
          clueBig: { cell: big.c.cell, value: big.c.value },
          clueSmall: { cell: small.c.cell, value: small.c.value },
          target: T, S, R, run: [e, x, f], middle: x, ends: [e, f], corners: [g, h],
          needBig, needSmall: needS, needRun: needR, solutions: total,
        };
      }
    }
    return null;
  }

  // [D-D7] 容量见证：把“去掉 t 后 R 的容量上界”拆成读者能直接数的两类原子限制。
  // - leaves：R 中除 t 外的正交邻格都已安全（线索/已开格），故该格若为雷，搭档只能是 t；
  // - blocks：完全落在 R 内的“中心 + 两个正交邻”三格块，中心同时接两端，三格不能全雷，至多 2 雷。
  // 仅当 leaves 与唯一 block 恰好把 R 瓜分干净时，卡面才用这套具体说法；否则回退到通用容量句。
  function dominoClueCapWitness(N, st, U, t) {
    const R = U.filter(u => u !== t);
    const Rset = new Set(R);
    const leaves = [];
    for (const x of R) {
      const nb = E.orthNeighbors(N, x);
      if (nb.length && nb.every(v => v === t || st[v] === SAFE)) leaves.push(x);
    }
    const blocks = [];
    for (const b0 of E.dominoRunBlocks(N)) {
      if (!b0.every(c => Rset.has(c))) continue;
      const center = b0.find(c => {
        const ns = new Set(E.orthNeighbors(N, c));
        return b0.filter(d => d !== c).every(d => ns.has(d));
      }) ?? null;
      blocks.push({ cells: b0.slice().sort((a, b) => a - b), center });
    }
    const covered = new Set([...leaves, ...blocks.flatMap(b => b.cells)]);
    const explainable = leaves.length >= 1 && blocks.length === 1 &&
      covered.size === R.length && R.every(c => covered.has(c));
    return { leaves: leaves.sort((a, b) => a - b), blocks, explainable };
  }

  // [D-N] 局部多米诺计数网络（正向规划层）。
  // 把三类可重算事实放进同一个小规模连通网络：
  //   1) 无已知雷邻的已知雷 M，其全部未知正交邻 P 构成“搭档组”，按 D 恰有一雷；
  //   2) 每条普通线索扣除已知雷后，未知邻 U 恰需 need 雷（精确计数）；
  //   3) D 三格块未知部分 K 至多 cap=2-r 雷（上界过滤）。
  // 网络由“共享格”连成连通分量；只枚举包含目标的那个分量的局部摆法（变量数有硬上限，
  // 2^v 全枚举，不做 SAT）。在所有满足这些（都是全盘真约束的子集/放宽配对）的局部摆法中
  // 恒为同一值的格即被正向定格。只使用真约束的子集，故结论必然成立；枚举仅用于求交集，
  // 证书保存可重算的组、线索名额、块上界与区域，verifyDerive 用同一函数独立重放。
  // 返回 null 表示区域过大或没有任何恒定格。
  // 预算是搜索开销上限，与具体关卡/坐标无关；区域超过它就交给其它算子，不强行枚举。
  const DOMINO_NET_MAX_VARS = 24;
  const DOMINO_NET_BFS_CELLS = 48;
  function inspectDominoLocalNetwork(N, st, clueList, adj, target) {
    const nAll = N * N;
    if (!Number.isInteger(target) || target < 0 || target >= nAll || st[target] !== UNK) return null;
    const groups = [];
    const cons = [];
    for (let m = 0; m < nAll; m++) {
      if (st[m] !== MINE) continue;
      const nb = E.orthNeighbors(N, m);
      const knownMineNb = nb.filter(u => st[u] === MINE).length;
      const P = nb.filter(u => st[u] === UNK).sort((a, b) => a - b);
      if (knownMineNb === 0 && P.length >= 1) {
        groups.push({ anchor: m, cells: P.slice() });
        cons.push({ kind: 'partner', anchor: m, cells: P, eq: 1 });
      }
    }
    const clueSrc = [];
    for (const c of clueList) {
      const info = clueInfo(st, c, adj);
      const need = c.value - info.m;
      const U = info.U.slice().sort((a, b) => a - b);
      if (U.length && Number.isInteger(need) && need >= 0 && need <= U.length) {
        clueSrc.push({ cell: c.cell, value: c.value, cells: U.slice(), need });
        cons.push({ kind: 'clue', clue: c.cell, value: c.value, cells: U, eq: need });
      }
    }
    const caps = [];
    for (const block of E.dominoRunBlocks(N)) {
      const K = block.filter(i => st[i] === UNK).sort((a, b) => a - b);
      const r = block.filter(i => st[i] === MINE).length;
      const cap = 2 - r;
      if (K.length && cap >= 0 && cap < K.length)
        caps.push({ block: block.slice().sort((a, b) => a - b), K, cap });
    }
    // 精确计数约束的超图连通分量（仅靠共享格连接，块上界只作过滤，不扩大连接）。
    const parent = cons.map((_, i) => i);
    const find = x => { while (parent[x] !== x) { parent[x] = parent[parent[x]]; x = parent[x]; } return x; };
    const cellToCons = new Map();
    cons.forEach((c, i) => {
      for (const x of c.cells) {
        if (!cellToCons.has(x)) cellToCons.set(x, []);
        cellToCons.get(x).push(i);
      }
    });
    for (const arr of cellToCons.values())
      for (let i = 1; i < arr.length; i++) { const a = find(arr[0]), b = find(arr[i]); if (a !== b) parent[a] = b; }
    // 选定目标所在（或正交未知路径可达）的精确计数分量。外围目标本身可能不属于任何线索/
    // 搭档组，先沿未知格做有界 BFS 碰到附近约束，再取这些约束的整个并查集分量。
    const roots = new Set();
    const tIdx = cons.findIndex(c => c.cells.includes(target));
    if (tIdx >= 0) roots.add(find(tIdx));
    const seenCell = new Set([target]);
    const bfs = [target];
    let visited = 0;
    while (bfs.length && visited < DOMINO_NET_BFS_CELLS) {
      const v = bfs.shift(); visited++;
      const hit = cellToCons.get(v);
      if (hit) for (const i of hit) roots.add(find(i));
      for (const u of E.orthNeighbors(N, v)) {
        if (st[u] === UNK && !seenCell.has(u)) { seenCell.add(u); bfs.push(u); }
      }
    }
    const tc = cons.filter((_, j) => roots.has(find(j)));
    const seedSet = new Set();
    for (const c of tc) for (const x of c.cells) if (st[x] === UNK) seedSet.add(x);
    seedSet.add(target);
    const seed = [...seedSet].sort((a, b) => a - b);
    // 配对手闭包：种子格的全部正交邻都纳入区域，使种子雷的搭档计数完整。
    const R = new Set(seed);
    for (const v of seed) for (const u of E.orthNeighbors(N, v)) R.add(u);
    const region = [...R].filter(x => st[x] === UNK).sort((a, b) => a - b);
    if (region.length === 0 || region.length > DOMINO_NET_MAX_VARS) return null;
    const idx = new Map(region.map((v, i) => [v, i]));
    const valueOf = (assign, x) => {
      if (st[x] === MINE) return 1;
      if (st[x] === SAFE) return 0;
      const i = idx.get(x);
      return i == null ? 0 : assign[i]; // 区域外未知邻在局部核算中按可外配放宽
    };
    const relCaps = caps.filter(cp => cp.K.every(x => idx.has(x)));
    const domInfo = new Map();
    for (const v of R) {
      const nb = E.orthNeighbors(N, v);
      const extUnk = nb.filter(u => st[u] === UNK && !idx.has(u));
      domInfo.set(v, { nb, extUnk });
    }
    // 约束的变量/固定值展开，供 DFS 与剪枝共用。
    const eqItems = tc.map(c => ({
      eq: c.eq,
      items: c.cells.map(x => ({ vi: idx.has(x) ? idx.get(x) : -1, fixed: st[x] === MINE ? 1 : st[x] === SAFE ? 0 : null })),
    }));
    const capItems = relCaps.map(cp => ({
      cap: cp.cap,
      items: cp.K.map(x => ({ vi: idx.has(x) ? idx.get(x) : -1, fixed: st[x] === MINE ? 1 : st[x] === SAFE ? 0 : null })),
    }));
    let forcedMine = null, forcedSafe = null, solutions = 0;
    const assign = new Int8Array(region.length).fill(-1);
    const leafOk = () => {
      for (const c of eqItems) {
        let sum = 0;
        for (const it of c.items) sum += it.fixed != null ? it.fixed : assign[it.vi];
        if (sum !== c.eq) return false;
      }
      for (const cp of capItems) {
        let sum = 0;
        for (const it of cp.items) sum += it.fixed != null ? it.fixed : assign[it.vi];
        if (sum > cp.cap) return false;
      }
      for (const v of R) {
        if (valueOf(assign, v) !== MINE) continue;
        const { nb, extUnk } = domInfo.get(v);
        let partners = 0;
        for (const u of nb) partners += valueOf(assign, u);
        if (partners >= 2) return false; // 至少两个正交雷邻，必非法
        // 邻格已全部在区域/已知内时搭档数必须恰为 1；有区域外未知邻则放宽（可在外部配对）。
        if (extUnk.length === 0 && partners !== 1) return false;
      }
      return true;
    };
    // 精确计数的上下界剪枝：已定值和 + 剩余未定量必须能凑出 eq。
    const eqPrune = () => {
      for (const c of eqItems) {
        let cur = 0, free = 0;
        for (const it of c.items) {
          if (it.fixed != null) cur += it.fixed;
          else if (assign[it.vi] !== -1) cur += assign[it.vi];
          else free++;
        }
        if (cur > c.eq || cur + free < c.eq) return false;
      }
      return true;
    };
    const degree = new Array(region.length).fill(0);
    for (const c of eqItems) for (const it of c.items) if (it.vi >= 0) degree[it.vi]++;
    const order = region.map((_, i) => i).sort((a, b) => degree[b] - degree[a]);
    const dfs = k => {
      if (k === order.length) {
        if (!leafOk()) return;
        solutions++;
        if (!forcedMine) {
          forcedMine = new Set(); forcedSafe = new Set();
          region.forEach((v, i) => ((assign[i] ? forcedMine : forcedSafe).add(v)));
        } else {
          region.forEach((v, i) => { if (assign[i]) forcedSafe.delete(v); else forcedMine.delete(v); });
        }
        return;
      }
      if (!eqPrune()) return;
      const vi = order[k];
      for (const val of [0, 1]) {
        assign[vi] = val;
        dfs(k + 1);
        assign[vi] = -1;
        // 交集已空则不可能再产生恒定格，提前收束。
        if (forcedMine && forcedSafe && forcedMine.size === 0 && forcedSafe.size === 0) return;
      }
    };
    dfs(0);
    const fM = [...(forcedMine || [])].sort((a, b) => a - b);
    const fS = [...(forcedSafe || [])].sort((a, b) => a - b);
    if (!fM.length && !fS.length) return null;
    return {
      target, seed, region, groups, clues: clueSrc, caps: relCaps,
      constraints: tc.map(c => c.kind === 'partner'
        ? { kind: 'partner', anchor: c.anchor, cells: c.cells.slice(), eq: c.eq }
        : { kind: 'clue', clue: c.clue, value: c.value, cells: c.cells.slice(), eq: c.eq }),
      forcedMine: fM, forcedSafe: fS, solutions,
    };
  }

  // [D-E] domino-quota-overflow 的唯一重算入口，生成器、verifyDerive 与统一队列共用。
  // 容量线索 C1 的剩余名额给共享组 S 一个上界 cap；缺口线索 C2 还需 r2，其独有组 B
  // 至少承担 gap=r2-cap 颗雷。B 恰为闭合搭档对 {x,p}：x 除 p 外的正交邻全已知安全，
  // 故 x 有雷必带 p；B 至少一雷 => p 必为雷。不采信任何自报字段。
  function inspectDominoQuotaOverflow(ctx, st, rule) {
    if (!ctx || !ctx.domino || !rule || rule.type !== 'domino-quota-overflow') return null;
    if (ctx.multi || ctx.liar || ctx.wall || ctx.cancellation || ctx.cross) return null;
    const N = ctx.N, n = N * N, adj = ctx.adj;
    const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
    const srt = cells => cells.slice().sort((a, b) => a - b);
    if (!intCell(rule.anchor) || !intCell(rule.exit) || rule.anchor === rule.exit) return null;
    const c1 = (ctx.clues || []).find(c => c.cell === rule.capClue?.cell && c.value === rule.capClue?.value);
    const c2 = (ctx.clues || []).find(c => c.cell === rule.clue?.cell && c.value === rule.clue?.value);
    if (!c1 || !c2 || c1.cell === c2.cell) return null;
    const i1 = clueInfo(st, c1, adj), i2 = clueInfo(st, c2, adj);
    const r1 = c1.value - i1.m, r2 = c2.value - i2.m;
    if (r1 < 0 || r2 < 0) return null;
    const set1 = new Set(i1.U), set2 = new Set(i2.U);
    const S = srt(i1.U.filter(x => set2.has(x)));
    const B = srt(i2.U.filter(x => !set1.has(x)));
    if (!S.length || !B.length) return null;
    const cap = Math.min(r1, S.length);
    const gap = r2 - cap;
    if (!(gap >= 1 && gap <= B.length)) return null;
    const x = rule.anchor, p = rule.exit;
    if (st[x] !== UNK || st[p] !== UNK) return null;
    if (B.length !== 2 || !B.includes(x) || !B.includes(p) || !sameCells(B, srt([x, p]))) return null;
    const nb = E.orthNeighbors(N, x);
    const unkNb = nb.filter(u => st[u] === UNK);
    if (unkNb.length !== 1 || unkNb[0] !== p) return null;
    if (!nb.every(u => u === p || st[u] === SAFE)) return null;
    if (!sameCells(srt(rule.S || []), S) || !sameCells(srt(rule.B || []), B)) return null;
    if (rule.capNeed !== r1 || rule.cap !== cap || rule.need !== r2 || rule.gap !== gap) return null;
    return { capClue: c1, clue: c2, S, B, anchor: x, exit: p, capNeed: r1, cap, need: r2, gap,
      conclusions: [{ cell: p, val: MINE }] };
  }

  // [D-PC] 相邻未知对 {a,b} 的“至多一雷”容量见证。纯几何/定格/线索重算，不采信自报字段。
  // 两种可直接讲成图卡的原子形状：
  //  A) known-mine-contact：端点 ep 除另一对格之外还正交贴着一颗已知雷 m；
  //     若 a、b 同雷，ep 同时有 m、b 两个正交雷邻，违反每雷恰有一个搭档。
  //  B) partner-starvation：a、b 同雷即互成搭档，二者其余正交邻全被迫安全；
  //     未配对已知雷 anchor 的未知正交候选 anchorCand 中恰有一雷；支持线索把这一雷
  //     计入后，扣除被封死的 bridge，剩余格必须全部占满，exit 必雷；而 exit 的所有
  //     正交邻要么已知安全、要么被配对封死，于是 exit 没有搭档，矛盾。
  function inspectPartnerCapPair(N, st, clues, adj, a, b) {
    const n = N * N;
    const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
    const srt = cells => cells.slice().sort((x, y) => x - y);
    if (!intCell(a) || !intCell(b) || a === b) return null;
    if (st[a] !== UNK || st[b] !== UNK) return null;
    if (!E.orthNeighbors(N, a).includes(b)) return null;

    // A) 已知雷接触型。
    for (const ep of [a, b]) {
      const other = ep === a ? b : a;
      const mine = E.orthNeighbors(N, ep).find(v => v !== other && st[v] === MINE);
      if (mine != null) return { kind: 'known-mine-contact', endpoint: ep, mine };
    }

    // B) 搭档饥饿链型。分别尝试把 a 或 b 作为“配对后其余邻格全封死”的端点。
    const clueList = clues || [];
    for (const x of [a, b]) {
      const y = x === a ? b : a;
      const pair = new Set([x, y]);
      const sealedSet = new Set([...E.orthNeighbors(N, x), ...E.orthNeighbors(N, y)]
        .filter(v => !pair.has(v)));
      const sealed = srt([...sealedSet]);
      for (let anchor = 0; anchor < n; anchor++) {
        if (st[anchor] !== MINE) continue;
        const anb = E.orthNeighbors(N, anchor);
        // anchor 必须尚未配对：没有已知雷正交邻，才能把“恰一搭档”落在未知候选里。
        if (anb.some(v => st[v] === MINE)) continue;
        const anchorCand = srt(anb.filter(v => st[v] === UNK));
        const anchorSafe = srt(anb.filter(v => st[v] === SAFE));
        if (!anchorCand.length) continue;
        for (const c of clueList) {
          if (!adj[c.cell].includes(anchor)) continue;
          const info = clueInfo(st, c, adj);
          const U = srt(info.U);
          const Uset = new Set(U);
          const need = c.value - info.m;
          if (!(need >= 1)) continue;
          // anchor 的全部未知搭档候选都必须被支持线索看到，才能代入“候选中恰一雷”。
          if (!anchorCand.every(v => Uset.has(v))) continue;
          const residualNeed = need - 1;
          const R = U.filter(v => !anchorCand.includes(v));
          if (!(residualNeed >= 0 && residualNeed <= R.length)) continue;
          // bridge：R 中被 a、b 配对封死的一格；它安全后，其余 R 必须全部占满。
          for (const bridge of R) {
            if (!sealedSet.has(bridge)) continue;
            const Rp = R.filter(v => v !== bridge);
            if (residualNeed !== Rp.length) continue;
            for (const exit of Rp) {
              if (st[exit] !== UNK) continue;
              const exitSealed = [];
              const exitSafe = [];
              let starved = true;
              for (const q of E.orthNeighbors(N, exit)) {
                if (st[q] === MINE || pair.has(q)) { starved = false; break; }
                if (st[q] === SAFE) { exitSafe.push(q); continue; }
                if (sealedSet.has(q)) { exitSealed.push(q); continue; }
                starved = false; break;
              }
              if (!starved) continue;
              return {
                kind: 'partner-starvation', endpoint: x, other: y, anchor,
                anchorCand, anchorSafe, supportClue: { cell: c.cell, value: c.value },
                U, need, bridge, exit, sealed,
                exitSealed: srt(exitSealed), exitSafe: srt(exitSafe),
              };
            }
          }
        }
      }
    }
    return null;
  }

  function partnerWitnessMatches(stored, w) {
    if (!stored || stored.kind !== w.kind) return false;
    if (w.kind === 'known-mine-contact') {
      return stored.endpoint === w.endpoint && stored.mine === w.mine;
    }
    return stored.endpoint === w.endpoint && stored.other === w.other &&
      stored.anchor === w.anchor &&
      sameCells(stored.anchorCand || [], w.anchorCand) &&
      sameCells(stored.anchorSafe || [], w.anchorSafe) &&
      stored.supportClue && stored.supportClue.cell === w.supportClue.cell &&
      stored.supportClue.value === w.supportClue.value &&
      sameCells(stored.U || [], w.U) && stored.need === w.need &&
      stored.bridge === w.bridge && stored.exit === w.exit &&
      sameCells(stored.sealed || [], w.sealed) &&
      sameCells(stored.exitSealed || [], w.exitSealed) &&
      sameCells(stored.exitSafe || [], w.exitSafe);
  }

  // [D-PC] domino-partner-cap-mine 的唯一重算入口，生成器与 verifyDerive 共用。
  // 主线索 C 的未知邻 U 被拆成若干两两不交的“至多一雷”相邻对（容量各 1）与自由格 F；
  // 去掉目标 t 后可容纳的雷数 capExcept 仍小于剩余名额 need，则 t 必雷。
  function inspectDominoPartnerCapMine(ctx, st, rule) {
    if (!ctx || !ctx.domino || !rule || rule.type !== 'domino-partner-cap-mine') return null;
    if (ctx.multi || ctx.liar || ctx.wall || ctx.cancellation || ctx.cross) return null;
    const N = ctx.N, n = N * N, adj = ctx.adj;
    const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
    const srt = cells => cells.slice().sort((a, b) => a - b);
    const c = (ctx.clues || []).find(x => x.cell === rule.clue?.cell && x.value === rule.clue?.value);
    if (!c) return null;
    const info = clueInfo(st, c, adj);
    const U = srt(info.U);
    const need = c.value - info.m;
    const t = rule.target;
    if (!intCell(t) || st[t] !== UNK || !U.includes(t)) return null;
    if (!sameCells(srt(rule.U || []), U)) return null;
    if (rule.need !== need) return null;
    if (!(need >= 1)) return null;
    if (!Array.isArray(rule.pairs) || rule.pairs.length < 1) return null;

    const used = new Set();
    const pairs = [];
    for (const p of rule.pairs) {
      if (!p || !Array.isArray(p.cells) || p.cells.length !== 2) return null;
      const [a, b] = srt(p.cells);
      if (!intCell(a) || !intCell(b) || a === b) return null;
      if (!U.includes(a) || !U.includes(b)) return null;
      if (used.has(a) || used.has(b)) return null;
      used.add(a); used.add(b);
      if (p.cap !== 1) return null;
      const w = inspectPartnerCapPair(N, st, ctx.clues || [], adj, a, b);
      if (!w || !partnerWitnessMatches(p.witness, w)) return null;
      pairs.push({ cells: [a, b], cap: 1, witness: w });
    }
    const free = U.filter(x => !used.has(x));
    const k = pairs.length;
    const capExcept = k + free.length - (free.includes(t) ? 1 : 0);
    if (!(need > capExcept)) return null;
    if (Number.isInteger(rule.capExcept) && rule.capExcept !== capExcept) return null;
    return { clue: c, U, need, target: t, pairs, free, capExcept,
      conclusions: [{ cell: t, val: MINE }] };
  }

  // 重叠通道配额（conn-gate-quota）：
  // 多个雷路切口 G_i 共享同一个公共核 C。直接相加各切口会把 C 重复计数 k 次，
  // 因此按“雷的贡献”做正向记账：C 中每颗雷贡献 k 个切口名额，C 外两两不交的
  // 残组 R_i 中每颗雷只贡献 1 个名额；R_i 都是某条精确计数线索的未知邻格子集，
  // 其雷数受该线索余量 cap 限制。每个 G_i 至少含一雷，故 k <= k*|C 中未知雷| + cap。
  // 证书用计数恒等式校验；展示层在强星形结构中也可改写为“假设 C 为空→
  // 不交残组需 k 雷而 cap 不足→立刻矛盾”，但必须说明假设的来源与即时矛盾。
  // C 为单格且 k > cap 时直接定位该格为雷。
  function connGateWitness(st, adj, n, gateSet, witness, clues) {
    if (!witness || typeof witness !== 'object') return false;
    const comp = connComps(st, gateSet, adj, n);
    const comp0 = connComps(st, -1, adj, n);
    if (witness.kind === 'known') {
      const a = witness.a, b = witness.b;
      if (!Number.isInteger(a) || !Number.isInteger(b) || a === b) return false;
      if (st[a] !== MINE || st[b] !== MINE || gateSet.has(a) || gateSet.has(b)) return false;
      // [C] 前提要求两颗已知雷在完整盘面中连通；否则该盘已矛盾，不能产出直证。
      return comp0[a] === comp0[b] && comp[a] !== comp[b];
    }
    if (witness.kind === 'clue') {
      const a = witness.b;
      const clue = clues.find(c => c.cell === witness.clue?.cell && c.value === witness.clue?.value);
      if (!clue || !Number.isInteger(a) || st[a] !== MINE || gateSet.has(a)) return false;
      const info = clueInfo(st, clue, adj);
      const S = Array.isArray(witness.cells) ? witness.cells : [];
      if (!S.length || new Set(S).size !== S.length) return false;
      const Sset = new Set(S), G = gateSet;
      if (S.some(x => !Number.isInteger(x) || x < 0 || x >= n || st[x] !== UNK || !info.U.includes(x))) return false;
      const inS = S.filter(x => !G.has(x));
      if (!inS.length) return false;
      // 若 G 全空，S\G 之外的线索未知邻格最多容纳这些雷；需求超过容量时，
      // S\G 中必有雷。
      const need = clue.value - info.m;
      const outside = info.U.filter(x => !Sset.has(x) && !G.has(x)).length;
      if (need <= outside) return false;
      if (Number.isInteger(witness.need) && witness.need !== need) return false;
      if (Number.isInteger(witness.outside) && witness.outside !== outside) return false;
      const ids = new Set(inS.map(x => comp[x]));
      if (ids.size !== 1 || comp[a] === comp[inS[0]]) return false;
      // 线索在 G 全空时才强迫 S\G 出雷；完整盘面中它必须能经 G 一侧连到已知雷。
      return comp0[a] === comp0[inS[0]];
    }
    if (witness.kind === 'clue-clue') {
      // 零已知旗时的双线索锚点：两条不同线索各自用容量义务强迫一侧候选区出雷，
      // 删除 gate 后两侧落在不同连通分量；完整图中两侧连通（gate 是唯一隔开处）。
      // 全部计数与分量均在此重算，不采信自报 need/outside。
      const sideFields = [
        { clueRef: witness.clue1, cells: witness.cells1, need: witness.need1, outside: witness.outside1 },
        { clueRef: witness.clue2, cells: witness.cells2, need: witness.need2, outside: witness.outside2 },
      ];
      const sides = [];
      for (const sf of sideFields) {
        const clue = clues.find(c => c.cell === sf.clueRef?.cell && c.value === sf.clueRef?.value);
        if (!clue) return false;
        const S = Array.isArray(sf.cells) ? sf.cells : [];
        if (!S.length || new Set(S).size !== S.length) return false;
        const info = clueInfo(st, clue, adj);
        if (S.some(x => !Number.isInteger(x) || x < 0 || x >= n || st[x] !== UNK || !info.U.includes(x))) return false;
        const Sset = new Set(S), G = gateSet;
        const inS = S.filter(x => !G.has(x));
        if (!inS.length) return false;
        const need = clue.value - info.m;
        if (!(need >= 1)) return false;
        // 与单 clue 见证同一容量不等式：U\(S∪G) 的格子数 < 剩余名额，
        // 则 G 全空时 S\G 中必有一颗被该线索强迫的雷。
        const outside = info.U.filter(x => !Sset.has(x) && !G.has(x)).length;
        if (need <= outside) return false;
        if (Number.isInteger(sf.need) && sf.need !== need) return false;
        if (Number.isInteger(sf.outside) && sf.outside !== outside) return false;
        const ids = new Set(inS.map(x => comp[x]));
        if (ids.size !== 1) return false;
        sides.push({ clueCell: clue.cell, inS, id: comp[inS[0]] });
      }
      const [p, q] = sides;
      if (p.clueCell === q.clueCell) return false; // 必须是两条不同线索，否则不能强迫两颗不同雷
      if (p.id === q.id) return false;             // 删 gate 后两侧仍连通 ⇒ 不是割
      // 完整非安全图中两侧必须连通；否则盘面本身已矛盾，不能产出直证。
      return comp0[p.inS[0]] === comp0[q.inS[0]];
    }
    return false;
  }

  // 一条线索在删除 gate 后、按连通分量分组的“容量可强迫候选区”。
  // 生成器与 connGateWitness 的 clue/clue-clue 重放共用同一计数口径。
  function clueForcedGroups(st, adj, n, gateSet, clue, comp) {
    const info = clueInfo(st, clue, adj);
    const need = clue.value - info.m;
    if (!(need >= 1)) return [];
    const groups = new Map();
    for (const x of info.U) {
      if (gateSet.has(x)) continue;
      const id = comp[x];
      if (!groups.has(id)) groups.set(id, []);
      groups.get(id).push(x);
    }
    const out = [];
    for (const [id, cells] of groups) {
      const Sset = new Set(cells);
      const outside = info.U.filter(x => !gateSet.has(x) && !Sset.has(x)).length;
      if (need <= outside) continue;
      out.push({ id, cells: cells.slice().sort((a, b) => a - b), need, outside });
    }
    return out;
  }

  // 零已知雷（或单锚点失效）时搜索 clue-clue 见证：两条不同线索各强迫一侧候选区，
  // 删 gate 后分量不同、完整图连通。带配对上限，避免大盘平方爆炸。
  const CLUE_CLUE_PAIR_BUDGET = 4000;
  function findConnGateClueClueWitness(st, adj, n, gateSet, clues, comp, comp0) {
    const options = [];
    for (const clue of clues || []) {
      for (const g of clueForcedGroups(st, adj, n, gateSet, clue, comp)) {
        options.push({ clue: { cell: clue.cell, value: clue.value }, ...g });
      }
      if (options.length >= 40) break;
    }
    let checks = 0;
    for (let i = 0; i < options.length; i++) {
      for (let j = i + 1; j < options.length; j++) {
        if (++checks > CLUE_CLUE_PAIR_BUDGET) return null;
        const a = options[i], b = options[j];
        if (a.clue.cell === b.clue.cell || a.id === b.id) continue;
        if (comp0[a.cells[0]] !== comp0[b.cells[0]]) continue;
        return {
          kind: 'clue-clue',
          clue1: a.clue, cells1: a.cells, need1: a.need, outside1: a.outside,
          clue2: b.clue, cells2: b.cells, need2: b.need, outside2: b.outside,
        };
      }
    }
    return null;
  }

  function findConnGateWitness(st, adj, n, G, clues, mines) {
    const gateSet = new Set(G);
    const comp = connComps(st, gateSet, adj, n);
    const byComp = new Map();
    for (const m of mines) {
      if (gateSet.has(m) || st[m] !== MINE) continue;
      const id = comp[m];
      if (!byComp.has(id)) byComp.set(id, m);
    }
    const ids = [...byComp.keys()];
    if (ids.length >= 2) return { kind: 'known', a: byComp.get(ids[0]), b: byComp.get(ids[1]) };

    // 用一条线索的计数保证某个局部区域在 G 全空时仍有雷，再找另一侧已知雷。
    for (const clue of clues) {
      const info = clueInfo(st, clue, adj);
      const need = clue.value - info.m;
      if (need < 1) continue;
      const groups = new Map();
      for (const x of info.U) {
        if (gateSet.has(x)) continue;
        const id = comp[x];
        if (!groups.has(id)) groups.set(id, []);
        groups.get(id).push(x);
      }
      for (const [id, cells] of groups) {
        const Sset = new Set(cells);
        const outside = info.U.filter(x => !gateSet.has(x) && !Sset.has(x)).length;
        if (need <= outside) continue;
        const b = mines.find(m => !gateSet.has(m) && comp[m] !== id);
        if (Number.isInteger(b)) {
          return { kind: 'clue', clue: { cell: clue.cell, value: clue.value }, cells: cells.slice().sort((a, b2) => a - b2), b, need, outside };
        }
      }
    }
    return null;
  }

  function packConnGateFamily(candidates, cap, U) {
    if (!candidates.length) return null;
    const byMask = new Map();
    for (const c of candidates) {
      if (!byMask.has(c.mask) || c.total < byMask.get(c.mask).total) byMask.set(c.mask, c);
    }
    const full = (1 << U.length) - 1;
    const best = Array.from({ length: full + 1 }, () => new Map());
    best[0].set(0, { total: 0, chosen: [] });
    for (let mask = 0; mask <= full; mask++) {
      for (const [count, cur] of best[mask]) {
        for (const c of byMask.values()) {
          if (mask & c.mask) continue;
          const nextMask = mask | c.mask;
          const nextCount = count + 1;
          const next = { total: cur.total + c.R.length, chosen: [...cur.chosen, c] };
          const old = best[nextMask].get(nextCount);
          if (!old || next.total < old.total) best[nextMask].set(nextCount, next);
        }
      }
    }
    let answer = null;
    for (const table of best) {
      for (const [count, cur] of table) {
        if (count <= cap) continue;
        if (!answer || count < answer.count || (count === answer.count && cur.total < answer.total)) {
          answer = { count, ...cur };
        }
      }
    }
    return answer?.chosen || null;
  }

  function findConnGateQuotaStep(ctx, st, goal) {
    if (!ctx.conn || ctx.multi || ctx.liar || ctx.wall || ctx.cancellation || ctx.cross || ctx.domino) return null;
    const goalValue = goal?.val ?? goal?.value;
    if (!goal || goalValue !== MINE || st[goal.cell] !== UNK) return null;
    const { adj, n, clues } = ctx;
    const mines = knownMinesArr(st);
    let best = null;
    for (const quotaClue of clues) {
      const qInfo = clueInfo(st, quotaClue, adj);
      if (!qInfo || !Array.isArray(qInfo.U) || qInfo.U.length < 2) continue;
      const U = qInfo.U.slice().sort((a, b) => a - b);
      const cap = quotaClue.value - qInfo.m;
      // cap=0 表示该线索已饱和、其全部未知邻格都被计数强制为安全，此时残组不可能再
      // 容纳“每口至少一雷”所需的雷，配额不等式不产生门缺口；饱和线索的安全格由
      // clue-unit/pin 路径处理，本算子不在此返回。cap>=1 才进入家族搜索。
      if (!Number.isInteger(cap) || cap < 1 || cap >= U.length || U.includes(goal.cell)) continue;
      const candidates = [];
      for (let mask = 1; mask < (1 << U.length); mask++) {
        const R = U.filter((_, i) => mask & (1 << i));
        const G = [goal.cell, ...R].sort((a, b) => a - b);
        const witness = findConnGateWitness(st, adj, n, G, clues, mines);
        if (!witness) continue;
        // 与公共校验器同一强口径复核（含 [C] comp0 连通前提），只保留必能重放的见证。
        if (!connGateWitness(st, adj, n, new Set(G), witness, clues)) continue;
        candidates.push({ mask, R, G, total: R.length, witness });
      }
      const chosen = packConnGateFamily(candidates, cap, U);
      if (!chosen || chosen.length <= cap) continue;
      const gates = chosen.map(c => ({
        cells: c.G.slice(),
        residual: c.R.slice(),
        witness: c.witness,
      })).sort((a, b) => {
        for (let i = 0; i < Math.min(a.cells.length, b.cells.length); i++) {
          if (a.cells[i] !== b.cells[i]) return a.cells[i] - b.cells[i];
        }
        return a.cells.length - b.cells.length;
      });
      const rule = {
        type: 'conn-gate-quota',
        quota: { cell: quotaClue.cell, value: quotaClue.value },
        core: [goal.cell],
        cap,
        quotaM: qInfo.m,
        quotaU: U.slice(),
        gates,
      };
      const candidate = deduction(rule, [{ cell: goal.cell, val: MINE }]);
      const score = { k: gates.length, cells: gates.reduce((s, g) => s + g.residual.length, 0) };
      if (!best || score.k < best.score.k || (score.k === best.score.k && score.cells < best.score.cells)) best = { step: candidate, score };
    }
    if (best) return best.step;
    // 单线索家族凑不出时，泛化到“多条配额线索的联合容量 + 多格公共核（可被饱和线索钉空）”。
    const general = findGeneralConnGateQuotaStep(ctx, st, goal);
    if (general) return general;
    // 配额门家族确实不成立时，回退到已有的原子 [O] clue-cut 直证（不是新算子，结论仍由
    // clue-cut 校验器独立判定）。覆盖“目标所在鸽巢组里的其余格在删掉目标后根本连不到
    // 已知雷”的孤立侧情形——它不是配额门切口，但同样是合法的连通直证。
    return findClueCutGoalStep(ctx, st, goal);
  }

  // 面向单个目标的通用 clue-cut 搜索：对每条触及目标的证据线索，枚举其未知邻格子集 S，
  // 要求 S 至少一雷（组外名额不足），且删掉目标 x 后 S 中其余格都与已知雷锚点不连通。
  // 候选在返回前必须通过与公共校验器同一入口 verifyDerive，保证只交付可重放证书。
  function findClueCutGoalStep(ctx, st, goal) {
    if (!ctx.conn) return null;
    const x = goal?.cell;
    if (!Number.isInteger(x) || st[x] !== UNK) return null;
    const { adj, n, clues } = ctx;
    const mines = knownMinesArr(st);
    if (!mines.length) return null;
    const compX = connComps(st, x, adj, n);
    for (const clue of clues) {
      const info = clueInfo(st, clue, adj);
      if (!info || !Array.isArray(info.U) || info.U.length < 2 || !info.U.includes(x)) continue;
      const need = clue.value - info.m;
      if (!Number.isInteger(need) || need < 1) continue;
      const U = info.U.slice().sort((a, b) => a - b);
      // 线索只有八邻格，U<=8，子集枚举有界。
      for (let mask = 1; mask < (1 << U.length); mask++) {
        const S = U.filter((_, i) => mask & (1 << i));
        if (S.length < 2 || !S.includes(x)) continue;
        // 组外未知邻格不足以容纳所需雷数 => S 中至少一颗雷。
        if (!(need > U.length - S.length)) continue;
        for (const anchor of mines) {
          let separated = true;
          for (const y of S) {
            if (y !== x && compX[y] === compX[anchor]) { separated = false; break; }
          }
          if (!separated) continue;
          const rule = {
            type: 'clue-cut',
            clue: { cell: clue.cell, value: clue.value },
            cell: x,
            S: S.slice(),
            anchor,
            m: info.m,
            u: U.length,
          };
          const step = deduction(rule, [{ cell: x, val: MINE }]);
          if (!verifyDerive(ctx, step, st, null)) return step;
        }
      }
    }
    return null;
  }

  // 多条配额线索的联合容量上界：残组并集 R 中雷数必须同时满足每条线索
  // “R∩U_j 中雷数 ≤ 该线索剩余名额 cap_j”。这是一个很小的 0/1 容量问题，
  // 在有界格集上做精确枚举；超出预算时退回到恒安全的逐线索名额和上界。
  // 生成器与校验器共用同一重算入口，不采信证书自报容量。
  const JOINT_CAP_ENUM_LIMIT = 18; // 残组并集超过此规模不做精确枚举
  function jointQuotaCapacity(st, adj, quotaRefs, cells) {
    const R = (cells || []).filter(x => Number.isInteger(x)).sort((a, b) => a - b);
    const uniq = [];
    for (const x of R) if (!uniq.includes(x)) uniq.push(x);
    if (!uniq.length) return 0;
    const constraints = [];
    let sumCap = 0;
    for (const q of quotaRefs) {
      const info = clueInfo(st, q, adj);
      const cap = q.value - info.m;
      if (!Number.isInteger(cap) || cap < 0) return null; // 盘面已矛盾
      sumCap += cap;
      const idSet = new Set();
      uniq.forEach((x, i) => { if (info.U.includes(x)) idSet.add(i); });
      constraints.push({ cap, ids: [...idSet] });
    }
    const coveredIds = new Set();
    for (const constraint of constraints) for (const id of constraint.ids) coveredIds.add(id);
    const allCovered = coveredIds.size === uniq.length;
    // 只有当所有格都受至少一条配额约束时，Σcap 才是有效的保守上界；
    // 未覆盖格不受这些线索限制，此时退回到“R 全部可雷”的平凡上界。
    const soundFallback = allCovered ? Math.min(uniq.length, sumCap) : uniq.length;
    if (uniq.length > JOINT_CAP_ENUM_LIMIT) return soundFallback;
    const k = uniq.length;
    const used = new Array(constraints.length).fill(0);
    let bestCap = 0;
    let nodes = 0;
    const NODE_BUDGET = 200000;
    const dfs = (pos, count) => {
      if (++nodes > NODE_BUDGET) return;
      if (count + (k - pos) <= bestCap) return;
      if (pos === k) { if (count > bestCap) bestCap = count; return; }
      // 先尝试放雷：任一相关线索超名额则不可行。
      let canMine = true;
      for (let j = 0; j < constraints.length; j++) {
        if (constraints[j].ids.includes(pos) && used[j] + 1 > constraints[j].cap) { canMine = false; break; }
      }
      if (canMine) {
        for (let j = 0; j < constraints.length; j++) if (constraints[j].ids.includes(pos)) used[j]++;
        dfs(pos + 1, count + 1);
        for (let j = 0; j < constraints.length; j++) if (constraints[j].ids.includes(pos)) used[j]--;
      }
      if (nodes <= NODE_BUDGET) dfs(pos + 1, count);
    };
    dfs(0, 0);
    if (nodes > NODE_BUDGET) return soundFallback;
    return Math.min(bestCap, soundFallback);
  }

  // 由“已饱和线索（剩余名额 0）”强制安全的未知邻格。返回 cell -> 线索引用。
  function saturatedPinCells(st, adj, clues) {
    const pins = new Map();
    for (const c of clues || []) {
      const info = clueInfo(st, c, adj);
      if (c.value - info.m !== 0) continue;
      for (const x of info.U) if (!pins.has(x)) pins.set(x, { cell: c.cell, value: c.value });
    }
    return pins;
  }

  // 泛化搜索：选择一组配额线索 Q（可变长，按并集规模与枚举预算有界），在其未知邻格并集 V
  // 上枚举“目标 + 残组”的有效雷路切口，打包两两不交的残组；用联合容量判定 k>B。
  // 若存在饱和线索可钉空的额外公共核格，则把它们一并放进 core（计数只推出 C≥1，再钉空其余格定位目标）。
  const GENERAL_QUOTA_UNION_LIMIT = 16; // 2^16 掩码上限，避免大盘爆炸
  const GENERAL_CUT_BUDGET = 120000;

  function findGeneralConnGateQuotaStep(ctx, st, goal) {
    if (!ctx.conn || ctx.multi || ctx.liar || ctx.wall || ctx.cancellation || ctx.cross || ctx.domino) return null;
    const t = goal.cell;
    if (!Number.isInteger(t) || st[t] !== UNK) return null;
    const { N, adj, n, clues } = ctx;
    const mines = knownMinesArr(st);
    // 三类 gate 见证对已知雷数量的要求不同，不能用全局“至少 N 颗旗”拦截：
    // - known 割见证：必须有两颗已知雷，它们在完整 [C] 图中连通、删掉 gate 后分离；
    // - clue 容量见证：只需一颗已知雷 b 作连通锚点，另一侧由某条线索的余量计数
    //   强迫候选区出雷（见 connGateWitness 的 clue 分支）；
    // - clue-clue 双线索见证：不需要已知雷，两侧各由一条线索的容量义务强迫出雷。
    const allowKnownWitness = mines.length >= 2;
    const comp0 = connComps(st, -1, adj, n);
    const pinMap = saturatedPinCells(st, adj, clues);

    // 候选配额线索：有余量、未知邻格不少于 2、目标不在其邻格、且未到“全部未知皆雷”。
    const eligible = [];
    for (const c of clues) {
      const info = clueInfo(st, c, adj);
      const cap = c.value - info.m;
      if (!Number.isInteger(cap) || cap < 1) continue;
      if (info.U.length < 2 || cap >= info.U.length) continue;
      if (info.U.includes(t)) continue;
      eligible.push({ ref: { cell: c.cell, value: c.value }, info, cap });
    }
    if (eligible.length < 2) return null; // 单线索已由旧路径处理；这里至少两条才体现联合容量

    // 结构性优先序：目标到该线索任一未知邻格的八邻图距离更近者先搜（不使用坐标/关卡）。
    const distToTarget = bfsDistances(N, adj, t);
    eligible.sort((a, b) => {
      const da = Math.min(...a.info.U.map(x => distToTarget[x] ?? Infinity));
      const db = Math.min(...b.info.U.map(x => distToTarget[x] ?? Infinity));
      return da - db || a.ref.cell - b.ref.cell;
    });

    let budget = GENERAL_CUT_BUDGET;
    let best = null; // {score, rule}

    // 枚举可变长配额线索集合：DFS 组合，按并集大小剪枝；预算耗尽即停。
    const enumerateSets = (chosen, start, seenSet) => {
      if (budget <= 0) return;
      if (chosen.length >= 2) {
        const V = [...seenSet].sort((a, b) => a - b);
        if (V.length <= GENERAL_QUOTA_UNION_LIMIT && !V.includes(t)) {
          const found = searchQuotaSetFamily({ ctx, st, adj, n, t, V,
            qrefs: chosen.map(e => e.ref), clues, mines, comp0, pinMap, allowKnownWitness,
            tick: () => { budget--; return budget; } });
          if (found && (!best || betterGeneral(found.score, best.score))) best = found;
        }
      }
      for (let i = start; i < eligible.length; i++) {
        if (budget <= 0) return;
        const e = eligible[i];
        const nextSeen = new Set(seenSet);
        let size = seenSet.size;
        for (const x of e.info.U) if (!nextSeen.has(x)) { nextSeen.add(x); size++; }
        if (size > GENERAL_QUOTA_UNION_LIMIT) continue;
        enumerateSets(chosen.concat(e), i + 1, nextSeen);
      }
    };
    enumerateSets([], 0, new Set());

    if (!best) return null;
    return deduction(best.rule, [{ cell: t, val: MINE }]);
  }

  function betterGeneral(a, b) {
    // 统一按证书简洁度排序：通道数 → 残组总格数 → 公共核格数 → 配额线索数 →
    // 不实际覆盖任何残组的“冗余配额”数。最后两项是通用的解释性偏好，不改变数学条件。
    if (a.k !== b.k) return a.k < b.k;
    if (a.cells !== b.cells) return a.cells < b.cells;
    if ((a.coreLen ?? 1) !== (b.coreLen ?? 1)) return (a.coreLen ?? 1) < (b.coreLen ?? 1);
    if ((a.qCount ?? 1) !== (b.qCount ?? 1)) return (a.qCount ?? 1) < (b.qCount ?? 1);
    return (a.vacuous ?? 0) < (b.vacuous ?? 0);
  }

  // 在给定配额集合与并集 V 上枚举切口候选、打包不交残组并构造规则。
  function searchQuotaSetFamily(args) {
    const { st, adj, n, t, V, qrefs, clues, mines, comp0, pinMap, allowKnownWitness, tick } = args;
    const Vindex = new Map(V.map((x, i) => [x, i]));
    const candidates = [];
    const full = (1 << V.length) - 1;
    for (let mask = 1; mask <= full; mask++) {
      if (tick() <= 0) return null;
      const R = V.filter((_, i) => mask & (1 << i));
      const baseGate = new Set([t, ...R]);
      const witness = findConnGateWitnessWithComp(st, adj, n, baseGate, mines, comp0, clues, allowKnownWitness);
      if (!witness) continue;
      candidates.push({ mask, R, witness });
    }
    if (!candidates.length) return null;

    // 每个掩码只保留残组最小的候选；容量只取决于并集掩码。
    const byMask = new Map();
    for (const c of candidates) {
      const old = byMask.get(c.mask);
      if (!old || c.R.length < old.R.length) byMask.set(c.mask, c);
    }

    // 容量按并集掩码记忆化。
    const capCache = new Map();
    const capOfMask = mask => {
      if (capCache.has(mask)) return capCache.get(mask);
      const unionCells = V.filter((_, i) => mask & (1 << i));
      const cap = jointQuotaCapacity(st, adj, qrefs, unionCells);
      capCache.set(mask, cap);
      return cap;
    };

    // 子集 DP：对每个 (并集 mask, 通道数) 保留残组总格子最少的一组选择。
    // 转移数设硬边界；超预算时退回“最小残组优先”的贪心打包（仍独立校验容量）。
    const DP_TRANSITION_BUDGET = 400000;
    let transitions = 0;
    const dp = Array.from({ length: full + 1 }, () => new Map());
    dp[0].set(0, { total: 0, chosen: [] });
    let dpLimited = false;
    outer:
    for (let mask = 0; mask <= full; mask++) {
      for (const [count, cur] of dp[mask]) {
        for (const c of byMask.values()) {
          if (mask & c.mask) continue;
          if (++transitions > DP_TRANSITION_BUDGET) { dpLimited = true; break outer; }
          const nm = mask | c.mask;
          const nc = count + 1;
          const nt = cur.total + c.R.length;
          const old = dp[nm].get(nc);
          if (!old || nt < old.total) dp[nm].set(nc, { total: nt, chosen: [...cur.chosen, c] });
        }
      }
    }

    const consider = (k, cur) => {
      const mask = cur.unionMask;
      const cap = capOfMask(mask);
      if (!Number.isInteger(cap) || !(k > cap)) return null;
      return { k, cap, unionMask: mask, unionCells: V.filter((_, i) => mask & (1 << i)), chosen: cur.chosen, total: cur.total };
    };

    let answer = null;
    if (!dpLimited) {
      for (let mask = 0; mask <= full; mask++) {
        for (const [k, cur0] of dp[mask]) {
          if (k < 1) continue;
          const cur = { unionMask: mask, chosen: cur0.chosen, total: cur0.total };
          const cand = consider(k, cur);
          if (cand && (!answer || betterGeneral({ k: cand.k, cells: cand.total }, { k: answer.k, cells: answer.total }))) answer = cand;
        }
      }
    }
    if (!answer) {
      // 有界贪心回退：残组小者优先，取两两不交的极大族，再用联合容量判定。
      const greedy = candidates.slice().sort((a, b) => a.R.length - b.R.length || a.mask - b.mask);
      const chosen = [];
      let used = 0;
      for (const c of greedy) {
        if (used & c.mask) continue;
        chosen.push(c); used |= c.mask;
      }
      if (chosen.length >= 1) {
        const cand = consider(chosen.length, { unionMask: used, chosen, total: chosen.reduce((s, c) => s + c.R.length, 0) });
        if (cand) answer = cand;
      }
    }
    if (!answer) return null;

    // 多格公共核：把“饱和线索已钉空、且不在残组并集内”的格子加入 core。
    const pinCells = [...pinMap.keys()].filter(x => x !== t && !Vindex.has(x)).sort((a, b) => a - b);
    const core = [t, ...pinCells].sort((a, b) => a - b);
    const pins = pinCells.map(cell => ({ cell, clue: pinMap.get(cell) }));

    const gates = answer.chosen.map(c => {
      const cells = [...new Set([...core, ...c.R])].sort((a, b) => a - b);
      const gateSet = new Set(cells);
      // 用最终核集合独立复核见证仍成立（超集割对已知雷见证单调成立）。
      const witnessOk = connGateWitness(st, adj, n, gateSet, c.witness, clues);
      if (!witnessOk) return null;
      return { cells, residual: c.R.slice().sort((a, b) => a - b), witness: c.witness };
    });
    if (gates.some(g => g === null)) return null;
    gates.sort((a, b) => {
      for (let i = 0; i < Math.min(a.cells.length, b.cells.length); i++) {
        if (a.cells[i] !== b.cells[i]) return a.cells[i] - b.cells[i];
      }
      return a.cells.length - b.cells.length;
    });

    const quotaEntries = qrefs.map(q => {
      const info = clueInfo(st, q, adj);
      return { cell: q.cell, value: q.value, m: info.m, cap: q.value - info.m, U: info.U.slice().sort((a, b) => a - b) };
    });
    const residualUnion = new Set(answer.unionCells);
    const vacuous = quotaEntries.reduce((cnt, qe) =>
      cnt + (qe.U.some(x => residualUnion.has(x)) ? 0 : 1), 0);
    const rule = {
      type: 'conn-gate-quota',
      quotas: quotaEntries,
      target: t,
      core,
      cap: answer.cap,
      capacity: answer.cap,
      pins,
      gates,
    };
    return { rule, score: { k: gates.length, cells: answer.total, coreLen: core.length, qCount: quotaEntries.length, vacuous } };
  }

  // 搜索期见证：复用 findConnGateWitness，但 comp0 只算一次，并优先返回完整盘面连通的已知雷对。
  // allowKnownWitness=false（已知雷不足两颗）时不产出 known 见证，只走单锚点的 clue 容量见证；
  // 连一颗已知雷都没有时，最后尝试 clue-clue 双线索锚点。
  function findConnGateWitnessWithComp(st, adj, n, gateSet, mines, comp0, clues, allowKnownWitness) {
    const gateSetObj = gateSet instanceof Set ? gateSet : new Set(gateSet);
    const comp = connComps(st, gateSetObj, adj, n);
    const byComp = new Map();
    for (const m of mines) {
      if (gateSetObj.has(m) || st[m] !== MINE) continue;
      const id = comp[m];
      if (!byComp.has(id)) byComp.set(id, m);
    }
    const ids = [...byComp.keys()];
    // 优先选择在完整非安全图中连通、删 gate 后断开的已知雷对（合法 [C] 前提）。
    // known 见证必须有两颗不同分量里的已知雷；单旗盘面跳过此分支。
    if (allowKnownWitness !== false && ids.length >= 2) {
      for (let i = 0; i < ids.length; i++) for (let j = i + 1; j < ids.length; j++) {
        const a = byComp.get(ids[i]), b = byComp.get(ids[j]);
        if (comp0[a] === comp0[b] && comp[a] !== comp[b]) return { kind: 'known', a, b };
      }
    }
    // clue 容量见证只需一颗已知雷 b；findConnGateWitness 内部保证其计数前提与割关系。
    const clueWitness = findConnGateWitness(st, adj, n, [...gateSetObj], clues, mines);
    if (clueWitness) return clueWitness;
    // 零已知雷（或单锚点不成立）时，两条线索各自强迫一侧候选区。
    return findConnGateClueClueWitness(st, adj, n, gateSetObj, clues, comp, comp0);
  }

  // 八邻图距离（用于配额线索的结构性优先序；纯图论，不涉及坐标/关卡）。
  function bfsDistances(N, adj, target) {
    const n = N * N;
    const dist = new Int16Array(n).fill(-1);
    dist[target] = 0;
    const q = [target];
    for (let head = 0; head < q.length; head++) {
      const u = q[head];
      for (const v of adj[u]) if (dist[v] === -1) { dist[v] = dist[u] + 1; q.push(v); }
    }
    return dist;
  }

  function validateConnGateQuotaRule(rule, ctx, st) {
    if (!ctx.conn) return '未启用 [C] 限制';
    if (ctx.multi || ctx.liar || ctx.wall || ctx.cancellation || ctx.cross || ctx.domino) return '当前变体不支持 conn-gate-quota';
    if (!rule || typeof rule !== 'object') return '缺少 conn-gate-quota 规则';
    if (Array.isArray(rule.quotas)) return validateGeneralConnGateQuotaRule(rule, ctx, st);
    const { adj, n, clues } = ctx;
    const q = clues.find(c => c.cell === rule.quota?.cell && c.value === rule.quota?.value);
    if (!q) return '配额线索不在证据中';
    const qInfo = clueInfo(st, q, adj);
    const U = qInfo.U.slice().sort((a, b) => a - b);
    const cap = q.value - qInfo.m;
    if (!Number.isInteger(cap) || cap < 0) return '配额线索已有雷数超过线索值';
    if (rule.cap !== cap || !sameCells(rule.quotaU || [], U)) return '配额线索的雷数或未知邻格与盘面不符';
    const core = Array.isArray(rule.core) ? rule.core : [];
    if (core.length !== 1 || core[0] !== rule.target && rule.target !== undefined) return 'conn-gate-quota 当前只支持单格公共核定位';
    const target = core[0];
    if (!Number.isInteger(target) || st[target] !== UNK) return '公共核目标不是未知格';
    if (U.includes(target)) return '公共核不能位于配额线索的未知邻格中';
    const gates = Array.isArray(rule.gates) ? rule.gates : [];
    if (gates.length < 1 || gates.length > U.length + 1) return '通道数量无效';
    const seenResidual = new Set();
    const seenGates = new Set();
    for (const gate of gates) {
      const cells = Array.isArray(gate.cells) ? gate.cells : [];
      const residual = Array.isArray(gate.residual) ? gate.residual : [];
      if (!residual.length) return '配额通道必须包含非空残组';
      if (!cells.length || new Set(cells).size !== cells.length || cells.some(x => !Number.isInteger(x) || x < 0 || x >= n || st[x] !== UNK)) return 'gate 格组无效';
      const gateKey = cells.slice().sort((a, b) => a - b).join(',');
      if (seenGates.has(gateKey)) return '重复通道不能重复计入配额';
      seenGates.add(gateKey);
      const cellSet = new Set(cells);
      if (!core.every(x => cellSet.has(x))) return '每个 gate 必须包含公共核';
      const expectedResidual = cells.filter(x => !core.includes(x)).sort((a, b) => a - b);
      if (!sameCells(residual.slice().sort((a, b) => a - b), expectedResidual)) return 'gate 残组与格组不一致';
      if (residual.some(x => !U.includes(x))) return 'gate 残组不是配额线索的未知邻格';
      if (new Set(residual).size !== residual.length) return 'gate 残组重复';
      for (const x of residual) {
        if (seenResidual.has(x)) return '各 gate 的残组必须两两不交';
        seenResidual.add(x);
      }
      if (!connGateWitness(st, adj, n, cellSet, gate.witness, clues)) return 'gate 不是有效雷路切口';
    }
    const k = gates.length;
    if (!(k > cap)) return '通道数未超过配额容量，不能推出公共核有雷';
    // 结论由 verifyDerive 的通用 concl 检查另行约束；这里只保证恒等式成立。
    return null;
  }

  // 多配额 / 多格公共核版本的独立重放校验：
  // 1) 每条配额线索的余量与未知邻格必须与盘面一致；
  // 2) 每个 gate 含完整 core、残组等于 gate\core、残组两两不交且落在配额并集 V 内、见证为真割；
  // 3) 联合容量 B 由同一重算入口得到，k>B 推出 core 至少一雷；
  // 4) core 中除目标外的每格都必须由某条饱和线索独立钉空，从而定位目标。
  function validateGeneralConnGateQuotaRule(rule, ctx, st) {
    const { adj, n, clues } = ctx;
    const qEntries = Array.isArray(rule.quotas) ? rule.quotas : [];
    if (qEntries.length < 1) return '缺少配额线索 quotas';
    const quotaRefs = [];
    const V = new Set();
    for (const qe of qEntries) {
      const q = clues.find(c => c.cell === qe?.cell && c.value === qe?.value);
      if (!q) return '配额线索不在证据中';
      const info = clueInfo(st, q, adj);
      const cap = q.value - info.m;
      if (!Number.isInteger(cap) || cap < 0) return '配额线索已有雷数超过线索值';
      // 若证书带了重算字段，必须与盘面一致，防止篡改容量。
      if (Number.isInteger(qe.cap) && qe.cap !== cap) return '配额线索剩余容量与盘面不符';
      if (Number.isInteger(qe.m) && qe.m !== info.m) return '配额线索已知雷数与盘面不符';
      if (Array.isArray(qe.U) && !sameCells(qe.U.slice().sort((a, b) => a - b), info.U.slice().sort((a, b) => a - b)))
        return '配额线索未知邻格与盘面不符';
      quotaRefs.push({ cell: q.cell, value: q.value });
      for (const x of info.U) V.add(x);
    }

    const target = Number.isInteger(rule.target) ? rule.target
      : (Array.isArray(rule.core) ? rule.core[0] : null);
    if (!Number.isInteger(target) || target < 0 || target >= n || st[target] !== UNK) return '公共核目标不是未知格';
    const core = Array.isArray(rule.core) ? rule.core : [];
    if (!core.length || new Set(core).size !== core.length ||
      core.some(x => !Number.isInteger(x) || x < 0 || x >= n || st[x] !== UNK)) return '公共核格组无效';
    if (!core.includes(target)) return '公共核必须包含目标格';
    if (core.some(x => V.has(x))) return '公共核不能位于配额线索的未知邻格并集中';

    // 钉空前提：每条 pin 必须来自一条已饱和线索，且该格确为其未知邻格。
    const pinnedSafe = new Set();
    for (const p of Array.isArray(rule.pins) ? rule.pins : []) {
      const pc = clues.find(c => c.cell === p?.clue?.cell && c.value === p?.clue?.value);
      if (!pc) return '钉空线索不在证据中';
      const info = clueInfo(st, pc, adj);
      if (pc.value - info.m !== 0) return '钉空线索尚未饱和，不能推出邻格安全';
      if (!Number.isInteger(p.cell) || !info.U.includes(p.cell) || st[p.cell] !== UNK) return '钉空格不是饱和线索的未知邻格';
      if (!core.includes(p.cell)) return '钉空格必须属于公共核';
      if (p.cell === target) return '目标格不能被钉空';
      pinnedSafe.add(p.cell);
    }
    for (const x of core) {
      if (x !== target && !pinnedSafe.has(x)) return '公共核中除目标外的格子缺少饱和线索钉空前提';
    }

    const gates = Array.isArray(rule.gates) ? rule.gates : [];
    if (gates.length < 1 || gates.length > V.size + core.length + 1) return '通道数量无效';
    const seenResidual = new Set();
    const seenGates = new Set();
    for (const gate of gates) {
      const cells = Array.isArray(gate.cells) ? gate.cells : [];
      const residual = Array.isArray(gate.residual) ? gate.residual : [];
      if (!residual.length) return '配额通道必须包含非空残组';
      if (!cells.length || new Set(cells).size !== cells.length ||
        cells.some(x => !Number.isInteger(x) || x < 0 || x >= n || st[x] !== UNK)) return 'gate 格组无效';
      const gateKey = cells.slice().sort((a, b) => a - b).join(',');
      if (seenGates.has(gateKey)) return '重复通道不能重复计入配额';
      seenGates.add(gateKey);
      const cellSet = new Set(cells);
      if (!core.every(x => cellSet.has(x))) return '每个 gate 必须包含完整公共核';
      const expectedResidual = cells.filter(x => !core.includes(x)).sort((a, b) => a - b);
      if (!sameCells(residual.slice().sort((a, b) => a - b), expectedResidual)) return 'gate 残组与格组不一致';
      if (residual.some(x => !V.has(x))) return 'gate 残组不是任一配额线索的未知邻格';
      if (new Set(residual).size !== residual.length) return 'gate 残组重复';
      for (const x of residual) {
        if (seenResidual.has(x)) return '各 gate 的残组必须两两不交';
        seenResidual.add(x);
      }
      if (!connGateWitness(st, adj, n, cellSet, gate.witness, clues)) return 'gate 不是有效雷路切口';
    }

    const k = gates.length;
    const runion = [...seenResidual].sort((a, b) => a - b);
    const cap = jointQuotaCapacity(st, adj, quotaRefs, runion);
    if (!Number.isInteger(cap)) return '联合容量无法重算';
    if (Number.isInteger(rule.cap) && rule.cap !== cap) return '联合容量与盘面重算结果不符';
    if (Number.isInteger(rule.capacity) && rule.capacity !== cap) return '联合容量与盘面重算结果不符';
    if (!(k > cap)) return '通道数未超过联合容量，不能推出公共核有雷';
    // 恒等式 k <= k*|C中雷| + r，r<=cap<k，故 C 至少一雷；其余核格已被钉空 ⇒ 目标为雷。
    return null;
  }

  // Each rule reads the same board and returns a certificate step or conflict.
  // Ordering is an explanation preference; only the proof driver writes cells.
  function createLocalRules(ctx) {
    const { N, n, adj, facts, clues, total, conn, quad, multi, liar, wall, target } = ctx;
    const specialClues = multi || liar || wall;
    const blocks = quad ? E.quadBlocks(N) : [];
    // [D] 三格块（中心 + 两个正交邻居；直三连/L 均可，斜向不在其中）。
    const dominoBlocks = ctx.domino ? E.dominoRunBlocks(N) : [];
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

    // [D] 正向配对闭包的三种原子推导。只读取当前定格，不做枚举/反证：
    // 1) 已知雷 M 没有已知雷邻、恰有一个未知正交邻 P => P 必为雷（M 必须有唯一搭档）；
    // 2) 已知雷 M 已有唯一已知雷正交邻 P => M 的其余未知正交邻全空；
    // 3) D 三格块已有两雷、剩一未知 => 剩余格空（三格全雷会让中心有两个正交雷邻）。
    function dominoBlockCenter(block) {
      const [a, b, c] = block;
      const orth = x => E.orthNeighbors(N, x);
      if (orth(a).includes(b) && orth(a).includes(c)) return a;
      if (orth(b).includes(a) && orth(b).includes(c)) return b;
      if (orth(c).includes(a) && orth(c).includes(b)) return c;
      return null;
    }

    function* dominoClosureSteps(st) {
      for (let m = 0; m < n; m++) {
        if (st[m] !== MINE) continue;
        const nb = E.orthNeighbors(N, m);
        const neighbors = nb.slice().sort((a, b) => a - b);
        const knownMines = nb.filter(u => st[u] === MINE);
        const unknown = nb.filter(u => st[u] === UNK).sort((a, b) => a - b);
        if (knownMines.length === 0 && unknown.length === 1) {
          const partner = unknown[0];
          yield deduction(
            { type: 'domino-partner-mine', mine: m, partner, neighbors },
            [{ cell: partner, val: MINE }]);
        } else if (knownMines.length === 1 && unknown.length > 0) {
          yield deduction(
            { type: 'domino-partner-safe', mine: m, partner: knownMines[0], neighbors, cells: unknown },
            unknown.map(cell => ({ cell, val: SAFE })));
        }
      }
      for (const block of dominoBlocks) {
        const knownMines = block.filter(c => st[c] === MINE);
        const unknown = block.filter(c => st[c] === UNK);
        if (knownMines.length === 2 && unknown.length === 1) {
          const rest = unknown[0];
          yield deduction(
            { type: 'domino-run-cap', block: block.slice(), center: dominoBlockCenter(block), cells: [rest] },
            [{ cell: rest, val: SAFE }]);
        }
      }
    }

    function dominoClosure(st, conflictsOnly) {
      if (!ctx.domino || conflictsOnly) return null;
      const candidates = Array.from(dominoClosureSteps(st));
      if (!candidates.length) return null;
      // 目标相关的一步优先，缩短证明；其余按格子扫描顺序。
      if (target) {
        const hit = candidates.find(step => step.conclusions.some(c => c.cell === target.cell && c.val === target.value));
        if (hit) return hit;
      }
      return candidates[0];
    }

    // [D] 直接容量算子：全部只用“唯一搭档”与格组容量，无反证、无分类、无枚举。
    // 每个产出都能由 verifyDerive 从当前定格独立重算；字段只是见证。
    const sortedCells = cells => cells.slice().sort((a, b) => a - b);
    const runShape = arms => {
      const [r1, c1] = [Math.floor(arms[0] / N), arms[0] % N];
      const [r2, c2] = [Math.floor(arms[1] / N), arms[1] % N];
      const straight = (r1 === r2 && Math.abs(c1 - c2) === 2) ||
        (c1 === c2 && Math.abs(r1 - r2) === 2);
      return straight ? 'straight' : 'L';
    };

    // [D-A] 饱和来源只依赖当前定格的线索计数，按状态预计算一次，块间复用。
    //  - clue：单线索 U 恰为块未知格 K，q = need；
    //  - difference：高/低线索未知邻格作差，差值组 D 恰为 K，q = needH - needL。
    function runSpillClueSources(st) {
      if (specialClues) return { clues: [], diffs: [] };
      const infos = plainClues.map(c => ({ c, info: clueInfo(st, c, adj) }));
      const clues = infos.map(({ c, info }) => ({
        clue: { ...c }, need: c.value - info.m, U: sortedCells(info.U),
      }));
      const diffs = [];
      for (const hi of infos) {
        const Uh = new Set(hi.info.U);
        for (const lo of infos) {
          if (hi.c.cell === lo.c.cell) continue;
          if (!lo.info.U.every(x => Uh.has(x))) continue;
          const Lo = new Set(lo.info.U);
          const D = sortedCells(hi.info.U.filter(x => !Lo.has(x)));
          const needH = hi.c.value - hi.info.m;
          const needL = lo.c.value - lo.info.m;
          diffs.push({ high: { ...hi.c }, low: { ...lo.c }, needH, needL, delta: needH - needL, D });
        }
      }
      return { clues, diffs };
    }

    // [D-A] 饱和三格块（直三连或 L）的单臂唯一出口外溢：目标 T 同时贴中心 B 与出口 P。
    function* dominoRunSpillSteps(st) {
      if (!ctx.domino || specialClues) return;
      const { clues: clueSrc, diffs } = runSpillClueSources(st);
      // 线索 U 中包含某颗无已知雷邻的已知雷 M 的全部未知正交邻 P。
      // M 的唯一搭档恰在 P 中，因此线索名额先扣掉这一颗，剩余 U\\P 可与块的未知格对齐。
      const partnerSources = [];
      for (const s of clueSrc) {
        for (let m = 0; m < n; m++) {
          if (st[m] !== MINE) continue;
          const mNb = E.orthNeighbors(N, m);
          if (mNb.some(u => st[u] === MINE)) continue;
          const P = sortedCells(mNb.filter(u => st[u] === UNK));
          if (!P.length || !P.every(p => s.U.includes(p))) continue;
          const residual = sortedCells(s.U.filter(u => !P.includes(u)));
          const q = s.need - 1;
          if (q < 0) continue;
          partnerSources.push({ source: 'partner-deduction', ...s, mine: m, P, residual, q });
        }
      }
      for (const block of dominoBlocks) {
        const center = dominoBlockCenter(block);
        if (center == null) continue;
        const arms = block.filter(c => c !== center);
        const shape = runShape(arms);
        const K = block.filter(c => st[c] === UNK);
        const r = block.filter(c => st[c] === MINE).length;
        const sources = [];
        if (K.length) {
          for (const s of clueSrc) {
            if (sameCells(sortedCells(K), s.U) && r + s.need === 2)
              sources.push({ source: 'clue', ...s, q: s.need });
          }
          for (const d of diffs) {
            if (sameCells(sortedCells(K), d.D) && r + d.delta === 2)
              sources.push({ source: 'difference', ...d, q: d.delta });
          }
          for (const ps of partnerSources) {
            if (sameCells(sortedCells(K), ps.residual) && r + ps.q === 2)
              sources.push(ps);
          }
        }
        if (r === 2 && K.length === 0) sources.push({ source: 'known-count', q: 0 });
        if (!sources.length) continue;
        const centerNb = E.orthNeighbors(N, center);
        for (const arm of arms) {
          const armNb = E.orthNeighbors(N, arm);
          const out = armNb.filter(c => c !== center);
          const outUnk = out.filter(c => st[c] === UNK);
          if (outUnk.length !== 1) continue;
          const p = outUnk[0];
          if (!out.every(c => c === p || st[c] === SAFE)) continue;
          const safeOut = sortedCells(out.filter(c => st[c] === SAFE));
          for (const t of centerNb) {
            if (st[t] !== UNK || block.includes(t)) continue;
            if (!E.orthNeighbors(N, p).includes(t)) continue;
            for (const sat of sources) {
              const saturation = { source: sat.source, knownMines: r, required: sat.q, q: sat.q, total: 2 };
              if (sat.source === 'clue') Object.assign(saturation,
                { clue: sat.clue, need: sat.need, U: sat.U });
              else if (sat.source === 'difference') Object.assign(saturation,
                { high: sat.high, low: sat.low, needH: sat.needH, needL: sat.needL, delta: sat.delta, D: sat.D });
              else if (sat.source === 'partner-deduction') Object.assign(saturation,
                { clue: sat.clue, need: sat.need, U: sat.U, mine: sat.mine, P: sat.P, residual: sat.residual });
              yield deduction(
                { type: 'domino-run-spill-safe', shape, block: sortedCells(block), center, arm, p, target: t, r,
                  saturation, armNeighbors: sortedCells(armNb), safeOut },
                [{ cell: t, val: SAFE }]);
            }
          }
        }
      }
    }

    // [D-B] domino-chain-saturation：全部未知格恰为一条简单正交链，链外正交邻全安全；
    // 总雷配额给出链内 2m 雷，k=3m-1 时唯一排布 MM. 重复、MM 收尾，端点必雷、间隔必空。
    function* dominoChainSteps(st) {
      if (!ctx.domino || total == null) return;
      const unk = [];
      for (let i = 0; i < n; i++) if (st[i] === UNK) unk.push(i);
      if (unk.length < 2) return;
      const unkSet = new Set(unk);
      const neigh = new Map();
      for (const u of unk) neigh.set(u, E.orthNeighbors(N, u).filter(v => unkSet.has(v)));
      if (unk.some(u => neigh.get(u).length > 2)) return;
      const ends = unk.filter(u => neigh.get(u).length === 1).sort((a, b) => a - b);
      if (ends.length !== 2) return;
      const order = [];
      let prev = -1, cur = ends[0];
      while (cur !== -1) {
        if (order.includes(cur)) return;
        order.push(cur);
        const next = neigh.get(cur).find(v => v !== prev);
        prev = cur;
        cur = next === undefined ? -1 : next;
      }
      if (order.length !== unk.length) return;
      for (let i = 0; i < order.length; i++) {
        const expected = [];
        if (i > 0) expected.push(order[i - 1]);
        if (i + 1 < order.length) expected.push(order[i + 1]);
        if (!sameCells(sortedCells(neigh.get(order[i])), sortedCells(expected))) return;
      }
      // 链外正交邻必须全部已知安全：链上雷的搭档只能在链内。
      for (const u of unk) {
        for (const v of E.orthNeighbors(N, u)) {
          if (unkSet.has(v)) continue;
          if (st[v] !== SAFE) return;
        }
      }
      let knownMines = 0;
      for (let i = 0; i < n; i++) if (st[i] === MINE) knownMines++;
      const remain = total - knownMines;
      if (!Number.isInteger(remain) || remain < 0 || remain % 2 !== 0) return;
      const m = remain / 2;
      if (m < 1) return;
      const k = order.length;
      if (k !== 3 * m - 1) return;
      const endpoints = [order[0], order[k - 1]];
      const gaps = [];
      for (let i = 2; i < k; i += 3) gaps.push(order[i]);
      const conclusions = [
        ...endpoints.map(cell => ({ cell, val: MINE })),
        ...gaps.map(cell => ({ cell, val: SAFE })),
      ];
      yield deduction(
        { type: 'domino-chain-saturation', chain: order.slice(), m, k, total, knownMines, remain,
          endpoints: sortedCells(endpoints), gaps: sortedCells(gaps) },
        conclusions);
    }

    // [D-C] domino-partner-quota-fill：m 个两两不交的搭档候选组 P_i（各为一个无已知雷邻
    // 的已知雷 M_i 的全部未知正交邻，每组恰一雷）；其余未知格 R。恒等式 雷(R)=T-k-m，
    // 恰等于 |R| 时 R 全雷，等于 0 时 R 全空。
    function* dominoPartnerQuotaSteps(st) {
      if (!ctx.domino || total == null) return;
      const knownMines = [], unknown = [];
      for (let i = 0; i < n; i++) {
        if (st[i] === MINE) knownMines.push(i);
        else if (st[i] === UNK) unknown.push(i);
      }
      if (!unknown.length) return;
      const groups = [];
      for (const mCell of knownMines) {
        const nb = E.orthNeighbors(N, mCell);
        const knownMineNb = nb.filter(u => st[u] === MINE);
        const P = nb.filter(u => st[u] === UNK).sort((a, b) => a - b);
        if (knownMineNb.length === 0 && P.length >= 1) groups.push({ mine: mCell, P });
      }
      if (!groups.length) return;
      const seen = new Set();
      for (const g of groups) for (const c of g.P) {
        if (seen.has(c)) return; // 候选组必须两两不交
        seen.add(c);
      }
      const R = unknown.filter(u => !seen.has(u)).sort((a, b) => a - b);
      const kCount = knownMines.length, mCount = groups.length;
      const q = total - kCount - mCount;
      if (!Number.isInteger(q) || q < 0 || q > R.length) return;
      let conclusions = null, mode = null;
      if (q === R.length) {
        mode = 'all-mine';
        conclusions = R.map(cell => ({ cell, val: MINE }));
      } else if (q === 0 && R.length > 0) {
        mode = 'all-safe';
        conclusions = R.map(cell => ({ cell, val: SAFE }));
      }
      if (!conclusions || !conclusions.length) return;
      yield deduction(
        { type: 'domino-partner-quota-fill', total, known: kCount, m: mCount, q, mode,
          groups: groups.map(g => ({ mine: g.mine, P: g.P.slice() })), R },
        conclusions);
    }

    // [D-D1] domino-block-cap-fill：线索 C 的未知邻 U 中选若干两两不交的 D 三格块 B_i，
    // K_i=B_i∩U∩未知，r_i=块内已知雷，cap_i=min(|K_i|,2-r_i)；R=U\∪K_i。
    // need > Σcap_i + |R|-1 等价于 need ≥ Σcap_i+|R|，容量必须占满，故 R 中目标 T 必雷。
    // 搜索只枚举产生缺口（|K_i|>cap_i）的块；缺口块对不等式才有贡献。
    function* dominoBlockCapFillSteps(st) {
      if (!ctx.domino || specialClues) return;
      const NODE_BUDGET = 200000;
      for (const clue of plainClues) {
        const info = clueInfo(st, clue, adj);
        const U = sortedCells(info.U);
        const need = clue.value - info.m;
        if (!U.length || need <= 0) continue;
        const Uset = new Set(U);
        const deficit = [];
        for (const block of dominoBlocks) {
          const K = block.filter(c => st[c] === UNK && Uset.has(c)).sort((a, b) => a - b);
          if (!K.length) continue;
          const r = block.filter(c => st[c] === MINE).length;
          if (r > 2) continue;
          const cap = Math.min(K.length, 2 - r);
          if (K.length - cap <= 0) continue;
          deficit.push({ block: block.slice().sort((a, b) => a - b), K, r, cap });
        }
        if (!deficit.length) continue;
        const threshold = U.length - need; // Σ(|K|-cap) ≥ threshold 即触发
        const combos = [];
        const used = new Set();
        const chosen = [];
        let nodes = 0;
        const dfs = (start, sumD, sumCap, sumK) => {
          if (nodes++ > NODE_BUDGET) return;
          if (sumD >= threshold && chosen.length) {
            combos.push({ chosen: chosen.slice(), sumD, sumCap, sumK });
          }
          for (let i = start; i < deficit.length; i++) {
            const d = deficit[i];
            if (d.block.some(c => used.has(c))) continue;
            for (const c of d.block) used.add(c);
            chosen.push(d);
            dfs(i + 1, sumD + d.K.length - d.cap, sumCap + d.cap, sumK + d.K.length);
            chosen.pop();
            for (const c of d.block) used.delete(c);
          }
        };
        dfs(0, 0, 0, 0);
        for (const combo of combos) {
          const Kunion = new Set();
          for (const d of combo.chosen) for (const k of d.K) Kunion.add(k);
          const R = U.filter(c => !Kunion.has(c));
          if (!R.length) continue;
          const sumCap = combo.sumCap;
          if (!(need > sumCap + R.length - 1)) continue;
          for (const t of R) {
            yield deduction(
              {
                type: 'domino-block-cap-fill', clue: { ...clue }, target: t,
                blocks: combo.chosen.map(d => d.block),
                K: combo.chosen.map(d => d.K.slice()),
                r: combo.chosen.map(d => d.r),
                cap: combo.chosen.map(d => d.cap),
                sumCap, U, R, need,
              },
              [{ cell: t, val: MINE }]);
          }
        }
      }
    }

    // [D-D2] domino-anchor-partner-fill：已知雷 M 无已知雷正交邻，其全部未知正交邻 P
    // 恰有一颗搭档；普通线索 C 看到 M、need=1 且 P⊆U，则 C 仅剩的名额必被该搭档占用，
    // U\P 全安全。
    function* dominoAnchorPartnerFillSteps(st) {
      if (!ctx.domino || specialClues) return;
      for (let mCell = 0; mCell < n; mCell++) {
        if (st[mCell] !== MINE) continue;
        const mNb = E.orthNeighbors(N, mCell);
        if (mNb.some(u => st[u] === MINE)) continue;
        const P = mNb.filter(u => st[u] === UNK).sort((a, b) => a - b);
        if (!P.length) continue;
        const Pset = new Set(P);
        for (const clue of plainClues) {
          if (!adj[clue.cell].includes(mCell)) continue;
          const info = clueInfo(st, clue, adj);
          const U = sortedCells(info.U);
          const need = clue.value - info.m;
          if (need !== 1) continue;
          if (!P.every(p => U.includes(p))) continue;
          const cells = U.filter(u => !Pset.has(u));
          if (!cells.length) continue;
          yield deduction(
            { type: 'domino-anchor-partner-fill', mine: mCell, clue: { ...clue },
              P, U, need, cells },
            cells.map(cell => ({ cell, val: SAFE })));
        }
      }
    }

    // [D-D3] domino-diff-l-spill-safe：两线索未知邻作差（允许低线索有独有格 B），
    // 高值独有 A 恰为 L 三格块的全部未知格，delta=needH-needL=块容量 capA。
    // 由 mines(A)-mines(B)=delta 与各自上界，块必饱和到 2 雷、B 全空；再走单臂出口外溢。
    function* dominoDiffLSpillSteps(st) {
      if (!ctx.domino || specialClues) return;
      const infos = plainClues.map(c => ({ c, info: clueInfo(st, c, adj) }));
      for (const hi of infos) {
        const UH = sortedCells(hi.info.U);
        const needH = hi.c.value - hi.info.m;
        const Hset = new Set(UH);
        for (const lo of infos) {
          if (lo.c.cell === hi.c.cell) continue;
          const UL = sortedCells(lo.info.U);
          const needL = lo.c.value - lo.info.m;
          const Lset = new Set(UL);
          const A = sortedCells(UH.filter(x => !Lset.has(x)));
          const B = sortedCells(UL.filter(x => !Hset.has(x)));
          const delta = needH - needL;
          if (A.length < 2 || delta <= 0) continue;
          for (const block of dominoBlocks) {
            const K = sortedCells(block.filter(c => st[c] === UNK));
            if (!sameCells(K, A)) continue;
            const center = dominoBlockCenter(block);
            if (center == null) continue;
            const arms = block.filter(c => c !== center);
            const [ar1, ac1] = [Math.floor(arms[0] / N), arms[0] % N];
            const [ar2, ac2] = [Math.floor(arms[1] / N), arms[1] % N];
            if (!(Math.abs(ar1 - ar2) === 1 && Math.abs(ac1 - ac2) === 1)) continue; // 仅 L
            const r = block.filter(c => st[c] === MINE).length;
            if (r > 2) continue;
            const capA = Math.min(A.length, 2 - r);
            if (r + capA !== 2) continue;
            if (delta !== capA) continue;
            for (const arm of arms) {
              const armNb = E.orthNeighbors(N, arm);
              const out = armNb.filter(c => c !== center);
              const outUnk = out.filter(c => st[c] === UNK);
              if (outUnk.length !== 1) continue;
              const p = outUnk[0];
              if (!out.every(c => c === p || st[c] === SAFE)) continue;
              const safeOut = sortedCells(out.filter(c => st[c] === SAFE));
              for (const t of E.orthNeighbors(N, center)) {
                if (st[t] !== UNK || block.includes(t)) continue;
                if (!E.orthNeighbors(N, p).includes(t)) continue;
                yield deduction(
                  {
                    type: 'domino-diff-l-spill-safe',
                    high: { ...hi.c }, low: { ...lo.c },
                    UH, UL, needH, needL, A, B, delta,
                    block: sortedCells(block), center, arm, p, target: t, r, capA,
                    armNeighbors: sortedCells(armNb), safeOut,
                  },
                  [{ cell: t, val: SAFE }]);
              }
            }
          }
        }
      }
    }

    // [D-D4] domino-partner-cover-cap：T 无已知雷正交邻，全部未知正交邻 P 都是搭档候选；
    // 每个 p 都有一条 need≤1 且同时看到 T、p 的普通线索（线索可不同）。T 若雷必配某 p，
    // 对应线索将数到 T+p 两颗新增雷，超过名额，故 T 空。
    function* dominoPartnerCoverCapSteps(st) {
      if (!ctx.domino || specialClues) return;
      const infos = plainClues.map(c => ({ c, info: clueInfo(st, c, adj) }));
      for (let t = 0; t < n; t++) {
        if (st[t] !== UNK) continue;
        const nb = E.orthNeighbors(N, t);
        const P = nb.filter(u => st[u] === UNK).sort((a, b) => a - b);
        if (P.length < 1 || P.length > 4) continue;
        if (!nb.every(u => P.includes(u) || st[u] === SAFE)) continue;
        const covers = [];
        let covered = true;
        for (const p of P) {
          const witness = infos.find(({ c, info }) =>
            info.U.includes(t) && info.U.includes(p) && (c.value - info.m) <= 1);
          if (!witness) { covered = false; break; }
          covers.push({ p, clue: { ...witness.c }, need: witness.c.value - witness.info.m });
        }
        if (!covered) continue;
        yield deduction(
          { type: 'domino-partner-cover-cap', target: t, P, covers },
          [{ cell: t, val: SAFE }]);
      }
    }

    // [D-D5] domino-ladder-edge-safe：线索 C 扣除已知雷后，未知邻格恰为相邻两格 P 且
    // need=1（P 恰一雷）。P 是封闭 3×2 梯的一条短边：P-M-T 三层、共 6 个未知格，梯外
    // 正交邻全安全。P 中那颗雷的同边搭档已空，只能与中排对应格配对；该中排格配对后，
    // 对边 T 的两格都失去一切可配对的雷邻，故 T 全空。旋转/镜像由几何枚举覆盖。
    function* dominoLadderEdgeSafeSteps(st) {
      if (!ctx.domino || specialClues) return;
      for (const clue of plainClues) {
        const info = clueInfo(st, clue, adj);
        const P = sortedCells(info.U);
        const need = clue.value - info.m;
        if (need !== 1 || P.length !== 2) continue;
        const ladder = dominoLadderGeometry(N, st, P);
        if (!ladder) continue;
        yield deduction(
          { type: 'domino-ladder-edge-safe', clue: { ...clue }, need,
            pair: ladder.pair, middle: ladder.middle, edge: ladder.edge, ladder: ladder.ladder },
          ladder.edge.map(cell => ({ cell, val: SAFE })));
      }
    }

    // [D-D6] domino-total-region-fill：总雷配额等于各封闭自由区配对容量之和时，各区饱和，
    // 把在所有饱和配置中恒雷/恒空的格直接定格。容量与恒定格由 inspectDominoTotalRegion 重算。
    function* dominoTotalRegionFillSteps(st) {
      if (!ctx.domino) return;
      const inspected = inspectDominoTotalRegion(N, st, total);
      if (!inspected) return;
      yield deduction(
        { type: 'domino-total-region-fill', total, known: inspected.known, need: inspected.need,
          capSum: inspected.capSum, regions: inspected.regions, witnesses: inspected.witnesses },
        inspected.conclusions);
    }

    // [D-D7] domino-clue-cap-mine：线索 C 还需 need 雷于 U；若去掉目标 t 后 U 的多米诺
    // 可行容量上界仍小于 need，则 t 必雷。容量由 dominoClueCapMax 独立重算（宽松上界）。
    function* dominoClueCapMineSteps(st) {
      if (!ctx.domino || specialClues) return;
      for (const clue of plainClues) {
        const info = clueInfo(st, clue, adj);
        const U = sortedCells(info.U);
        const need = clue.value - info.m;
        if (!U.length || need <= 0 || U.length > 8) continue;
        for (const t of U) {
          const cap = dominoClueCapMax(N, st, U, t);
          if (need <= cap) continue;
          const witness = dominoClueCapWitness(N, st, U, t);
          yield deduction(
            { type: 'domino-clue-cap-mine', clue: { ...clue }, target: t, U, need, cap, witness },
            [{ cell: t, val: MINE }]);
        }
      }
    }

    // [D-PC] domino-partner-cap-mine：把一条线索的未知邻 U 拆成若干两两不交的容量对
    // （每对由 inspectPartnerCapPair 证明至多一雷）与自由格；若去掉目标后的容量仍小于
    // need，则目标必雷。U 是单条八邻域线索的未知邻，至多 8 格，匹配枚举规模有数学上界。
    function* dominoPartnerCapMineSteps(st) {
      if (!ctx.domino || specialClues) return;
      const out = [];
      for (const clue of plainClues) {
        const info = clueInfo(st, clue, adj);
        const U = sortedCells(info.U);
        const need = clue.value - info.m;
        if (!(need >= 1) || U.length < 2 || U.length > 8) continue;
        const edgeAt = new Map();
        for (let i = 0; i < U.length; i++) {
          for (let j = i + 1; j < U.length; j++) {
            const a = U[i], b = U[j];
            if (!E.orthNeighbors(N, a).includes(b)) continue;
            const w = inspectPartnerCapPair(N, st, plainClues, adj, a, b);
            if (w) edgeAt.set(a * n + b, { a, b, w });
          }
        }
        if (!edgeAt.size) continue;
        const seen = new Set();
        const matched = new Set();
        const chosen = [];
        const evaluate = () => {
          const pairCells = chosen.map(e => [e.a, e.b]);
          const usedCells = new Set(pairCells.flat());
          const free = U.filter(x => !usedCells.has(x));
          const k = chosen.length;
          for (const t of U) {
            const capExcept = k + free.length - (free.includes(t) ? 1 : 0);
            if (!(need > capExcept)) continue;
            const key = pairCells.map(p => p[0] + '-' + p[1]).sort().join('|') + '#' + t;
            if (seen.has(key)) continue;
            seen.add(key);
            out.push({
              pairCount: k, target: t,
              step: deduction(
                {
                  type: 'domino-partner-cap-mine', clue: { ...clue }, target: t, U, need, capExcept,
                  pairs: chosen.map(e => ({ cells: [e.a, e.b], cap: 1, witness: e.w })),
                },
                [{ cell: t, val: MINE }]),
            });
          }
        };
        const rec = i => {
          if (i >= U.length) { evaluate(); return; }
          const a = U[i];
          if (matched.has(a)) { rec(i + 1); return; }
          rec(i + 1); // a 不配对，作为自由格
          for (let j = i + 1; j < U.length; j++) {
            const b = U[j];
            if (matched.has(b)) continue;
            const e = edgeAt.get(a * n + b);
            if (!e) continue;
            matched.add(a); matched.add(b); chosen.push(e);
            rec(i + 1);
            chosen.pop(); matched.delete(a); matched.delete(b);
          }
        };
        rec(0);
      }
      // 配对越多容量越紧，优先输出更强的分区；同强度按目标格稳定排序。
      out.sort((x, y) => y.pairCount - x.pairCount || x.target - y.target);
      for (const item of out) yield item.step;
    }

    // [D-E] domino-quota-overflow：共享格上界 -> 独有搭档对名额缺口 -> 唯一出口必雷。
    function* dominoQuotaOverflowSteps(st) {
      if (!ctx.domino || specialClues) return;
      for (const c1 of plainClues) {
        const info1 = clueInfo(st, c1, adj);
        const r1 = c1.value - info1.m;
        if (r1 < 0) continue;
        const set1 = new Set(info1.U);
        for (const c2 of plainClues) {
          if (c1.cell === c2.cell) continue;
          const info2 = clueInfo(st, c2, adj);
          const r2 = c2.value - info2.m;
          if (r2 < 0) continue;
          const set2 = new Set(info2.U);
          const S = sortedCells(info1.U.filter(x => set2.has(x)));
          const B = sortedCells(info2.U.filter(x => !set1.has(x)));
          if (!S.length || B.length !== 2) continue;
          const cap = Math.min(r1, S.length);
          const gap = r2 - cap;
          if (!(gap >= 1 && gap <= B.length)) continue;
          for (const [x, p] of [[B[0], B[1]], [B[1], B[0]]]) {
            const nb = E.orthNeighbors(N, x);
            const unkNb = nb.filter(u => st[u] === UNK);
            if (unkNb.length !== 1 || unkNb[0] !== p) continue;
            if (!nb.every(u => u === p || st[u] === SAFE)) continue;
            const rule = {
              type: 'domino-quota-overflow',
              capClue: { ...c1 }, clue: { ...c2 }, S, B, anchor: x, exit: p,
              capNeed: r1, cap, need: r2, gap,
            };
            if (!inspectDominoQuotaOverflow(ctx, st, rule)) continue;
            yield deduction(rule, [{ cell: p, val: MINE }]);
          }
        }
      }
    }

    // [D-N] 局部多米诺计数网络：搭档组 exact1、线索精确名额与 D 块上界在一个小规模
    // 连通分量内联合传播。检查器纯重算、不采信自报字段；这里只取目标所在网络的恒定格。
    const netCache = new Map();
    // 注意：完整“局部网络名额传播”步 domino-local-network-fill（无 focus）已按产品要求
    // 从生产搜索中移除——它会输出多组名额连续扣减的算术长卡。底层检查器 inspectDominoLocalNetwork
    // 仅保留给原子的“单锚点聚焦步”dominoAnchorClosureStep 与公共校验器重放。

    // 网络见证字段（供聚焦锚点步与校验器共用，校验器按同一组字段重算）。
    function networkFields(insp, focus, closure) {
      return {
        type: 'domino-local-network-fill',
        ...(Number.isInteger(focus) ? { focus } : {}),
        ...(closure ? { closure } : {}),
        target: insp.target, seed: insp.seed, region: insp.region,
        groups: insp.groups, clues: insp.clues, caps: insp.caps, constraints: insp.constraints,
        forcedMine: insp.forcedMine, forcedSafe: insp.forcedSafe, solutions: insp.solutions,
      };
    }

    // 目标导向第一步：当目标 T 为安全、且网络配额能单独定格一颗锚点雷 M，使 M 的可行
    // 搭档全部邻接 T 时，只输出“M 必雷”这一原子结论；收口交给 dominoGoalReverseStep。
    function dominoAnchorClosureStep(st) {
      if (!ctx.domino || specialClues || !target || target.value !== SAFE) return null;
      const t = target.cell;
      if (st[t] !== UNK) return null;
      const key = 'anchor:' + st.join('');
      let insp = netCache.get(key);
      if (insp === undefined) {
        insp = inspectDominoLocalNetwork(N, st, plainClues, adj, t);
        netCache.set(key, insp);
      }
      if (!insp) return null;
      const nt = E.orthNeighbors(N, t);
      for (const m of insp.forcedMine) {
        if (st[m] !== UNK) continue;
        const stM = st.slice();
        stM[m] = MINE;
        if (E.orthNeighbors(N, m).some(v => stM[v] === MINE)) continue;
        if (nt.includes(m) || nt.some(v => stM[v] === MINE)) continue;
        const vp = dominoViablePartners(N, stM, m);
        if (!vp.viable.length || !vp.viable.every(g => nt.includes(g))) continue;
        const closure = { target: t, mine: m, group: vp.viable, blocked: vp.blocked };
        return deduction(networkFields(insp, m, closure), [{ cell: m, val: MINE }]);
      }
      return null;
    }

    // 目标导向第二步：在当前盘面找一颗未配对已知雷 M，其可行搭档全部邻接 ctx.target。
    // 只服务指定目标，避免通用队列先绕到无关格。
    function dominoGoalReverseStep(st) {
      if (!ctx.domino || specialClues || !target || target.value !== SAFE) return null;
      const t = target.cell;
      if (st[t] !== UNK) return null;
      const nt = E.orthNeighbors(N, t);
      for (let m = 0; m < n; m++) {
        if (st[m] !== MINE) continue;
        if (E.orthNeighbors(N, m).some(v => st[v] === MINE)) continue;
        if (nt.includes(m) || nt.some(v => st[v] === MINE)) continue;
        const vp = dominoViablePartners(N, st, m);
        if (!vp.viable.length || !vp.viable.every(g => nt.includes(g))) continue;
        return deduction(
          { type: 'domino-reverse-shared-partner-safe', target: t, mine: m,
            group: vp.viable, candidates: vp.raw, blocked: vp.blocked,
            neighbors: sortedCells(nt) },
          [{ cell: t, val: SAFE }]);
      }
      return null;
    }

    // 目标导向：路径护盾。仅用当前普通线索（#1 最小证据也能成立），输出目标安全的一步。
    function dominoPathShieldStep(st) {
      if (!ctx.domino || specialClues || !target || target.value !== SAFE) return null;
      const insp = inspectPathShield(N, st, plainClues, adj, target);
      if (!insp) return null;
      return deduction({ type: 'domino-path-shield-safe', ...insp },
        [{ cell: target.cell, val: SAFE }]);
    }

    // 目标导向：三连恰二封印。
    function dominoRunTwoSealStep(st) {
      if (!ctx.domino || specialClues || !target || target.value !== SAFE) return null;
      const insp = inspectRunTwoSeal(N, st, plainClues, adj, target);
      if (!insp) return null;
      return deduction({ ...insp }, [{ cell: target.cell, val: SAFE }]);
    }

    function* dominoCapacitySteps(st) {
      if (!ctx.domino && !ctx.snake) return;
      // 1) domino-no-partner-safe：[D]/[S] 中每颗雷至少有一个正交雷邻；
      //    T 的正交邻格全已知安全，则 T 不可能有搭档（[S] 下也就不能为雷）。
      for (let t = 0; t < n; t++) {
        if (st[t] !== UNK) continue;
        const nb = E.orthNeighbors(N, t);
        if (!nb.length || !nb.every(u => st[u] === SAFE)) continue;
        yield deduction(
          { type: 'domino-no-partner-safe', target: t, neighbors: sortedCells(nb) },
          [{ cell: t, val: SAFE }]);
      }
      // [S] 只共享这一条“雷必须有正交雷邻”的必要性质，其余均为 [D] 专属规则。
      if (!ctx.domino) return;
      // 1b) domino-shared-partner-safe：T 的全部未知搭档候选都被未配对已知雷覆盖。
      // 单颗 M 覆盖全部候选时保留 mine/group；多个 M 分别覆盖时使用 cover 见证。
      const unpairedMines = [];
      for (let m = 0; m < n; m++) {
        if (st[m] !== MINE) continue;
        if (!E.orthNeighbors(N, m).some(u => st[u] === MINE)) unpairedMines.push(m);
      }
      for (let t = 0; t < n; t++) {
        if (st[t] !== UNK) continue;
        const nbT = E.orthNeighbors(N, t);
        const partners = sortedCells(nbT.filter(u => st[u] === UNK));
        if (!partners.length) continue;
        if (!nbT.every(u => partners.includes(u) || st[u] === SAFE)) continue;

        let singleCover = null;
        for (const m of unpairedMines) {
          const group = sortedCells(E.orthNeighbors(N, m).filter(u => st[u] === UNK));
          if (group.length && partners.every(p => group.includes(p))) {
            singleCover = { m, group };
            break;
          }
        }
        if (singleCover) {
          yield deduction(
            { type: 'domino-shared-partner-safe', target: t, mine: singleCover.m,
              group: singleCover.group, partners, neighbors: sortedCells(nbT) },
            [{ cell: t, val: SAFE }]);
          continue;
        }

        const cover = partners.map(p => unpairedMines.find(m => E.orthNeighbors(N, m).includes(p)));
        if (cover.every(Number.isInteger)) {
          yield deduction(
            { type: 'domino-shared-partner-safe', target: t, partners, cover,
              anchors: sortedCells([...new Set(cover)]), neighbors: sortedCells(nbT) },
            [{ cell: t, val: SAFE }]);
        }
      }

      // 1c) domino-reverse-shared-partner-safe：已知雷 M 的全部“可行搭档” G 都邻接 T。
      // 已贴着另一颗已知雷的候选不可能再配 M，先从 G 中剔除（见 dominoViablePartners）。
      // T 若配 G 中一格，该格会同时邻接 M 与 T；T 若配 G 外一格，M 只能选 G 中一格，
      // 而该格同样同时邻接 M 与 T。两种情况都让某颗搭档出现两个雷邻，故 T 为空。
      for (const m of unpairedMines) {
        const { raw, blocked, viable } = dominoViablePartners(N, st, m);
        if (!viable.length) continue;
        for (let t = 0; t < n; t++) {
          if (st[t] !== UNK || t === m) continue;
          const nt = E.orthNeighbors(N, t);
          if (nt.includes(m) || nt.some(u => st[u] === MINE)) continue;
          if (!viable.every(g => nt.includes(g))) continue;
          yield deduction(
            { type: 'domino-reverse-shared-partner-safe', target: t, mine: m,
              group: viable, candidates: raw, blocked,
              neighbors: sortedCells(nt) },
            [{ cell: t, val: SAFE }]);
        }
      }
      if (!specialClues) {
        for (const clue of plainClues) {
          const geom = dominoCornerSupportGeometry(N, st, adj, clue);
          if (!geom) continue;
          yield deduction(
            { type: 'domino-corner-support-safe', target: geom.target, bridge: geom.bridge,
              support: geom.support, base: geom.base, clue: { ...clue } },
            [{ cell: geom.target, val: SAFE }]);
        }
      }
      // 2)-5) 都依赖普通八邻线索；变体线索的计数语义不同，不在此产出。
      if (specialClues) return;
      for (const clue of plainClues) {
        const info = clueInfo(st, clue, adj);
        const U = info.U;
        const Uset = new Set(U);
        const need = clue.value - info.m;

        // 2) domino-partner-set-cap：T 的全部未知正交邻格 P（1–3 个搭档候选）都在 C 的
        //    当前未知邻格 U 内，其余正交邻格已知安全（因此也没有已知雷邻）。T 若为雷，
        //    D 要求它与 P 中唯一一格配对，T 与该搭档都被 C 看到，至少新增 2 雷，超过 need<=1。
        //    旧类型 domino-pair-clue-cap（P 恰 1 格）仅保留给旧证书重放。
        for (const t of U) {
          const nb = E.orthNeighbors(N, t);
          const unknownNb = nb.filter(u => st[u] === UNK);
          if (unknownNb.length < 1 || unknownNb.length > 3) continue;
          if (!nb.every(u => unknownNb.includes(u) || st[u] === SAFE)) continue;
          if (!unknownNb.every(p => Uset.has(p))) continue;
          if (need > 1) continue;
          const partners = sortedCells(unknownNb);
          yield deduction(
            { type: 'domino-partner-set-cap', target: t, partners, clue: { ...clue },
              neighbors: sortedCells(nb), need },
            [{ cell: t, val: SAFE }]);
        }

        // 3) domino-unique-exit-mine：X 只剩 P 一个未知正交邻格，其余邻格全安全。
        //    P 若空则 X 也不能雷，U 中最多剩 |U|-2 格满足 k；k 超过该容量则 P 必雷。
        for (const x of U) {
          const nb = E.orthNeighbors(N, x);
          const unknownNb = nb.filter(u => st[u] === UNK);
          if (unknownNb.length !== 1) continue;
          const p = unknownNb[0];
          if (!nb.every(u => u === p || st[u] === SAFE)) continue;
          if (!Uset.has(p)) continue;
          if (!(need > U.length - 2)) continue;
          yield deduction(
            { type: 'domino-unique-exit-mine', target: p, x, partner: p, clue: { ...clue },
              U: sortedCells(U), need },
            [{ cell: p, val: MINE }]);
        }

        // 5) domino-residual-run-fill：D 三格块 B 对其未知交集 K 至多贡献 cap 颗雷，
        //    块外 O 每格至多一颗；当 k 恰等于 O.length+cap，O 必须全部占满。
        for (const block of dominoBlocks) {
          const K = block.filter(c => st[c] === UNK);
          if (!K.length || !K.every(c => Uset.has(c))) continue;
          const r = block.filter(c => st[c] === MINE).length;
          const cap = Math.max(0, 2 - r);
          if (cap > K.length) continue;
          const Kset = new Set(K);
          const O = U.filter(c => !Kset.has(c));
          if (!O.length) continue;
          if (need !== O.length + cap) continue;
          yield deduction(
            { type: 'domino-residual-run-fill', clue: { ...clue }, block: sortedCells(block),
              U: sortedCells(U), K: sortedCells(K), cap, O: sortedCells(O), need },
            O.map(cell => ({ cell, val: MINE })));
        }

        // 6) domino-run-spill-safe 已推广为独立生成器（见 dominoRunSpillSteps），
        //    支持直三连与 L，并携带 clue/difference/known-count 三种可重算饱和来源。
      }

      // 4) domino-partner-subset-safe：已知雷 M 看到 C；C 扣除已知雷后的未知邻格 S
      //    全是 M 的未知正交邻格且 need>=1，故 M 的搭档必在 S，其余未知正交邻格全空。
      for (let mCell = 0; mCell < n; mCell++) {
        if (st[mCell] !== MINE) continue;
        const mUnknown = E.orthNeighbors(N, mCell).filter(u => st[u] === UNK);
        if (!mUnknown.length) continue;
        const mUnkSet = new Set(mUnknown);
        for (const clue of plainClues) {
          if (!adj[clue.cell].includes(mCell)) continue;
          const info = clueInfo(st, clue, adj);
          const S = info.U;
          const need = clue.value - info.m;
          if (!S.length || need < 1) continue;
          if (!S.every(c => mUnkSet.has(c))) continue;
          const Sset = new Set(S);
          const cells = mUnknown.filter(c => !Sset.has(c));
          if (!cells.length) continue;
          yield deduction(
            { type: 'domino-partner-subset-safe', mine: mCell, clue: { ...clue },
              S: sortedCells(S), need, cells: sortedCells(cells) },
            cells.map(cell => ({ cell, val: SAFE })));
        }
      }

      // 6) domino-elbow-anchor：高线索 C_A 扣已知雷后，未知邻格恰为 L 三格 {X,T,Y}
      //    （T 为拐角）且需要 2 雷。Y 除 T 外只有一个未知正交出口 P，另两正交邻安全；
      //    低线索 C_B 剩余名额 <=1 且同时看到 Y、P，Y 若雷不能与 P 配对，只能与 T 成对。
      //    L 组要 2 雷，X 单独至多承担 1，故 T 必雷。旋转/镜像由几何枚举覆盖。
      for (const ca of plainClues) {
        const infoA = clueInfo(st, ca, adj);
        const UA = infoA.U;
        const needA = ca.value - infoA.m;
        if (needA !== 2 || UA.length !== 3) continue;
        for (const block of dominoBlocks) {
          if (!sameCells(sortedCells(block), sortedCells(UA))) continue;
          const center = dominoBlockCenter(block);
          if (center == null) continue;
          const arms = block.filter(c => c !== center);
          const [r1, c1] = [Math.floor(arms[0] / N), arms[0] % N];
          const [r2, c2] = [Math.floor(arms[1] / N), arms[1] % N];
          // 只要 L（两臂垂直、互为对角），直三连不在本范式范围。
          if (!(Math.abs(r1 - r2) === 1 && Math.abs(c1 - c2) === 1)) continue;
          for (const y of arms) {
            const x = arms.find(c => c !== y);
            const yNb = E.orthNeighbors(N, y);
            const yUnknown = yNb.filter(u => st[u] === UNK);
            if (yUnknown.length !== 2 || !yUnknown.includes(center)) continue;
            const p = yUnknown.find(u => u !== center);
            if (!yNb.every(u => u === center || u === p || st[u] === SAFE)) continue;
            for (const cb of plainClues) {
              if (cb.cell === ca.cell) continue;
              if (!adj[cb.cell].includes(y) || !adj[cb.cell].includes(p)) continue;
              const infoB = clueInfo(st, cb, adj);
              const needB = cb.value - infoB.m;
              if (needB < 0 || needB > 1) continue;
              yield deduction(
                { type: 'domino-elbow-anchor', anchor: center, x, y, p,
                  high: { ...ca }, low: { ...cb }, U: sortedCells(UA), need: needA,
                  lowNeed: needB, yNeighbors: sortedCells(yNb) },
                [{ cell: center, val: MINE }]);
            }
          }
        }
      }

      // 7) domino-l-corner-safe：2×2 角块 A-X/T-Z。配对线索 C1 的未知八邻恰为 {X,Z}、
      //    还需 1 雷（X、Z 恰一雷）；X 在块内的两个正交邻是 A、Z，块外两正交邻全安全。
      //    容量线索 C2 剩余名额 <=1 且同时看到 A、X，A、X 不能同雷。X 若雷，C1 迫使 Z 空，
      //    其搭档只能是 A，于是 A、X 同雷超额，故 X 必空。后续 clue-unit/partner-mine 接 Z、T。
      for (const quad of E.quadBlocks(N)) {
        for (const x of quad) {
          if (st[x] !== UNK) continue;
          const xNb = E.orthNeighbors(N, x);
          const inBlock = quad.filter(c => xNb.includes(c));
          if (inBlock.length !== 2) continue;
          const t = quad.find(c => c !== x && !inBlock.includes(c));
          if (t == null || st[t] !== UNK) continue;
          if (!inBlock.every(c => st[c] === UNK)) continue;
          if (!xNb.every(u => inBlock.includes(u) || st[u] === SAFE)) continue;
          for (const z of inBlock) {
            const a = inBlock.find(c => c !== z);
            for (const c1 of plainClues) {
              const info1 = clueInfo(st, c1, adj);
              const need1 = c1.value - info1.m;
              if (need1 !== 1 || !sameCells(sortedCells(info1.U), sortedCells([x, z]))) continue;
              for (const c2 of plainClues) {
                if (c2.cell === c1.cell) continue;
                if (!adj[c2.cell].includes(a) || !adj[c2.cell].includes(x)) continue;
                const info2 = clueInfo(st, c2, adj);
                const need2 = c2.value - info2.m;
                if (need2 < 0 || need2 > 1) continue;
                yield deduction(
                  { type: 'domino-l-corner-safe', x, a, z, t,
                    pairClue: { ...c1 }, capClue: { ...c2 },
                    U1: sortedCells(info1.U), need1, need2, xNeighbors: sortedCells(xNb) },
                  [{ cell: x, val: SAFE }]);
              }
            }
          }
        }
      }

      // 8) domino-channel-mine：已知雷 M 的未知正交邻与高线索 H 未知邻的交集 K 至多贡献
      //    1 雷（M 只有一个搭档），故 H 邻域中 K 外的通道组 O 至少需 needH-1 雷。
      //    桥格 D 的未知正交邻恰为目标 T 与出口 E；低线索 L 剩余名额 <=1 且同时看到 D、E，
      //    封死 D-E 配对，于是 D 若雷必配 T。当 O 去掉 T、D 后的容量仍小于下界，T 必雷。
      for (let mCell = 0; mCell < n; mCell++) {
        if (st[mCell] !== MINE) continue;
        const mOrth = E.orthNeighbors(N, mCell);
        const mUnknown = new Set(mOrth.filter(u => st[u] === UNK));
        if (!mUnknown.size) continue;
        for (const h of plainClues) {
          const infoH = clueInfo(st, h, adj);
          const UH = infoH.U;
          const needH = h.value - infoH.m;
          if (needH < 2) continue;
          const K = UH.filter(c => mUnknown.has(c));
          if (!K.length) continue;
          const Kset = new Set(K);
          const O = UH.filter(c => !Kset.has(c));
          const lower = needH - 1;
          if (lower < 1) continue;
          for (const d of O) {
            if (st[d] !== UNK) continue;
            const dNb = E.orthNeighbors(N, d);
            const dUnknown = dNb.filter(u => st[u] === UNK);
            if (dUnknown.length !== 2) continue;
            if (!dNb.every(u => dUnknown.includes(u) || st[u] === SAFE)) continue;
            for (const t of dUnknown) {
              const e = dUnknown.find(u => u !== t);
              if (!O.includes(t) || t === e) continue;
              const R = O.filter(c => c !== t && c !== d);
              if (!(lower > R.length)) continue;
              for (const l of plainClues) {
                if (l.cell === h.cell) continue;
                if (!adj[l.cell].includes(d) || !adj[l.cell].includes(e)) continue;
                const infoL = clueInfo(st, l, adj);
                const needL = l.value - infoL.m;
                if (needL < 0 || needL > 1) continue;
                yield deduction(
                  { type: 'domino-channel-mine', mine: mCell, high: { ...h }, low: { ...l },
                    target: t, bridge: d, alt: e, K: sortedCells(K), O: sortedCells(O),
                    R: sortedCells(R), needH, needL, lower, dNeighbors: sortedCells(dNb) },
                  [{ cell: t, val: MINE }]);
              }
            }
          }
        }
      }

      // 9) domino-run-spill-safe：饱和三格块（直/L）单臂出口封锁目标（含线索差值来源）。
      yield* dominoRunSpillSteps(st);
      // 10) domino-chain-saturation：全未知格为简单链且配额 k=3m-1 的唯一排布。
      yield* dominoChainSteps(st);
      // 11) domino-partner-quota-fill：不交搭档组扣账后 R 占满/排空。
      yield* dominoPartnerQuotaSteps(st);
      // 12) domino-block-cap-fill：多不交 D 块容量缺口 + R 余量逼目标雷。
      yield* dominoBlockCapFillSteps(st);
      // 13) domino-anchor-partner-fill：锚雷搭档名额被唯一线索占用，余邻排空。
      yield* dominoAnchorPartnerFillSteps(st);
      // 14) domino-diff-l-spill-safe：非包含线索作差饱和 L 块后单臂外溢。
      yield* dominoDiffLSpillSteps(st);
      // 15) domino-partner-cover-cap：多线索分别封住每个搭档候选。
      yield* dominoPartnerCoverCapSteps(st);
      // 16) domino-ladder-edge-safe：封闭 3×2 梯短边恰一雷，逼对边全空。
      yield* dominoLadderEdgeSafeSteps(st);
      // 17) domino-total-region-fill：总雷配额等于各封闭区配对容量之和时占满定格。
      yield* dominoTotalRegionFillSteps(st);
      // 19) domino-quota-overflow：共享上界形成名额缺口，闭合搭档对的唯一出口必雷。
      yield* dominoQuotaOverflowSteps(st);
      // 18) domino-clue-cap-mine 不放在此高优先聚合：它是枚举型容量，优先级让给
      //     clue-unit 等更简单的直接算子；作为独立 nextRule 排在 clueUnits 之后。
    }

    function dominoCapacity(st, conflictsOnly) {
      if ((!ctx.domino && !ctx.snake) || conflictsOnly) return null;
      const candidates = Array.from(dominoCapacitySteps(st));
      if (!candidates.length) return null;
      if (target) {
        const hit = candidates.find(step => step.conclusions.some(c => c.cell === target.cell && c.val === target.value));
        if (hit) return hit;
      }
      return candidates[0];
    }

    // D7 的独立优先级入口：仅在更简单的 clue-unit 等规则之后才采用枚举型容量。
    function dominoClueCap(st, conflictsOnly) {
      if (!ctx.domino || conflictsOnly) return null;
      const candidates = Array.from(dominoClueCapMineSteps(st));
      if (!candidates.length) return null;
      if (target) {
        const hit = candidates.find(step => step.conclusions.some(c => c.cell === target.cell && c.val === target.value));
        if (hit) return hit;
      }
      return candidates[0];
    }

    // [D-PC] 配对容量分区入口：优先输出直接定格目标的一步，否则取最强分区。
    function dominoPartnerCap(st, conflictsOnly) {
      if (!ctx.domino || conflictsOnly) return null;
      const candidates = Array.from(dominoPartnerCapMineSteps(st));
      if (!candidates.length) return null;
      if (target) {
        const hit = candidates.find(step => step.conclusions.some(c => c.cell === target.cell && c.val === target.value));
        if (hit) return hit;
      }
      return candidates[0];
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
      (st, conflictsOnly) => !conflictsOnly && dominoGoalReverseStep(st),
      dominoClosure,
      dominoCapacity,
      (st, conflictsOnly) => !conflictsOnly && quadUnits(st).next().value,
      (st, conflictsOnly) => !conflictsOnly && clueUnits(st).next().value,
      dominoPartnerCap,
      dominoClueCap,
      quadQuota, totalCount, pathConflict, clueOverlap, connCut, corridor,
      (st, conflictsOnly) => !conflictsOnly && dominoPathShieldStep(st),
      (st, conflictsOnly) => !conflictsOnly && dominoRunTwoSealStep(st),
      (st, conflictsOnly) => !conflictsOnly && dominoAnchorClosureStep(st),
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
    return { next, alternates, blocks, plainClues, liarOrder, liarPairs, inClue, findPathRule, findPathQuota, wallClues,
      capacityCandidates: st => Array.from(dominoCapacitySteps(st)),
      clueCapCandidates: st => Array.from(dominoClueCapMineSteps(st)),
      partnerCapCandidates: st => Array.from(dominoPartnerCapMineSteps(st)) };
  }

  function verifyDerive(ctx, step, st, bounds) {
    const { N, n, clues, conn, adj } = ctx;
    const rule = step.rule, concl = step.conclusions;
    if (!Array.isArray(concl) || !concl.length) return '步骤没有结论';
    if (rule.type === 'n-clue-fill' || rule.type === 'n-pair-cancel' || rule.type === 'n-total-quota' || rule.type === 'n-network-cancel') {
      if (!ctx.cancellation) return '[N] 相消算子只能用于相消染色变体';
      return Cancellation.verifyStep(ctx, step, st);
    }
    if (rule.type === 'x-clue-fill' || rule.type === 'x-network') {
      if (!ctx.cross) return '[X] 十字线算子只能用于十字线变体';
      return Cross.verifyStep(ctx, step, st);
    }
    // N/X 线索读数是带符号差或十字线和，不是普通邻格雷数。总雷数规则与
    // 已证 count 界不读取物理线索；其余旧 derive 规则在 N/X 下必须停用。
    if ((ctx.cancellation || ctx.cross) && !['total-unit', 'count-fill'].includes(rule.type))
      return (ctx.cancellation ? '[N]' : '[X]') + ' 模式不能使用普通线索规则';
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
    if (rule.type === 'domino-partner-mine' || rule.type === 'domino-partner-safe' || rule.type === 'domino-run-cap') {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
      if (rule.type === 'domino-partner-mine' || rule.type === 'domino-partner-safe') {
        const m = rule.mine;
        if (!intCell(m) || st[m] !== MINE) return '[D] 依据雷格不是已知雷';
        const nb = E.orthNeighbors(N, m);
        if (Array.isArray(rule.neighbors) && !sameCells(rule.neighbors.slice().sort((a, b) => a - b), nb.slice().sort((a, b) => a - b)))
          return '[D] 正交邻格清单与盘面重算不符';
        const knownMines = nb.filter(u => st[u] === MINE);
        const unknown = nb.filter(u => st[u] === UNK).sort((a, b) => a - b);
        if (rule.type === 'domino-partner-mine') {
          const p = rule.partner;
          if (!intCell(p) || p === m || !nb.includes(p)) return '[D] 搭档格不是该雷的正交邻格';
          if (st[p] !== UNK) return '[D] 结论格在该步骤前不是未知格';
          if (knownMines.length !== 0 || unknown.length !== 1 || unknown[0] !== p)
            return '[D] 该雷没有“其余邻格全安全、仅剩一个未知”的唯一搭档局面';
          if (concl.length !== 1 || concl[0].cell !== p || concl[0].val !== MINE)
            return '[D] 结论应为唯一未知正交邻格必为雷';
          return null;
        }
        const p = rule.partner;
        if (!intCell(p) || p === m || !nb.includes(p) || st[p] !== MINE) return '[D] 搭档格不是已知雷正交邻格';
        if (knownMines.length !== 1 || knownMines[0] !== p) return '[D] 该雷的已知雷正交邻格不唯一，不能按已有搭档排空';
        if (!unknown.length) return '[D] 该雷已无未知正交邻格，没有可排空的结论';
        if (!Array.isArray(rule.cells) || !sameCells(rule.cells, unknown)) return '[D] 排空格清单与当前未知正交邻格不符';
        if (concl.length !== unknown.length) return '[D] 结论数量与未知正交邻格数不符';
        const seen = new Set();
        for (const x of concl) {
          if (!intCell(x.cell) || x.val !== SAFE || st[x.cell] !== UNK || !unknown.includes(x.cell) || seen.has(x.cell))
            return '[D] 结论必须是全部未知正交邻格且均为空';
          seen.add(x.cell);
        }
        if (seen.size !== unknown.length) return '[D] 遗漏了未知正交邻格';
        return null;
      }
      // domino-run-cap：块必须是 E.dominoRunBlocks 中的中心+两正交邻三格块。
      const block = rule.block;
      if (!Array.isArray(block) || block.length !== 3 || new Set(block).size !== 3 || !block.every(intCell))
        return '[D] 三格块字段无效';
      const sortedBlock = block.slice().sort((a, b) => a - b);
      if (!E.dominoRunBlocks(N).some(b => sameCells(b, sortedBlock)))
        return '[D] 该三格不是 D 块（中心加两个正交邻居，斜向三连不算）';
      const [a, b, c] = sortedBlock;
      const orth = x => E.orthNeighbors(N, x);
      const center = orth(a).includes(b) && orth(a).includes(c) ? a
        : orth(b).includes(a) && orth(b).includes(c) ? b
        : orth(c).includes(a) && orth(c).includes(b) ? c : null;
      if (center == null) return '[D] 三格块找不到公共中心';
      if (rule.center != null && rule.center !== center) return '[D] 三格块中心与几何重算不符';
      const knownMines = sortedBlock.filter(x => st[x] === MINE);
      const unknown = sortedBlock.filter(x => st[x] === UNK);
      if (knownMines.length !== 2 || unknown.length !== 1) return '[D] 块中不是恰好两颗已知雷加一个未知格';
      const rest = unknown[0];
      if (concl.length !== 1 || concl[0].cell !== rest || concl[0].val !== SAFE)
        return '[D] 结论应为块中剩余未知格必为空';
      return null;
    }
    if (['domino-no-partner-safe', 'domino-pair-clue-cap', 'domino-partner-set-cap',
      'domino-unique-exit-mine', 'domino-partner-subset-safe', 'domino-residual-run-fill',
      'domino-shared-partner-safe', 'domino-reverse-shared-partner-safe', 'domino-path-shield-safe',
      'domino-run-two-seal-safe', 'domino-corner-support-safe'].includes(rule.type)) {
      const noPartner = rule.type === 'domino-no-partner-safe';
      if (noPartner ? !(ctx.domino || ctx.snake) : !ctx.domino)
        return '[D] 未启用多米诺规则';
      const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
      const srt = cells => cells.slice().sort((a, b) => a - b);
      const clueOf = ref => clues.find(c => c.cell === ref?.cell && c.value === ref?.value);
      const plainMode = !ctx.multi && !ctx.liar && !ctx.wall;
      const checkAllUnk = items => items.every(x => intCell(x.cell) && st[x.cell] === UNK);

      // 1) domino-no-partner-safe：所有正交邻格已知安全 => T 无搭档。
      if (rule.type === 'domino-no-partner-safe') {
        const t = rule.target;
        if (!intCell(t) || st[t] !== UNK) return '[D] 目标格不是步骤前的未知格';
        const nb = E.orthNeighbors(N, t);
        if (!nb.length || !nb.every(u => st[u] === SAFE)) return '[D] 目标格仍存在未知或为雷的正交邻格';
        if (Array.isArray(rule.neighbors) && !sameCells(srt(rule.neighbors), srt(nb)))
          return '[D] 正交邻格清单与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为目标格必为空';
        return null;
      }

      // 1b) domino-shared-partner-safe：T 的候选搭档被一个或多个未配对已知雷覆盖。
      if (rule.type === 'domino-shared-partner-safe') {
        const t = rule.target;
        if (!intCell(t)) return '[D] 目标格无效';
        if (st[t] !== UNK) return '[D] 目标格不是步骤前的未知格';
        const nbT = E.orthNeighbors(N, t);
        const P = srt(nbT.filter(u => st[u] === UNK));
        if (!P.length || !nbT.every(u => P.includes(u) || st[u] === SAFE))
          return '[D] 目标格必须没有已知雷邻，且至少有一个未知搭档候选';
        if (!sameCells(P, srt(rule.partners || [])))
          return '[D] partners 字段与盘面重算不符';

        const isUnpairedMine = m => intCell(m) && st[m] === MINE &&
          !E.orthNeighbors(N, m).some(u => st[u] === MINE);
        if (Array.isArray(rule.cover)) {
          const cover = rule.cover;
          if (cover.length !== P.length || !cover.every(Number.isInteger))
            return '[D] cover 必须与 partners 一一对应';
          for (let i = 0; i < P.length; i++) {
            const m = cover[i];
            if (!isUnpairedMine(m) || !E.orthNeighbors(N, m).includes(P[i]))
              return '[D] 每个候选都必须邻接一颗尚未配对的已知雷';
          }
          const anchors = srt([...new Set(cover)]);
          if (Array.isArray(rule.anchors) && !sameCells(anchors, srt(rule.anchors)))
            return '[D] anchors 字段与 cover 重算不符';
        } else {
          const m = rule.mine;
          if (!isUnpairedMine(m)) return '[D] 依据雷必须是尚无已知雷邻的已知雷';
          const G = srt(E.orthNeighbors(N, m).filter(u => st[u] === UNK));
          if (!G.length || !P.every(p => G.includes(p)))
            return '[D] 目标的全部未知搭档候选必须包含在依据雷的候选组内';
          if (!sameCells(G, srt(rule.group || [])))
            return '[D] group 字段与盘面重算不符';
        }
        if (Array.isArray(rule.neighbors) && !sameCells(srt(rule.neighbors), srt(nbT)))
          return '[D] 正交邻格清单与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为目标格必为空';
        return null;
      }

      // 1c) domino-reverse-shared-partner-safe：已知雷可行候选组全部落在目标邻域。
      if (rule.type === 'domino-reverse-shared-partner-safe') {
        const t = rule.target, m = rule.mine;
        if (!intCell(t) || !intCell(m) || st[t] !== UNK || st[m] !== MINE)
          return '[D] 反向共享搭档的目标/依据雷状态无效';
        const vp = dominoViablePartners(N, st, m);
        const G = srt(rule.group || []);
        const newForm = sameCells(G, vp.viable);
        // 旧证书把全部未知邻格当作候选（当时没有被其他已知雷占住的候选）。
        const legacyForm = sameCells(G, vp.raw) && vp.blocked.length === 0;
        if (!newForm && !legacyForm)
          return '[D] 依据雷可行候选组与盘面重算不符';
        if (Array.isArray(rule.blocked) && !sameCells(srt(rule.blocked), vp.blocked))
          return '[D] 被占候选清单与重算不符';
        if (Array.isArray(rule.candidates) && !sameCells(srt(rule.candidates), vp.raw))
          return '[D] 依据雷全部未知邻格清单与重算不符';
        if (E.orthNeighbors(N, m).some(u => st[u] === MINE))
          return '[D] 依据雷必须尚未配对';
        const nbT = E.orthNeighbors(N, t);
        if (nbT.includes(m) || nbT.some(u => st[u] === MINE))
          return '[D] 目标不能紧邻已知雷';
        // 新形式只需“可行搭档”全邻接目标；旧形式要求全部未知候选邻接目标。
        const effective = newForm ? vp.viable : vp.raw;
        if (!effective.length || !effective.every(g => nbT.includes(g)))
          return '[D] 依据雷的全部可行候选都必须邻接目标';
        if (Array.isArray(rule.neighbors) && !sameCells(srt(rule.neighbors), srt(nbT)))
          return '[D] 目标邻格清单与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为目标格必为空';
        return null;
      }

      // 1c-bis) domino-path-shield-safe：重算路径护盾的枚举与角色见证。
      if (rule.type === 'domino-path-shield-safe') {
        if (!ctx.domino) return '[D] 未启用多米诺规则';
        if (!(!ctx.multi && !ctx.liar && !ctx.wall)) return '[D] 路径护盾仅适用于普通线索';
        if (!intCell(rule.target) || st[rule.target] !== UNK) return '[D] 路径护盾目标状态无效';
        const insp = inspectPathShield(N, st, clues, adj, { cell: rule.target });
        if (!insp) return '[D] 路径护盾结构或枚举不成立';
        const canon = x => JSON.stringify(x);
        if (rule.clue?.cell !== insp.clue.cell || rule.clue?.value !== insp.clue.value)
          return '[D] 路径护盾线索与重算不符';
        for (const k of ['target', 'need', 'A', 'B', 'solutions']) {
          if (rule[k] !== insp[k]) return `[D] 路径护盾字段 ${k} 与重算不符`;
        }
        if (!sameCells(srt(rule.U || []), srt(insp.U))) return '[D] 路径护盾 U 集合不符';
        if (!sameCells(srt(rule.viableA || []), srt(insp.viableA))) return '[D] 路径护盾可行搭档不符';
        if (!sameCells(srt(rule.blockedA || []), srt(insp.blockedA))) return '[D] 路径护盾被占候选不符';
        if (!sameCells(srt(rule.safeU || []), srt(insp.safeU))) return '[D] 路径护盾 A 安全分支不符';
        if (!sameCells(srt(rule.contactSafe || []), srt(insp.contactSafe))) return '[D] 路径护盾接触空格不符';
        if (!sameCells(srt(rule.shieldPair || []), srt(insp.shieldPair))) return '[D] 路径护盾封闭配对不符';
        if (canon(rule.flagMate || null) !== canon(insp.flagMate || null)) return '[D] 路径护盾旗配对不符';
        if (concl.length !== 1 || concl[0].cell !== rule.target || concl[0].val !== SAFE)
          return '[D] 结论应为目标格必为空';
        return null;
      }

      // 1c-ter) domino-run-two-seal-safe：重算三连恰二封印。
      if (rule.type === 'domino-run-two-seal-safe') {
        if (!ctx.domino) return '[D] 未启用多米诺规则';
        if (!(!ctx.multi && !ctx.liar && !ctx.wall)) return '[D] 三连封印仅适用于普通线索';
        if (!intCell(rule.target) || st[rule.target] !== UNK) return '[D] 三连封印目标状态无效';
        const insp = inspectRunTwoSeal(N, st, clues, adj, { cell: rule.target });
        if (!insp) return '[D] 三连封印结构或枚举不成立';
        if (rule.clueBig?.cell !== insp.clueBig.cell || rule.clueSmall?.cell !== insp.clueSmall.cell)
          return '[D] 三连封印线索对与重算不符';
        for (const k of ['target', 'middle', 'needRun', 'solutions']) {
          if (rule[k] !== insp[k]) return `[D] 三连封印字段 ${k} 与重算不符`;
        }
        for (const k of ['R', 'run', 'ends', 'corners', 'S']) {
          if (!sameCells(srt(rule[k] || []), srt(insp[k] || []))) return `[D] 三连封印 ${k} 与重算不符`;
        }
        if (concl.length !== 1 || concl[0].cell !== rule.target || concl[0].val !== SAFE)
          return '[D] 结论应为目标格必为空';
        return null;
      }

      // 1d) domino-corner-support-safe：重算角格封锁几何。
      if (rule.type === 'domino-corner-support-safe') {
        const clue = clueOf(rule.clue);
        if (!clue) return '[D] 角格封锁依据线索不在证据中';
        const geom = dominoCornerSupportGeometry(N, st, adj, clue);
        if (!geom) return '[D] 角格封锁几何或线索名额不成立';
        if (rule.target !== geom.target || rule.bridge !== geom.bridge ||
            !sameCells(srt(rule.support || []), geom.support) ||
            !sameCells(srt(rule.base || []), geom.base))
          return '[D] 角格封锁字段与盘面重算不符';
        if (concl.length !== 1 || concl[0].cell !== geom.target || concl[0].val !== SAFE)
          return '[D] 结论应为角格目标必为空';
        return null;
      }

      // 2) domino-pair-clue-cap：T 的唯一未知正交邻格 P 与 T 同被 C 看到，need<=1。
      if (rule.type === 'domino-pair-clue-cap') {
        if (!plainMode) return '[D] 配对容量算子仅适用于普通线索';
        const t = rule.target, p = rule.partner;
        if (!intCell(t) || !intCell(p) || t === p || st[t] !== UNK || st[p] !== UNK)
          return '[D] 目标格或搭档格不是步骤前的两个不同未知格';
        const nb = E.orthNeighbors(N, t);
        if (Array.isArray(rule.neighbors) && !sameCells(srt(rule.neighbors), srt(nb)))
          return '[D] 正交邻格清单与重算不符';
        const unknownNb = nb.filter(u => st[u] === UNK);
        if (unknownNb.length !== 1 || unknownNb[0] !== p)
          return '[D] T 必须恰有一个未知正交邻格 P';
        if (!nb.every(u => u === p || st[u] === SAFE))
          return '[D] T 的其余正交邻格必须全部已知安全';
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        if (!adj[c.cell].includes(t) || !adj[c.cell].includes(p))
          return '[D] 线索必须同时看到 T 与 P';
        const info = clueInfo(st, c, adj);
        const need = c.value - info.m;
        if (rule.need !== need) return '[D] 线索剩余需求 need 与重算不符';
        if (!(need <= 1)) return '[D] 线索剩余名额超过 1，成对两颗雷不一定超额';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE || st[t] !== UNK)
          return '[D] 结论应为 T 必为空';
        return null;
      }

      // 2b) domino-partner-set-cap：T 的全部未知正交邻格 P 恰为候选集，且都在 C 的 U 内，
      //     其余正交邻格全安全（无已知雷邻），need<=1。独立重算，不采信自报集合。
      if (rule.type === 'domino-partner-set-cap') {
        if (!plainMode) return '[D] 搭档集合容量算子仅适用于普通线索';
        const t = rule.target;
        if (!intCell(t) || st[t] !== UNK) return '[D] 目标格不是步骤前的未知格';
        const nb = E.orthNeighbors(N, t);
        if (Array.isArray(rule.neighbors) && !sameCells(srt(rule.neighbors), srt(nb)))
          return '[D] 正交邻格清单与重算不符';
        const unknownNb = nb.filter(u => st[u] === UNK);
        if (unknownNb.length < 1 || unknownNb.length > 3)
          return '[D] T 必须有 1–3 个未知正交邻格作为搭档候选';
        // 非候选正交邻格必须全部已知安全：这同时排除了已知雷正交邻。
        if (!nb.every(u => unknownNb.includes(u) || st[u] === SAFE))
          return '[D] T 的其余正交邻格必须全部已知安全（不能有已知雷邻）';
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        const info = clueInfo(st, c, adj);
        const U = info.U;
        if (!U.includes(t)) return '[D] T 必须是线索的当前未知邻格';
        const P = rule.partners;
        if (!Array.isArray(P) || !P.every(intCell) || new Set(P).size !== P.length || P.includes(t))
          return '[D] 搭档候选集合字段无效';
        if (!sameCells(srt(P), srt(unknownNb)))
          return '[D] 搭档候选集合必须恰为 T 的全部未知正交邻格';
        if (!P.every(p => U.includes(p)))
          return '[D] 所有搭档候选都必须在线索的当前未知邻格内（无视野外出口）';
        const need = c.value - info.m;
        if (rule.need !== need) return '[D] 线索剩余需求 need 与重算不符';
        if (!(need <= 1)) return '[D] 线索剩余名额超过 1，成对两颗雷不一定超额';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为 T 必为空';
        return null;
      }

      // 3) domino-unique-exit-mine：容量 k>|U|-2 迫使唯一出口 P 为雷。
      if (rule.type === 'domino-unique-exit-mine') {
        if (!plainMode) return '[D] 唯一出口容量算子仅适用于普通线索';
        const p = rule.target, x = rule.x;
        if (!intCell(p) || !intCell(x) || p === x || st[p] !== UNK || st[x] !== UNK)
          return '[D] 出口格或 X 不是步骤前的两个不同未知格';
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        const info = clueInfo(st, c, adj);
        const U = info.U, k = c.value - info.m;
        if (!U.includes(x) || !U.includes(p)) return '[D] X 与 P 都必须是线索的当前未知邻格';
        const nb = E.orthNeighbors(N, x);
        const unknownNb = nb.filter(u => st[u] === UNK);
        if (unknownNb.length !== 1 || unknownNb[0] !== p)
          return '[D] X 必须恰有一个未知正交邻格 P';
        if (!nb.every(u => u === p || st[u] === SAFE))
          return '[D] X 的其他正交邻格必须全部已知安全（不能是已知雷）';
        if (!(k > U.length - 2)) return '[D] 剩余需求未超过去掉 X、P 后的最大容量';
        if (rule.need !== k || !sameCells(srt(rule.U || []), srt(U)))
          return '[D] 剩余需求或未知邻格集合与重算不符';
        if (concl.length !== 1 || concl[0].cell !== p || concl[0].val !== MINE)
          return '[D] 结论应为唯一出口 P 必为雷';
        return null;
      }

      // 4) domino-partner-subset-safe：搭档必在 S，M 的其余未知正交邻格全空。
      if (rule.type === 'domino-partner-subset-safe') {
        if (!plainMode) return '[D] 搭档子集容量算子仅适用于普通线索';
        const m = rule.mine;
        if (!intCell(m) || st[m] !== MINE) return '[D] 依据雷格不是已知雷';
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        if (!adj[c.cell].includes(m)) return '[D] 线索必须看到该已知雷';
        const info = clueInfo(st, c, adj);
        const S = info.U, need = c.value - info.m;
        if (!S.length || need < 1) return '[D] 线索扣除已知雷后必须仍有非空未知邻格与正需求';
        const mUnknown = E.orthNeighbors(N, m).filter(u => st[u] === UNK);
        if (!S.every(u => mUnknown.includes(u))) return '[D] 线索剩余未知邻格必须全部是 M 的未知正交邻格';
        const Sset = new Set(S);
        const forced = srt(mUnknown.filter(u => !Sset.has(u)));
        if (!forced.length) return '[D] M 已无 S 之外的未知正交邻格，没有可排空结论';
        if (!sameCells(srt(rule.S || []), srt(S)) || rule.need !== need ||
            !sameCells(srt(rule.cells || []), forced))
          return '[D] S、need 或排空集合与重算不符';
        const expected = forced.map(cell => ({ cell, val: SAFE }));
        if (!sameCountConclusions(expected, concl) || !checkAllUnk(concl))
          return '[D] 结论必须恰好是 M 的未知正交邻格中不在 S 的集合且全为空';
        return null;
      }

      // 5) domino-residual-run-fill：最大容量恰等于需求，O 必须全部为雷。
      if (rule.type === 'domino-residual-run-fill') {
        if (!plainMode) return '[D] 残量占满算子仅适用于普通线索';
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        const info = clueInfo(st, c, adj);
        const U = info.U, k = c.value - info.m;
        const block = rule.block;
        if (!Array.isArray(block) || block.length !== 3 || new Set(block).size !== 3 || !block.every(intCell))
          return '[D] 三格块字段无效';
        const sortedBlock = srt(block);
        if (!E.dominoRunBlocks(N).some(b => sameCells(b, sortedBlock)))
          return '[D] 该三格不是 D 块（中心加两个正交邻居）';
        const K = sortedBlock.filter(x => st[x] === UNK);
        if (!K.length || !K.every(x => U.includes(x)))
          return '[D] 三格块的未知格必须全部属于线索的未知邻格 U';
        const r = sortedBlock.filter(x => st[x] === MINE).length;
        const cap = Math.max(0, 2 - r);
        if (cap > K.length) return '[D] 块容量上界超过未知格数，容量账不成立';
        const Kset = new Set(K);
        const O = srt(U.filter(x => !Kset.has(x)));
        if (!O.length) return '[D] 块外集合 O 为空，没有可占满的结论格';
        if (k !== O.length + cap) return '[D] 线索需求不等于块外格数加块容量，不能判定占满';
        if (rule.need !== k || rule.cap !== cap ||
            !sameCells(srt(rule.U || []), srt(U)) || !sameCells(srt(rule.K || []), srt(K)) ||
            !sameCells(srt(rule.O || []), O))
          return '[D] need/cap/U/K/O 与重算不符';
        const expected = O.map(cell => ({ cell, val: MINE }));
        if (!sameCountConclusions(expected, concl) || !checkAllUnk(concl))
          return '[D] 结论必须恰好是 O 中全部格且均为雷';
        return null;
      }
    }
    if (['domino-elbow-anchor', 'domino-l-corner-safe', 'domino-channel-mine',
      'domino-l-spill-safe', 'domino-run-spill-safe',
      'domino-chain-saturation', 'domino-partner-quota-fill'].includes(rule.type)) {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
      const srt = cells => cells.slice().sort((a, b) => a - b);
      const clueOf = ref => clues.find(c => c.cell === ref?.cell && c.value === ref?.value);
      const plainMode = !ctx.multi && !ctx.liar && !ctx.wall;
      const orth = x => E.orthNeighbors(N, x);
      const rowCol = x => [Math.floor(x / N), x % N];
      const distinctInts = cells => cells.every(intCell) && new Set(cells).size === cells.length;
      const total = ctx.total;
      if (!plainMode) return '[D] 新容量几何算子仅适用于普通线索';

      // A) domino-elbow-anchor：独立重算 L 三格、Y 的唯一出口与两条线索的剩余名额。
      if (rule.type === 'domino-elbow-anchor') {
        const t = rule.anchor, x = rule.x, y = rule.y, p = rule.p;
        if (!distinctInts([t, x, y, p])) return '[D] 拐角/两臂/出口字段无效';
        if (![t, x, y, p].every(c => st[c] === UNK)) return '[D] 见证格在该步骤前必须全部未知';
        const ca = clueOf(rule.high), cb = clueOf(rule.low);
        if (!ca || !cb || ca.cell === cb.cell) return '[D] 两条依据线索缺失或相同';
        const infoA = clueInfo(st, ca, adj);
        const needA = ca.value - infoA.m;
        if (needA !== 2 || !sameCells(srt(infoA.U), srt([x, t, y])))
          return '[D] 高线索扣除已知雷后必须恰为 L 三格且还需 2 雷';
        if (!E.dominoRunBlocks(N).some(b => sameCells(srt(b), srt([x, t, y]))))
          return '[D] 三格不是 D 几何块';
        const center = orth(x).includes(t) && orth(x).includes(y) ? x
          : orth(t).includes(x) && orth(t).includes(y) ? t
          : orth(y).includes(x) && orth(y).includes(t) ? y : null;
        if (center !== t) return '[D] 目标格必须是 L 三格的拐角';
        const [rx, cx] = rowCol(x), [ry, cy] = rowCol(y);
        if (!(Math.abs(rx - ry) === 1 && Math.abs(cx - cy) === 1))
          return '[D] 两臂必须垂直构成 L，直三连不适用本算子';
        const yNb = orth(y);
        const yUnknown = yNb.filter(u => st[u] === UNK);
        if (!sameCells(srt(yUnknown), srt([t, p])))
          return '[D] Y 必须恰有 T、P 两个未知正交邻格';
        if (!yNb.every(u => u === t || u === p || st[u] === SAFE))
          return '[D] Y 的其余正交邻格必须全部已知安全（不能是已知雷）';
        if (!adj[cb.cell].includes(y) || !adj[cb.cell].includes(p))
          return '[D] 低线索必须同时看到 Y 与 P';
        const infoB = clueInfo(st, cb, adj);
        const needB = cb.value - infoB.m;
        if (needB < 0 || needB > 1) return '[D] 低线索剩余名额必须不超过 1，否则 Y、P 可成对';
        if (rule.need !== needA || rule.lowNeed !== needB ||
            !sameCells(srt(rule.U || []), srt(infoA.U)) ||
            !sameCells(srt(rule.yNeighbors || []), srt(yNb)))
          return '[D] need/U/yNeighbors 字段与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== MINE)
          return '[D] 结论应为拐角 T 必为雷';
        return null;
      }

      // B) domino-l-corner-safe：独立重算 2×2 角块、X 的封闭出口与两条线索的容量。
      if (rule.type === 'domino-l-corner-safe') {
        const x = rule.x, a = rule.a, z = rule.z, t = rule.t;
        if (!distinctInts([x, a, z, t])) return '[D] 角块字段无效';
        if (![x, a, z, t].every(c => st[c] === UNK)) return '[D] 角块四格在该步骤前必须全部未知';
        const quad = E.quadBlocks(N).find(b => sameCells(srt(b), srt([x, a, z, t])));
        if (!quad) return '[D] A/X/T/Z 必须构成完整 2×2 角块';
        const xNb = orth(x);
        const inBlock = quad.filter(c => xNb.includes(c));
        if (!sameCells(srt(inBlock), srt([a, z])))
          return '[D] A、Z 必须是 X 在角块内的两个正交邻格';
        if (xNb.includes(t)) return '[D] T 必须是 X 的对角格';
        if (!xNb.every(u => u === a || u === z || st[u] === SAFE))
          return '[D] X 在角块外的两个正交邻格必须全部已知安全';
        const c1 = clueOf(rule.pairClue), c2 = clueOf(rule.capClue);
        if (!c1 || !c2 || c1.cell === c2.cell) return '[D] 两条依据线索缺失或相同';
        const info1 = clueInfo(st, c1, adj);
        const need1 = c1.value - info1.m;
        if (need1 !== 1 || !sameCells(srt(info1.U), srt([x, z])))
          return '[D] 配对线索的未知八邻必须恰为 X、Z 且还需 1 雷';
        if (!adj[c2.cell].includes(a) || !adj[c2.cell].includes(x))
          return '[D] 容量线索必须同时看到 A 与 X';
        const info2 = clueInfo(st, c2, adj);
        const need2 = c2.value - info2.m;
        if (need2 < 0 || need2 > 1) return '[D] 容量线索剩余名额必须不超过 1，否则 A、X 可同雷';
        if (rule.need1 !== need1 || rule.need2 !== need2 ||
            !sameCells(srt(rule.U1 || []), srt(info1.U)) ||
            !sameCells(srt(rule.xNeighbors || []), srt(xNb)))
          return '[D] need/U1/xNeighbors 字段与重算不符';
        if (concl.length !== 1 || concl[0].cell !== x || concl[0].val !== SAFE)
          return '[D] 结论应为 X 必为空';
        return null;
      }

      // C) domino-channel-mine：独立重算 K/O/R 容量账、D 的出口与低线索封堵。
      if (rule.type === 'domino-channel-mine') {
        const m = rule.mine, h = rule.high, l = rule.low, t = rule.target, d = rule.bridge, e = rule.alt;
        if (!intCell(m) || st[m] !== MINE) return '[D] 依据雷格不是已知雷';
        if (!distinctInts([t, d, e]) || new Set([m, t, d, e]).size !== 4) return '[D] 通道字段无效';
        if (![t, d, e].every(c => st[c] === UNK)) return '[D] 目标/桥格/出口在该步骤前必须未知';
        const ch = clueOf(h), cl = clueOf(l);
        if (!ch || !cl || ch.cell === cl.cell) return '[D] 高/低两条依据线索缺失或相同';
        const infoH = clueInfo(st, ch, adj);
        const needH = ch.value - infoH.m;
        if (needH < 2) return '[D] 高线索剩余需求至少为 2，通道组才至少需 1 雷';
        const mOrth = orth(m);
        const K = infoH.U.filter(c => mOrth.includes(c));
        if (!K.length) return '[D] 高线索未知邻格与已知雷正交邻没有交集 K';
        const Kset = new Set(K);
        const O = srt(infoH.U.filter(c => !Kset.has(c)));
        if (!O.includes(t) || !O.includes(d)) return '[D] 目标与桥格必须属于通道组 O';
        const lower = needH - 1;
        if (lower < 1) return '[D] 通道组下界必须至少为 1';
        const R = O.filter(c => c !== t && c !== d);
        if (!(lower > R.length)) return '[D] 通道组去掉目标与桥格后的容量足以承载下界，不能定目标';
        const dNb = orth(d);
        const dUnknown = dNb.filter(u => st[u] === UNK);
        if (!sameCells(srt(dUnknown), srt([t, e])))
          return '[D] 桥格 D 必须恰有目标 T、出口 E 两个未知正交邻格';
        if (!dNb.every(u => u === t || u === e || st[u] === SAFE))
          return '[D] 桥格 D 的其余正交邻格必须全部已知安全（不能是已知雷）';
        const infoL = clueInfo(st, cl, adj);
        const needL = cl.value - infoL.m;
        if (needL < 0 || needL > 1) return '[D] 低线索剩余名额必须不超过 1，否则 D、E 可同雷配对';
        if (!infoL.U.includes(d) || !infoL.U.includes(e))
          return '[D] 低线索必须同时看到 D 与 E';
        if (rule.needH !== needH || rule.needL !== needL || rule.lower !== lower ||
            !sameCells(srt(rule.K || []), srt(K)) ||
            !sameCells(srt(rule.O || []), O) ||
            !sameCells(srt(rule.R || []), R) ||
            !sameCells(srt(rule.dNeighbors || []), srt(dNb)))
          return '[D] need/lower/K/O/R/dNeighbors 字段与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== MINE)
          return '[D] 结论应为通道目标 T 必为雷';
        return null;
      }

      // D) domino-l-spill-safe：独立重算饱和计数、L 几何、臂的唯一出口与
      //    T-X/P 双正交邻接；统一封锁不变量由这些前提保证，不接受字段自报。
      if (rule.type === 'domino-l-spill-safe') {
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        const info = clueInfo(st, c, adj);
        const U = info.U, need = c.value - info.m;
        const block = rule.block;
        if (!Array.isArray(block) || block.length !== 3 || new Set(block).size !== 3 || !block.every(intCell))
          return '[D] 三格块字段无效';
        const sb = srt(block);
        if (!E.dominoRunBlocks(N).some(b => sameCells(srt(b), sb)))
          return '[D] 该三格不是 D 块（中心加两个正交邻居）';
        const center = orth(sb[0]).includes(sb[1]) && orth(sb[0]).includes(sb[2]) ? sb[0]
          : orth(sb[1]).includes(sb[0]) && orth(sb[1]).includes(sb[2]) ? sb[1]
          : orth(sb[2]).includes(sb[0]) && orth(sb[2]).includes(sb[1]) ? sb[2] : null;
        if (center == null) return '[D] 三格块找不到公共中心';
        if (rule.center !== center) return '[D] 三格块中心与几何重算不符';
        const arms = sb.filter(x => x !== center);
        const [ar1, ac1] = rowCol(arms[0]), [ar2, ac2] = rowCol(arms[1]);
        if (!(Math.abs(ar1 - ar2) === 1 && Math.abs(ac1 - ac2) === 1))
          return '[D] 本算子只适用于两臂垂直的 L 三格块，直三连不适用';
        const arm = rule.arm, p = rule.p, t = rule.target;
        if (!distinctInts([arm, p, t])) return '[D] 臂/出口/目标字段无效';
        if (!sb.includes(arm) || arm === center) return '[D] 臂必须是块内非中心格';
        if (sb.includes(t)) return '[D] 目标必须在 L 块外';
        if (st[t] !== UNK || st[p] !== UNK) return '[D] 目标格与出口格在步骤前必须未知';
        const K = sb.filter(x => st[x] === UNK);
        const r = sb.filter(x => st[x] === MINE).length;
        if (!K.length || !sameCells(srt(K), srt(U)))
          return '[D] 线索当前未知邻格必须恰好等于块内未知格';
        if (r + need !== 2) return '[D] 块未饱和到恰有两颗雷（r+need 必须等于 2）';
        const armNb = orth(arm);
        const out = armNb.filter(u => u !== center);
        const outUnk = out.filter(u => st[u] === UNK);
        if (!sameCells(srt(outUnk), srt([p])))
          return '[D] 臂在中心外必须恰有一个未知正交邻格 P';
        if (!out.every(u => u === p || st[u] === SAFE))
          return '[D] 臂的其余块外正交邻格必须全部已知安全（不能是已知雷）';
        const safeOut = srt(out.filter(u => st[u] === SAFE));
        if (!orth(center).includes(t) || !orth(p).includes(t))
          return '[D] 目标必须同时与中心 X、出口 P 正交相邻';
        if (rule.r !== r || rule.need !== need ||
            !sameCells(srt(rule.U || []), srt(U)) ||
            !sameCells(srt(rule.armNeighbors || []), srt(armNb)) ||
            !sameCells(srt(rule.safeOut || []), safeOut))
          return '[D] r/need/U/armNeighbors/safeOut 字段与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为目标格必为空';
        return null;
      }

      // E) domino-run-spill-safe：独立重算块几何（直/L）、饱和来源与单臂出口封锁。
      if (rule.type === 'domino-run-spill-safe') {
        const block = rule.block;
        if (!Array.isArray(block) || block.length !== 3 || new Set(block).size !== 3 || !block.every(intCell))
          return '[D] 三格块字段无效';
        const sb = srt(block);
        if (!E.dominoRunBlocks(N).some(b => sameCells(srt(b), sb)))
          return '[D] 该三格不是 D 块（中心加两个正交邻居）';
        const center = orth(sb[0]).includes(sb[1]) && orth(sb[0]).includes(sb[2]) ? sb[0]
          : orth(sb[1]).includes(sb[0]) && orth(sb[1]).includes(sb[2]) ? sb[1]
          : orth(sb[2]).includes(sb[0]) && orth(sb[2]).includes(sb[1]) ? sb[2] : null;
        if (center == null) return '[D] 三格块找不到公共中心';
        if (rule.center !== center) return '[D] 三格块中心与几何重算不符';
        const arms = sb.filter(x => x !== center);
        const [ar1, ac1] = rowCol(arms[0]), [ar2, ac2] = rowCol(arms[1]);
        const straight = (ar1 === ar2 && Math.abs(ac1 - ac2) === 2) ||
          (ac1 === ac2 && Math.abs(ar1 - ar2) === 2);
        const shape = straight ? 'straight' : 'L';
        if (rule.shape !== shape) return '[D] 块形状字段与几何重算不符';
        const arm = rule.arm, p = rule.p, t = rule.target;
        if (!distinctInts([arm, p, t])) return '[D] 臂/出口/目标字段无效';
        if (!sb.includes(arm) || arm === center) return '[D] 臂必须是块内非中心格';
        if (sb.includes(t)) return '[D] 目标必须在块外';
        if (st[t] !== UNK || st[p] !== UNK) return '[D] 目标格与出口格在步骤前必须未知';
        const K = sb.filter(x => st[x] === UNK);
        const r = sb.filter(x => st[x] === MINE).length;
        if (rule.r !== r) return '[D] 块内已知雷数 r 与重算不符';
        const sat = rule.saturation;
        if (!sat || !['clue', 'difference', 'known-count', 'partner-deduction'].includes(sat.source))
          return '[D] 饱和来源字段无效';
        if (sat.knownMines !== r || sat.total !== 2) return '[D] 饱和计数字段与重算不符';
        let q;
        if (sat.source === 'clue') {
          const c = clueOf(sat.clue);
          if (!c) return '[D] 依据线索不在证据中';
          const info = clueInfo(st, c, adj);
          const need = c.value - info.m;
          if (!K.length || !sameCells(srt(K), srt(info.U)))
            return '[D] 线索当前未知邻格必须恰好等于块内未知格';
          if (r + need !== 2) return '[D] 单线索未使块饱和到恰两颗雷';
          if (sat.required !== need || sat.need !== need ||
              !sameCells(srt(sat.U || []), srt(info.U)))
            return '[D] need/U 饱和字段与重算不符';
          q = need;
        } else if (sat.source === 'partner-deduction') {
          const c = clueOf(sat.clue);
          if (!c) return '[D] 依据线索不在证据中';
          const info = clueInfo(st, c, adj);
          const need = c.value - info.m;
          const m = sat.mine;
          if (!intCell(m) || st[m] !== MINE) return '[D] 扣减搭档组的锚格不是已知雷';
          const mNb = orth(m);
          if (mNb.some(u => st[u] === MINE)) return '[D] 锚雷已有已知雷邻，不能按唯一未知搭档组扣减';
          const P = srt(mNb.filter(u => st[u] === UNK));
          if (!P.length || !sameCells(P, srt(sat.P || [])))
            return '[D] 锚雷未知正交邻格 P 与重算不符';
          if (!P.every(p => info.U.includes(p)))
            return '[D] 搭档候选 P 必须全部在线索当前未知邻格内';
          const residual = srt(info.U.filter(u => !P.includes(u)));
          const q0 = need - 1;
          if (q0 < 0 || !sameCells(residual, srt(sat.residual || [])) || !sameCells(residual, K))
            return '[D] 线索名额扣除搭档组后的剩余格必须等于块内未知格';
          if (r + q0 !== 2) return '[D] 搭档组扣减后未使块饱和到恰两颗雷';
          if (sat.required !== q0 || sat.need !== need || sat.q !== q0 ||
              !sameCells(srt(sat.U || []), srt(info.U)) || sat.mine !== m)
            return '[D] partner-deduction 饱和字段与重算不符';
          q = q0;
        } else if (sat.source === 'difference') {
          const ch = clueOf(sat.high), cl = clueOf(sat.low);
          if (!ch || !cl || ch.cell === cl.cell) return '[D] 两条作差线索缺失或相同';
          const ih = clueInfo(st, ch, adj), il = clueInfo(st, cl, adj);
          if (!il.U.every(x => ih.U.includes(x))) return '[D] 低线索未知邻格必须包含于高线索';
          const Lo = new Set(il.U);
          const D = ih.U.filter(x => !Lo.has(x));
          const needH = ch.value - ih.m, needL = cl.value - il.m, delta = needH - needL;
          if (!K.length || !sameCells(srt(K), srt(D)))
            return '[D] 两线索差值组必须恰好等于块内未知格';
          if (r + delta !== 2) return '[D] 线索差值未使块饱和到恰两颗雷';
          if (sat.required !== delta || sat.delta !== delta || sat.needH !== needH ||
              sat.needL !== needL || !sameCells(srt(sat.D || []), srt(D)))
            return '[D] delta/needH/needL/D 饱和字段与重算不符';
          q = delta;
        } else {
          if (r !== 2 || K.length !== 0)
            return '[D] known-count 来源要求块内恰有两颗已知雷且无未知格';
          q = 0;
        }
        if (sat.required !== q) return '[D] 饱和所需雷数字段与重算不符';
        const armNb = orth(arm);
        const out = armNb.filter(u => u !== center);
        const outUnk = out.filter(u => st[u] === UNK);
        if (!sameCells(srt(outUnk), srt([p])))
          return '[D] 臂在中心外必须恰有一个未知正交邻格 P';
        if (!out.every(u => u === p || st[u] === SAFE))
          return '[D] 臂的其余块外正交邻格必须全部已知安全（不能是已知雷）';
        const safeOut = srt(out.filter(u => st[u] === SAFE));
        if (!orth(center).includes(t) || !orth(p).includes(t))
          return '[D] 目标必须同时与中心 B、出口 P 正交相邻';
        if (!sameCells(srt(rule.armNeighbors || []), srt(armNb)) ||
            !sameCells(srt(rule.safeOut || []), safeOut))
          return '[D] armNeighbors/safeOut 字段与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为目标格必为空';
        return null;
      }

      // F) domino-chain-saturation：重算全未知简单链、链外安全环、总雷配额与唯一排布。
      if (rule.type === 'domino-chain-saturation') {
        if (total == null || !Number.isInteger(total)) return '[D] 链饱和需要总雷数';
        const chain = rule.chain;
        if (!Array.isArray(chain) || chain.length < 2 || !chain.every(intCell) ||
            new Set(chain).size !== chain.length)
          return '[D] 链字段无效';
        if (!chain.every(c => st[c] === UNK)) return '[D] 链上各格在步骤前必须全部未知';
        const allUnk = [];
        for (let i = 0; i < n; i++) if (st[i] === UNK) allUnk.push(i);
        if (!sameCells(srt(chain), srt(allUnk)))
          return '[D] 链必须覆盖当前全部未知格，总雷配额才能只落在链上';
        const k = chain.length, cset = new Set(chain);
        for (let i = 0; i + 1 < k; i++) {
          if (!orth(chain[i]).includes(chain[i + 1])) return '[D] 链相邻格必须正交相邻';
        }
        for (let i = 0; i < k; i++) {
          const expected = [];
          if (i > 0) expected.push(chain[i - 1]);
          if (i + 1 < k) expected.push(chain[i + 1]);
          const inChain = orth(chain[i]).filter(v => cset.has(v));
          if (!sameCells(srt(inChain), srt(expected)))
            return '[D] 未知格诱导图不是无分支、无弦的简单路径';
        }
        for (const c of chain) {
          for (const v of orth(c)) {
            if (!cset.has(v) && st[v] !== SAFE)
              return '[D] 链外格必须全部已知安全，链上雷的搭档只能在链内';
          }
        }
        let knownMines = 0;
        for (let i = 0; i < n; i++) if (st[i] === MINE) knownMines++;
        const remain = total - knownMines;
        if (!Number.isInteger(remain) || remain < 0 || remain % 2 !== 0)
          return '[D] 总雷配额不能给出整数 m 对链内雷';
        const m = remain / 2;
        if (m < 1 || k !== 3 * m - 1)
          return '[D] 链长不满足 k=3m−1，唯一排布不成立';
        if (rule.total !== total || rule.knownMines !== knownMines || rule.remain !== remain ||
            rule.m !== m || rule.k !== k)
          return '[D] total/knownMines/remain/m/k 字段与重算不符';
        const expEndpoints = [chain[0], chain[k - 1]];
        const expGaps = [];
        for (let i = 2; i < k; i += 3) expGaps.push(chain[i]);
        if (!sameCells(srt(rule.endpoints || []), srt(expEndpoints)) ||
            !sameCells(srt(rule.gaps || []), srt(expGaps)))
          return '[D] 端点/间隔格字段与唯一排布不符';
        const expected = [
          ...expEndpoints.map(cell => ({ cell, val: MINE })),
          ...expGaps.map(cell => ({ cell, val: SAFE })),
        ].sort((a, b) => a.cell - b.cell);
        if (!sameCountConclusions(expected, concl) ||
            !concl.every(x => intCell(x.cell) && st[x.cell] === UNK))
          return '[D] 结论必须恰好是两端必雷与间隔点必空';
        return null;
      }

      // G) domino-partner-quota-fill：重算候选组、不交性、R 与总雷扣账等式。
      if (rule.type === 'domino-partner-quota-fill') {
        if (total == null || !Number.isInteger(total)) return '[D] 搭档配额填满需要总雷数';
        const knownMines = [], unknown = [];
        for (let i = 0; i < n; i++) {
          if (st[i] === MINE) knownMines.push(i);
          else if (st[i] === UNK) unknown.push(i);
        }
        const groups = [];
        for (const mCell of knownMines) {
          const nb = orth(mCell);
          const knownMineNb = nb.filter(u => st[u] === MINE);
          const P = nb.filter(u => st[u] === UNK).sort((a, b) => a - b);
          if (knownMineNb.length === 0 && P.length >= 1) groups.push({ mine: mCell, P });
        }
        const seen = new Set();
        for (const g of groups) for (const c of g.P) {
          if (seen.has(c)) return '[D] 搭档候选组必须两两不交';
          seen.add(c);
        }
        const R = unknown.filter(u => !seen.has(u)).sort((a, b) => a - b);
        if (!Array.isArray(rule.groups) || rule.groups.length !== groups.length)
          return '[D] 候选组数量字段与重算不符';
        for (const g of groups) {
          const cert = rule.groups.find(x => x && x.mine === g.mine);
          if (!cert || !sameCells(srt(cert.P || []), srt(g.P)))
            return '[D] 候选组的依据雷或全部未知正交邻与重算不符';
        }
        if (!sameCells(srt(rule.R || []), R)) return '[D] 剩余未知格 R 与重算不符';
        const kCount = knownMines.length, mCount = groups.length;
        const q = total - kCount - mCount;
        if (!Number.isInteger(q) || q < 0 || q > R.length)
          return '[D] 总雷扣账后的 R 雷数不在可行区间';
        if (rule.total !== total || rule.known !== kCount || rule.m !== mCount || rule.q !== q)
          return '[D] total/known/m/q 字段与重算不符';
        let expected, mode;
        if (q === R.length) { mode = 'all-mine'; expected = R.map(cell => ({ cell, val: MINE })); }
        else if (q === 0) { mode = 'all-safe'; expected = R.map(cell => ({ cell, val: SAFE })); }
        else return '[D] 配额不紧：R 既不能全部占满也不能全部排空';
        if (rule.mode !== mode) return '[D] 填满/排空模式字段与等式不符';
        if (!sameCountConclusions(expected, concl) ||
            !concl.every(x => intCell(x.cell) && st[x.cell] === UNK))
          return '[D] 结论必须恰好是 R 中全部格且取值正确';
        return null;
      }
    }
    if (['domino-block-cap-fill', 'domino-anchor-partner-fill',
      'domino-diff-l-spill-safe', 'domino-partner-cover-cap'].includes(rule.type)) {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
      const srt = cells => cells.slice().sort((a, b) => a - b);
      const clueOf = ref => clues.find(c => c.cell === ref?.cell && c.value === ref?.value);
      const plainMode = !ctx.multi && !ctx.liar && !ctx.wall;
      if (!plainMode) return '[D] 新容量算子仅适用于普通线索';

      // D1) domino-block-cap-fill：重算每块 K/r/cap、两两不交、R 与精确严格不等式。
      if (rule.type === 'domino-block-cap-fill') {
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        const info = clueInfo(st, c, adj);
        const U = srt(info.U), need = c.value - info.m;
        const t = rule.target;
        if (!intCell(t) || st[t] !== UNK || !U.includes(t))
          return '[D] 目标必须是线索当前未知邻格';
        if (rule.need !== need || !sameCells(srt(rule.U || []), U))
          return '[D] need/U 字段与重算不符';
        const blocks = rule.blocks;
        if (!Array.isArray(blocks) || !blocks.length || blocks.length > U.length)
          return '[D] 块集合字段无效';
        const seenBlockCells = new Set();
        const Kunion = new Set();
        let sumCap = 0;
        for (let i = 0; i < blocks.length; i++) {
          const block = blocks[i];
          if (!Array.isArray(block) || block.length !== 3 || new Set(block).size !== 3 || !block.every(intCell))
            return '[D] 三格块字段无效';
          const sb = srt(block);
          if (!E.dominoRunBlocks(N).some(b => sameCells(srt(b), sb)))
            return '[D] 该三格不是 D 块（中心加两个正交邻居）';
          if (sb.some(x => seenBlockCells.has(x))) return '[D] 所选 D 块必须两两不交';
          sb.forEach(x => seenBlockCells.add(x));
          const K = srt(sb.filter(x => st[x] === UNK && U.includes(x)));
          if (!K.length) return '[D] 块在 U 内的未知部分 K 不能为空';
          const r = sb.filter(x => st[x] === MINE).length;
          if (r > 2) return '[D] 块内已知雷超过 2，容量前提不成立';
          const cap = Math.min(K.length, 2 - r);
          const certK = rule.K?.[i], certR = rule.r?.[i], certCap = rule.cap?.[i];
          if (!Array.isArray(certK) || !sameCells(srt(certK), K) || certR !== r || certCap !== cap)
            return '[D] K/r/cap 字段与重算不符';
          K.forEach(x => Kunion.add(x));
          sumCap += cap;
        }
        const R = srt(U.filter(x => !Kunion.has(x)));
        if (!R.includes(t)) return '[D] 目标必须属于块外余量 R';
        if (!sameCells(srt(rule.R || []), R) || rule.sumCap !== sumCap)
          return '[D] R/sumCap 字段与重算不符';
        // 精确条件：去掉目标后其余 R 格至多 |R|-1 颗。
        if (!(need > sumCap + R.length - 1))
          return '[D] 容量不等式不紧：去掉目标后仍可能满足线索';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== MINE)
          return '[D] 结论应为目标 T 必为雷';
        return null;
      }

      // D2) domino-anchor-partner-fill：重算锚雷无已知雷邻、P、线索 need=1 与排空集。
      if (rule.type === 'domino-anchor-partner-fill') {
        const m = rule.mine;
        if (!intCell(m) || st[m] !== MINE) return '[D] 依据雷格不是已知雷';
        const mNb = E.orthNeighbors(N, m);
        if (mNb.some(u => st[u] === MINE)) return '[D] 锚雷已有已知雷正交邻，搭档已确定';
        const P = srt(mNb.filter(u => st[u] === UNK));
        if (!P.length) return '[D] 锚雷必须有未知正交邻作为搭档候选';
        if (!sameCells(srt(rule.P || []), P)) return '[D] 候选集 P 与重算不符';
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        if (!adj[c.cell].includes(m)) return '[D] 线索必须看到该锚雷';
        const info = clueInfo(st, c, adj);
        const U = srt(info.U), need = c.value - info.m;
        if (rule.need !== need) return '[D] need 字段与重算不符';
        if (need !== 1) return '[D] 线索扣除已知雷后必须恰剩 1 个名额';
        if (!P.every(p => U.includes(p))) return '[D] 锚雷全部未知正交邻必须都在线索 U 内';
        const Pset = new Set(P);
        const cells = srt(U.filter(u => !Pset.has(u)));
        if (!cells.length) return '[D] U\\P 为空，没有可排空结论';
        if (!sameCells(srt(rule.U || []), U) || !sameCells(srt(rule.cells || []), cells))
          return '[D] U/cells 字段与重算不符';
        const expected = cells.map(cell => ({ cell, val: SAFE }));
        if (!sameCountConclusions(expected, concl) ||
            !concl.every(x => intCell(x.cell) && st[x.cell] === UNK))
          return '[D] 结论必须恰好是 U\\P 全部格且均为空';
        return null;
      }

      // D3) domino-diff-l-spill-safe：重算作差集合、L 块饱和等式与单臂出口几何。
      if (rule.type === 'domino-diff-l-spill-safe') {
        const ch = clueOf(rule.high), cl = clueOf(rule.low);
        if (!ch || !cl || ch.cell === cl.cell) return '[D] 两条作差线索缺失或相同';
        const ih = clueInfo(st, ch, adj), il = clueInfo(st, cl, adj);
        const UH = srt(ih.U), UL = srt(il.U);
        const needH = ch.value - ih.m, needL = cl.value - il.m;
        const Hset = new Set(UH), Lset = new Set(UL);
        const A = srt(UH.filter(x => !Lset.has(x)));
        const B = srt(UL.filter(x => !Hset.has(x)));
        const delta = needH - needL;
        if (rule.needH !== needH || rule.needL !== needL || rule.delta !== delta ||
            !sameCells(srt(rule.UH || []), UH) || !sameCells(srt(rule.UL || []), UL) ||
            !sameCells(srt(rule.A || []), A) || !sameCells(srt(rule.B || []), B))
          return '[D] 作差集合或 need 字段与重算不符';
        if (!(delta > 0)) return '[D] 高值线索余量差必须为正';
        const block = rule.block;
        if (!Array.isArray(block) || block.length !== 3 || new Set(block).size !== 3 || !block.every(intCell))
          return '[D] 三格块字段无效';
        const sb = srt(block);
        if (!E.dominoRunBlocks(N).some(b => sameCells(srt(b), sb)))
          return '[D] 该三格不是 D 块';
        const center = E.orthNeighbors(N, sb[0]).includes(sb[1]) && E.orthNeighbors(N, sb[0]).includes(sb[2]) ? sb[0]
          : E.orthNeighbors(N, sb[1]).includes(sb[0]) && E.orthNeighbors(N, sb[1]).includes(sb[2]) ? sb[1]
          : E.orthNeighbors(N, sb[2]).includes(sb[0]) && E.orthNeighbors(N, sb[2]).includes(sb[1]) ? sb[2] : null;
        if (center == null || rule.center !== center) return '[D] 块中心与重算不符';
        const arms = sb.filter(x => x !== center);
        const [ar1, ac1] = [Math.floor(arms[0] / N), arms[0] % N];
        const [ar2, ac2] = [Math.floor(arms[1] / N), arms[1] % N];
        if (!(Math.abs(ar1 - ar2) === 1 && Math.abs(ac1 - ac2) === 1))
          return '[D] 本算子只适用于两臂垂直的 L 块';
        const K = srt(sb.filter(x => st[x] === UNK));
        if (!sameCells(K, A)) return '[D] 高值独有集 A 必须恰为块内全部未知格';
        const r = sb.filter(x => st[x] === MINE).length;
        if (r > 2) return '[D] 块内已知雷过多';
        const capA = Math.min(A.length, 2 - r);
        if (rule.r !== r || rule.capA !== capA) return '[D] r/capA 字段与重算不符';
        if (r + capA !== 2 || delta !== capA)
          return '[D] 差值未使 L 块饱和到恰两颗雷';
        const arm = rule.arm, p = rule.p, t = rule.target;
        if (![arm, p, t].every(intCell) || new Set([arm, p, t]).size !== 3)
          return '[D] 臂/出口/目标字段无效';
        if (!sb.includes(arm) || arm === center || sb.includes(t))
          return '[D] 臂必须是块内非中心格，目标必须在块外';
        if (st[t] !== UNK || st[p] !== UNK) return '[D] 目标与出口在步骤前必须未知';
        const armNb = E.orthNeighbors(N, arm);
        const out = armNb.filter(u => u !== center);
        const outUnk = out.filter(u => st[u] === UNK);
        if (!sameCells(srt(outUnk), srt([p])))
          return '[D] 臂在中心外必须恰有一个未知正交邻 P';
        if (!out.every(u => u === p || st[u] === SAFE))
          return '[D] 臂的其余块外正交邻必须全部已知安全';
        if (!E.orthNeighbors(N, center).includes(t) || !E.orthNeighbors(N, p).includes(t))
          return '[D] 目标必须同时邻接中心与出口 P';
        const safeOut = srt(out.filter(u => st[u] === SAFE));
        if (!sameCells(srt(rule.armNeighbors || []), srt(armNb)) ||
            !sameCells(srt(rule.safeOut || []), safeOut))
          return '[D] armNeighbors/safeOut 字段与重算不符';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为目标 T 必为空';
        return null;
      }

      // D4) domino-partner-cover-cap：重算 P、无已知雷邻，且每个 p 都有合格覆盖线索。
      if (rule.type === 'domino-partner-cover-cap') {
        const t = rule.target;
        if (!intCell(t) || st[t] !== UNK) return '[D] 目标不是步骤前未知格';
        const nb = E.orthNeighbors(N, t);
        const P = srt(nb.filter(u => st[u] === UNK));
        if (P.length < 1 || P.length > 4) return '[D] T 必须有 1–4 个未知正交邻候选';
        if (!nb.every(u => P.includes(u) || st[u] === SAFE))
          return '[D] T 的正交邻不能含已知雷（否则搭档可能是已知雷）';
        if (!sameCells(srt(rule.P || []), P)) return '[D] 候选集 P 与重算不符';
        const covers = rule.covers;
        if (!Array.isArray(covers) || covers.length !== P.length)
          return '[D] 每个候选 p 都必须有一条覆盖线索';
        const coveredP = new Set();
        for (const item of covers) {
          const p = item?.p;
          if (!intCell(p) || !P.includes(p) || coveredP.has(p))
            return '[D] 覆盖项必须与候选 p 一一对应';
          coveredP.add(p);
          const c = clueOf(item.clue);
          if (!c) return '[D] 覆盖线索不在证据中';
          const info = clueInfo(st, c, adj);
          const need = c.value - info.m;
          if (item.need !== need) return '[D] 覆盖线索 need 字段与重算不符';
          if (need > 1) return '[D] 覆盖线索剩余名额必须不超过 1';
          if (!info.U.includes(t) || !info.U.includes(p))
            return '[D] 覆盖线索必须同时把 T、p 作为当前未知邻格';
        }
        if (coveredP.size !== P.length) return '[D] 存在未被覆盖的搭档候选';
        if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== SAFE)
          return '[D] 结论应为目标 T 必为空';
        return null;
      }
    }
    if (rule.type === 'domino-ladder-edge-safe' || rule.type === 'domino-total-region-fill') {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
      const srt = cells => cells.slice().sort((a, b) => a - b);
      const clueOf = ref => clues.find(c => c.cell === ref?.cell && c.value === ref?.value);
      const plainMode = !ctx.multi && !ctx.liar && !ctx.wall;

      // D5) domino-ladder-edge-safe：独立重算线索 need、短边 P 与封闭梯几何。
      if (rule.type === 'domino-ladder-edge-safe') {
        if (!plainMode) return '[D] 梯边算子仅适用于普通线索';
        const c = clueOf(rule.clue);
        if (!c) return '[D] 依据线索不在证据中';
        const info = clueInfo(st, c, adj);
        const need = c.value - info.m;
        const P = srt(info.U);
        if (need !== 1 || P.length !== 2) return '[D] 线索扣除已知雷后必须恰有相邻两格且还需 1 雷';
        const geom = dominoLadderGeometry(N, st, P);
        if (!geom) return '[D] 两格未构成封闭 3×2 梯的短边';
        if (rule.need !== need || !sameCells(srt(rule.pair || []), geom.pair) ||
            !sameCells(srt(rule.middle || []), geom.middle) ||
            !sameCells(srt(rule.edge || []), geom.edge) ||
            !sameCells(srt(rule.ladder || []), geom.ladder))
          return '[D] need/pair/middle/edge/ladder 与重算不符';
        if (concl.length !== 2) return '[D] 结论必须恰好是对边两格';
        const expected = geom.edge.map(cell => ({ cell, val: SAFE }));
        if (!sameCountConclusions(expected, concl)) return '[D] 结论必须是对边两格均为空';
        for (const x of concl) if (!intCell(x.cell) || st[x.cell] !== UNK || x.val !== SAFE)
          return '[D] 结论格在该步骤前必须未知且判空';
        return null;
      }

      // D6) domino-total-region-fill：用同一纯检查器重算容量、饱和条件与恒定格。
      if (rule.type === 'domino-total-region-fill') {
        if (ctx.total == null) return '[D] 总雷区域算子需要总雷数证据';
        const inspected = inspectDominoTotalRegion(N, st, ctx.total);
        if (!inspected) return '[D] 区域配对容量或总需求不满足占满条件';
        if (rule.total !== ctx.total || rule.known !== inspected.known ||
            rule.need !== inspected.need || rule.capSum !== inspected.capSum)
          return '[D] total/known/need/capSum 与重算不符';
        if (!Array.isArray(rule.regions) || rule.regions.length !== inspected.regions.length)
          return '[D] 分区清单与重算不符';
        for (let i = 0; i < inspected.regions.length; i++) {
          const a = rule.regions[i], b = inspected.regions[i];
          if (!a || !sameCells(srt(a.cells || []), b.cells) ||
              !sameCells(srt(a.flags || []), b.flags) || a.cap !== b.cap)
            return '[D] 分区格集/孤旗/容量与重算不符';
        }
        if (!sameCountConclusions(inspected.conclusions, concl))
          return '[D] 结论必须恰好是各饱和区中恒雷/恒空的格子';
        for (const x of concl) if (!intCell(x.cell) || st[x.cell] !== UNK)
          return '[D] 结论格在该步骤前必须未知';
        return null;
      }
    }
    if (rule.type === 'domino-clue-cap-mine') {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      if (!(!ctx.multi && !ctx.liar && !ctx.wall)) return '[D] 线索配对容量算子仅适用于普通线索';
      const intCell = x => Number.isInteger(x) && x >= 0 && x < n;
      const c = clues.find(x => x.cell === rule.clue?.cell && x.value === rule.clue?.value);
      if (!c) return '[D] 依据线索不在证据中';
      const info = clueInfo(st, c, adj);
      const U = info.U.slice().sort((a, b) => a - b);
      const need = c.value - info.m;
      const t = rule.target;
      if (!intCell(t) || st[t] !== UNK || !U.includes(t)) return '[D] 目标必须是线索当前未知邻格';
      if (!Array.isArray(rule.U) || !sameCells(rule.U.slice().sort((a, b) => a - b), U))
        return '[D] U 集合与重算不符';
      if (rule.need !== need) return '[D] need 与重算不符';
      if (!(need > 0 && U.length <= 8)) return '[D] 线索需求或邻域规模不满足算子前提';
      const cap = dominoClueCapMax(N, st, U, t);
      if (rule.cap !== cap) return '[D] 配对容量上界与重算不符';
      if (!(need > cap)) return '[D] 需求未超过去掉目标后的容量上界';
      if (concl.length !== 1 || concl[0].cell !== t || concl[0].val !== MINE)
        return '[D] 结论应为目标必为雷';
      return null;
    }
    if (rule.type === 'domino-partner-cap-mine') {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      const insp = inspectDominoPartnerCapMine(ctx, st, rule);
      if (!insp) return '[D] 配对容量分区、容量对见证或名额收束不成立，或见证字段与重算不符';
      if (!sameCountConclusions(insp.conclusions, concl))
        return '[D] 结论必须恰好是分区收束出的目标格必为雷';
      return null;
    }
    if (rule.type === 'domino-quota-overflow') {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      const insp = inspectDominoQuotaOverflow(ctx, st, rule);
      if (!insp) return '[D] 共享上界、名额缺口或唯一搭档出口不成立，或见证字段与重算不符';
      if (!sameCountConclusions(insp.conclusions, concl))
        return '[D] 结论必须恰好是唯一出口格必为雷';
      return null;
    }
    if (rule.type === 'domino-local-network-fill') {
      if (!ctx.domino) return '[D] 未启用多米诺规则';
      if (!(!ctx.multi && !ctx.liar && !ctx.wall)) return '[D] 局部计数网络仅适用于普通线索';
      // 完整“名额传播”长卡已按要求删除：生产不再生成无 focus 的网络步，校验也拒绝重放。
      // 仅保留带 focus 的单锚点原子步（先定格一颗锚点雷，再由结构算子收口）。
      if (!Number.isInteger(rule.focus))
        return '[D] 完整名额传播算子已移除，请改用原子配对/容量算子';
      const insp = inspectDominoLocalNetwork(N, st, clues, adj, rule.target);
      if (!insp) return '[D] 局部计数网络不成立或规模超出可重算上限';
      const canon = x => JSON.stringify(x);
      if (!sameCells(Array.isArray(rule.region) ? rule.region : [], insp.region)) return '[D] 网络区域与盘面重算不符';
      if (!sameCells(Array.isArray(rule.seed) ? rule.seed : [], insp.seed)) return '[D] 网络种子与盘面重算不符';
      if (canon(rule.groups || []) !== canon(insp.groups)) return '[D] 搭档组与盘面重算不符';
      if (canon(rule.clues || []) !== canon(insp.clues)) return '[D] 线索名额与盘面重算不符';
      if (canon(rule.caps || []) !== canon(insp.caps)) return '[D] 块上界与盘面重算不符';
      if (canon(rule.constraints || []) !== canon(insp.constraints)) return '[D] 计数约束与盘面重算不符';
      if (rule.solutions !== insp.solutions) return '[D] 网络枚举解数与重算不符';
      if (rule.target !== insp.target || !sameCells(rule.forcedMine || [], insp.forcedMine) ||
          !sameCells(rule.forcedSafe || [], insp.forcedSafe))
        return '[D] 网络恒定格见证与盘面重算不符';
      // 聚焦锚点步：只取网络中一颗恒定雷作为本步结论（用于先定格锚点、再做结构收口）。
      if (Number.isInteger(rule.focus)) {
        if (!insp.forcedMine.includes(rule.focus))
          return '[D] 聚焦锚点不在网络恒定雷集合中';
        if (rule.closure && (rule.closure.mine !== rule.focus || rule.closure.target !== rule.target))
          return '[D] 聚焦闭包见证与锚点/目标不符';
        if (!sameCountConclusions([{ cell: rule.focus, val: MINE }], concl))
          return '[D] 聚焦步结论必须恰为锚点必雷';
        return null;
      }
      const expected = [
        ...insp.forcedMine.map(cell => ({ cell, val: MINE })),
        ...insp.forcedSafe.map(cell => ({ cell, val: SAFE })),
      ].sort((a, b) => a.cell - b.cell);
      if (!sameCountConclusions(expected, concl)) return '[D] 网络恒定格结论与重算不符';
      return null;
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
    if (rule.type === 'conn-gate-quota') {
      const error = validateConnGateQuotaRule(rule, ctx, st);
      if (error) return error;
      const goalCell = Number.isInteger(rule.target) ? rule.target : rule.core[0];
      if (concl.length !== 1 || concl[0].cell !== goalCell || concl[0].val !== MINE) {
        return '结论应为公共核目标格必为雷';
      }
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

  // 目标定向入口：只取 domino-quota-overflow 中直接定格 goal 的一步，供 check_pattern
  // 等生产入口复用与主搜索相同的生成器/校验器。
  function proveDominoQuotaOverflowGoal(ctx, st, goal) {
    const step = createLocalRules(ctx).capacityCandidates(st)
      .find(s => s.rule?.type === 'domino-quota-overflow' &&
        s.conclusions.some(c => c.cell === goal.cell && c.val === goal.value));
    return step ? { assume: null, direct: true, steps: [step] } : null;
  }

  function proveDominoSharedPartnerGoal(ctx, st, goal) {
    const step = createLocalRules(ctx).capacityCandidates(st)
      .find(s => s.rule?.type === 'domino-shared-partner-safe' &&
        s.conclusions.some(c => c.cell === goal.cell && c.val === goal.value));
    return step ? { assume: null, direct: true, steps: [step] } : null;
  }

  function proveDominoPathShieldGoal(ctx, st, goal) {
    const rules = createLocalRules({ ...ctx, target: goal });
    const step = rules.next(st, false, true);
    if (step?.rule?.type === 'domino-path-shield-safe' &&
        step.conclusions.some(c => c.cell === goal.cell && c.val === goal.value))
      return { assume: null, direct: true, steps: [step] };
    return null;
  }

  function proveDominoRunTwoSealGoal(ctx, st, goal) {
    const rules = createLocalRules({ ...ctx, target: goal });
    const step = rules.next(st, false, true);
    if (step?.rule?.type === 'domino-run-two-seal-safe' &&
        step.conclusions.some(c => c.cell === goal.cell && c.val === goal.value))
      return { assume: null, direct: true, steps: [step] };
    return null;
  }

  // [D-PC] 多步正向链：配对容量定格中间雷 -> 三格块排空 -> 搭档唯一定格目标。
  // 与主搜索共用同一个 next 优先级与提交循环，check_pattern 不替它挑组合。
  function proveDominoPartnerCapChainGoal(ctx, st, goal) {
    const rules = createLocalRules({ ...ctx, target: goal });
    const work = st.slice();
    const steps = [];
    for (let i = 0; i < 8; i++) {
      const step = rules.next(work, false, true);
      if (!step || step.kind !== 'derive' || !Array.isArray(step.conclusions)) return null;
      steps.push(step);
      for (const c of step.conclusions) {
        if (work[c.cell] !== UNK && work[c.cell] !== c.val) return null;
        work[c.cell] = c.val;
      }
      if (work[goal.cell] === goal.value) return { assume: null, direct: true, steps };
    }
    return null;
  }

  return { createLocalRules, verifyDerive, verifyConflict, inspectDominoQuotaOverflow,
    proveDominoQuotaOverflowGoal, proveDominoSharedPartnerGoal, proveDominoPathShieldGoal,
    proveDominoRunTwoSealGoal, proveDominoPartnerCapChainGoal, findConnGateQuotaStep,
    validateConnGateQuotaRule };
});
