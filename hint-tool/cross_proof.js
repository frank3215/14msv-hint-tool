/*
 * [X] 十字线变体的直接证明算子。
 *
 * 语义（与 engine.crossRegion 一致）：每条线索以自身为中心，统计横、纵四个
 * 方向各延伸 reach（默认 2）格的十字线上的普通雷数，系数恒为 +1；边界裁剪，
 * 线索格本身计入区域（它是已翻开的安全格）。
 *
 * 本模块只做“共享掩码 × 区域组”的组计数推理：
 *   - x-clue-fill  单条线索：十字线上的未知格只有一个组，计数被可行约束钉到
 *                  0（全空）或满额（全雷）时定格；
 *   - x-network    两条及以上线索的十字线网络（含双线索共享臂段、多线索网络），
 *                  可联立 [R] 总雷数的“外部组”；按“被哪些线索的十字线看到”
 *                  把未知格分组，组计数 CSP 求所有可行解中恒定为 0/满额的组。
 *
 * 发现器与校验器共用纯函数；校验器始终从 ctx/st 独立重新分解、重新做区间
 * 剪枝与可行性判定，不采信证书自报的分组或结论。组内格子在同一组约束下对称，
 * 枚举的是“组计数”而不是逐格掩码；枚举只用于重放校验，不进入图卡文案。
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintCrossProof = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const MINE = 1, SAFE = 0, UNK = -1;
  const RULE_FILL = 'x-clue-fill';
  const RULE_NETWORK = 'x-network';
  const WIKI_ANCHOR = 'x-cross-line';

  // 组计数可行性搜索的资源保护。超过预算一律 fail-closed（放弃该候选），
  // 绝不在证据不足时定格。
  const FORCE_NODE_CAP = 60000;
  const EXTREME_NODE_CAP = 300000;
  const SUBSET_MAX_K = 16;
  const SUBSET_MAX_COMBOS = 120000;
  const SOLVE_DEADLINE_MS = 2500;
  // 线索数达到该阈值且存在前置钉定组时，把网络拆成 2..4 张有序卡片。
  const STAGE_CLUES = 6;
  const MAX_CARDS = 4;
  // 简单小核优先枚举：8×8 最多 33 条线索，C(33,4)=40920 可完整枚举；
  // k=5 起组合数陡增（C(33,5)=237336、C(33,8)=13.9M），只做有界快试，
  // 深核交给多项式的 global shot + 反向贪心与结构引导。
  const FAST_MAX_K = 4;
  const FAST_PER_K_COMBOS = 60000;
  // 深核兜底枚举的每 k 组合预算：超预算只跳过该 k，绝不终止更大 k/global 路径。
  const DEEP_PER_K_COMBOS = SUBSET_MAX_COMBOS;
  // 反向贪心的候选删除检查上限。k<=33 时一轮删除 O(k)、至多 k 轮，O(k^2) 量级。
  const SHRINK_MAX_CHECKS = 1200;
  // 核线索数达到该值时，文案明确标注为需要联立大量线索的“全局网络长证”。
  const LONG_NETWORK_K = 12;

  // 组属主掩码一律用 BigInt：JS 位运算只有 32 位，线索序号 >=31 时 1<<i
  // 会回绕/碰撞（实测 33 线索盘踩到）。证书里的掩码仍尽量写成 number，
  // 只有超过 31 位时才序列化为十进制字符串，旧 number 证书照常接受。
  const MASK_OUTSIDE = -1n;
  function bitAt(i) { return 1n << BigInt(i); }
  function maskHas(mask, i) {
    const m = typeof mask === 'bigint' ? mask : BigInt(mask);
    return (m & bitAt(i)) !== 0n;
  }
  function maskToCert(mask) {
    if (mask === MASK_OUTSIDE) return -1;
    if (mask >= 0n && mask <= 0x7fffffffn) return Number(mask);
    return mask.toString();
  }
  function certMaskEquals(certMask, modelMask) {
    if (typeof certMask === 'bigint' || typeof modelMask === 'bigint') {
      let a;
      try { a = BigInt(certMask); } catch (_) { return false; }
      return a === modelMask;
    }
    return certMask === modelMask;
  }

  function cellLabel(N, cell) {
    return '(' + (Math.floor(cell / N) + 1) + ',' + (cell % N + 1) + ')';
  }

  function sortCells(cells) { return cells.slice().sort((a, b) => a - b); }

  function clueReach(ctx, ref) {
    const r = ref && Number.isInteger(ref.reach) ? ref.reach
      : ctx && Number.isInteger(ctx.reach) ? ctx.reach : 2;
    return r > 0 ? r : 2;
  }

  function regionOf(N, ctx, ref) {
    return E.crossRegion(N, ref.cell, clueReach(ctx, ref));
  }

  // 把规则里的线索引用解析为证据中的线索（格与值必须一致）。
  function resolveClues(ctx, refs) {
    const evidence = (ctx && ctx.clues) || [];
    const out = [];
    for (const ref of refs || []) {
      if (!ref || !Number.isInteger(ref.cell)) return null;
      const c = evidence.find(x => x.cell === ref.cell && x.value === ref.value);
      if (!c) return null;
      out.push({ cell: c.cell, value: c.value, reach: clueReach(ctx, c) });
    }
    return out;
  }

  function countKnownMines(N, st) {
    let m = 0;
    for (let i = 0; i < N * N; i++) if (st[i] === MINE) m++;
    return m;
  }

  /**
   * 分解：每条线索的十字线区域 -> 已知雷固定贡献 fixed[i]；未知格按
   * “被哪些线索看到”的位掩码分组（系数全 +1，不需要颜色维度）。
   * total 非空时，线索并集之外的未知格合成一个外部组（mask=-1），并增加
   * 一条总额等式。返回的模型是 CSP 的唯一事实来源。
   */
  function buildModel(N, st, refs, total, ctx) {
    const k = refs.length;
    const reach = clueReach(ctx, refs[0] || {});
    const lists = refs.map(r => regionOf(N, ctx, r));
    const fixed = new Array(k).fill(0);
    const maskOf = new Map();
    let ok = true;
    for (let i = 0; i < k; i++) {
      for (const x of lists[i]) {
        if (st[x] === MINE) fixed[i]++;
        else if (st[x] === UNK) maskOf.set(x, (maskOf.get(x) || 0n) | bitAt(i));
      }
      const need = refs[i].value - fixed[i];
      if (need < 0) ok = false;
    }
    const groupMap = new Map();
    for (const [cell, mask] of maskOf) {
      let g = groupMap.get(mask);
      if (!g) { g = { mask, outside: false, cells: [] }; groupMap.set(mask, g); }
      g.cells.push(cell);
    }
    const groups = [...groupMap.values()]
      .map(g => ({ mask: g.mask, outside: false, cells: sortCells(g.cells) }))
      .sort((a, b) => (a.mask < b.mask ? -1 : a.mask > b.mask ? 1 : a.cells[0] - b.cells[0]));

    const union = sortCells([...maskOf.keys()]);
    const unionSet = new Set(union);
    const knownMines = countKnownMines(N, st);
    let outside = [];
    let totalNeed = null;
    if (total != null) {
      outside = sortCells(Array.from({ length: N * N }, (_, i) => i)
        .filter(i => st[i] === UNK && !unionSet.has(i)));
      groups.push({ mask: MASK_OUTSIDE, outside: true, cells: outside });
      totalNeed = total - knownMines;
      if (totalNeed < 0 || totalNeed > N * N - knownMines) ok = false;
    }

    const eqs = [];
    for (let i = 0; i < k; i++) {
      const vars = [];
      for (let gi = 0; gi < groups.length; gi++) {
        if (!groups[gi].outside && (groups[gi].mask & bitAt(i)) !== 0n) vars.push(gi);
      }
      eqs.push({ vars, d: refs[i].value - fixed[i], clue: i });
    }
    if (total != null) {
      eqs.push({ vars: groups.map((_, gi) => gi), d: totalNeed, total: true });
    }

    const cellGroup = new Map();
    groups.forEach((g, gi) => { for (const c of g.cells) cellGroup.set(c, gi); });
    return { ok, k, groups, eqs, fixed, lists, union, outside, knownMines, total, totalNeed, cellGroup, reach };
  }

  /**
   * 区间剪枝 + 回溯的可行性判定。bound 可把某个组的计数钉在 [lo,hi]。
   * 返回 true/false；预算耗尽返回 'cap'（调用方必须放弃该候选）。
   */
  function feasible(model, bound, nodeCap) {
    const G = model.groups.length;
    const cap = nodeCap || FORCE_NODE_CAP;
    const lo = new Array(G).fill(0);
    const hi = model.groups.map(g => g.cells.length);
    if (bound) {
      lo[bound.g] = Math.max(lo[bound.g], bound.lo);
      hi[bound.g] = Math.min(hi[bound.g], bound.hi);
      if (lo[bound.g] > hi[bound.g]) return false;
    }
    let nodes = 0;

    function propagate() {
      let changed = true;
      while (changed) {
        changed = false;
        for (const e of model.eqs) {
          let sL = 0, sH = 0;
          for (const g of e.vars) { sL += lo[g]; sH += hi[g]; }
          if (e.d < sL || e.d > sH) return false;
          for (const g of e.vars) {
            const nl = Math.max(lo[g], e.d - (sH - hi[g]));
            const nh = Math.min(hi[g], e.d - (sL - lo[g]));
            if (nl > hi[g] || nh < lo[g]) return false;
            if (nl > lo[g]) { lo[g] = nl; changed = true; }
            if (nh < hi[g]) { hi[g] = nh; changed = true; }
          }
        }
      }
      return true;
    }

    function dfs() {
      if (++nodes > cap) return 'cap';
      if (!propagate()) return false;
      let pick = -1, best = Infinity;
      for (let g = 0; g < G; g++) {
        const d = hi[g] - lo[g];
        if (d > 0 && d < best) { best = d; pick = g; }
      }
      if (pick < 0) return true;
      const sLo = lo.slice(), sHi = hi.slice();
      for (let v = lo[pick]; v <= hi[pick]; v++) {
        lo[pick] = hi[pick] = v;
        const r = dfs();
        for (let g = 0; g < G; g++) { lo[g] = sLo[g]; hi[g] = sHi[g]; }
        if (r === true) return true;
        if (r === 'cap') return 'cap';
      }
      return false;
    }
    return dfs();
  }

  // 判定目标格所在组是否被钉到唯一容量端点。返回 0/1/'cap'/null。
  function targetForce(model, cell, cap) {
    const gi = model.cellGroup.get(cell);
    if (gi == null) return null;
    const s = model.groups[gi].cells.length;
    if (s === 0) return null;
    const notFull = feasible(model, { g: gi, lo: 0, hi: s - 1 }, cap);
    const notEmpty = feasible(model, { g: gi, lo: 1, hi: s }, cap);
    if (notFull === 'cap' || notEmpty === 'cap') return 'cap';
    if (notFull === false && notEmpty === true) return 1; // 必须满额 -> 目标为雷
    if (notEmpty === false && notFull === true) return 0; // 必须为 0 -> 目标为空
    return null;
  }

  // 求所有被钉到 0/满额的组（用于构造证书的全部钉定组）。
  // 返回 pins 数组；预算耗尽返回 null。
  function extremePins(model) {
    const pins = [];
    for (let gi = 0; gi < model.groups.length; gi++) {
      const s = model.groups[gi].cells.length;
      if (s === 0) continue;
      const notFull = feasible(model, { g: gi, lo: 0, hi: s - 1 }, EXTREME_NODE_CAP);
      const notEmpty = feasible(model, { g: gi, lo: 1, hi: s }, EXTREME_NODE_CAP);
      if (notFull === 'cap' || notEmpty === 'cap') return null;
      if (notFull === false && notEmpty === true) pins.push({ g: gi, count: s, val: MINE });
      else if (notEmpty === false && notFull === true) pins.push({ g: gi, count: 0, val: SAFE });
    }
    return pins;
  }

  function applyConclusions(st, step) {
    for (const c of step.conclusions) st[c.cell] = c.val;
  }

  function toConclusions(pins, model) {
    const out = [];
    for (const p of pins) for (const cell of model.groups[p.g].cells) out.push({ cell, val: p.val });
    out.sort((a, b) => a.cell - b.cell);
    return out;
  }

  function makeStep(type, rule, conclusions) {
    return { kind: 'derive', rule: { type, ...rule }, conclusions };
  }

  // ---------- 目标连通组件 ----------

  // 两条线索若在当前状态共享一个未知十字线格，其组计数变量耦合。
  // 从所有看得到目标的线索 BFS，得到目标相关连通组件。
  function connectedComponent(ctx, st, goalCell) {
    const N = ctx.N;
    const clues = allClues(ctx);
    // [R] 总雷数等式把所有未知格组联进同一条守恒式：只要联立总额，
    // 任意线索都经总额与其余线索耦合（簇 I/II 的私有段两两不相交、
    // 目标在所有十字线外时也如此）。此时整个线索集就是一个组件。
    if (ctx.total != null) return clues;
    const regions = clues.map(c => regionOf(N, ctx, c));
    const sees = clues.map((c, i) => regions[i].includes(goalCell));
    const unknownSets = regions.map(list => new Set(list.filter(x => st[x] === UNK)));
    const adj = clues.map(() => []);
    for (let i = 0; i < clues.length; i++) {
      for (let j = i + 1; j < clues.length; j++) {
        let shared = false;
        for (const x of unknownSets[i]) if (unknownSets[j].has(x)) { shared = true; break; }
        if (shared) { adj[i].push(j); adj[j].push(i); }
      }
    }
    const seen = new Set();
    const stack = [];
    clues.forEach((c, i) => { if (sees[i]) { seen.add(i); stack.push(i); } });
    while (stack.length) {
      const u = stack.pop();
      for (const v of adj[u]) if (!seen.has(v)) { seen.add(v); stack.push(v); }
    }
    return [...seen].sort((a, b) => a - b).map(i => clues[i]);
  }

  function allClues(ctx) {
    return (ctx && ctx.clues || []).filter(c => c && Number.isInteger(c.cell) && Number.isInteger(c.value));
  }

  // 惰性组合生成器：逐组产出，调用方可以在任意预算点停止，避免一次性
  // 构造 C(n,k) 个数组（C(33,8) 达 13.9M，eager 会造成百 MB 内存尖峰）。
  function* combosOf(items, k) {
    const n = items.length;
    if (k === 0) { yield []; return; }
    if (k > n || k < 0) return;
    const pos = Array.from({ length: k }, (_, i) => i);
    for (;;) {
      yield pos.map(i => items[i]);
      let j = k - 1;
      while (j >= 0 && pos[j] === n - k + j) j--;
      if (j < 0) return;
      pos[j]++;
      for (let t = j + 1; t < k; t++) pos[t] = pos[t - 1] + 1;
    }
  }

  function clueNeed(ctx, st, ref) {
    const region = regionOf(ctx.N, ctx, ref);
    let fixed = 0;
    for (const x of region) if (st[x] === MINE) fixed++;
    return ref.value - fixed;
  }

  // 用一组候选线索重放生产 CSP，判定目标是否被钉到指定值。
  // 返回 true/false；预算耗尽按 false（放弃该候选，绝不臆断）。
  function goalHolds(ctx, st, goal, refs, useTotal, deadline, cap) {
    if (deadline && Date.now() > deadline) return false;
    const total = useTotal ? ctx.total : null;
    const model = buildModel(ctx.N, st, refs, total, ctx);
    if (!model.ok) return false;
    const force = targetForce(model, goal.cell, cap || FORCE_NODE_CAP);
    if (force === 'cap' || force === null) return false;
    return force === goal.val;
  }

  function splitClueLists(ctx, st, goal) {
    const clues = allClues(ctx);
    const component = connectedComponent(ctx, st, goal.cell);
    const compCells = new Set(component.map(c => c.cell));
    const rest = clues.filter(c => !compCells.has(c.cell));
    // 组件在前、其余在后；子集枚举按这个顺序取组合。
    return { clues, component, ordered: component.concat(rest) };
  }

  /**
   * 逐 k 惰性枚举。perKCap 到达时只跳过当前 k（continue 更大的 k），
   * 只有墙钟 deadline 到达才整体停止——修复旧实现一个 k 触顶就
   * return null、连更大 k 与全量兜底都不可达的缺陷。
   */
  function enumeratePhases(ctx, st, goal, phases, minK, maxK, perKCap, deadline, fullFallback) {
    const total = ctx.total == null ? null : ctx.total;
    for (const phase of phases) {
      const list = phase.list || [];
      if (!list.length) continue;
      const upper = Math.min(list.length, maxK);
      for (let k = Math.max(0, minK); k <= upper; k++) {
        if (deadline && Date.now() > deadline) return null;
        let seen = 0;
        for (const combo of combosOf(list, k)) {
          if (++seen > perKCap) break; // 本 k 组合预算用尽：跳过该 k
          if (deadline && Date.now() > deadline) return null;
          // 不带 total 先试；需要 total 时再联立总额。
          let win = trySet(ctx, st, goal, combo, false, deadline);
          if (win) return win;
          if (total != null) {
            win = trySet(ctx, st, goal, combo, true, deadline);
            if (win) return win;
          }
        }
      }
      // 组件/全量线索整体兜底一次（不受 per-k 组合上限裁剪）。
      if (fullFallback && !phase.allowRest) {
        const win = trySet(ctx, st, goal, list, false, deadline) ||
          (total != null ? trySet(ctx, st, goal, list, true, deadline) : null);
        if (win) return win;
      }
    }
    return null;
  }

  // 旧入口：保留“k 递增 + 组件优先”的对外语义，内部改为惰性 + per-k 预算。
  function findWinningSet(ctx, st, goal, deadline) {
    const { component, ordered } = splitClueLists(ctx, st, goal);
    if (!allClues(ctx).length) {
      if (ctx.total == null) return null;
      return trySet(ctx, st, goal, [], true, deadline);
    }
    const phases = [
      { list: component, allowRest: false },
      { list: ordered, allowRest: true },
    ];
    return enumeratePhases(ctx, st, goal, phases, 0, SUBSET_MAX_K, DEEP_PER_K_COMBOS, deadline, true);
  }

  // 反向删除贪心的一种确定性顺序。所有顺序都只决定删除尝试次序，
  // 每一次删除是否被接受一律由生产 CSP 重放决定。
  function shrinkWithOrder(ctx, st, goal, refs0, useTotal, deadline, budget, orderFn) {
    let cur = refs0.slice();
    let changed = true;
    while (changed) {
      changed = false;
      if (budget.checks >= SHRINK_MAX_CHECKS || (deadline && Date.now() > deadline)) break;
      const order = orderFn(cur);
      for (const i of order) {
        if (budget.checks >= SHRINK_MAX_CHECKS || (deadline && Date.now() > deadline)) break;
        budget.checks++;
        const trial = cur.slice(0, i).concat(cur.slice(i + 1));
        if (goalHolds(ctx, st, goal, trial, useTotal, deadline)) {
          cur = trial;
          changed = true;
          break; // 列表已变，按新顺序重新扫一轮
        }
      }
    }
    return cur;
  }

  // 结构引导的簇 I 核抽取：在“未知臂段两两不相交”的线索独立集里找
  // Σ 剩余需求 == 总额剩余名额 的集合。子集和本身指数级，这里用带
  // 和/冲突剪枝的有界 DFS（节点与 CSP 检查都有上限），且每个候选都
  // 重新过生产 CSP；找不到就回退贪心核，正确性不依赖搜索完备性。
  const QUOTA_DFS_MAX_NODES = 20000;
  const QUOTA_DFS_MAX_CHECKS = 200;
  function findQuotaCore(ctx, st, goal, deadline, all) {
    if (ctx.total == null || !all.length) return null;
    const N = ctx.N;
    const knownMines = countKnownMines(N, st);
    const targetNeed = ctx.total - knownMines;
    if (!Number.isInteger(targetNeed) || targetNeed < 0) return null;
    const infos = [];
    for (const ref of all) {
      const region = regionOf(N, ctx, ref);
      let fixed = 0;
      const unknown = [];
      for (const x of region) {
        if (st[x] === MINE) fixed++;
        else if (st[x] === UNK) unknown.push(x);
      }
      const need = ref.value - fixed;
      if (need >= 0 && need <= unknown.length && need > 0) {
        infos.push({ ref, need, set: new Set(unknown) });
      }
    }
    const n = infos.length;
    if (n < 1) return null;
    let conflict = new Array(n).fill(0n);
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      let shared = false;
      for (const x of infos[i].set) if (infos[j].set.has(x)) { shared = true; break; }
      if (shared) { conflict[i] |= bitAt(j); conflict[j] |= bitAt(i); }
    }
    const suffix = new Array(n + 1).fill(0);
    for (let i = n - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + infos[i].need;

    let nodes = 0, checks = 0;
    let best = null;
    const chosen = [];
    function consider() {
      if (checks++ >= QUOTA_DFS_MAX_CHECKS) return;
      if (deadline && Date.now() > deadline) return;
      const refs = chosen.map(i => infos[i].ref);
      const win = trySet(ctx, st, goal, refs, true, deadline);
      if (win && (!best || refs.length < best.refs.length)) best = win;
    }
    function dfs(i, sum, mask) {
      if (best && best.refs.length === 1) return;
      if (++nodes > QUOTA_DFS_MAX_NODES || checks >= QUOTA_DFS_MAX_CHECKS) return;
      if (deadline && Date.now() > deadline) return;
      if (sum === targetNeed) { consider(); return; }
      if (i >= n || sum > targetNeed) return;
      if (sum + suffix[i] < targetNeed) return;
      // 包含当前线索（不与已选冲突）。
      if ((mask & bitAt(i)) === 0n && sum + infos[i].need <= targetNeed) {
        chosen.push(i);
        dfs(i + 1, sum + infos[i].need, mask | conflict[i] | bitAt(i));
        chosen.pop();
      }
      // 不包含。
      dfs(i + 1, sum, mask);
    }
    dfs(0, 0, 0n);
    return best;
  }

  /**
   * 全局 shot + 反向贪心缩核（多项式快路径）。
   * 先用全部可见线索（total 可用则联立）做一次端点判定；命中后用多种
   * 确定性删除顺序各缩一次，取最小的“不可再删且可校验”核。不承诺全局
   * 最小，只承诺核可被公共校验器重放且明显更短。
   */
  function findGlobalCore(ctx, st, goal, deadline, all) {
    if (!all.length) {
      return ctx.total != null ? trySet(ctx, st, goal, [], true, deadline) : null;
    }
    const modes = ctx.total != null ? [true, false] : [false];
    const budget = { checks: 0 };
    let best = null;
    for (const useTotal of modes) {
      if (deadline && Date.now() > deadline) break;
      if (!goalHolds(ctx, st, goal, all, useTotal, deadline)) continue;
      const needOf = new Map();
      for (const r of all) needOf.set(r.cell, clueNeed(ctx, st, r));
      const orderFns = [
        cur => cur.map((_, i) => i).reverse(),
        cur => cur.map((_, i) => i),
        cur => cur.map((_, i) => i).sort((a, b) =>
          (needOf.get(cur[b].cell) - needOf.get(cur[a].cell)) || (cur[a].cell - cur[b].cell)),
        cur => cur.map((_, i) => i).sort((a, b) =>
          (needOf.get(cur[a].cell) - needOf.get(cur[b].cell)) || (cur[a].cell - cur[b].cell)),
      ];
      let modeBest = null;
      for (const orderFn of orderFns) {
        if (budget.checks >= SHRINK_MAX_CHECKS || (deadline && Date.now() > deadline)) break;
        const core = shrinkWithOrder(ctx, st, goal, all, useTotal, deadline, budget, orderFn);
        const win = trySet(ctx, st, goal, core, useTotal, deadline);
        if (win && (!modeBest || core.length < modeBest.refs.length)) modeBest = win;
      }
      if (modeBest && (!best || modeBest.refs.length < best.refs.length ||
          (modeBest.refs.length === best.refs.length && useTotal && !best.useTotal))) {
        best = modeBest;
      }
    }
    // 结构引导：簇 I 的“私有段定额占满”核可能比单删除贪心更小（路径依赖），
    // 用有界 DFS 补一次；任何候选仍由上面的 trySet 生产 CSP 背书。
    if (ctx.total != null && !(deadline && Date.now() > deadline)) {
      const quota = findQuotaCore(ctx, st, goal, deadline, all);
      if (quota && (!best || quota.refs.length < best.refs.length)) best = quota;
    }
    return best;
  }

  /**
   * 选核总管线：简单 k≤4 枚举优先（不被大卡抢占）→ 全局+贪心快路径 →
   * k≥5 惰性深搜兜底。任何阶段成功都返回带模型的可校验核。
   */
  function findProofCore(ctx, st, goal, deadline) {
    const { clues, component, ordered } = splitClueLists(ctx, st, goal);
    if (!clues.length) {
      return ctx.total != null ? trySet(ctx, st, goal, [], true, deadline) : null;
    }
    const phases = [{ list: component, allowRest: false }];
    const compKey = component.map(c => c.cell).join(',');
    const allKey = ordered.map(c => c.cell).join(',');
    if (allKey !== compKey) phases.push({ list: ordered, allowRest: true });

    let win = enumeratePhases(ctx, st, goal, phases, 0, FAST_MAX_K, FAST_PER_K_COMBOS, deadline, false);
    if (win) return win;

    win = findGlobalCore(ctx, st, goal, deadline, clues);
    if (win) return win;

    return enumeratePhases(ctx, st, goal, phases, FAST_MAX_K + 1, SUBSET_MAX_K,
      DEEP_PER_K_COMBOS, deadline, true);
  }

  function trySet(ctx, st, goal, refs, useTotal, deadline) {
    if (deadline && Date.now() > deadline) return null;
    const total = useTotal ? ctx.total : null;
    const model = buildModel(ctx.N, st, refs, total, ctx);
    if (!model.ok) return null;
    const force = targetForce(model, goal.cell, FORCE_NODE_CAP);
    if (force === 'cap') return null;
    if (force === goal.val) return { refs, useTotal, model };
    return null;
  }

  // ---------- 证书步骤构造 ----------

  function fillStep(ctx, st, ref) {
    const refs = resolveClues(ctx, [ref]);
    if (!refs) return null;
    const model = buildModel(ctx.N, st, refs, null, ctx);
    if (!model.ok) return null;
    const pins = extremePins(model);
    if (!pins) return null;
    const goalPin = pins.find(p => model.groups[p.g].cells.includes(ctx.targetCell));
    if (!goalPin) return null;
    const conclusions = toConclusions(pins, model);
    if (!conclusions.length) return null;
    const rule = { clue: refs[0] };
    return makeStep(RULE_FILL, rule, conclusions);
  }

  // 用指定线索集构造 x-network 步骤。pinKeys 可只声明部分钉定组（分卡用）；
  // 校验器仍从当前 st 独立重算全部可行域并逐条核对。
  function networkStep(ctx, st, refs, useTotal, pinKeys) {
    const resolved = resolveClues(ctx, refs);
    if (!resolved) return null;
    const total = useTotal ? ctx.total : null;
    const model = buildModel(ctx.N, st, resolved, total, ctx);
    if (!model.ok) return null;
    let pins = extremePins(model);
    if (!pins) return null;
    if (pinKeys) {
      const allow = new Set(pinKeys);
      pins = pins.filter(p => allow.has(model.groups[p.g].cells.join(',')));
    }
    if (!pins.length) return null;
    const conclusions = toConclusions(pins, model);
    if (!conclusions.length) return null;
    const rule = {
      clues: resolved.map(r => ({ cell: r.cell, value: r.value })),
      total: total == null ? null : total,
      groups: model.groups.map(g => ({ mask: maskToCert(g.mask), outside: !!g.outside, cells: g.cells })),
      fixed: model.fixed,
      pins: pins.map(p => ({ g: p.g, count: p.count })),
    };
    return makeStep(RULE_NETWORK, rule, conclusions);
  }

  // 复杂网络有序分卡：目标钉定组放最后一张，其余钉定组分成至多 MAX_CARDS-1
  // 个前置卡；每步在上一步结论落盘后的状态上独立重算。
  function buildStages(ctx, st0, goal, refs, useTotal, model0) {
    if (refs.length < STAGE_CLUES) return null;
    const pins0 = extremePins(model0);
    if (!pins0) return null;
    const goalPin = pins0.find(p => model0.groups[p.g].cells.includes(goal.cell) && p.val === goal.val);
    if (!goalPin) return null;
    const anchors = pins0.filter(p => p !== goalPin);
    let buckets;
    if (anchors.length + 1 <= MAX_CARDS) {
      buckets = anchors.map(p => [p]);
    } else {
      const nBuckets = MAX_CARDS - 1;
      buckets = Array.from({ length: nBuckets }, () => []);
      anchors.forEach((p, i) => buckets[Math.min(nBuckets - 1, Math.floor(i * nBuckets / anchors.length))].push(p));
    }
    buckets.push([goalPin]);
    const st = Int8Array.from(st0);
    const steps = [];
    for (const bucket of buckets) {
      if (!bucket.length) continue;
      const keys = bucket.map(p => model0.groups[p.g].cells.join(','));
      const step = networkStep(ctx, st, refs, useTotal, keys);
      if (!step) return null;
      steps.push(step);
      applyConclusions(st, step);
    }
    if (steps.length < 2 || st[goal.cell] !== goal.val) return null;
    return steps;
  }

  /**
   * 目标导向求解：找到最小可读约束集；单线索走 x-clue-fill，其余走
   * x-network；复杂网络拆 2..4 张有序卡。返回 {steps, st} 或 null。
   */
  function solveGoal(ctx, facts, target, options) {
    options = options || {};
    const st = Int8Array.from(facts);
    const goal = { cell: target.cell, val: target.value };
    if (st[goal.cell] !== UNK) return null;
    const deadline = options.deadline || (Date.now() + SOLVE_DEADLINE_MS);

    const win = findProofCore(ctx, st, goal, deadline);
    if (!win) return null;
    const { refs, useTotal, model } = win;

    // 单线索且不用 total：专用 x-clue-fill（零/满额单十字）。
    if (refs.length === 1 && !useTotal) {
      const step = fillStep({ ...ctx, targetCell: goal.cell }, st, refs[0]);
      if (step && step.conclusions.some(c => c.cell === goal.cell && c.val === goal.val)) {
        return { steps: [step], st: applyAndReturn(st, [step]) };
      }
    }

    // 簇 I/II 的配额闭合/等一星形状是“一张卡数完名额”的紧凑直接证明，
    // 单卡承载全部端点结论，不再拆成多卡；长网络仍走有序分卡。
    const story = detectStory(model);
    const compactShape = !!story && (story.kind === 'quota-fill' || story.kind === 'star-quota');

    // 复杂网络优先拆卡；失败则单卡兜底。
    if (!compactShape && refs.length >= STAGE_CLUES) {
      const staged = buildStages({ ...ctx, targetCell: goal.cell }, st, goal, refs, useTotal, model);
      if (staged && staged.length > 1) {
        const st2 = Int8Array.from(st);
        for (const s of staged) applyConclusions(st2, s);
        if (st2[goal.cell] === goal.val) return { steps: staged, st: st2 };
      }
    }
    const step = networkStep({ ...ctx, targetCell: goal.cell }, st, refs, useTotal, null);
    if (!step || !step.conclusions.some(c => c.cell === goal.cell && c.val === goal.val)) return null;
    const st2 = Int8Array.from(st);
    applyConclusions(st2, step);
    return { steps: [step], st: st2 };
  }

  function applyAndReturn(st, steps) {
    const out = Int8Array.from(st);
    for (const s of steps) applyConclusions(out, s);
    return out;
  }

  // ---------- 校验器：独立重算 ----------

  function validateConclusions(expected, concl, N) {
    if (!Array.isArray(concl) || !concl.length) return '步骤没有结论';
    if (concl.length !== expected.length) return '结论数量与独立重算结果不符';
    const sorted = concl.slice().sort((a, b) => a.cell - b.cell);
    for (let i = 0; i < expected.length; i++) {
      if (sorted[i].cell !== expected[i].cell || sorted[i].val !== expected[i].val)
        return '结论格或取值与独立重算不符';
    }
    for (const c of concl) {
      if (!Number.isInteger(c.cell) || c.cell < 0 || c.cell >= N * N || (c.val !== MINE && c.val !== SAFE))
        return '结论格式无效';
    }
    return null;
  }

  function sameCertGroups(cert, actual) {
    if (!Array.isArray(cert) || cert.length !== actual.length) return false;
    for (let i = 0; i < actual.length; i++) {
      const a = cert[i], b = actual[i];
      if (!a || !certMaskEquals(a.mask, b.mask) || !!a.outside !== !!b.outside) return false;
      if (!Array.isArray(a.cells) || a.cells.length !== b.cells.length) return false;
      for (let j = 0; j < b.cells.length; j++) if (a.cells[j] !== b.cells[j]) return false;
    }
    return true;
  }

  // 返回 null 表示通过；否则返回错误说明。
  function inspectRule(rule, ctx, st) {
    if (!rule || typeof rule.type !== 'string') return '缺少 X 算子类型';
    const N = ctx.N;
    if (rule.type === RULE_FILL) {
      const refs = resolveClues(ctx, [rule.clue]);
      if (!refs) return 'x-clue-fill：线索不在证据中';
      const model = buildModel(N, st, refs, null, ctx);
      if (!model.ok) return 'x-clue-fill：线索约束与盘面矛盾';
      const pins = extremePins(model);
      if (!pins) return 'x-clue-fill：可行域重算超出预算，无法确认';
      // 单线索只有一个未知组；证书必须声明该组的唯一端点。
      const expected = toConclusions(pins, model);
      if (!expected.length) return 'x-clue-fill：该线索当前不能定格任何格';
      return validateConclusions(expected, rule.__conclusions, N);
    }
    if (rule.type === RULE_NETWORK) {
      if (!Array.isArray(rule.clues)) return 'x-network：需要线索清单';
      if (rule.clues.length === 0 && rule.total == null)
        return 'x-network：无线索时必须联立总雷数';
      const refs = resolveClues(ctx, rule.clues);
      if (!refs) return 'x-network：引用线索不在证据中';
      if (refs.some((r, i) => r.cell !== (rule.clues[i] || {}).cell || r.value !== (rule.clues[i] || {}).value))
        return 'x-network：线索引用与证据不符';
      if (new Set(refs.map(r => r.cell)).size !== refs.length) return 'x-network：线索重复';
      const useTotal = rule.total != null;
      if (useTotal && (ctx.total == null || rule.total !== ctx.total))
        return 'x-network：总雷数与证据不符';
      if (!useTotal && ctx.total != null && rule.total !== null && rule.total !== undefined)
        return 'x-network：总额字段无效';
      const total = useTotal ? ctx.total : null;
      const model = buildModel(N, st, refs, total, ctx);
      if (!model.ok) return 'x-network：约束与盘面事实矛盾';
      if (!sameCertGroups(rule.groups, model.groups))
        return 'x-network：共享掩码分组与独立重算不符';
      if (!Array.isArray(rule.fixed) || rule.fixed.length !== model.fixed.length ||
          rule.fixed.some((f, i) => f !== model.fixed[i]))
        return 'x-network：已知雷固定贡献与独立重算不符';
      // 先确认模型本身可行。
      const base = feasible(model, null, EXTREME_NODE_CAP);
      if (base === 'cap') return 'x-network：可行域重算超出预算，无法确认';
      if (base === false) return 'x-network：线索约束不可行';
      if (!Array.isArray(rule.pins) || !rule.pins.length) return 'x-network：缺少钉定组清单';

      const declared = [];
      for (const cp of rule.pins) {
        if (!Number.isInteger(cp.g) || cp.g < 0 || cp.g >= model.groups.length)
          return 'x-network：钉定组索引无效';
        const g = model.groups[cp.g];
        const s = g.cells.length;
        if (cp.count !== 0 && cp.count !== s)
          return 'x-network：只能定格容量端点（0 或满额）的组';
        // 独立重算该组是否在全部可行解中恒定为声明端点。
        const notFull = feasible(model, { g: cp.g, lo: 0, hi: s - 1 }, EXTREME_NODE_CAP);
        const notEmpty = feasible(model, { g: cp.g, lo: 1, hi: s }, EXTREME_NODE_CAP);
        if (notFull === 'cap' || notEmpty === 'cap') return 'x-network：钉定组重算超出预算';
        const forcedMine = notFull === false && notEmpty === true;
        const forcedSafe = notEmpty === false && notFull === true;
        if (cp.count === s && !forcedMine) return 'x-network：满额钉定不被全部可行解支持';
        if (cp.count === 0 && !forcedSafe) return 'x-network：零额钉定不被全部可行解支持';
        if ((cp.count !== 0 && cp.count !== s) || (!forcedMine && !forcedSafe))
          return 'x-network：钉定组不是可行域中的唯一容量端点';
        declared.push(cp);
      }
      const expected = [];
      for (const cp of declared) for (const cell of model.groups[cp.g].cells)
        expected.push({ cell, val: cp.count === 0 ? SAFE : MINE });
      expected.sort((a, b) => a.cell - b.cell);
      const err = validateConclusions(expected, rule.__conclusions, N);
      if (err) return 'x-network：' + err;
      return null;
    }
    return '未知 X 算子类型 ' + rule.type;
  }

  function verifyStep(ctx, step, st) {
    if (!step || step.kind !== 'derive' || !step.rule) return 'X 算子步骤格式无效';
    const rule = { ...step.rule, __conclusions: step.conclusions };
    return inspectRule(rule, ctx, st);
  }

  // ---------- 人类可读叙述（HTML 图卡与纯文本共用） ----------

  function cn(N, cells) { return cells.map(c => cellLabel(N, c)).join('、'); }

  function badge(i) { return ['①', '②', '③', '④', '⑤', '⑥', '⑦', '⑧', '⑨', '⑩'][i] || String(i + 1); }

  // ---------- 结构形状识别（只影响选核偏好与文案；结论仍由 x-network 背书） ----------

  const WIKI_QUOTA = { anchor: 'x-quota-fill', label: '私有臂段定额占满' };
  const WIKI_STAR = { anchor: 'x-exactly-one-star', label: '等一星簇与名额夹逼' };

  function ownersOfGroup(g, k) {
    const owners = [];
    for (let i = 0; i < k; i++) if (!g.outside && maskHas(g.mask, i)) owners.push(i);
    return owners;
  }

  function letterFor(n) {
    return String.fromCharCode(65 + (n % 26)) + (n >= 26 ? String(Math.floor(n / 26)) : '');
  }

  // 簇 I：每条线索在所选线索集内只有一个“单属主私有段”，剩余需求全部
  // 落在该段；各段定额之和恰等于总额剩余名额 -> 段外未知格全空。
  function detectQuotaStory(model, pins) {
    if (model.total == null || model.k < 1) return null;
    const k = model.k;
    const segments = [];
    let sumD = 0;
    for (let i = 0; i < k; i++) {
      const eq = model.eqs[i];
      if (!eq || eq.vars.length !== 1) return null;
      const gi = eq.vars[0];
      const g = model.groups[gi];
      if (!g || g.outside || g.mask !== bitAt(i)) return null;
      if (!Number.isInteger(eq.d) || eq.d < 0 || eq.d > g.cells.length) return null;
      segments.push({ gi, cells: g.cells, d: eq.d });
      sumD += eq.d;
    }
    if (sumD !== model.totalNeed) return null;
    // 段外只剩总额外部组（无线索拥有的组不可能存在）；它必须被独立重算钉为 0。
    const privateGi = new Set(segments.map(s => s.gi));
    const rest = model.groups.map((g, gi) => ({ g, gi })).filter(x => !privateGi.has(x.gi));
    if (!rest.length) return null;
    const zeroPins = new Set((pins || []).filter(p => p.count === 0).map(p => p.g));
    for (const { gi, g } of rest) {
      if (g.cells.length > 0 && !zeroPins.has(gi)) return null;
    }
    const groups = segments.map(s => ({ cells: s.cells, d: s.d, role: 'private' }));
    for (const { g } of rest) if (g.cells.length) groups.push({ cells: g.cells, d: 0, role: g.outside ? 'outside' : 'rest' });
    const letterMap = new Map();
    const legend = [];
    groups.forEach((grp, idx) => {
      const label = letterFor(idx);
      grp.label = label;
      legend.push({ label, cells: grp.cells });
      for (const c of grp.cells) letterMap.set(c, label);
    });
    return {
      kind: 'quota-fill', wiki: WIKI_QUOTA, segments, sumD,
      totalNeed: model.totalNeed, knownMines: model.knownMines, total: model.total,
      rest, groups, letterMap, legend,
    };
  }

  // 簇 II：若干“单线索单组”的私有基数段 + 一个单格中心与 m 个叶段成对
  // 计数的星簇 + 容量有限的闭合余量格；总额守恒把中心夹到唯一端点。
  function detectStarStory(model, pins) {
    if (model.total == null || model.k < 2) return null;
    const k = model.k;
    const pinByGi = new Map((pins || []).map(p => [p.g, p]));

    // 基数段：线索等式只有一个变量，且该组只属于这条线索。
    const base = [];
    const classifiedGi = new Set();
    for (let i = 0; i < k; i++) {
      const eq = model.eqs[i];
      if (!eq || eq.vars.length !== 1) continue;
      const gi = eq.vars[0];
      const g = model.groups[gi];
      if (g && !g.outside && g.mask === bitAt(i) && eq.d >= 0 && eq.d <= g.cells.length) {
        base.push({ i, gi, d: eq.d, cells: g.cells });
        classifiedGi.add(gi);
      }
    }

    // 中心候选：被 >=2 条线索拥有，且每条相关线索等式恰为“中心 + 一个
    // 单属主叶段”两个变量。取叶线索最多的候选。
    let best = null;
    for (let gi = 0; gi < model.groups.length; gi++) {
      const g = model.groups[gi];
      if (g.outside || g.cells.length !== 1) continue;
      const owners = ownersOfGroup(g, k);
      if (owners.length < 2) continue;
      const starClues = [];
      let ok = true;
      for (const i of owners) {
        const eq = model.eqs[i];
        if (!eq || eq.vars.length !== 2) { ok = false; break; }
        const armGi = eq.vars.find(v => v !== gi);
        if (armGi == null) { ok = false; break; }
        const arm = model.groups[armGi];
        if (!arm || arm.outside || arm.mask !== bitAt(i)) { ok = false; break; }
        if (eq.d < 0 || eq.d > arm.cells.length + 1) { ok = false; break; }
        starClues.push({ i, armGi, d: eq.d, cells: arm.cells });
      }
      if (!ok || starClues.length < 2) continue;
      if (!best || starClues.length > best.starClues.length) best = { gi, center: g, starClues };
    }
    if (!best) return null;

    const { gi: centerGi, center, starClues } = best;
    const armGiSet = new Set(starClues.map(s => s.armGi));
    if (classifiedGi.has(centerGi) || starClues.some(s => classifiedGi.has(s.armGi))) return null;
    classifiedGi.add(centerGi);
    armGiSet.forEach(x => classifiedGi.add(x));

    const B = base.reduce((a, x) => a + x.d, 0);
    const Ds = starClues.reduce((a, x) => a + x.d, 0);
    const m = starClues.length;
    const Tn = model.totalNeed;
    // p 为中心格雷数（单格，只能 0/1）。守恒式给出余量组总雷数 r(p)。
    const r0 = Tn - B - Ds;
    const r1 = r0 + (m - 1);
    const residual = model.groups
      .map((g, idx) => ({ g, gi: idx }))
      .filter(x => !classifiedGi.has(x.gi) && x.g.cells.length > 0);
    const capR = residual.reduce((a, x) => a + x.g.cells.length, 0);
    const branchOk = (p, r) => {
      if (r < 0 || r > capR) return false;
      for (const s of starClues) {
        const a = s.d - p;
        if (a < 0 || a > s.cells.length) return false;
      }
      return true;
    };
    const ok0 = branchOk(0, r0);
    const ok1 = branchOk(1, r1);
    // 只有一个中心取值在容量上可行，才是“夹逼”故事；否则交给通用叙述。
    if (ok0 === ok1) return null;
    const forcedP = ok0 ? 0 : 1;
    const forcedR = forcedP === 0 ? r0 : r1;
    const centerPin = pinByGi.get(centerGi);
    if (!centerPin || centerPin.count !== forcedP) return null;

    const groups = [
      ...base.map(x => ({ cells: x.cells, d: x.d, role: 'base' })),
      { cells: center.cells, d: forcedP, role: 'center' },
      ...starClues.map(s => ({ cells: s.cells, d: s.d - forcedP, role: 'arm', pairD: s.d })),
      ...residual.map(x => ({ cells: x.g.cells, d: null, role: x.g.outside ? 'outside' : 'rest' })),
    ];
    const letterMap = new Map();
    const legend = [];
    groups.forEach((grp, idx) => {
      const label = letterFor(idx);
      grp.label = label;
      legend.push({ label, cells: grp.cells });
      for (const c of grp.cells) letterMap.set(c, label);
    });
    const labelOfRole = role => groups.filter(g => g.role === role).map(g => g.label);
    return {
      kind: 'star-quota', wiki: WIKI_STAR,
      base, centerGi, centerCells: center.cells, starClues, residual,
      B, Ds, m, Tn, capR, r0, r1, forcedP, forcedR,
      uniformOne: starClues.every(s => s.d === 1),
      groups, letterMap, legend,
      baseLabels: labelOfRole('base'), centerLabel: groups.find(g => g.role === 'center').label,
      armLabels: labelOfRole('arm'), residualLabels: labelOfRole('outside').concat(labelOfRole('rest')),
    };
  }

  // 供 solveGoal 与 narration 共用的纯结构识别。
  function detectStory(model) {
    let pins = null;
    try { pins = extremePins(model); } catch (_) { pins = null; }
    if (!pins) return null;
    return detectQuotaStory(model, pins) || detectStarStory(model, pins);
  }

  // 把结构故事写成读者可直接数出来的中文句子（字母引用，不手拼坐标）。
  function storyLines(story) {
    const lines = [];
    if (story.kind === 'quota-fill') {
      const segLabels = story.groups.slice(0, story.segments.length).map(g => g.label);
      const restLabels = story.groups.slice(story.segments.length).map(g => g.label);
      lines.push('[X] 每条线索扣掉十字线上已插的旗后，还差的雷都只能落在它独有的私有臂段里；相同字母的格子属于同一段，各段互不重叠。');
      lines.push(`于是 ${segLabels.map(l => `${l} 段`).join('、')} 各自的雷数被读数单独钉死，逐段数完一共 ${story.sumD} 颗；[R] 总额 ${story.total} 颗雷减去已确定的 ${story.knownMines} 颗，未知格中正好还剩 ${story.totalNeed} 个名额。`);
      lines.push(`这 ${story.sumD} 个名额与剩余的 ${story.totalNeed} 个正好相等：私有段已经把名额全部占满，${restLabels.map(l => `${l} 段`).join('、')} 这些十字线并集之外的格子一颗雷也放不下，只能全空。`);
      return lines;
    }
    // star-quota
    const s = story;
    lines.push('[X] 把这组十字线的未知格按“被哪几条线索共同看到”分组，相同字母的格子是同一组：' +
      `${s.baseLabels.map(l => `${l} 是私有基数段`).join('、')}；${s.centerLabel} 是星簇中心；` +
      `${s.armLabels.map(l => `${l} 是与中心配对的叶段`).join('、')}；${s.residualLabels.map(l => `${l} 是闭合余量格`).join('、')}。`);
    lines.push(`各基数段被一条线索单独钉死，合起来已经占了 ${s.B} 个名额。中心只有一格，它和每片叶段被同一条线索绑成固定名额` +
      (s.uniformOne ? '（每对恰有一颗雷）' : '') + `，所以星簇的雷数只有两档：中心为空时共 ${s.Ds} 颗，中心为雷时共 ${s.Ds - (s.m - 1)} 颗。`);
    const restWord = s.residualLabels.map(l => `${l} 段`).join('、') || '余量格';
    if (s.forcedP === 0) {
      lines.push(`总额还剩 ${s.Tn} 个名额。若中心为雷，星簇只占 ${s.Ds - (s.m - 1)} 颗，多出的名额必须压到 ${restWord} 上，而这些格子一共只有 ${s.capR} 个容量，装不下；因此中心只能为空。`);
      lines.push(`中心为空时各叶段按配对全部补足，星簇恰占 ${s.Ds} 颗，剩余的 ${s.r0} 个名额落在 ${restWord}，${s.r0 === 0 ? '余量格全部为空' : `余量格被占 ${s.r0} 颗`}。`);
    } else {
      lines.push(`总额还剩 ${s.Tn} 个名额。若中心为空，仅基数段与星簇就要 ${s.B + s.Ds} 颗，超过剩余名额（余量格容量也接不住差额）；因此中心必为雷。`);
      lines.push(`中心为雷时星簇占 ${s.Ds - (s.m - 1)} 颗，各叶段随之少一颗；余下 ${s.r1} 个名额只能落在 ${restWord}` +
        (s.r1 === s.capR ? '，余量格容量被全部填满、都是雷' : `，余量格合计 ${s.r1} 颗`) + '。');
    }
    return lines;
  }

  // 依据证书分组与钉定，生成图卡区域、共有臂段与中文叙述。
  function narration(rule, ctx, st, conclusions) {
    const N = ctx.N;
    const clues = ctx.clues || [];
    const concl = conclusions || rule.__conclusions || [];
    const forcedMap = new Map(concl.map(c => [c.cell, c.val]));
    const out = { lines: [], regions: [], shared: [], clues: [], wiki: { anchor: WIKI_ANCHOR, label: '十字线零与共有臂段' } };
    const findRef = ref => clues.find(c => c.cell === ref.cell && c.value === ref.value) || ref;

    if (rule.type === RULE_FILL) {
      const ref = findRef(rule.clue);
      out.clues = [ref.cell];
      const resolved = resolveClues(ctx, [ref]);
      const modelRef = resolved ? resolved[0] : ref;
      const model = buildModel(N, st, [modelRef], null, ctx);
      const g = model.groups[0];
      if (g) out.regions.push({ cells: g.cells, color: 'gold' });
      const need = ref.value - model.fixed[0];
      const n = g ? g.cells.length : 0;
      out.lines.push(`[X] 线索 ${cellLabel(N, ref.cell)} 显示 ${ref.value}：十字线（自身加横纵各两格）上的雷数必须恰好等于 ${ref.value}。`);
      out.lines.push(`十字线上已确定 ${model.fixed[0]} 颗雷，剩下的未知格 ${n ? cn(N, g.cells) : '（无）'} 还要放 ${need} 颗。`);
      const allMine = g && g.cells.every(c => forcedMap.get(c) === MINE);
      const allSafe = g && g.cells.every(c => forcedMap.get(c) === SAFE);
      if (allMine && n === need) {
        out.lines.push(`需要的 ${need} 颗正好占满这 ${n} 个未知格的全部容量，所以 ${cn(N, g.cells)} 全部是雷。`);
      } else if (allSafe && need === 0) {
        out.lines.push(`还需的雷数是 0，这 ${n} 个十字线上的未知格全部为空。`);
      } else if (g) {
        out.lines.push(`容量与名额把这组未知格的雷数钉到唯一端点：${cn(N, g.cells)} 只能${allMine ? '全部是雷、容量占满' : '全部为空'}。`);
      }
      return out;
    }

    // RULE_NETWORK
    const refs = resolveClues(ctx, rule.clues) || rule.clues || [];
    out.clues = refs.map(c => c.cell);
    const groups = Array.isArray(rule.groups) ? rule.groups : [];
    const k = refs.length;
    const palette = ['gold', 'blue', 'orange', 'mint', 'violet', 'rose'];
    for (const g of groups) {
      const owners = [];
      for (let i = 0; i < k; i++) if (!g.outside && maskHas(g.mask, i)) owners.push(i);
      const color = g.outside ? 'indigo' : owners.length >= 2 ? 'shared' : palette[owners[0] % palette.length];
      out.regions.push({ cells: g.cells, color });
      if (owners.length >= 2) out.shared.push(...g.cells);
    }
    out.shared = sortCells([...new Set(out.shared)]);

    // 结构形状（簇 I/II）：重建模型识别配额/星簇形状，生成字母化可读叙述。
    let story = null;
    if (rule.total != null) {
      const storyModel = buildModel(N, st, refs, rule.total, ctx);
      if (storyModel.ok) story = detectStory(storyModel);
    }
    if (story) {
      out.lines.push(...storyLines(story));
      out.letters = story.letterMap;
      out.legend = story.legend;
      out.wiki = { ...story.wiki };
      const targetCell = ctx.targetCell;
      if (targetCell != null) {
        const tv = forcedMap.get(targetCell);
        const lab = story.letterMap.get(targetCell);
        if ((tv === MINE || tv === SAFE)) {
          out.lines.push(lab
            ? `目标格属于 ${lab} 段，因此该格必为${tv === MINE ? '雷' : '空'}。`
            : `因此 ${cellLabel(N, targetCell)} 必为${tv === MINE ? '雷' : '空'}。`);
        }
      }
      return out;
    }

    out.lines.push(`[X] 每条线索只数自己十字线上的雷：线索格加横、纵方向各两格，边界自动裁短。`);
    if (k === 0) {
      out.lines.push(`这一步不使用具体线索，只联立 [R] 总雷数与全盘已确定的雷数。`);
    } else if (k === 1) {
      out.lines.push(`这条线索与全盘总额联立，按十字线上的未知格容量夹逼。`);
    } else {
      out.lines.push(`把这 ${k} 条线索十字线上的未知格，按“被哪几条线共同看到”分成 ${groups.filter(g => !g.outside).length} 组；被两条以上线索同时看到的是共有臂段（描边格），同组格子在各线索里计数相同。`);
    }
    if (k >= LONG_NETWORK_K) {
      out.lines.push(`这是需要联立 ${k} 条线索的全局网络卡（长证）：结论由整组十字线的可行域端点保证，不是一句话短范式。`);
    }

    const pins = rule.pins || [];
    for (const pin of pins) {
      const g = groups[pin.g];
      if (!g) continue;
      const owners = [];
      for (let i = 0; i < k; i++) if (!g.outside && maskHas(g.mask, i)) owners.push(i);
      const full = pin.count === g.cells.length;
      let role;
      if (g.outside) role = '所有十字线之外、由总额统管的未知格';
      else if (owners.length >= k && k > 1) role = '所有线索的共有臂段';
      else if (owners.length === 1) role = `线索${badge(owners[0])}独有的臂段`;
      else role = `线索${owners.map(badge).join('、')}的共有臂段`;
      if (g.outside) {
        out.lines.push(`${role} ${cn(N, g.cells)}：总额名额扣去线索区域后被夹到${full ? '满额，全部是雷' : ' 0，全部为空'}。`);
      } else if (full) {
        out.lines.push(`${role} ${cn(N, g.cells)}（${g.cells.length} 格）的雷数被各线索的读数与组容量夹到上限，容量占满，所以全部是雷。`);
      } else {
        out.lines.push(`${role} ${cn(N, g.cells)}（${g.cells.length} 格）在所有可行摆法里雷数都只能是 0，所以全部为空。`);
      }
    }

    if (rule.total != null) {
      const model = buildModel(N, st, refs, rule.total, ctx);
      out.lines.push(`[R] 全盘共 ${rule.total} 颗雷，当前已确定 ${model.knownMines} 颗；十字线组之外的名额与各线容量联立后，剩余格的雷数被唯一确定。`);
    }

    const targetCell = ctx.targetCell;
    if (targetCell != null) {
      const tv = forcedMap.get(targetCell);
      if (tv === MINE || tv === SAFE)
        out.lines.push(`因此 ${cellLabel(N, targetCell)} 必为${tv === MINE ? '雷' : '空'}。`);
    }
    return out;
  }

  return {
    RULE_FILL, RULE_NETWORK, WIKI_ANCHOR,
    crossRegion: (N, cell, reach) => E.crossRegion(N, cell, reach || 2),
    buildModel, feasible, targetForce, extremePins,
    connectedComponent, findWinningSet, findProofCore, solveGoal,
    fillStep, networkStep, buildStages,
    inspectRule, verifyStep, narration, detectStory, storyLines,
    combosOf, maskHas, maskToCert,
    cellLabel,
  };
});
