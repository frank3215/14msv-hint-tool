/*
 * [N] 相消变体的直接证明算子。
 *
 * 语义（与 engine.cancellationSign 一致）：(r+c) 偶的格子权重 +1（浅色），
 * (r+c) 奇的格子权重 -1（深色）；每条线索显示值是带符号邻雷和的绝对值。
 *
 * 本模块只做“颜色组容量 / 共有格相消 / 总额名额”的符号推理：
 *   - n-clue-fill   单条线索：颜色组计数被可行约束钉到 0 或满额时定格；
 *   - n-pair-cancel 两条线索：共有格在带符号和中相消，残差按整数距离/
 *                    饱和容量/奇偶余量推出目标；
 *   - n-total-quota  [R] 剩余雷数与线索颜色组容量联立，总额等式紧时定格；
 *   - n-network-cancel N 条线索的颜色相消网络：按“共享掩码 × 颜色”把未知格
 *                    分成组计数，带区间剪枝的组计数 CSP 求跨全部可行指派恒定
 *                    在 0/满额的组；复杂网络拆成 2..4 张有序容量/相消卡。
 *
 * 发现器与校验器共用纯函数，但校验器始终从 ctx/st 重新分解、重新枚举
 * 可行组计数，不采信规则里自报的格子或结论。组内格子在同一约束下对称，
 * 因此枚举“组计数”而非掩码；枚举只用于重放校验，不进入图卡文案。
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintCancellationProof = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const MINE = 1, SAFE = 0, UNK = -1;
  const RULE_FILL = 'n-clue-fill';
  const RULE_PAIR = 'n-pair-cancel';
  const RULE_TOTAL = 'n-total-quota';
  const RULE_NETWORK = 'n-network-cancel';

  const VARIANT_BALANCE = 'balance';
  const VARIANT_SAT_PARITY = 'sat-parity';
  const VARIANT_CAPACITY = 'capacity';
  const VARIANT_WHOLE = 'whole';

  // 组计数枚举上限：超过则拒绝该候选（宁可漏证，不做无界搜索）。
  const MAX_VECTORS = 200000;
  const MAX_NODES = 2000000;
  const MAX_UNION = 24;
  // 发现期“宽作用域”探针（组件闭包/全集）使用更紧的节点帽：命中即返回，
  // 封顶只放弃该候选并让后续紧凑路径接管；校验器始终用完整帽独立重放。
  const TOTAL_WIDE_NODE_CAP = 200000;
  // decompose 用 32 位整数位掩码记录“被哪些线索看见”，候选线索数超过 31
  // 会让掩码回绕；结构化宽候选只在安全宽度内使用，超出则交给 k≤5/子集路径。
  const MAX_MASK_CLUES = 31;
  // N 路径的独立墙钟预算：紧凑闭包/全集探针通常毫秒级命中，800ms 只用于
  // 容纳排在字典序后部的 k≤5 组合；不影响 X 等其它变体。
  const SOLVE_DEADLINE_MS = 800;

  // N 线索颜色相消网络：变量是“共享掩码 × 颜色”组的雷数（不是单格），
  // 区间可达剪枝后规模很小。这些上限只用于发现/重放的资源保护。
  const NET_MAX_CLUES = 12;
  const NET_MAX_UNION = 40;
  // 整组件网络的硬正确性宽度：decompose 用 32 位掩码，线索数 >31 会回绕。
  // 并集格数不再作为硬误杀阈值（union 41/44 的便宜模型曾被旧 40 门挡掉），
  // 真实成本由节点帽 + 协作式死线约束。
  const NET_WHOLE_MAX_CLUES = MAX_MASK_CLUES;
  const NET_MAX_NODES = 2000000;
  const NET_MAX_VECTORS = 200000;
  const NET_SUBSET_MAX_K = 11;
  const NET_MAX_TRIES = 240;
  // 目标锚定束搜索“最小网络核”快路径：小帽探针 + 独立子预算，先于昂贵的
  // 整组件满枚举。束宽只是候选排序宽度，不是答案线索数上限。
  const NET_CORE_NODE_CAP = 120000;
  const NET_CORE_SEARCH_MS = 350;   // 束搜索独立子预算
  const NET_CORE_MINIMIZE_MS = 120; // 命中后删除最小化的独立预算
  const NET_CORE_BEAM_WIDTH = 8;
  // 整组件兜底探针的发现帽（校验器仍用 NET_MAX_NODES 完整帽独立重放）。
  const NET_WHOLE_NODE_CAP = 1000000;
  const NET_WHOLE_SPARSE_NODE_CAP = 400000; // 未知并集偏大时收紧
  const NET_WHOLE_SPARSE_UNION = 48;
  const NET_WHOLE_BUDGET_MS = 350;
  // DFS 协作式墙钟检查步长（节点数），避免单次 CSP 不可中断地烧过死线。
  const NET_DEADLINE_CHECK_STEP = 4096;
  // 线索数达到该阈值的网络视为“复杂链”，把钉定组拆成 2..4 张有序卡片，
  // 每张只讲一个容量/相消结论；小网络仍用一张卡讲完。
  const NET_STAGE_CLUES = 8;
  const NET_MAX_CARDS = 4;

  function sign(N, cell) { return E.cancellationSign(N, cell); }

  function neighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const rr = r + dr, cc = c + dc;
      if (rr >= 0 && rr < N && cc >= 0 && cc < N) out.push(rr * N + cc);
    }
    return out;
  }

  function cellLabel(N, cell) {
    return '(' + (Math.floor(cell / N) + 1) + ',' + (cell % N + 1) + ')';
  }

  function sortCells(cells) { return cells.slice().sort((a, b) => a - b); }

  function clueEqual(a, b) {
    return !!a && !!b && a.cell === b.cell && a.value === b.value;
  }

  // 把规则里的线索引用解析为证据中的线索（值必须一致）。
  function resolveClues(ctx, refs) {
    const evidence = ctx.clues || [];
    const out = [];
    for (const ref of refs || []) {
      if (!ref || !Number.isInteger(ref.cell)) return null;
      const c = evidence.find(x => x.cell === ref.cell && x.value === ref.value);
      if (!c) return null;
      out.push({ cell: c.cell, value: c.value });
    }
    return out;
  }

  // 把一组线索的未知邻格按“被哪些线索看到（位掩码）× 颜色”分组。
  // 每个未知格恰好属于一个组；已知雷只累计每条线索的固定带符号贡献。
  function decompose(N, st, refs, adj) {
    const k = refs.length;
    const lists = refs.map(r => (adj && adj[r.cell]) ? adj[r.cell] : neighbors(N, r.cell));
    const fixed = new Array(k).fill(0);
    const maskOf = new Map();
    for (let i = 0; i < k; i++) {
      for (const x of lists[i]) {
        if (st[x] === MINE) fixed[i] += sign(N, x);
        else if (st[x] === UNK) maskOf.set(x, (maskOf.get(x) || 0) | (1 << i));
      }
    }
    const groupMap = new Map();
    for (const [cell, mask] of maskOf) {
      const s = sign(N, cell);
      const key = mask + ':' + (s > 0 ? 1 : 0);
      let g = groupMap.get(key);
      if (!g) { g = { mask, sign: s, cells: [] }; groupMap.set(key, g); }
      g.cells.push(cell);
    }
    const groups = [...groupMap.values()]
      .map(g => ({ mask: g.mask, sign: g.sign, cells: sortCells(g.cells) }))
      .sort((a, b) => a.mask - b.mask || b.sign - a.sign);
    const union = sortCells([...maskOf.keys()]);
    return { lists, fixed, groups, union, maskOf };
  }

  function knownTotals(N, st) {
    let known = 0, unknown = 0;
    for (let i = 0; i < N * N; i++) {
      if (st[i] === MINE) known++;
      else if (st[i] === UNK) unknown++;
    }
    return { known, unknown };
  }

  function totalRemaining(N, st, total) {
    if (total == null) return null;
    const { known, unknown } = knownTotals(N, st);
    return { total, known, unknown, need: total - known };
  }

  /**
   * 枚举可行组计数，求“跨全部可行指派恒定为 0 或满额”的组，
   * 这些组的所有格子被定格。total 非空时，线索并集外的未知格不参与
   * 笛卡尔枚举：其雷数由 need - 线索组雷数直接确定，若恒定为 0 或满额
   * 同样定格。返回 null 表示搜索空间过大（调用方应放弃该候选）。
   */
  function backbone(N, st, refs, options) {
    options = options || {};
    if (!refs.length && options.total == null) return { forced: new Map(), vectors: 0, groups: [], union: [], outside: null };
    const dec = decompose(N, st, refs, options.adj);
    if (dec.union.length > MAX_UNION) return null;
    const nodeCap = options.nodeCap || MAX_NODES;
    const vectorCap = options.vectorCap || MAX_VECTORS;
    const tr = options.total == null ? null : totalRemaining(N, st, options.total);
    if (tr && (tr.need < 0 || tr.need > tr.unknown)) return { inconsistent: true, forced: new Map(), vectors: 0 };

    const groups = dec.groups;
    const G = groups.length;
    const sizes = groups.map(g => g.cells.length);
    const unionSet = new Set(dec.union);
    const outCells = tr
      ? sortCells(Array.from({ length: N * N }, (_, i) => i).filter(i => st[i] === UNK && !unionSet.has(i)))
      : [];

    const valueSets = groups.map(() => new Set());
    const outsideCounts = new Set();
    const counts = new Array(G).fill(0);
    let vectors = 0, nodes = 0, capped = false;

    function leaf() {
      let clueMines = 0;
      for (let gi = 0; gi < G; gi++) clueMines += counts[gi];
      let outsideMines = 0;
      if (tr) {
        outsideMines = tr.need - clueMines;
        if (outsideMines < 0 || outsideMines > outCells.length) return;
      }
      for (let ci = 0; ci < refs.length; ci++) {
        let s = dec.fixed[ci];
        for (let gi = 0; gi < G; gi++) {
          const g = groups[gi];
          if (g.mask & (1 << ci)) s += g.sign * counts[gi];
        }
        const v = refs[ci].value;
        if (s !== v && s !== -v) return;
      }
      vectors++;
      for (let gi = 0; gi < G; gi++) valueSets[gi].add(counts[gi]);
      if (tr) outsideCounts.add(outsideMines);
    }
    function dfs(i) {
      if (capped) return;
      if (i === G) { leaf(); return; }
      for (let c = 0; c <= sizes[i]; c++) {
        counts[i] = c; nodes++;
        if (nodes > nodeCap) { capped = true; return; }
        dfs(i + 1);
        if (capped) return;
      }
    }
    dfs(0);
    if (capped || vectors > vectorCap) return null;
    if (vectors === 0) return { inconsistent: true, forced: new Map(), vectors: 0, dec, groups, outside: outCells, tr };

    const forced = new Map();
    groups.forEach((g, gi) => {
      if (valueSets[gi].size !== 1) return;
      const c = [...valueSets[gi]][0];
      if (c === 0) for (const cell of g.cells) forced.set(cell, SAFE);
      else if (c === g.cells.length) for (const cell of g.cells) forced.set(cell, MINE);
    });
    if (tr && outsideCounts.size === 1) {
      const c = [...outsideCounts][0];
      if (c === 0) for (const cell of outCells) forced.set(cell, SAFE);
      else if (c === outCells.length) for (const cell of outCells) forced.set(cell, MINE);
    }
    return { forced, vectors, dec, groups, outside: outCells, tr };
  }

  function toConclusions(forced) {
    return [...forced.entries()]
      .sort((a, b) => a[0] - b[0])
      .map(([cell, val]) => ({ cell, val }));
  }

  // ---------- n-balance-cancel：对称差只剩一个未知格 ----------

  function pairSets(N, st, c1, c2, adj) {
    const l1 = adj && adj[c1.cell] ? adj[c1.cell] : neighbors(N, c1.cell);
    const l2 = adj && adj[c2.cell] ? adj[c2.cell] : neighbors(N, c2.cell);
    const s1 = new Set(l1), s2 = new Set(l2);
    const only1 = l1.filter(x => !s2.has(x));
    const only2 = l2.filter(x => !s1.has(x));
    return { l1, l2, s1, s2, only1, only2 };
  }

  // 严格距离引理：S1-S2 = K + w*t，|S1|=v1、|S2|=v2。
  // 两个带符号和可取 ±v，故差只能落在 D={±v1±v2}；逐 t∈{0,1} 检查。
  function balanceWitness(N, st, c1, c2, adj) {
    const { only1, only2 } = pairSets(N, st, c1, c2, adj);
    const exclUnknown = only1.concat(only2).filter(x => st[x] === UNK);
    if (exclUnknown.length !== 1) return null;
    const target = exclUnknown[0];
    let K = 0;
    for (const x of only1) if (st[x] === MINE) K += sign(N, x);
    for (const x of only2) if (st[x] === MINE) K -= sign(N, x);
    const inFirst = only1.includes(target);
    const w = (inFirst ? 1 : -1) * sign(N, target);
    const allowed = new Set();
    for (const a of [1, -1]) for (const b of [1, -1]) allowed.add(a * c1.value - b * c2.value);
    const feasible = [];
    for (const m of [0, 1]) if (allowed.has(K + w * m)) feasible.push(m);
    return { target, K, w, allowed: [...allowed], feasible, forced: feasible.length === 1 ? (feasible[0] === 1 ? MINE : SAFE) : null };
  }

  // ---------- 饱和共享对 + 奇偶余量 ----------

  // 线索 B 的约束把 A、B 共有未知格组的雷数恒定为 k；A 除该组外只剩
  // 目标一个未知格时，由带符号和与邻雷总数同奇偶推出目标。
  function satParityWitness(N, st, cA, cB, adj) {
    const { l1: la, s1: setA, l2: lb } = pairSets(N, st, cA, cB, adj);
    const unknownA = la.filter(x => st[x] === UNK);
    const sharedU = unknownA.filter(x => lb.includes(x));
    const remainder = unknownA.filter(x => !lb.includes(x));
    if (remainder.length !== 1) return null;
    const target = remainder[0];
    // 分解 B 的未知格为 共有/独有 × 颜色 四组，枚举 B 单独的可行计数。
    const groups = [
      { key: 'sharedP', cells: sharedU.filter(x => sign(N, x) > 0) },
      { key: 'sharedQ', cells: sharedU.filter(x => sign(N, x) < 0) },
      { key: 'onlyP', cells: lb.filter(x => st[x] === UNK && !setA.has(x) && sign(N, x) > 0) },
      { key: 'onlyQ', cells: lb.filter(x => st[x] === UNK && !setA.has(x) && sign(N, x) < 0) },
    ].map(g => ({ ...g, cells: sortCells(g.cells) }));
    let fixedB = 0;
    for (const x of lb) if (st[x] === MINE) fixedB += sign(N, x);
    const sizes = groups.map(g => g.cells.length);
    const sharedCountVals = new Set();
    let vectors = 0;
    const counts = [0, 0, 0, 0];
    function leaf() {
      let s = fixedB;
      // sharedP/onlyP 系数 +1，sharedQ/onlyQ 系数 -1
      s += counts[0] - counts[1] + counts[2] - counts[3];
      if (s !== cB.value && s !== -cB.value) return;
      vectors++;
      sharedCountVals.add(counts[0] + counts[1]);
    }
    function dfs(i) {
      if (i === 4) { leaf(); return; }
      for (let c = 0; c <= sizes[i]; c++) { counts[i] = c; dfs(i + 1); }
    }
    dfs(0);
    if (vectors === 0 || sharedCountVals.size !== 1) return null;
    const sharedMines = [...sharedCountVals][0];
    // A 的邻雷总数（含已知雷、共有组、目标）与显示值同奇偶。
    let knownMineCountA = 0;
    for (const x of la) if (st[x] === MINE) knownMineCountA++;
    const parityNeed = ((cA.value - knownMineCountA - sharedMines) % 2 + 2) % 2;
    // parityNeed 是 target 必须取的值（0 空 / 1 雷）。
    return {
      target, shared: sortCells(sharedU), sharedMines,
      knownMineCountA, parity: parityNeed,
      forced: parityNeed === 1 ? MINE : SAFE,
      saturated: cB.value >= Math.max(
        groups[0].cells.length + groups[2].cells.length,
        groups[1].cells.length + groups[3].cells.length) && cB.value > 0,
    };
  }

  // 为双线索选择最贴切的可读变体。
  function classifyPair(N, st, c1, c2, adj, forced) {
    const bw = balanceWitness(N, st, c1, c2, adj);
    if (bw && bw.forced != null && forced.has(bw.target) && forced.get(bw.target) === bw.forced) {
      return { variant: VARIANT_BALANCE, witness: bw };
    }
    const sp = satParityWitness(N, st, c1, c2, adj) || satParityWitness(N, st, c2, c1, adj);
    if (sp && sp.forced != null && forced.has(sp.target) && forced.get(sp.target) === sp.forced) {
      return { variant: VARIANT_SAT_PARITY, witness: sp };
    }
    return { variant: VARIANT_CAPACITY, witness: null };
  }

  // ---------- 发现器：构造证书步骤 ----------

  function makeStep(type, rule, conclusions) {
    return { kind: 'derive', rule: { type, ...rule }, conclusions };
  }

  function fillStep(ctx, st, clue) {
    const refs = resolveClues(ctx, [clue]);
    if (!refs) return null;
    const res = backbone(ctx.N, st, refs, { adj: ctx.adj });
    if (!res || res.inconsistent || res.forced.size === 0) return null;
    const conclusions = toConclusions(res.forced);
    return makeStep(RULE_FILL, { clue: refs[0] }, conclusions);
  }

  function pairStep(ctx, st, c1, c2) {
    const refs = resolveClues(ctx, [c1, c2]);
    if (!refs || refs[0].cell === refs[1].cell) return null;
    const res = backbone(ctx.N, st, refs, { adj: ctx.adj });
    if (!res || res.inconsistent || res.forced.size === 0) return null;
    const conclusions = toConclusions(res.forced);
    const cls = classifyPair(ctx.N, st, refs[0], refs[1], ctx.adj, res.forced);
    const rule = { c1: refs[0], c2: refs[1], variant: cls.variant };
    if (cls.variant === VARIANT_BALANCE) {
      rule.balance = { target: cls.witness.target, K: cls.witness.K, w: cls.witness.w };
    } else if (cls.variant === VARIANT_SAT_PARITY) {
      const spFirst = satParityWitness(ctx.N, st, refs[0], refs[1], ctx.adj);
      const sp = spFirst || satParityWitness(ctx.N, st, refs[1], refs[0], ctx.adj);
      const parityRef = spFirst ? refs[0] : refs[1]; // cA：含目标的奇偶线索
      const satRef = spFirst ? refs[1] : refs[0];    // cB：饱和线索
      rule.parity = {
        satClue: satRef, parityClue: parityRef,
        shared: sp.shared, sharedMines: sp.sharedMines, target: sp.target,
      };
    }
    return makeStep(RULE_PAIR, rule, conclusions);
  }

  function totalWholeStep(ctx, st) {
    if (ctx.total == null) return null;
    const tr = totalRemaining(ctx.N, st, ctx.total);
    if (!tr || tr.need < 0 || tr.need > tr.unknown) return null;
    if (tr.need !== 0 && tr.need !== tr.unknown) return null;
    const conclusions = [];
    for (let i = 0; i < ctx.N * ctx.N; i++) {
      if (st[i] !== UNK) continue;
      conclusions.push({ cell: i, val: tr.need === 0 ? SAFE : MINE });
    }
    if (!conclusions.length) return null;
    return makeStep(RULE_TOTAL, { total: ctx.total, clues: [], variant: VARIANT_WHOLE }, conclusions);
  }

  function totalStep(ctx, st, clueRefs, probeOptions) {
    if (ctx.total == null || !clueRefs.length) return null;
    const refs = resolveClues(ctx, clueRefs);
    if (!refs) return null;
    const res = backbone(ctx.N, st, refs, Object.assign({ total: ctx.total, adj: ctx.adj }, probeOptions || {}));
    if (!res || res.inconsistent || res.forced.size === 0) return null;
    // 全板总额等式下，outside 组可能就是全部未知；whole 分支单独处理。
    const conclusions = toConclusions(res.forced);
    if (!conclusions.length) return null;
    return makeStep(RULE_TOTAL, { total: ctx.total, clues: refs, variant: 'capacity' }, conclusions);
  }

  function stepHitsGoal(step, goal) {
    return !!step && step.conclusions.some(c => c.cell === goal.cell && c.val === goal.val);
  }

  function sameClueSet(a, b) {
    if (a.length !== b.length) return false;
    const sa = new Set(a.map(c => c.cell));
    return b.every(c => sa.has(c.cell));
  }

  // 总额候选发现：
  //   whole（全局名额）→ 目标连通组件闭包 / 全部线索（结构化宽作用域，
  //   各自一次有界探针）→ 既有 k≤5 紧凑组合枚举。
  // 选择时紧凑 k≤5 命中优先（保持历史卡片，宽作用域不抢简单卡）；
  // 紧凑枚举在死线处停止后，回退到线索数更少的结构化候选（组件优先于全集）。
  // 所有候选都只是构造引用，最终结论由 inspectRule 独立重算把关。
  function findTotalGoalStep(ctx, st, goal, deadline) {
    if (ctx.total == null) return null;
    const whole = totalWholeStep(ctx, st);
    if (whole && stepHitsGoal(whole, goal)) return whole;

    const clues = ctx.clues;
    const component = networkComponent(ctx, st, goal.cell);

    // 结构化宽作用域：便宜的单次探针，先于昂贵的 k≤5 全组合执行。
    // 先用紧凑节点帽快速放弃不命中/过大的模型；若紧帽封顶（null），再用
    // 完整帽复核一次，避免漏掉节点需求较大但仍有界的闭包证明（校验器同帽）。
    const wideHits = [];
    const considerWide = (refs, scope) => {
      if (!refs.length || refs.length > MAX_MASK_CLUES) return;
      if (sameClueSet(refs, clues) && scope !== 'all') return;
      let step = totalStep(ctx, st, refs, { nodeCap: TOTAL_WIDE_NODE_CAP });
      if (!step) step = totalStep(ctx, st, refs);
      if (stepHitsGoal(step, goal)) wideHits.push({ step, clueCount: refs.length, scope });
    };
    if (component.length >= 2) considerWide(component, 'component');
    considerWide(clues, 'all');

    // 既有紧凑路径：k 递增、同 k 按线索下标字典序，命中即得最紧凑证书。
    let compact = null;
    const maxK = Math.min(5, clues.length);
    enumerateK:
    for (let k = 1; k <= maxK; k++) {
      const combos = [];
      (function comb(start, cur) {
        if (cur.length === k) { combos.push(cur.slice()); return; }
        for (let i = start; i < clues.length; i++) { cur.push(i); comb(i + 1, cur); cur.pop(); }
      })(0, []);
      for (const combo of combos) {
        if (deadline && Date.now() > deadline) break enumerateK;
        const refs = combo.map(i => clues[i]);
        const step = totalStep(ctx, st, refs);
        if (stepHitsGoal(step, goal)) { compact = step; break; }
      }
    }
    if (compact) return compact;

    if (wideHits.length) {
      wideHits.sort((a, b) => a.clueCount - b.clueCount || (a.scope === 'component' ? -1 : 1));
      return wideHits[0].step;
    }
    return null;
  }

  // ---------- n-network-cancel：N 线索颜色组相消网络 ----------

  /**
   * 组计数 CSP（发现器与校验器共用的纯函数）。
   *
   * 变量是 decompose 得到的每个“共享掩码 × 颜色”组的雷数 c_g∈[0,组大小]，
   * 每条线索一条带符号等式 f_i + Σ_g a_ig c_g = ±v_i。DFS 按组计数枚举，
   * 每个节点用各线索剩余组的可达区间做剪枝：若 ±v_i 都落不进当前可达
   * 带符号和区间，该子树无可行解。剪枝只删除必然无解的分支，叶子仍逐条
   * 精确核对，因此 valueSets 是“全部可行组计数”的精确集合。
   *
   * 返回 capped=true 表示预算耗尽、不能下结论（调用方必须放弃该候选）。
   */
  function networkCSP(N, st, refs, options) {
    options = options || {};
    const dec = decompose(N, st, refs, options.adj);
    const groups = dec.groups;
    const G = groups.length;
    const k = refs.length;
    const sizes = groups.map(g => g.cells.length);
    const coef = groups.map(g => refs.map((_, i) => (g.mask & (1 << i)) ? g.sign : 0));
    const values = refs.map(r => r.value);
    const counts = new Array(G).fill(0);
    const valueSets = groups.map(() => new Set());
    const nodeCap = options.nodeCap || NET_MAX_NODES;
    const vectorCap = options.vectorCap || NET_MAX_VECTORS;
    const deadline = options.deadline || null;
    // 发现/分卡阶段可传入按 solveGoal 作用域的 memo，复用同一状态、同一模型
    // 的可行域；校验器 inspectRule 不传 memo，始终独立重算。键含 st 全量指纹
    // 与有序引用（位掩码依赖线索顺序），状态落盘后不会命中旧结果。
    const memo = options.memo || null;
    let memoKey = null;
    if (memo) {
      memoKey = [N, st.join(''), nodeCap, vectorCap,
        refs.map(r => r.cell + ':' + r.value).join(',')].join('|');
      const cached = memo.get(memoKey);
      if (cached) return cached;
    }
    let vectors = 0, nodes = 0, capped = false, deadlineCapped = false;

    // 搜索顺序与证书的规范分组顺序解耦：先枚举“紧凑”组（格少、被多条线索
    // 共有），让区间剪枝尽早生效；valueSets 仍按规范组索引回填。
    const ownerCount = groups.map(g => {
      let n = 0; for (let ci = 0; ci < k; ci++) if (g.mask & (1 << ci)) n++;
      return n;
    });
    const order = groups.map((_, gi) => gi).sort((a, b) =>
      sizes[a] - sizes[b] || ownerCount[b] - ownerCount[a] || a - b);

    function feasibleLeaf() {
      for (let ci = 0; ci < k; ci++) {
        let s = dec.fixed[ci];
        for (let gi = 0; gi < G; gi++) s += coef[gi][ci] * counts[gi];
        if (s !== values[ci] && s !== -values[ci]) return false;
      }
      return true;
    }

    function dfs(pos) {
      if (capped) return;
      if (pos === G) {
        if (!feasibleLeaf()) return;
        vectors++;
        if (vectors > vectorCap) { capped = true; return; }
        for (let gi = 0; gi < G; gi++) valueSets[gi].add(counts[gi]);
        return;
      }
      // 当前已分配组的贡献
      const cur = new Array(k).fill(0);
      for (let p = 0; p < pos; p++) {
        const gi = order[p];
        for (let ci = 0; ci < k; ci++) cur[ci] += coef[gi][ci] * counts[gi];
      }
      // 剩余组独立取 [0,size] 时，每条线索带符号和的可达区间
      const lo = new Array(k).fill(0), hi = new Array(k).fill(0);
      for (let p = pos; p < G; p++) {
        const gi = order[p];
        for (let ci = 0; ci < k; ci++) {
          const a = coef[gi][ci];
          if (a > 0) hi[ci] += sizes[gi];
          else if (a < 0) lo[ci] -= sizes[gi];
        }
      }
      for (let ci = 0; ci < k; ci++) {
        const base = dec.fixed[ci] + cur[ci];
        const v = values[ci];
        if (!(base + lo[ci] <= v && v <= base + hi[ci]) &&
            !(base + lo[ci] <= -v && -v <= base + hi[ci])) return;
      }
      const gi = order[pos];
      for (let c = 0; c <= sizes[gi]; c++) {
        counts[gi] = c;
        nodes++;
        if (nodes > nodeCap) { capped = true; return; }
        if (deadline && (nodes & (NET_DEADLINE_CHECK_STEP - 1)) === 0 && Date.now() > deadline) {
          capped = true; deadlineCapped = true; return;
        }
        dfs(pos + 1);
        if (capped) return;
      }
    }
    dfs(0);
    const result = {
      dec, groups, fixed: dec.fixed, union: dec.union, G,
      valueSets, vectors, nodes, capped,
      inconsistent: !capped && vectors === 0,
    };
    // 墙钟超时的结果依赖时间点，不缓存；节点/向量帽与穷尽结果是确定性的。
    if (memo && !(capped && deadlineCapped)) {
      if (memo.size >= 512) memo.delete(memo.keys().next().value);
      memo.set(memoKey, result);
    }
    return result;
  }

  // 跨全部可行组计数恒定在 0 或满额的组 → 可直接定格的格。
  // 组内格子在所有线索等式下对称：只有计数恒为 0/满额时，具体格才恒定。
  function extremePins(res) {
    const pins = [];
    res.groups.forEach((g, gi) => {
      const set = res.valueSets[gi];
      if (set.size !== 1) return;
      const count = [...set][0];
      if (count === 0) pins.push({ g: gi, count: 0, val: SAFE });
      else if (count === g.cells.length) pins.push({ g: gi, count, val: MINE });
    });
    return pins;
  }

  // 用指定线索集构造一个 n-network-cancel 步骤。pinFilter 可只声明部分钉定组
  // （用于有序分卡）；cspOptions 透传发现期 memo/节点帽/死线。校验器仍独立
  // 重算全部可行域并逐条核对（inspectRule 不传这些发现期选项）。
  function networkStep(ctx, st, clueRefs, pinFilter, cspOptions) {
    const refs = resolveClues(ctx, clueRefs);
    if (!refs || refs.length < 2) return null;
    const res = networkCSP(ctx.N, st, refs, Object.assign({ adj: ctx.adj }, cspOptions || {}));
    if (!res || res.capped || res.inconsistent || res.vectors === 0) return null;
    let pins = extremePins(res);
    if (pinFilter) {
      const allow = new Set(pinFilter);
      pins = pins.filter(p => allow.has(res.groups[p.g].cells.join(',')));
    }
    if (!pins.length) return null;
    const conclusions = [];
    for (const p of pins) for (const cell of res.groups[p.g].cells) conclusions.push({ cell, val: p.val });
    if (!conclusions.length) return null;
    const rule = {
      clues: refs,
      groups: res.groups.map(g => ({ mask: g.mask, sign: g.sign, cells: g.cells })),
      fixed: res.fixed,
      pins: pins.map(p => ({ g: p.g, count: p.count })),
    };
    return makeStep(RULE_NETWORK, rule, conclusions);
  }

  // 目标相关的线索连通组件：两条线索若在当前状态共享一个未知邻格，
  // 它们的组计数变量就耦合；从所有看得到目标的线索做 BFS。
  function networkComponent(ctx, st, goalCell) {
    const clues = ctx.clues || [];
    const listOf = cell => (ctx.adj && ctx.adj[cell]) ? ctx.adj[cell] : neighbors(ctx.N, cell);
    const seeing = clues.filter(c => listOf(c.cell).includes(goalCell));
    if (!seeing.length) return [];
    const unknownSets = clues.map(c => new Set(listOf(c.cell).filter(x => st[x] === UNK)));
    const adjClue = clues.map(() => []);
    for (let i = 0; i < clues.length; i++) {
      for (let j = i + 1; j < clues.length; j++) {
        let shared = false;
        for (const x of unknownSets[i]) if (unknownSets[j].has(x)) { shared = true; break; }
        if (shared) { adjClue[i].push(j); adjClue[j].push(i); }
      }
    }
    const indexOf = new Map(clues.map((c, i) => [c.cell, i]));
    const seen = new Set();
    const stack = seeing.map(c => indexOf.get(c.cell)).filter(i => i != null);
    for (const s of stack) seen.add(s);
    while (stack.length) {
      const u = stack.pop();
      for (const v of adjClue[u]) if (!seen.has(v)) { seen.add(v); stack.push(v); }
    }
    return [...seen].sort((a, b) => a - b).map(i => clues[i]);
  }

  // 有界子集搜索：整组件过大/超预算时，从目标线索出发按规模递增找支持集。
  // 注意它强制保留全部看见目标的 seed；更紧凑、允许丢弃 seed 的核由
  // findCoreNetworkStep 束搜索优先处理，这里只作兜底。
  function networkSubsetStep(ctx, st, goal, component, deadline, memo) {
    if (!component.length) return null;
    const listOf = cell => (ctx.adj && ctx.adj[cell]) ? ctx.adj[cell] : neighbors(ctx.N, cell);
    const seed = component.filter(c => listOf(c.cell).includes(goal.cell));
    const seedSet = new Set(seed.map(c => c.cell));
    const rest = component.filter(c => !seedSet.has(c.cell));
    if (!seed.length) return null;
    let tries = 0;
    const maxK = Math.min(component.length, NET_SUBSET_MAX_K);
    for (let k = seed.length; k <= maxK; k++) {
      const extraCount = k - seed.length;
      if (extraCount > rest.length) break;
      const combos = [];
      (function comb(start, cur) {
        if (cur.length === extraCount) { combos.push(cur.slice()); return; }
        for (let i = start; i < rest.length; i++) { cur.push(i); comb(i + 1, cur); cur.pop(); }
      })(0, []);
      for (const extra of combos) {
        if (deadline && Date.now() > deadline) return null;
        if (++tries > NET_MAX_TRIES) return null;
        const refs = seed.concat(extra.map(i => rest[i]));
        const step = networkStep(ctx, st, refs, null, { memo });
        if (step && step.conclusions.some(c => c.cell === goal.cell && c.val === goal.val)) return step;
      }
    }
    return null;
  }

  function goalPinnedByRes(res, goal) {
    return !!res && !res.capped && !res.inconsistent &&
      extremePins(res).some(p => res.groups[p.g].cells.includes(goal.cell) && p.val === goal.val);
  }

  // 束搜索评分：目标所在组的可行计数域越小越好，其次可行向量/节点越少。
  function coreScore(res, goal) {
    const gi = res.groups.findIndex(g => g.cells.includes(goal.cell));
    return [gi >= 0 ? res.valueSets[gi].size : 99, res.vectors, res.nodes];
  }
  function coreScoreLess(a, b) {
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] < b[i];
    return false;
  }

  // 目标锚定的包含极小网络核（通用、坐标无关）：
  // 从“直接看见目标”的线索分别单条起步（因此允许丢弃冗余 seed），逐层加入
  // 组件内线索，小帽探针 + 束宽排序；命中后做删除最小化。快路径有独立子
  // 预算与小节点帽，不会吃光总死线。返回的步骤仍由 networkStep 完整重算、
  // 再经 inspectRule/公共校验器独立重放。
  function findCoreNetworkStep(ctx, st, goal, deadline, memo) {
    const component = networkComponent(ctx, st, goal.cell);
    if (component.length < 2 || component.length > MAX_MASK_CLUES) return null;
    const listOf = cell => (ctx.adj && ctx.adj[cell]) ? ctx.adj[cell] : neighbors(ctx.N, cell);
    let seeds = component.filter(c => listOf(c.cell).includes(goal.cell));
    if (!seeds.length) seeds = [component[0]];
    const startedAt = Date.now();
    const outerDeadline = deadline || startedAt + SOLVE_DEADLINE_MS;
    const searchDeadline = Math.min(outerDeadline, startedAt + NET_CORE_SEARCH_MS);
    if (searchDeadline <= startedAt) return null;

    const probe = (refs, dl) => {
      try {
        return networkCSP(ctx.N, st, refs, {
          adj: ctx.adj, nodeCap: NET_CORE_NODE_CAP,
          deadline: dl || searchDeadline, memo,
        });
      } catch (e) { return null; }
    };
    const hitsGoal = step => !!step && stepHitsGoal(step, goal);
    // 证书构造复用发现期同一 nodeCap 与 memo：能命中目标的探针必已穷尽
    // （goalPinnedByRes 拒绝 capped），故这里直接命中缓存，绝不用默认大帽重跑。
    const buildStep = refs => networkStep(ctx, st, refs, null, {
      adj: ctx.adj, nodeCap: NET_CORE_NODE_CAP, memo,
    });

    // 删除最小化：逐条尝试移除，移除后目标仍被钉则真删，得到包含极小核。
    // 最小化用独立小预算，不挤占束搜索；预算耗尽时保留当前已验证可钉的核。
    const minimize = initial => {
      const minDeadline = Math.min(outerDeadline, Date.now() + NET_CORE_MINIMIZE_MS);
      let cur = initial.slice();
      let changed = true;
      while (changed && cur.length > 2 && Date.now() < minDeadline) {
        changed = false;
        for (let i = 0; i < cur.length; i++) {
          if (Date.now() >= minDeadline) break;
          const trial = cur.filter((_, j) => j !== i);
          if (trial.length < 2) continue;
          const res = probe(trial, minDeadline);
          if (goalPinnedByRes(res, goal)) { cur = trial; changed = true; break; }
        }
      }
      return cur;
    };
    // 每个候选只做一次 CSP 探针并复用结果评分/构造证书，避免翻倍耗光子预算。
    const evaluate = refs => {
      const res = probe(refs);
      if (!goalPinnedByRes(res, goal)) return { res, step: null };
      let core = refs;
      if (refs.length >= 2) core = minimize(refs);
      let step = buildStep(core);
      if (!hitsGoal(step) && core !== refs) {
        // 最小化受预算/帽限制时回退到已验证可钉目标的原集（其探针已穷尽）。
        step = buildStep(refs);
      }
      return { res, step: hitsGoal(step) ? step : null };
    };

    // 束搜索：从若干起始集出发逐层加线索，全局按评分保留宽度 B 的去重束。
    const beamFrom = initialSets => {
      const initSeen = new Set();
      let frontier = [];
      for (const refs of initialSets) {
        if (Date.now() >= searchDeadline) break;
        const sig = refs.map(c => c.cell).sort((a, b) => a - b).join(',');
        if (initSeen.has(sig)) continue;
        initSeen.add(sig);
        const ev = evaluate(refs);
        if (ev.step) return ev.step;
        if (ev.res && !ev.res.capped) frontier.push({ refs, key: coreScore(ev.res, goal) });
      }
      while (frontier.length && Date.now() < searchDeadline) {
        const children = [];
        let stop = false;
        for (const node of frontier) {
          const have = new Set(node.refs.map(c => c.cell));
          for (const c of component) {
            // 候选之间细粒度让位：避免一个轮次拖过子预算（单次探针另有帽/死线）。
            if (Date.now() >= searchDeadline) { stop = true; break; }
            if (have.has(c.cell)) continue;
            const refs = node.refs.concat(c);
            const ev = evaluate(refs);
            if (ev.step) return ev.step;
            if (!ev.res || ev.res.capped) continue;
            children.push({ refs, key: coreScore(ev.res, goal) });
          }
          if (stop) break;
        }
        if (stop) break;
        children.sort((a, b) => coreScoreLess(a.key, b.key) ? -1 : coreScoreLess(b.key, a.key) ? 1 : 0);
        const seen = new Set();
        const next = [];
        for (const ch of children) {
          const sig = ch.refs.map(c => c.cell).sort((a, b) => a - b).join(',');
          if (seen.has(sig)) continue;
          seen.add(sig);
          next.push(ch);
          if (next.length >= NET_CORE_BEAM_WIDTH) break;
        }
        frontier = next;
      }
      return null;
    };

    // 主路径：全部“直接看见目标”的 seed 作为一个起始集（约束最强、最省）。
    // 命中后的删除最小化会丢掉冗余 seed（如 7079 的冗余种子），得到包含极小核。
    const hit = beamFrom([seeds]);
    if (hit) return hit;
    // 补充路径：主路径未命中且仍有预算时，允许从单个 seed 独立生长，
    // 覆盖“最小核必须舍弃某个 seed”且全 seed 束无法到达的局面。
    if (Date.now() < searchDeadline) {
      const singles = seeds.map(s => [s]);
      const hitSingle = beamFrom(singles);
      if (hitSingle) return hitSingle;
    }
    return null;
  }

  // 整组件资源门：线索数受位掩码宽度硬约束；并集大小只用于选择发现帽，
  // 不再作为硬误杀阈值。是否真的跑整网由剩余死线、节点帽与协作式检查决定。
  function wholeNetworkPlan(component, unionSize, deadline) {
    if (component.length > NET_WHOLE_MAX_CLUES) return null;
    if (deadline && Date.now() >= deadline) return null;
    const startedAt = Date.now();
    const wallDeadline = Math.min(
      deadline || startedAt + SOLVE_DEADLINE_MS,
      startedAt + NET_WHOLE_BUDGET_MS);
    if (wallDeadline <= startedAt) return null;
    return {
      deadline: wallDeadline,
      nodeCap: unionSize > NET_WHOLE_SPARSE_UNION ? NET_WHOLE_SPARSE_NODE_CAP : NET_WHOLE_NODE_CAP,
    };
  }

  // 找一个直接强制目标的 N 网络步骤。顺序：紧凑极小核束搜索 → 资源门内的
  // 整组件探针 → 有界子集枚举。每一步都构造可独立校验的证书。
  function findNetworkGoalStep(ctx, st, goal, deadline, memo) {
    const component = networkComponent(ctx, st, goal.cell);
    if (component.length < 2) return null;

    const core = findCoreNetworkStep(ctx, st, goal, deadline, memo);
    if (core) return core;

    const unionSize = new Set(component.flatMap(c =>
      (ctx.adj && ctx.adj[c.cell]) ? ctx.adj[c.cell] : neighbors(ctx.N, c.cell))
      .filter(x => st[x] === UNK)).size;
    const plan = wholeNetworkPlan(component, unionSize, deadline);
    if (plan) {
      const step = networkStep(ctx, st, component, null, {
        memo, nodeCap: plan.nodeCap, deadline: plan.deadline,
      });
      if (step && step.conclusions.some(c => c.cell === goal.cell && c.val === goal.val)) return step;
      // 整组件没有直接命中（可能预算耗尽或目标需更小支持集）时继续子集搜索。
    }
    const subset = networkSubsetStep(ctx, st, goal, component, deadline, memo);
    if (subset) return subset;

    // 精确安全网：上述有界快路径都未在软预算内命中时，用与 inspectRule 完全
    // 相同的完整节点帽（NET_MAX_NODES）、不施加墙钟截断地重放整组件。大型多阶段
    // 网络（十余条线索）的穷尽发现可能超过 800ms 软预算，但不能仅因调度预算误杀
    // 可证目标；节点帽仍是爆炸上限，且结果由 networkStep 完整构造、公共校验器
    // 独立重放把关。这是通用兜底，不针对任何关卡或坐标。
    const exact = networkStep(ctx, st, component, null, { memo });
    if (exact && exact.conclusions.some(c => c.cell === goal.cell && c.val === goal.val)) return exact;
    return null;
  }

  // 任意能产生新定格的网络步骤（中间步），优先整组件。
  function findNetworkIntermediateStep(ctx, st, goalClueCells, deadline, memo) {
    const relevant = ctx.clues.filter(c => goalClueCells.has(c.cell));
    const seeds = relevant.length ? relevant : ctx.clues;
    if (seeds.length < 2) return null;
    const component = networkComponent(ctx, st, seeds[0].cell);
    if (component.length >= 2 && component.length <= NET_MAX_CLUES) {
      const step = networkStep(ctx, st, component, null, { memo });
      if (step && step.conclusions.length) return step;
    }
    return null;
  }

  // 复杂网络的有序分卡：把目标钉定组放在最后一张，其余钉定组逐组作为
  // 前置容量/相消结论；每一步都在“上一步结论已落盘”的状态上独立重算。
  // 返回 steps 数组；不适合拆分或任一步骤构造失败时返回 null（回退单卡）。
  function buildNetworkStages(ctx, st0, goal, refs, memo) {
    if (!refs || refs.length < NET_STAGE_CLUES) return null;
    const res0 = networkCSP(ctx.N, st0, refs, { adj: ctx.adj, memo });
    if (!res0 || res0.capped || res0.inconsistent) return null;
    const pins0 = extremePins(res0);
    const goalPin = pins0.find(p => res0.groups[p.g].cells.includes(goal.cell) && p.val === goal.val);
    if (!goalPin) return null;
    const anchors = pins0.filter(p => p !== goalPin);
    // 每组一张卡、目标最后；超过最大卡数时把前置组连续分到 NET_MAX_CARDS-1 组。
    let buckets;
    if (anchors.length + 1 <= NET_MAX_CARDS) {
      buckets = anchors.map(p => [p]);
    } else {
      const nBuckets = NET_MAX_CARDS - 1;
      buckets = Array.from({ length: nBuckets }, () => []);
      anchors.forEach((p, i) => buckets[Math.min(nBuckets - 1, Math.floor(i * nBuckets / anchors.length))].push(p));
    }
    buckets.push([goalPin]);
    const st = Int8Array.from(st0);
    const steps = [];
    for (const bucket of buckets) {
      if (!bucket.length) continue;
      const keys = bucket.map(p => res0.groups[p.g].cells.join(','));
      const step = networkStep(ctx, st, refs, keys, { memo });
      if (!step) return null;
      steps.push(step);
      applyConclusions(st, step);
    }
    if (steps.length < 2 || st[goal.cell] !== goal.val) return null;
    return steps;
  }

  // 找一个直接强制目标的单步：单线索 → 双线索 → N 网络 → 总额子集。
  function findGoalStep(ctx, st, goal, deadline, memo) {
    for (const clue of ctx.clues) {
      const step = fillStep(ctx, st, clue);
      if (step && step.conclusions.some(c => c.cell === goal.cell && c.val === goal.val)) return { step, kind: RULE_FILL };
    }
    for (let i = 0; i < ctx.clues.length; i++) {
      for (let j = i + 1; j < ctx.clues.length; j++) {
        if (deadline && Date.now() > deadline) return null;
        const step = pairStep(ctx, st, ctx.clues[i], ctx.clues[j]);
        if (step && step.conclusions.some(c => c.cell === goal.cell && c.val === goal.val)) return { step, kind: RULE_PAIR };
      }
    }
    const network = findNetworkGoalStep(ctx, st, goal, deadline, memo);
    if (network) return { step: network, kind: RULE_NETWORK };
    const total = findTotalGoalStep(ctx, st, goal, deadline);
    if (total) return { step: total, kind: RULE_TOTAL };
    return null;
  }

  function applyConclusions(st, step) {
    for (const c of step.conclusions) st[c.cell] = c.val;
  }

  // 目标导向的不动点搜索：先找一步到位的证书；否则取一个与目标线索
  // 邻域相关的中间定格，再继续。返回 steps（每步都可被 inspectRule 重放）。
  function solveGoal(ctx, facts, target, options) {
    options = options || {};
    const st = Int8Array.from(facts);
    const steps = [];
    const deadline = options.deadline || (Date.now() + SOLVE_DEADLINE_MS);
    // 单次求解内的发现期 CSP 复用缓存（按状态指纹+有序模型键控）；校验器
    // 独立重算，不共享此缓存。
    const cspMemo = new Map();
    const goal = { cell: target.cell, val: target.value };
    const goalClueCells = new Set();
    for (const c of ctx.clues) if ((ctx.adj?.[c.cell] || neighbors(ctx.N, c.cell)).includes(goal.cell)) goalClueCells.add(c.cell);

    for (let iter = 0; iter < 16; iter++) {
      if (st[goal.cell] === goal.val) return { steps, st };
      if (st[goal.cell] !== UNK) return null;
      const direct = findGoalStep(ctx, st, goal, deadline, cspMemo);
      if (direct) {
        // 复杂 N 网络优先拆成 2..4 张有序卡片（目标结论在最后一张）。
        if (direct.kind === RULE_NETWORK) {
          const staged = buildNetworkStages(ctx, st, goal, direct.step.rule.clues, cspMemo);
          if (staged && staged.length > 1) {
            for (const s of staged) applyConclusions(st, s);
            return { steps: staged, st };
          }
        }
        steps.push(direct.step);
        applyConclusions(st, direct.step);
        if (st[goal.cell] === goal.val) return { steps, st };
        continue;
      }
      if (Date.now() > deadline) return null;
      // 中间步：优先目标相关线索的 fill / pair / total。
      const intermediate = findIntermediateStep(ctx, st, goalClueCells, deadline, cspMemo);
      if (!intermediate) return null;
      steps.push(intermediate);
      applyConclusions(st, intermediate);
    }
    return st[goal.cell] === goal.val ? { steps, st } : null;
  }

  function findIntermediateStep(ctx, st, goalClueCells, deadline, memo) {
    const relevant = ctx.clues.filter(c => goalClueCells.has(c.cell));
    const ordered = relevant.length ? relevant : ctx.clues;
    // 1) 相关单线索 fill
    for (const clue of ordered) {
      const step = fillStep(ctx, st, clue);
      if (step && step.conclusions.length) return step;
    }
    // 2) 含相关线索的 pair
    for (let i = 0; i < ctx.clues.length; i++) for (let j = i + 1; j < ctx.clues.length; j++) {
      if (deadline && Date.now() > deadline) return null;
      if (relevant.length && !(goalClueCells.has(ctx.clues[i].cell) || goalClueCells.has(ctx.clues[j].cell))) continue;
      const step = pairStep(ctx, st, ctx.clues[i], ctx.clues[j]);
      if (step && step.conclusions.length) return step;
    }
    // 2.5) 多线索颜色相消网络：整组件组计数夹逼出的任意钉定组
    const network = findNetworkIntermediateStep(ctx, st, goalClueCells, deadline, memo);
    if (network) return network;
    // 3) 总额 whole / 单线索总额
    const whole = totalWholeStep(ctx, st);
    if (whole) return whole;
    if (ctx.total != null) {
      for (const clue of ordered) {
        const step = totalStep(ctx, st, [clue]);
        if (step && step.conclusions.length) return step;
      }
    }
    return null;
  }

  // ---------- 校验器：独立重算 ----------

  function validateConclusions(rule, expected, concl, N) {
    if (!Array.isArray(concl) || !concl.length) return '步骤没有结论';
    if (concl.length !== expected.length) return '结论数量与独立重算结果不符';
    const sorted = concl.slice().sort((a, b) => a.cell - b.cell);
    for (let i = 0; i < expected.length; i++) {
      if (sorted[i].cell !== expected[i].cell || sorted[i].val !== expected[i].val)
        return '结论格或取值与独立重算不符';
    }
    for (const c of concl) if (!Number.isInteger(c.cell) || c.cell < 0 || c.cell >= N * N || (c.val !== MINE && c.val !== SAFE))
      return '结论格式无效';
    return null;
  }

  // 返回 null 表示通过；否则返回错误说明。
  function inspectRule(rule, ctx, st) {
    if (!rule || typeof rule.type !== 'string') return '缺少 N 算子类型';
    const N = ctx.N;
    if (rule.type === RULE_FILL) {
      const refs = resolveClues(ctx, [rule.clue]);
      if (!refs) return 'n-clue-fill：线索不在证据中';
      const res = backbone(N, st, refs, { adj: ctx.adj });
      if (!res || res.inconsistent) return 'n-clue-fill：线索约束不可行';
      if (!res.forced.size) return 'n-clue-fill：该线索当前不能定格任何格';
      return validateConclusions(rule, toConclusions(res.forced), rule.__conclusions, N);
    }
    if (rule.type === RULE_PAIR) {
      const refs = resolveClues(ctx, [rule.c1, rule.c2]);
      if (!refs || refs[0].cell === refs[1].cell) return 'n-pair-cancel：需要两条不同的证据线索';
      const res = backbone(N, st, refs, { adj: ctx.adj });
      if (!res || res.inconsistent) return 'n-pair-cancel：两线索联立不可行';
      if (!res.forced.size) return 'n-pair-cancel：两线索不能定格任何格';
      const err = validateConclusions(rule, toConclusions(res.forced), rule.__conclusions, N);
      if (err) return err;
      const variant = rule.variant;
      if (variant === VARIANT_BALANCE) {
        const bw = balanceWitness(N, st, refs[0], refs[1], ctx.adj);
        if (!bw || bw.forced == null) return 'n-pair-cancel：平衡相消的单格距离前提不成立';
      } else if (variant === VARIANT_SAT_PARITY) {
        const sp = satParityWitness(N, st, refs[0], refs[1], ctx.adj) ||
          satParityWitness(N, st, refs[1], refs[0], ctx.adj);
        if (!sp || sp.forced == null) return 'n-pair-cancel：饱和共享对与奇偶余量前提不成立';
      } else if (variant !== VARIANT_CAPACITY) {
        return 'n-pair-cancel：未知变体';
      }
      return null;
    }
    if (rule.type === RULE_TOTAL) {
      if (ctx.total == null || rule.total !== ctx.total) return 'n-total-quota：总雷数与证据不符';
      if (rule.variant === VARIANT_WHOLE || !(rule.clues || []).length) {
        const tr = totalRemaining(N, st, ctx.total);
        if (!tr || tr.need < 0 || tr.need > tr.unknown) return 'n-total-quota：总额等式不成立';
        if (tr.need !== 0 && tr.need !== tr.unknown) return 'n-total-quota：剩余名额未整体占满';
        const expected = [];
        for (let i = 0; i < N * N; i++) if (st[i] === UNK) expected.push({ cell: i, val: tr.need === 0 ? SAFE : MINE });
        return validateConclusions(rule, expected, rule.__conclusions, N);
      }
      const refs = resolveClues(ctx, rule.clues);
      if (!refs) return 'n-total-quota：引用线索不在证据中';
      const res = backbone(N, st, refs, { total: ctx.total, adj: ctx.adj });
      if (!res || res.inconsistent) return 'n-total-quota：总额与线索容量联立不可行';
      if (!res.forced.size) return 'n-total-quota：总额名额结合颜色容量不能定格';
      return validateConclusions(rule, toConclusions(res.forced), rule.__conclusions, N);
    }
    if (rule.type === RULE_NETWORK) {
      if (!Array.isArray(rule.clues) || rule.clues.length < 2) return 'n-network-cancel：需要至少两条证据线索';
      const refs = resolveClues(ctx, rule.clues);
      if (!refs) return 'n-network-cancel：引用线索不在证据中';
      if (refs.some((r, i) => r.cell !== (rule.clues[i] || {}).cell || r.value !== (rule.clues[i] || {}).value))
        return 'n-network-cancel：线索引用与证据不符';
      if (new Set(refs.map(r => r.cell)).size !== refs.length) return 'n-network-cancel：线索重复';
      // 从当前 st 独立重算分解与可行域，不采信证书自报的分组。
      const res = networkCSP(N, st, refs, { adj: ctx.adj });
      if (!res || res.capped) return 'n-network-cancel：可行域重算超出预算，无法确认';
      if (res.inconsistent || res.vectors === 0) return 'n-network-cancel：线索约束不可行';
      if (!sameCertGroups(rule.groups, res.groups)) return 'n-network-cancel：颜色组分解与独立重算不符';
      if (!Array.isArray(rule.fixed) || rule.fixed.length !== res.fixed.length ||
          rule.fixed.some((f, i) => f !== res.fixed[i]))
        return 'n-network-cancel：已知雷固定偏移与独立重算不符';
      const expectedPins = extremePins(res);
      if (!Array.isArray(rule.pins) || !rule.pins.length)
        return 'n-network-cancel：缺少钉定组清单';
      const expectedByG = new Map(expectedPins.map(p => [p.g, p]));
      // 证书可只声明当前卡片要讲的钉定子集（有序分卡）；每个声明都必须是
      // 全部可行组计数中唯一的容量端点，结论格与声明严格一致。
      const declared = [];
      for (const cp of rule.pins) {
        if (!Number.isInteger(cp.g) || cp.g < 0 || cp.g >= res.groups.length)
          return 'n-network-cancel：钉定组索引无效';
        const set = res.valueSets[cp.g];
        if (set.size !== 1 || [...set][0] !== cp.count)
          return 'n-network-cancel：钉定组计数不被全部可行组计数支持';
        const g = res.groups[cp.g];
        if (cp.count !== 0 && cp.count !== g.cells.length)
          return 'n-network-cancel：只能定格容量端点（0 或满额）的组';
        if (!expectedByG.has(cp.g))
          return 'n-network-cancel：钉定组不是可行域中的唯一容量端点';
        declared.push(cp);
      }
      const expected = [];
      for (const cp of declared) for (const cell of res.groups[cp.g].cells)
        expected.push({ cell, val: cp.count === 0 ? SAFE : MINE });
      expected.sort((a, b) => a.cell - b.cell);
      const err = validateConclusions(rule, expected, rule.__conclusions, N);
      if (err) return 'n-network-cancel：' + err;
      return null;
    }
    return '未知 N 算子类型 ' + rule.type;
  }

  // 证书里的分组必须与独立重算的分解逐字段一致（mask/sign/排序后格子）。
  function sameCertGroups(cert, actual) {
    if (!Array.isArray(cert) || cert.length !== actual.length) return false;
    for (let i = 0; i < actual.length; i++) {
      const a = cert[i], b = actual[i];
      if (!a || a.mask !== b.mask || a.sign !== b.sign) return false;
      if (!Array.isArray(a.cells) || a.cells.length !== b.cells.length) return false;
      for (let j = 0; j < b.cells.length; j++) if (a.cells[j] !== b.cells[j]) return false;
    }
    return true;
  }

  // verifyDerive 适配：step 上带 conclusions。
  function verifyStep(ctx, step, st) {
    if (!step || step.kind !== 'derive' || !step.rule) return 'N 算子步骤格式无效';
    const rule = { ...step.rule, __conclusions: step.conclusions };
    return inspectRule(rule, ctx, st);
  }

  // ---------- 人类可读叙述（HTML 图卡与纯文本共用） ----------

  const cn = (N, cells) => cells.map(c => cellLabel(N, c)).join('、');
  const colorWord = s => (s > 0 ? '浅色' : '深色');

  // 为“整组被钉到同一取值”的组补一句容量说明；skipCells 中的格已由
  // 主论证（平衡距离 / 奇偶余量）讲过，避免重复。
  function appendForcedGroupLines(out, N, dec, forcedMap, skipCells) {
    if (!dec) return;
    const skip = skipCells ? new Set(skipCells) : null;
    for (const g of dec.groups) {
      const cells = g.cells.filter(c => !skip || !skip.has(c));
      if (!cells.length) continue;
      const vals = cells.map(c => forcedMap.get(c));
      if (!vals.length || vals.some(v => v === undefined) || !vals.every(v => v === vals[0])) continue;
      const role = g.mask === 3 ? '共有' : g.mask === 1 ? '线索①独有' : g.mask === 2 ? '线索②独有' : '其他';
      const val = vals[0];
      out.lines.push(`${role}的${colorWord(g.sign)}组 ${cn(N, cells)} 在相消后的整数差约束下只能${val === MINE ? '全部为雷、占满名额' : '全部为空'}。`);
    }
  }

  function groupLabel(N, g, role) {
    const base = `${colorWord(g.sign)}组${cn(N, g.cells)}`;
    return role ? `${role}的${base}` : base;
  }

  // 用单线索可行计数判断关键机制：极值满额 / v=0 两色相等。
  function clueMechanism(N, st, ref) {
    const dec = decompose(N, st, [ref]);
    const plus = dec.groups.find(g => g.sign > 0) || { cells: [] };
    const minus = dec.groups.find(g => g.sign < 0) || { cells: [] };
    const p = plus.cells.length, q = minus.cells.length, f = dec.fixed[0];
    const maxAbs = Math.max(Math.abs(f - q), Math.abs(f + p));
    const pairs = [];
    for (let e = 0; e <= p; e++) for (let o = 0; o <= q; o++) {
      const s = f + e - o;
      if (s === ref.value || s === -ref.value) pairs.push([e, o]);
    }
    return { plus, minus, f, p, q, maxAbs, extreme: maxAbs === ref.value && ref.value > 0, zero: ref.value === 0, pairs };
  }

  // 返回 {lines:[字符串], regions:[{cells,color}], shared:Set, clues:[cell]}
  function narration(rule, ctx, st, conclusions) {
    const N = ctx.N;
    const clues = (ctx.clues || []);
    const concl = conclusions || rule.__conclusions || [];
    const forcedMap = new Map(concl.map(c => [c.cell, c.val]));
    const find = ref => clues.find(c => c.cell === ref.cell && c.value === ref.value) || ref;
    const regionFor = (cells, sign) => ({ cells: sortCells(cells), color: sign > 0 ? 'gold' : 'blue' });
    const out = { lines: [], regions: [], shared: [], clues: [] };

    if (rule.type === RULE_FILL) {
      const ref = find(rule.clue);
      const m = clueMechanism(N, st, ref);
      out.clues = [ref.cell];
      if (m.plus.cells.length) out.regions.push(regionFor(m.plus.cells, 1));
      if (m.minus.cells.length) out.regions.push(regionFor(m.minus.cells, -1));
      out.lines.push(`线索 ${cellLabel(N, ref.cell)} 显示 ${ref.value}，是邻域内浅色（偶 r+c）与深色（奇 r+c）雷数差的绝对值。`);
      if (m.extreme) {
        out.lines.push(`扣除已知雷的固定贡献后，带符号和能达到的最大差值正是 ${ref.value}：两色容量已到极值，只能一组占满、另一组排空。`);
      } else if (m.zero) {
        out.lines.push('显示 0 要求浅、深两色的雷数相等；结合当前已知贡献与各组容量，这个相等数被钉死在 0 或满额。');
      } else {
        out.lines.push('扣除已知雷的固定贡献后，两色组的雷数必须满足带符号和等于 ±' + ref.value + '；在现有容量下，下列颜色组的雷数已被唯一确定。');
      }
      const forced = forcedMap;
      for (const g of [m.plus, m.minus]) {
        if (!g.cells.length) continue;
        const vals = g.cells.map(c => forced.get(c));
        if (vals.every(v => v === MINE)) out.lines.push(`${colorWord(g.sign)}组 ${cn(N, g.cells)} 必须全部是雷，名额恰好占满。`);
        else if (vals.every(v => v === SAFE)) out.lines.push(`${colorWord(g.sign)}组 ${cn(N, g.cells)} 必须全部为空。`);
      }
      return out;
    }

    if (rule.type === RULE_PAIR) {
      const c1 = find(rule.c1), c2 = find(rule.c2);
      out.clues = [c1.cell, c2.cell];
      const refs = resolveClues(ctx, [c1, c2]);
      const res = backbone(N, st, refs, { adj: ctx.adj });
      const dec = res && res.dec;
      if (dec) {
        const sharedCells = dec.groups.filter(g => (g.mask & 3) === 3).flatMap(g => g.cells);
        out.shared = sortCells(sharedCells);
        for (const g of dec.groups) {
          if (g.mask === 3) out.regions.push(regionFor(g.cells, g.sign));
          else out.regions.push(regionFor(g.cells, g.sign));
        }
      }
      if (rule.variant === VARIANT_BALANCE) {
        const bw = balanceWitness(N, st, c1, c2, ctx.adj);
        const t = bw ? bw.target : rule.balance.target;
        out.lines.push(`线索 ${cellLabel(N, c1.cell)}=${c1.value} 与 ${cellLabel(N, c2.cell)}=${c2.value} 共同看到的格子，雷在两条带符号和里同号，相消后完全抵消。`);
        if (bw && c1.value === c2.value && bw.K === 0 && bw.forced === SAFE) {
          out.lines.push(`相消后两边的差别只剩 ${cellLabel(N, t)} 这一格（权重 ${bw.w > 0 ? '+1' : '−1'}）。两个带符号和的绝对值同为 ${c1.value}，它们的差只能是 0 或 ±${2 * c1.value}；这一格是否为雷只让差偏移 1，故它不能是雷，${cellLabel(N, t)} 必为空。`);
        } else if (bw && bw.forced != null) {
          out.lines.push(`相消后的残差只由 ${cellLabel(N, t)} 这一格决定（含已知独有雷的固定偏移 ${bw.K}）；两条线索允许的带符号差集合为 {${bw.allowed.slice().sort((a, b) => a - b).join('、')}}，逐格核对后只有${cellLabel(N, t)} 取${bw.forced === MINE ? '雷' : '空'}时成立。`);
        }
        appendForcedGroupLines(out, N, dec, forcedMap, new Set([t]));
        return out;
      }
      if (rule.variant === VARIANT_SAT_PARITY) {
        const spFirst = satParityWitness(N, st, c1, c2, ctx.adj);
        const sp = spFirst || satParityWitness(N, st, c2, c1, ctx.adj);
        const d = rule.parity || {};
        const shared = sp ? sp.shared : d.shared || [];
        const sm = sp ? sp.sharedMines : d.sharedMines;
        const satClue = d.satClue || (spFirst ? c2 : c1);
        const parityClue = d.parityClue || (spFirst ? c1 : c2);
        const target = sp ? sp.target : d.target;
        out.lines.push(`线索 ${cellLabel(N, satClue.cell)}=${satClue.value} 的两色未知组容量差已到极值，只能一组全雷、另一组全空；它与线索 ${cellLabel(N, parityClue.cell)}=${parityClue.value} 共有的异色格 ${cn(N, shared)} 因此恰有 ${sm} 颗雷。`);
        out.lines.push(`带符号和与邻雷总数同奇偶（−1 与 +1 同奇偶）。共有格已贡献 ${sm} 颗雷，线索 ${cellLabel(N, parityClue.cell)} 还剩目标 ${cellLabel(N, target)} 这一个未知格，奇偶余量把它唯一钉为${(sp ? sp.forced : 0) === MINE ? '雷' : '空'}。`);
        appendForcedGroupLines(out, N, dec, forcedMap, new Set([target, ...shared]));
        return out;
      }
      // capacity：通用相消 + 颜色组容量
      out.lines.push(`两条线索共同看到的格子在带符号和中同号相消，只剩各自独有的颜色组参与比较。`);
      appendForcedGroupLines(out, N, dec, forcedMap, null);
      return out;
    }

    if (rule.type === RULE_NETWORK) {
      const refs = resolveClues(ctx, rule.clues) || rule.clues || [];
      out.clues = refs.map(c => c.cell);
      out.wiki = { anchor: 'n-color-network', label: '多线索颜色相消网络' };
      // 分组以证书为准：校验器已从当前 st 独立重算并逐字段比对过 rule.groups。
      const groups = Array.isArray(rule.groups) ? rule.groups : [];
      const fixed = Array.isArray(rule.fixed) ? rule.fixed : groups.map(() => 0);
      const badge = i => ['①', '②', '③', '④', '⑤', '⑥'][i] || String(i + 1);
      for (const g of groups) out.regions.push(regionFor(g.cells, g.sign));
      const sharedCells = groups.filter(g => {
        let n = 0; for (let i = 0; i < refs.length; i++) if (g.mask & (1 << i)) n++;
        return n >= 2;
      }).flatMap(g => g.cells);
      out.shared = sortCells(sharedCells);

      const k = refs.length, G = groups.length;
      out.lines.push(`这 ${k} 条线索按 [N] 相消规则读数：显示值是邻域内浅色格（r+c 偶）与深色格（r+c 奇）雷数差的绝对值。`);
      out.lines.push(`把它们邻域里的未知格按“被哪几条线索共同看到 × 颜色”分成 ${G} 个颜色组，每组雷数只能在 0 到组格数之间；被多条线索共有的组在各带符号和里同号出现，相消时整体抵消（描边格）。`);

      // 每条线索的容量可达区间端点，用于点出“满额极值”线索。
      const clueExtreme = refs.map((r, ci) => {
        let L = fixed[ci] || 0, U = L;
        for (const g of groups) {
          if (!(g.mask & (1 << ci))) continue;
          if (g.sign > 0) U += g.cells.length; else L -= g.cells.length;
        }
        const maxAbs = Math.max(Math.abs(L), Math.abs(U));
        return { saturated: r.value > 0 && r.value === maxAbs, L, U };
      });

      const pins = rule.pins || [];
      for (const pin of pins) {
        const g = groups[pin.g];
        if (!g) continue;
        const owners = [];
        for (let i = 0; i < refs.length; i++) if (g.mask & (1 << i)) owners.push(i);
        const role = owners.length >= k && k > 1 ? '所有线索共有'
          : owners.length === 1 ? `线索${badge(owners[0])}独有`
          : `线索${owners.map(badge).join('、')}共有`;
        const full = pin.count === g.cells.length;
        const satOwners = owners.filter(i => clueExtreme[i]?.saturated);
        let mechanism;
        if (full) {
          mechanism = satOwners.length
            ? `这组的容量被${satOwners.map(i => '线索' + badge(i)).join('、')}的显示值顶到上限，必须整组占满`
            : '把各线索等式中的共有组相消后，这组所在的残差容量被显示值夹到唯一满额端点';
        } else {
          mechanism = satOwners.length
            ? `线索${satOwners.map(i => badge(i)).join('、')}的容量极值要求这组贡献为 0`
            : '把共有组相消并代入各组容量后，这组雷数被夹到下限 0';
        }
        out.lines.push(`${role}的${colorWord(g.sign)}组 ${cn(N, g.cells)}（${g.cells.length} 格）：${mechanism}，所以${full ? '全部是雷' : '全部为空'}。`);
      }
      const targetCell = ctx.targetCell;
      const targetPin = targetCell != null && pins.find(p => groups[p.g] && groups[p.g].cells.includes(targetCell));
      if (targetPin) {
        const tv = forcedMap.get(targetCell);
        out.lines.push(`因此 ${cellLabel(N, targetCell)} 必为${tv === MINE ? '雷' : '空'}。`);
      }
      return out;
    }

    if (rule.type === RULE_TOTAL) {
      out.clues = (rule.clues || []).map(c => c.cell);
      const tr = totalRemaining(N, st, ctx.total);
      if (rule.variant === VARIANT_WHOLE || !(rule.clues || []).length) {
        out.lines.push(`[R] 全盘共 ${ctx.total} 颗雷，当前已确定 ${tr.known} 颗，还剩 ${tr.need} 颗，而未知格恰有 ${tr.unknown} 个：名额要么全部占满，要么全部排空。`);
        return out;
      }
      const refs = resolveClues(ctx, rule.clues);
      const res = backbone(N, st, refs, { total: ctx.total, adj: ctx.adj });
      if (res && res.dec) for (const g of res.dec.groups) out.regions.push(regionFor(g.cells, g.sign));
      const outside = res ? res.outside : [];
      out.lines.push(`[R] 全盘共 ${ctx.total} 颗雷，当前已确定 ${tr.known} 颗，还剩 ${tr.need} 颗要放进 ${tr.unknown} 个未知格。`);
      if (outside.length) {
        const floor = tr.need - outside.length;
        if (floor > 0) out.lines.push(`这些线索邻域之外还有 ${outside.length} 个未知格，最多容纳 ${outside.length} 颗，所以线索颜色组至少要放 ${floor} 颗；总额等式很紧。`);
      }
      out.lines.push('把剩余名额与线索的颜色组容量联立，下列颜色组的雷数被唯一钉为 0 或满额。');
      const forced = forcedMap;
      if (res) {
        for (const g of res.groups) {
          const vals = g.cells.map(c => forced.get(c));
          if (!vals.length || !vals.every(v => v !== undefined && v === vals[0])) continue;
          out.lines.push(`${colorWord(g.sign)}组 ${cn(N, g.cells)} 只能${vals[0] === MINE ? '全部为雷' : '全部为空'}。`);
        }
        const ov = outside.map(c => forced.get(c));
        if (ov.length && ov.every(v => v !== undefined && v === ov[0]))
          out.lines.push(`线索邻域外的未知格 ${cn(N, outside)} 只能${ov[0] === MINE ? '全部为雷' : '全部为空'}。`);
      }
      return out;
    }
    return { lines: ['N 相消推导'], regions: [], shared: [], clues: [] };
  }

  return {
    RULE_FILL, RULE_PAIR, RULE_TOTAL, RULE_NETWORK,
    SOLVE_DEADLINE_MS,
    VARIANT_BALANCE, VARIANT_SAT_PARITY, VARIANT_CAPACITY, VARIANT_WHOLE,
    sign, neighbors, cellLabel,
    decompose, backbone, balanceWitness, satParityWitness,
    networkCSP, extremePins, networkStep, networkComponent, findNetworkGoalStep, findCoreNetworkStep, buildNetworkStages,
    fillStep, pairStep, totalStep, totalWholeStep,
    findGoalStep, solveGoal, inspectRule, verifyStep, narration,
  };
});
