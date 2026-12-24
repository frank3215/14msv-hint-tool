'use strict';
// 第三轮反例驱动测试：独立审查 feat/conn-gate-quota 的通用 conn-gate-quota。
//
// 本文件不假设前两轮结论正确。所有“目标强制”结论都由独立于 proof_rules/search 的
// 穷举 [C] 模型求解器给出，并额外用“去掉 [C] 后目标可空”证明连通条件确实参与推导。
//
// 结果分两类：
//   1) R3-Z1 红例（当前实现的真实能力缺口）：盘面没有任何已知旗雷，三个切口的两侧
//      各由一条精确线索强迫出一颗雷（clue-clue 锚点）。数学上是合法的直接证明，但
//      findGeneralConnGateQuotaStep 开头 `mines.length < 1` 直接返回 null，且证书
//      witness 只支持 known / clue(单已知雷锚点)，无法表达“双线索区域”见证。
//      proveHint 对该盘只能走反证，不构成 direct conn-gate-quota。
//   2) 安全/正确性守卫（当前应全部通过）：联合容量在覆盖不变量下精确、伪造 pin /
//      重叠残组 / 假见证 / 错容量一律被公共校验器拒绝、finder 产物两两不交且可重放、
//      新 schema 文本渲染无 NaN/undefined。
//
// 红例未补齐前本文件以非零状态退出。
const assert = require('node:assert/strict');
const Core = require('./proof_core');
const Rules = require('./proof_rules');
const Cert = require('./proof_certificate');
const ProofSearch = require('./proof_search');
const Prover = require('./prover');

const MINE = Core.MINE, SAFE = Core.SAFE, UNK = Core.UNK;

// ---------- 独立 [C] 模型求解器（不调用 proof_rules/search） ----------
function parseBoard(rows) {
  const N = rows.length;
  const state = new Int8Array(N * N).fill(UNK);
  const digits = new Map();
  for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
    const ch = rows[r][c], i = r * N + c;
    if (ch === 'F') state[i] = MINE;
    else if (ch === '?') state[i] = SAFE;
    else if (ch >= '0' && ch <= '8') { state[i] = SAFE; digits.set(i, Number(ch)); }
    else if (ch !== '.') throw new Error('非法盘面字符 ' + ch + ' @' + r + ',' + c);
  }
  return { N, state, digits, adj: Core.buildAdj(N) };
}

// 返回 true/false/'limit'。conn=false 时不检查八连通。
function existsModel(rows, assume, conn = true, nodeLimit = 8_000_000) {
  const { N, state, digits, adj } = parseBoard(rows);
  const n = N * N;
  const vars = [];
  const assign = new Int8Array(n).fill(UNK);
  for (let i = 0; i < n; i++) { assign[i] = state[i]; if (state[i] === UNK) vars.push(i); }
  if (assume) {
    if (state[assume.cell] !== UNK) return state[assume.cell] === assume.val;
    assign[assume.cell] = assume.val;
    vars.splice(vars.indexOf(assume.cell), 1);
  }
  const clues = [...digits.entries()].map(([cell, value]) => ({ cell, value, nb: adj[cell] }));
  vars.sort((a, b) => clues.reduce((s, c) => s + (c.nb.includes(b) ? 1 : 0), 0)
    - clues.reduce((s, c) => s + (c.nb.includes(a) ? 1 : 0), 0));
  let calls = 0;
  function clueFeasible() {
    for (const c of clues) {
      let m = 0, u = 0;
      for (const x of c.nb) {
        if (assign[x] === MINE) m++;
        else if (assign[x] === UNK) u++;
      }
      if (m > c.value || m + u < c.value) return false;
    }
    return true;
  }
  function connOk() {
    if (!conn) return true;
    let start = -1;
    for (let i = 0; i < n; i++) if (assign[i] === MINE) { start = i; break; }
    if (start < 0) return true;
    const seen = new Uint8Array(n);
    const st = [start]; seen[start] = 1;
    while (st.length) {
      const u = st.pop();
      for (const v of adj[u]) if (assign[v] === MINE && !seen[v]) { seen[v] = 1; st.push(v); }
    }
    for (let i = 0; i < n; i++) if (assign[i] === MINE && !seen[i]) return false;
    return true;
  }
  function dfs(k) {
    if (++calls > nodeLimit) return 'limit';
    if (k === vars.length) return connOk();
    const i = vars[k];
    for (const val of [MINE, SAFE]) {
      assign[i] = val;
      if (clueFeasible() && dfs(k + 1) === true) return true;
      assign[i] = UNK;
    }
    return false;
  }
  return dfs(0);
}

// 独立穷举：给定配额线索与残组并集 R，求满足各线索剩余名额的最多雷数。
function exactJointCapacity(rows, quotaCells, R) {
  const { state, digits, adj } = parseBoard(rows);
  const qs = quotaCells.map(cell => {
    const value = digits.get(cell);
    let m = 0; const U = [];
    for (const j of adj[cell]) { if (state[j] === MINE) m++; else if (state[j] === UNK) U.push(j); }
    return { cap: value - m, U };
  });
  const uniq = [...new Set(R)];
  let best = 0;
  for (let mask = 0; mask < (1 << uniq.length); mask++) {
    const chosen = new Set();
    let cnt = 0;
    for (let i = 0; i < uniq.length; i++) if (mask & (1 << i)) { chosen.add(uniq[i]); cnt++; }
    let ok = true;
    for (const q of qs) {
      let c = 0;
      for (const x of q.U) if (chosen.has(x)) c++;
      if (c > q.cap) { ok = false; break; }
    }
    if (ok && cnt > best) best = cnt;
  }
  return best;
}

function ctxFor(rows, clues, target) {
  const N = rows.length;
  const facts = Array.from(Core.parseRows(N, rows, false));
  return { N, n: N * N, rows, facts, clues, adj: Core.buildAdj(N), conn: true, target: { cell: target, value: MINE } };
}
function verifyStep(ctx, step) {
  return Cert.verifyProof({ ...ctx, version: 1, mode: 'direct', root: { direct: true, steps: [step] } });
}

const failures = [];
function record(label, fn) {
  try { fn(); console.log('[PASS] ' + label); }
  catch (e) { failures.push(label + ' :: ' + e.message); console.log('[RED ] ' + label + ' :: ' + e.message); }
}

// ===========================================================================
// R3-Z1：零已知旗雷，双线索区域互为锚点的直接 conn-gate-quota
//
// 9x9，目标 t=43=(4,7)。三条整行切口：
//   G1={43,30,31} G2={43,39,40} G3={43,48,49}
// 顶部线索 13=1 的未知邻格 {21,22,23} 与底部线索 66=1 的未知邻格 {57,58} 各恰有一雷；
// 两区域在完整非安全图中连通，但删除任一切口后分离。[C] 迫使两雷间雷路穿过切口 ⇒
// 每个切口至少一雷。残组并集由配额线索 38=1、41=1 联合容量上界为 2 < 3。
// 全盘没有任何 F；当前 finder 的 `mines.length<1 → null` 使该直接证书无法生成。
// ===========================================================================
const Z1 = {
  id: 'R3-Z1-zero-mine-two-clue-anchors',
  rows: [
    '?????????',
    '????1????',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '???1???.?',
    '?????????',
  ],
  clues: [{ cell: 13, value: 1 }, { cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 66, value: 1 }],
  target: 43,
  topRegion: [21, 22, 23],
  bottomRegion: [57, 58],
  gates: [[30, 31], [39, 40], [48, 49]],
  quotaCells: [38, 41],
  residualUnion: [30, 31, 39, 40, 48, 49],
};

(function z1OracleAndStructure() {
  const { rows, target } = Z1;
  const safeC = existsModel(rows, { cell: target, val: SAFE }, true);
  const mineC = existsModel(rows, { cell: target, val: MINE }, true);
  assert.notEqual(safeC, 'limit', '求解器超预算');
  assert.notEqual(mineC, 'limit', '求解器超预算');
  assert.equal(safeC, false, '存在目标为空的合法 [C] 模型');
  assert.equal(mineC, true, '不存在目标为雷的模型，盘面矛盾');
  console.log('[ORACLE PASS] ' + Z1.id + '：目标在全部合法 [C] 模型中为雷');

  // 连通条件确实关键：去掉 [C] 后目标可以为空。
  const safeNoC = existsModel(rows, { cell: target, val: SAFE }, false);
  assert.notEqual(safeNoC, 'limit');
  assert.equal(safeNoC, true, '去掉 [C] 后应存在目标为空模型，否则本例不是连通门结构');
  console.log('[ORACLE PASS] ' + Z1.id + '：去掉 [C] 后目标可空，连通前提参与推导');

  // 独立图论核对：完整图两区域连通，删除每个切口后分离。
  const N = Z1.rows.length;
  const adj = Core.buildAdj(N);
  const st = Array.from(Core.parseRows(N, Z1.rows, false));
  const comp0 = Core.connComps(st, -1, adj, N * N);
  assert.equal(comp0[Z1.topRegion[0]], comp0[Z1.bottomRegion[0]], '两线索区域在完整图中不连通');
  for (const R of Z1.gates) {
    const G = new Set([target, ...R]);
    const comp = Core.connComps(st, G, adj, N * N);
    const topIds = new Set(Z1.topRegion.map(x => comp[x]));
    const botIds = new Set(Z1.bottomRegion.map(x => comp[x]));
    const sep = ![...topIds].some(id => botIds.has(id));
    assert.ok(sep, '切口 ' + JSON.stringify(R) + ' 未分离两侧线索区域');
  }
  console.log('[STRUCT PASS] ' + Z1.id + '：3 个切口均为两侧线索区域的真实割');

  // 独立容量核对：联合上界恰为 2 < 3。
  const cap = exactJointCapacity(Z1.rows, Z1.quotaCells, Z1.residualUnion);
  assert.equal(cap, 2, '独立穷举容量应为 2，实际 ' + cap);
  assert.ok(Z1.gates.length > cap, '通道数必须超过容量');
  console.log('[CAP PASS] ' + Z1.id + '：独立穷举联合容量=' + cap + '，k=3 > cap');
})();

// 红断言：finder 必须产出可由公共校验器重放的 conn-gate-quota 证书。
record(Z1.id + ' finder 应产出可校验的零雷双线索锚点证书', () => {
  const ctx = ctxFor(Z1.rows, Z1.clues, Z1.target);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, { cell: Z1.target, value: MINE });
  assert.ok(step, 'findConnGateQuotaStep 返回 null：零已知雷的 clue-clue 见证缺口');
  assert.ok(step.rule && step.rule.type === 'conn-gate-quota', '规则类型不是 conn-gate-quota');
  const checked = verifyStep(ctx, step);
  assert.ok(checked.ok, checked.errors.join('；'));
});

// 记录端到端现状（反证不算 direct）。
(function z1E2E() {
  const ev = Z1.clues.map(x => ({ kind: 'clue', ...x })).concat([{ kind: 'conn' }]);
  const res = ProofSearch.proveHint({ N: Z1.rows.length, rows: Z1.rows, evidence: ev, target: { cell: Z1.target, value: MINE } },
    { preferences: { avoidRefutation: true } });
  const root = res?.proof?.root;
  const direct = !!root && root.direct === true && !root.assume;
  console.log('[INFO] ' + Z1.id + ' proveHint direct=' + direct +
    ' assume=' + JSON.stringify(root?.assume || null) +
    ' steps=[' + ((root?.steps || []).map(s => s.rule?.type || s.kind).join(',')) + ']');
  if (direct && (root.steps || []).some(s => s.rule?.type === 'conn-gate-quota')) {
    console.log('[NOTE] 端到端已存在 direct conn-gate-quota（与直接 finder 红断言并存时以 finder 为准）');
  }
})();

// ===========================================================================
// 安全/正确性矩阵：在一个当前可生成的合法一般规则上做变异，校验器必须拒绝。
// 基线 R3-G1 = 第二轮 R2-C1 的三配额重叠盘（finder 产出 cap=2,k=3）。
// ===========================================================================
const G1 = {
  id: 'R3-G1-security-matrix',
  rows: [
    '?????????',
    '????F????',
    '???.....?',
    '??1..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '????F??.?',
    '?????????',
  ],
  clues: [{ cell: 29, value: 1 }, { cell: 38, value: 1 }, { cell: 41, value: 1 }],
  target: 43,
};
const g1Ctx = ctxFor(G1.rows, G1.clues, G1.target);
const g1Step = Rules.findConnGateQuotaStep(g1Ctx, g1Ctx.facts, { cell: G1.target, value: MINE });
assert.ok(g1Step, '安全矩阵基线必须能生成规则');
assert.equal(verifyStep(g1Ctx, g1Step).ok, true, '基线规则必须通过校验');
const baseRule = g1Step.rule;

function expectReject(label, mutate) {
  record(label, () => {
    const rule = JSON.parse(JSON.stringify(baseRule));
    mutate(rule);
    let err = null;
    try { err = Rules.validateConnGateQuotaRule(rule, g1Ctx, g1Ctx.facts); }
    catch (e) { err = 'threw:' + e.message; }
    assert.ok(err, '伪造/变异证书竟被校验器接受：' + JSON.stringify(rule).slice(0, 200));
  });
}

expectReject('重叠残组必须被拒绝', r => {
  const shared = r.gates[0].residual[0];
  r.gates[1].residual = r.gates[1].residual.concat([shared]);
  r.gates[1].cells = [...new Set([...r.gates[1].cells, shared])].sort((a, b) => a - b);
});
expectReject('非饱和线索伪造 pin 必须被拒绝', r => {
  // 29=1 在基线中 cap=1（非饱和），其邻格 30 不得被钉空。
  r.pins = [{ cell: 30, clue: { cell: 29, value: 1 } }];
  r.core = [30, ...r.core].sort((a, b) => a - b);
  r.gates.forEach(g => { g.cells = [...new Set([...g.cells, 30])].sort((a, b) => a - b); });
});
expectReject('pin 引用不存在线索必须被拒绝', r => {
  r.pins = [{ cell: 7, clue: { cell: 999, value: 0 } }];
  r.core = [7, ...r.core].sort((a, b) => a - b);
  r.gates.forEach(g => { g.cells = [...new Set([...g.cells, 7])].sort((a, b) => a - b); });
});

// 用带真实饱和线索 8=1（邻旗 16，U=[7]）的 T2 规则，精确测试 pin 归属。
const T2rows = [
  '???????.1',
  '????F??F?',
  '???.....?',
  '???..??.?',
  '??1..1?.?',
  '???..??.?',
  '???.....?',
  '????F??.?',
  '?????????',
];
const T2clues = [{ cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 8, value: 1 }];
const t2Ctx = ctxFor(T2rows, T2clues, 43);
const t2Step = Rules.findConnGateQuotaStep(t2Ctx, t2Ctx.facts, { cell: 43, value: MINE });
assert.ok(t2Step && verifyStep(t2Ctx, t2Step).ok, 'T2 pin 基线必须可生成并通过校验');
const t2Rule = t2Step.rule;
record('pin 格不属于饱和线索 U 必须被拒绝', () => {
  const r = JSON.parse(JSON.stringify(t2Rule));
  // 线索 8 饱和但 U 只有 [7]；把 pin 改挂到未知格 21（不是其邻格）。
  assert.equal(t2Ctx.facts[21], UNK, '前置：21 必须是未知格');
  r.pins = [{ cell: 21, clue: { cell: 8, value: 1 } }];
  r.core = [21, 43].sort((a, b) => a - b);
  r.gates.forEach(g => { g.cells = [21, 43, ...g.residual].sort((a, b) => a - b); });
  const err = Rules.validateConnGateQuotaRule(r, t2Ctx, t2Ctx.facts);
  assert.ok(err && /未知邻格|饱和/.test(err), 'pin 格不在饱和线索 U 应被拒绝，实际：' + err);
});
record('同一格被多个 pin 重复登记不影响（去重后仍合法）', () => {
  const r = JSON.parse(JSON.stringify(t2Rule));
  r.pins = [r.pins[0], { cell: 7, clue: { cell: 8, value: 1 } }];
  const err = Rules.validateConnGateQuotaRule(r, t2Ctx, t2Ctx.facts);
  assert.equal(err, null, '重复 pin 应被 Set 去重接受：' + err);
});
expectReject('虚报 cap 必须被拒绝', r => { r.cap = 0; r.capacity = 0; });
expectReject('残组落在配额并集 V 外必须被拒绝', r => {
  r.gates[0].residual = [21];
  r.gates[0].cells = [r.target, 21].sort((a, b) => a - b);
});
expectReject('target 不在 core 必须被拒绝', r => { r.core = r.core.filter(x => x !== r.target); });
expectReject('重复 gate 必须被拒绝', r => { r.gates.push(JSON.parse(JSON.stringify(r.gates[0]))); });
expectReject('伪造 known 见证（同分量）必须被拒绝', r => {
  r.gates.forEach(g => { if (g.witness && g.witness.kind === 'known') g.witness = { kind: 'known', a: 13, b: 16 }; });
});
expectReject('gate 格组含已知雷/安全格必须被拒绝', r => {
  // 13 是基线盘的已知旗雷（F），gate cells 不允许非 UNK。
  r.gates[0].cells = [13, ...r.gates[0].cells].sort((a, b) => a - b);
});

// 覆盖不变量下联合容量与独立穷举一致（基线残组并集）。
record('联合容量独立对拍（G1 残组并集）', () => {
  const R = [...new Set(baseRule.gates.flatMap(g => g.residual))];
  const want = exactJointCapacity(G1.rows, [29, 38, 41], R);
  assert.equal(want, baseRule.cap, '独立容量 ' + want + ' 与规则 cap ' + baseRule.cap + ' 不一致');
  const checked = verifyStep(g1Ctx, g1Step);
  assert.ok(checked.ok, checked.errors.join('；'));
});

// finder 产物不变量：任意成功输出的残组必须两两不交（防止静默支持重叠）。
record('finder 输出残组两两不交（G1）', () => {
  const seen = new Set();
  for (const g of baseRule.gates) for (const x of g.residual) {
    assert.ok(!seen.has(x), 'finder 产出重叠残组 ' + x);
    seen.add(x);
  }
});

// 渲染守卫：多配额 + pin 新 schema 文本不得出现 NaN/undefined。
record('新 schema（多配额+pin）渲染无 NaN/undefined 且容量正确', () => {
  const ctx = t2Ctx;
  const step = t2Step;
  const proof = { version: 1, N: 9, rows: T2rows, facts: Array.from(ctx.facts), clues: T2clues,
    conn: true, target: { cell: 43, value: MINE }, mode: 'direct', root: { direct: true, steps: [step] } };
  const text = Prover.renderProofText(proof);
  assert.ok(!/NaN|undefined|Infinity|\[object/.test(text), '渲染出现异常占位：' + text.slice(0, 200));
  assert.match(text, /至多容纳\s*2\s*颗雷/, '容量文案数量错误：' + text.slice(0, 300));
});

// ===========================================================================
console.log('\n==== 第三轮汇总 ====');
console.log('失败/缺口断言数: ' + failures.length);
for (const f of failures) console.log(' - ' + f);
process.exit(failures.length > 0 ? 1 : 0);
