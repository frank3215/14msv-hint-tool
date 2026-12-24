'use strict';
// 反例驱动测试：conn-gate-quota 尚未支持、但组合中间结论/性质后应当能生成的更一般结构。
// 每个用例都带一个独立于证明算子的穷举/剪枝 [C] 求解器，先证明盘面合法且目标在所有
// 合法模型中为雷，再断言“通用化 gate-quota 生成器”应当产出可校验的直接证书。
// 当前实现下，后半组断言必然失败（finder 返回 null 或只给单线索/单格核）。
const assert = require('node:assert/strict');
const Core = require('./proof_core');
const Rules = require('./proof_rules');
const Cert = require('./proof_certificate');
const ProofSearch = require('./proof_search');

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
  }
  const adj = Core.buildAdj(N);
  return { N, state, digits, adj };
}

// 在 assume={cell,val} 下是否存在合法 [C] 模型；带线索剪枝。
function existsModel(rows, assume, conn = true, nodeLimit = 4_000_000) {
  const { N, state, digits, adj } = parseBoard(rows);
  const n = N * N;
  const vars = [];
  const assign = new Int8Array(n).fill(UNK);
  for (let i = 0; i < n; i++) {
    assign[i] = state[i];
    if (state[i] === UNK) vars.push(i);
  }
  if (assume) {
    if (state[assume.cell] !== UNK) return (state[assume.cell] === assume.val) ? true : false;
    assign[assume.cell] = assume.val;
    vars.splice(vars.indexOf(assume.cell), 1);
  }
  const clues = [...digits.entries()].map(([cell, value]) => ({ cell, value, nb: adj[cell] }));
  vars.sort((a, b) => {
    const score = x => clues.reduce((s, c) => s + (c.nb.includes(x) ? 1 : 0), 0);
    return score(b) - score(a);
  });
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
    if (k === vars.length) return connOk() ? true : false;
    const i = vars[k];
    for (const val of [MINE, SAFE]) {
      assign[i] = val;
      if (clueFeasible()) {
        const r = dfs(k + 1);
        if (r === 'limit') return 'limit';
        if (r === true) return true;
      }
      assign[i] = UNK;
    }
    return false;
  }
  return dfs(0);
}

// 目标在所有 [C] 模型中为雷：目标为安全的模型不存在，且目标为雷的模型存在。
function verifyForcedMine(rows, target) {
  const safe = existsModel(rows, { cell: target.cell, val: SAFE }, true);
  const mine = existsModel(rows, { cell: target.cell, val: MINE }, true);
  assert.notEqual(safe, 'limit', '求解器超预算（盘面未知格过多）');
  assert.notEqual(mine, 'limit', '求解器超预算（盘面未知格过多）');
  assert.equal(safe, false, '存在目标为空的合法 [C] 模型，目标并非必然为雷');
  assert.equal(mine, true, '不存在目标为雷的合法模型，盘面/证据矛盾');
}

function ctxFor(c) {
  const N = c.rows.length;
  const facts = Array.from(Core.parseRows(N, c.rows, false));
  return { N, n: N * N, rows: c.rows, facts, clues: c.clues, adj: Core.buildAdj(N), conn: true, target: c.target };
}

function verifyStep(ctx, step) {
  const checked = Cert.verifyProof({
    ...ctx, version: 1, mode: 'direct', root: { direct: true, steps: [step] },
  });
  assert.ok(checked.ok, checked.errors.join('；'));
}

// ---------- 用例 ----------
// T1：跨两条配额线索的混合残组扇形。每个 gate 的残组同时含 Q1 的 a_i 与 Q2 的 b_i，
// 任何单线索 U 都凑不出家族；联合容量 cap1+cap2=2 < 通道数 3。
const T1 = {
  id: 'T1-two-quota-mixed-fan',
  direction: '跨两条配额线索合并容量',
  rows: [
    '?????????',
    '????F????',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '????F??.?',
    '?????????',
  ],
  clues: [{ cell: 38, value: 1 }, { cell: 41, value: 1 }],
  target: { cell: 43, value: MINE },
  // 期望的通用化形态：一条规则同时引用两条配额线索，联合容量 2，至少 3 个混合残组通道。
  expect: rule => Array.isArray(rule.quotas) && rule.quotas.length >= 2 &&
    rule.gates.length >= 3 && rule.core.length === 1 && rule.core[0] === 43,
  expectDesc: 'rule.quotas>=2 且 gates>=3 的联合容量 conn-gate-quota',
};

// T2：多格公共核 C={t,u}。3 个通道 + 联合容量 2 先推出 C 至少一雷；
// 独立饱和线索 S 证明 u 安全，从而定位 t。当前校验器只接受 core 单格。
const T2 = {
  id: 'T2-multicore-count-then-pin',
  direction: '多格公共核先计 C≥1，再固定其余核格',
  rows: [
    '???????.1',
    '????F??F?',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '????F??.?',
    '?????????',
  ],
  clues: [{ cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 8, value: 1 }],
  target: { cell: 43, value: MINE },
  expect: rule => Array.isArray(rule.core) && rule.core.length >= 2 &&
    rule.core.includes(43) && rule.gates.length >= 3,
  expectDesc: 'core 含目标且长度>=2 的多格核计数步骤',
};

const CASES = [T1, T2];

// ---------- 运行 ----------
let oraclePassed = 0, gapFailures = 0;
const gapReport = [];
for (const c of CASES) {
  const label = `${c.id}（${c.direction}）`;
  try {
    verifyForcedMine(c.rows, c.target);
    oraclePassed++;
    console.log(`[ORACLE PASS] ${label}：目标在全部合法 [C] 模型中为雷`);
  } catch (e) {
    gapFailures++;
    gapReport.push(`${label}  oracle 失败: ${e.message}`);
    console.log(`[ORACLE FAIL] ${label}: ${e.message}`);
    continue;
  }
  const ctx = ctxFor(c);
  let step = null, finderError = null;
  try { step = Rules.findConnGateQuotaStep(ctx, ctx.facts, c.target); }
  catch (e) { finderError = e.message; }
  try {
    assert.ok(step, `${c.id}: 当前 findConnGateQuotaStep 返回 null，无法生成${c.expectDesc}`);
    assert.ok(c.expect(step.rule), `${c.id}: 已生成步骤但形态不是${c.expectDesc}；rule=${JSON.stringify(step.rule).slice(0, 200)}`);
    verifyStep(ctx, step);
    console.log(`[GAP PASS] ${label}：通用化生成器已产出可校验步骤`);
  } catch (e) {
    gapFailures++;
    gapReport.push(`${label}\n    ${e.message}${finderError ? `（finder 抛错: ${finderError}）` : ''}`);
    console.log(`[GAP RED ] ${label}: ${e.message}${finderError ? `（finder 抛错: ${finderError}）` : ''}`);
  }
  // 记录整盘 proveHint 现状（区分“整盘能证”与“算子能生成”）。
  const ev = [...c.clues.map(x => ({ kind: 'clue', ...x })), { kind: 'conn' }];
  const res = ProofSearch.proveHint({ N: c.rows.length, rows: c.rows, evidence: ev, target: c.target },
    { preferences: { avoidRefutation: true } });
  if (res.ok) {
    const root = res.proof.root;
    const direct = root && root.direct === true && !root.assume;
    const types = (root.steps || []).map(s => s.rule?.type || s.kind).join(',');
    console.log(`           proveHint: ok direct=${direct} steps=[${types}]`);
  } else {
    console.log(`           proveHint: 未找到证明（${String(res.error || '').slice(0, 70)}）`);
  }
}

console.log('\n==== 汇总 ====');
console.log(`独立 oracle 通过用例: ${oraclePassed}/${CASES.length}`);
console.log(`通用化缺口断言失败（当前代码预期为红）: ${gapFailures}`);
for (const line of gapReport) console.log(' - ' + line);
// 这些测试在未实现通用化前必须以非零状态退出。
process.exit(gapFailures > 0 ? 1 : 0);
