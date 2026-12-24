'use strict';
// 第二轮反例驱动测试：审查“刚泛化后”的 conn-gate-quota 仍漏掉的结构。
//
// 与 test_conn_gate_generalization.js 相同，每个红例都先用独立于 proof_rules/search
// 的穷举 [C] 求解器证明盘面合法、目标在所有合法 [C] 模型中为雷，再断言“直接生成器”
// 应当产出可由公共校验器重放的 conn-gate-quota 证书。
//
// 关键区分：proveHint 在反证假设下能证（root.assume 非空）不算 conn-gate-quota direct
// 已生成；本文件同时检查是否存在 direct=true 且含 conn-gate-quota 的证书。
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
  }
  return { N, state, digits, adj: Core.buildAdj(N) };
}

function existsModel(rows, assume, conn = true, nodeLimit = 4_000_000) {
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

function verifyForcedMine(rows, target) {
  const safe = existsModel(rows, { cell: target, val: SAFE }, true);
  const mine = existsModel(rows, { cell: target, val: MINE }, true);
  assert.notEqual(safe, 'limit', '求解器超预算');
  assert.notEqual(mine, 'limit', '求解器超预算');
  assert.equal(safe, false, '存在目标为空的合法 [C] 模型');
  assert.equal(mine, true, '不存在目标为雷的模型，盘面矛盾');
}

function ctxFor(c) {
  const N = c.rows.length;
  const facts = Array.from(Core.parseRows(N, c.rows, false));
  return { N, n: N * N, rows: c.rows, facts, clues: c.clues, adj: Core.buildAdj(N), conn: true, target: c.target };
}

function verifyStep(ctx, step) {
  return Cert.verifyProof({ ...ctx, version: 1, mode: 'direct', root: { direct: true, steps: [step] } });
}

function directConnGateProof(res) {
  const root = res?.proof?.root;
  if (!res.ok || !root || root.direct !== true || root.assume) return false;
  return (root.steps || []).some(s => s.rule?.type === 'conn-gate-quota');
}

// ---------- R2-A：单颗已知旗 + clue 容量见证 + 两条配额线索联合容量 ----------
//
// 拓扑沿用第一轮 T1 的“左右两条走廊”：目标 43=(4,7) 切断右走廊，左走廊是 c3/c4
// 两列 3 行的瓶颈；三个不交整行切口 R1={30,31}、R2={39,40}、R3={48,49} 都是割。
// 与 T1 的差别：顶部已知雷 13 被替换成线索 13=1，它强制顶部候选区 {21,22,23}
// 出雷；三个 gate 全部只能用 clue 见证（锚点是唯一旗 67）。
// 联合容量：Q38 管 c3 列（cap1）、Q41 管 c4 列（cap1），残组并集至多 2 雷 < 3 通道。
//
// 现状：findGeneralConnGateQuotaStep 开头 `mines.length < 2` 直接返回 null，
// 而 clue 见证本只需一颗已知雷（findConnGateWitness 的 clue 分支）。
// proveHint 只能在“假设 43 为空”的反证子树里用 clue-cut 推出中间雷，没有 direct 证书。
const R2_A = {
  id: 'R2-A-one-mine-clue-witness-multi-quota',
  focus: '类别6：仅 1 颗已知雷时，clue 见证 + 多配额联合容量',
  rows: [
    '?????????',
    '????1????',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '????F??.?',
    '?????????',
  ],
  clues: [{ cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 13, value: 1 }],
  target: { cell: 43, value: MINE },
  requireWitnessBridge: true,
  // 期望生成形态：>=2 条配额线索、>=3 通道、core 含目标，且至少一个 gate 用 clue 见证。
  expectRule: rule => Array.isArray(rule.quotas) && rule.quotas.length >= 2 &&
    rule.gates.length >= 3 && Array.isArray(rule.core) && rule.core.includes(43) &&
    rule.gates.some(g => g.witness && g.witness.kind === 'clue'),
  // 手工写出的期望证书：证明校验器/数学接受该结构，缺口仅在自动生成。
  handRule() {
    const mk = R => ({
      cells: [43, ...R].sort((a, b) => a - b),
      residual: R.slice().sort((a, b) => a - b),
      witness: { kind: 'clue', clue: { cell: 13, value: 1 }, cells: [21, 22, 23], b: 67, need: 1, outside: 0 },
    });
    return {
      type: 'conn-gate-quota',
      quotas: [{ cell: 38, value: 1 }, { cell: 41, value: 1 }],
      target: 43, core: [43], cap: 2, capacity: 2, pins: [],
      gates: [mk([30, 31]), mk([39, 40]), mk([48, 49])],
    };
  },
};

// ---------- R2-C1（当前已支持，回归覆盖）：3 条配额线索且 U 重叠不重复计数 ----------
// 在 T1 上额外加线索 29=1，其 U={21,30,39} 与 Q38 的 U 在 {30,39} 重叠；
// jointQuotaCapacity 精确枚举仍得 cap=2（重叠格不重复计），finder 应成功。
const R2_C1 = {
  id: 'R2-C1-three-quota-overlap-ok',
  focus: '类别1/2：3+ 配额线索、U 重叠的保守联合容量（当前应绿）',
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
  target: { cell: 43, value: MINE },
};

// ---------- R2-B（当前已支持，组合覆盖）：前序先把“第二颗雷”落成格值，gate 再组合 ----------
// 与 R2-A 同为单旗 67 + clue13 见证，但额外有饱和线索 66=1（旗 67 已在其邻格），
// 先钉空 57/58；局部 clue-unit/clue-cut 可在无假设下推出具体雷格，使已知雷数升到 >=2，
// 随后 conn-gate-quota 基于新状态生成。整盘应存在 direct=true 且含 conn-gate-quota 的组合证书。
// 这说明“前序单格结论 -> 更新 st -> gate”的状态级组合已打通（区别于 R2-A 缺的命题/clue 直证）。
const R2_B = {
  id: 'R2-B-prior-cell-derivation-composes-ok',
  focus: '类别3/6：前序单格推导落格后与 gate 组合（当前应绿）',
  rows: [
    '?????????',
    '????1????',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '???1F??.?',
    '?????????',
  ],
  clues: [{ cell: 13, value: 1 }, { cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 66, value: 1 }],
  target: { cell: 43, value: MINE },
  e2eOnly: true,
};

const RED_CASES = [R2_A];
const GREEN_CASES = [R2_C1, R2_B];

let oraclePassed = 0;
const failures = [];

function runRedCase(c) {
  const label = `${c.id}（${c.focus}）`;
  try {
    verifyForcedMine(c.rows, c.target.cell);
    oraclePassed++;
    console.log(`[ORACLE PASS] ${label}`);
  } catch (e) {
    failures.push(`${label} oracle: ${e.message}`);
    console.log(`[ORACLE FAIL] ${label}: ${e.message}`);
    return;
  }
  const ctx = ctxFor(c);

  // 1) 手工期望证书必须被公共校验器接受（证明这是合法直接证明，而非数学上不成立）。
  const handStep = { kind: 'derive', rule: c.handRule(), conclusions: [{ cell: c.target.cell, val: MINE }] };
  const hand = verifyStep(ctx, handStep);
  if (!hand.ok) {
    failures.push(`${label} 手工期望证书未通过校验: ${hand.errors.join('；')}`);
    console.log(`[HAND  FAIL] ${label}: ${hand.errors.join('；')}`);
  } else {
    console.log(`[HAND  PASS] ${label}：期望结构可被公共校验器重放`);
  }
  // 渲染不得出现 NaN/undefined（类别7 的最小守卫）。
  try {
    const proof = { version: 1, N: ctx.N, rows: c.rows, facts: Array.from(ctx.facts), clues: c.clues,
      conn: true, target: c.target, mode: 'direct', root: { direct: true, steps: [handStep] } };
    const text = Prover.renderProofText(proof);
    assert.ok(!/NaN|undefined/.test(text), '纯文本渲染出现 NaN/undefined');
    console.log(`[RENDER PASS] ${label}：clue 见证多配额卡无 NaN/undefined`);
    if (c.requireWitnessBridge) {
      // 纯文本 general 分支必须像 HTML/单配额分支一样讲清“候选区的雷连到已知雷必经窄口”，
      // 否则读者无法逐步核对“线索还需 N 雷”为何推出“窄口含雷”。
      assert.match(text, /必经窄口|经过窄口|连到已知雷也必须经过窄口/,
        '纯文本 clue 见证卡缺少“候选区雷连到已知雷必经窄口”的关键桥接推理');
      console.log(`[BRIDGE PASS] ${label}：文本含窄口连通桥接推理`);
    }
  } catch (e) {
    failures.push(`${label} 渲染/文案缺口: ${e.message}`);
    console.log(`[RENDER RED ] ${label}: ${e.message}`);
  }

  // 2) 生产 finder 在原始事实上应直接产出期望形态。
  let step = null, finderError = null;
  try { step = Rules.findConnGateQuotaStep(ctx, ctx.facts, c.target); }
  catch (e) { finderError = e.message; }
  try {
    assert.ok(step, 'findConnGateQuotaStep 返回 null：单旗 clue 见证的多配额家族未生成');
    assert.ok(c.expectRule(step.rule), `形态不符：${JSON.stringify(step.rule).slice(0, 240)}`);
    const checked = verifyStep(ctx, step);
    assert.ok(checked.ok, checked.errors.join('；'));
    console.log(`[GAP PASS ] ${label}：finder 已产出可校验的期望证书`);
  } catch (e) {
    failures.push(`${label} finder 缺口: ${e.message}${finderError ? `（抛错 ${finderError}）` : ''}`);
    console.log(`[GAP RED  ] ${label}: ${e.message}${finderError ? `（抛错 ${finderError}）` : ''}`);
  }

  // 3) 端到端：必须存在 direct=true 且含 conn-gate-quota 的证明，反证不算。
  const ev = [...c.clues.map(x => ({ kind: 'clue', ...x })), { kind: 'conn' }];
  const res = ProofSearch.proveHint({ N: c.rows.length, rows: c.rows, evidence: ev, target: c.target },
    { preferences: { avoidRefutation: true } });
  if (directConnGateProof(res)) {
    console.log(`[DIRECT PASS] ${label}：proveHint 给出 direct conn-gate-quota 证明`);
  } else {
    const root = res?.proof?.root;
    const shape = res.ok ? `root.assume=${JSON.stringify(root?.assume)} steps=[${(root?.steps || []).map(s => s.rule?.type || s.kind).join(',')}]`
      : `未找到证明（${String(res.error || '').slice(0, 60)}）`;
    failures.push(`${label} 无 direct conn-gate-quota 证书；现状 ${shape}`);
    console.log(`[DIRECT RED] ${label}: 只有反证/无直接证书 —— ${shape}`);
  }
}

function runGreenCase(c) {
  const label = `${c.id}（${c.focus}）`;
  try {
    verifyForcedMine(c.rows, c.target.cell);
    oraclePassed++;
    const ev = [...c.clues.map(x => ({ kind: 'clue', ...x })), { kind: 'conn' }];
    const res = ProofSearch.proveHint({ N: c.rows.length, rows: c.rows, evidence: ev, target: c.target },
      { preferences: { avoidRefutation: true } });
    if (c.e2eOnly) {
      assert.ok(directConnGateProof(res), '应存在 direct 且含 conn-gate-quota 的组合证明');
      const types = (res.proof.root.steps || []).map(s => s.rule?.type || s.kind).join(',');
      console.log(`[GREEN PASS] ${label}：direct 组合证书 steps=[${types}]`);
      return;
    }
    const ctx = ctxFor(c);
    const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, c.target);
    assert.ok(step, '当前实现应已支持该结构');
    const checked = verifyStep(ctx, step);
    assert.ok(checked.ok, checked.errors.join('；'));
    console.log(`[GREEN PASS] ${label}：已生成并校验 gates=${step.rule.gates.length} cap=${step.rule.cap}`);
  } catch (e) {
    failures.push(`${label} 回归失败: ${e.message}`);
    console.log(`[GREEN FAIL] ${label}: ${e.message}`);
  }
}

for (const c of RED_CASES) runRedCase(c);
for (const c of GREEN_CASES) runGreenCase(c);

console.log('\n==== 第二轮汇总 ====');
console.log(`独立 oracle 通过: ${oraclePassed}/${RED_CASES.length + GREEN_CASES.length}`);
console.log(`失败/缺口断言: ${failures.length}`);
for (const f of failures) console.log(' - ' + f);
// 红例未实现前必须非零退出；全部能力补齐后应为 0。
process.exit(failures.length > 0 ? 1 : 0);
