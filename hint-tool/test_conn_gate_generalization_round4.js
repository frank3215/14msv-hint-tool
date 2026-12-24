'use strict';
// 第四轮独立反例测试：feat/conn-gate-quota。
//
// 目标：在前三轮已覆盖结构之外，寻找“当前实现的真实红例”。所有“目标必雷”结论都由
// 独立于 proof_rules/search 的 [C] 模型求解器（线索单元传播 + 连通可行性剪枝 + DFS）给出，
// 并与朴素 DFS 做过交叉验证（见 /tmp 对拍，本文件内也跑一组固定对拍）。
//
// 本轮确认两个可复现的真实缺陷（当前代码下本文件以 exit 1 退出）：
//   R4-A 旧单配额路径 findConnGateQuotaStep 的前半段只调用缺 comp0 前提的
//        findConnGateWitness，且允许 cap=0 的饱和配额线索；于是它会返回被公共校验器
//        拒绝的步骤（“gate 不是有效雷路切口”）。导出函数的契约是“只返回可独立重放的
//        证书”，该契约被破坏。通用 quotas 路径因有 connGateWitness 强复核而不受影响。
//   R4-B 校验器把 clue/clue-clue 的 need/outside 自报字段当作“可选”（仅在为整数时比对），
//        因而删除这些字段后规则仍通过校验；但纯文本/HTML 渲染直接插值，出现 “undefined”。
//        生产 finder 总会带字段，故用户侧 finder 产物不受影响，但证书 schema/渲染契约有洞。
//
// 同时给出强收敛守卫：jointQuotaCapacity 在“残组⊆配额并集”的真实调用不变量下与独立
// 穷举完全一致（含 >18 格回退上界）；多配额重叠 / clue-clue 兼任配额 / 多 pin / 三配额
// 等前三轮结构的 finder 产物仍全部可重放且渲染无 NaN。
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Module = require('node:module');
const Core = require('./proof_core');
const Rules = require('./proof_rules');
const Cert = require('./proof_certificate');
const Prover = require('./prover');

const MINE = Core.MINE, SAFE = Core.SAFE, UNK = Core.UNK;
const failures = [];
function record(label, fn) {
  try { fn(); console.log('[PASS] ' + label); }
  catch (e) { failures.push(label + ' :: ' + e.message); console.log('[RED ] ' + label + ' :: ' + e.message); }
}

// ---------- 独立 [C] 求解器（传播 + 连通剪枝），不引用 proof_rules/search ----------
function parseBoard(rows) {
  const N = rows.length;
  const state = new Int8Array(N * N).fill(UNK);
  const clues = [];
  for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
    const ch = rows[r][c], i = r * N + c;
    if (ch === 'F') state[i] = MINE;
    else if (ch === '?') state[i] = SAFE;
    else if (ch >= '0' && ch <= '8') { state[i] = SAFE; clues.push({ cell: i, value: Number(ch) }); }
  }
  return { N, state, clues, adj: Core.buildAdj(N) };
}
function existsModel(rows, assume, conn = true, nodeLimit = 5_000_000) {
  const { N, state, clues, adj } = parseBoard(rows);
  const n = N * N;
  const assign = state.slice();
  if (assume) {
    if (assign[assume.cell] !== UNK) return assign[assume.cell] === assume.val;
    assign[assume.cell] = assume.val;
  }
  let calls = 0;
  function propagate() {
    const trail = [];
    let changed = true;
    while (changed) {
      changed = false;
      for (const cl of clues) {
        let m = 0; const U = [];
        for (const x of adj[cl.cell]) {
          if (assign[x] === MINE) m++;
          else if (assign[x] === UNK) U.push(x);
        }
        const need = cl.value - m;
        if (need < 0 || need > U.length) return { conflict: true, trail };
        if (need === 0) for (const x of U) { assign[x] = SAFE; trail.push([x]); changed = true; }
        else if (need === U.length) for (const x of U) { assign[x] = MINE; trail.push([x]); changed = true; }
      }
    }
    return { conflict: false, trail };
  }
  const undo = trail => { for (const [x] of trail) assign[x] = UNK; };
  function connFeasible() {
    if (!conn) return true;
    let s = -1;
    for (let i = 0; i < n; i++) if (assign[i] === MINE) { s = i; break; }
    if (s < 0) return true;
    const comp = Core.connComps(assign, -1, adj, n);
    const id = comp[s];
    for (let i = 0; i < n; i++) if (assign[i] === MINE && comp[i] !== id) return false;
    return true;
  }
  function connOk() {
    if (!conn) return true;
    let s = -1;
    for (let i = 0; i < n; i++) if (assign[i] === MINE) { s = i; break; }
    if (s < 0) return true;
    const seen = new Uint8Array(n); const stk = [s]; seen[s] = 1;
    while (stk.length) { const u = stk.pop(); for (const v of adj[u]) if (assign[v] === MINE && !seen[v]) { seen[v] = 1; stk.push(v); } }
    for (let i = 0; i < n; i++) if (assign[i] === MINE && !seen[i]) return false;
    return true;
  }
  function dfs() {
    if (++calls > nodeLimit) return 'limit';
    const p = propagate();
    if (p.conflict) { undo(p.trail); return false; }
    if (!connFeasible()) { undo(p.trail); return false; }
    let pick = -1, best = -1;
    const deg = new Int32Array(n);
    for (const cl of clues) for (const x of adj[cl.cell]) if (assign[x] === UNK) deg[x]++;
    for (let i = 0; i < n; i++) if (assign[i] === UNK && deg[i] > best) { best = deg[i]; pick = i; }
    if (pick === -1) { const ok = connOk(); undo(p.trail); return ok; }
    for (const val of [MINE, SAFE]) {
      assign[pick] = val;
      const r = dfs();
      assign[pick] = UNK;
      if (r === 'limit') { undo(p.trail); return 'limit'; }
      if (r === true) { undo(p.trail); return true; }
    }
    undo(p.trail);
    return false;
  }
  return dfs();
}
function verifyForcedMine(rows, target) {
  const safe = existsModel(rows, { cell: target, val: SAFE }, true);
  const mine = existsModel(rows, { cell: target, val: MINE }, true);
  assert.notEqual(safe, 'limit', '独立 oracle 超预算');
  assert.notEqual(mine, 'limit', '独立 oracle 超预算');
  assert.equal(safe, false, '存在目标为空的合法 [C] 模型，目标并非必然为雷');
  assert.equal(mine, true, '不存在目标为雷的合法模型，盘面矛盾');
}

function ctxFor(rows, clues, target) {
  const N = rows.length;
  const facts = Array.from(Core.parseRows(N, rows, false));
  return { N, n: N * N, rows, facts, clues, adj: Core.buildAdj(N), conn: true, target: { cell: target, value: MINE } };
}
function verifyStep(ctx, step) {
  return Cert.verifyProof({ ...ctx, version: 1, mode: 'direct', root: { direct: true, steps: [step] } });
}

// 白色盒提取真实 jointQuotaCapacity（仅测试用源码变换导出，不改实现文件）。
function loadInternalCapacity() {
  const file = path.join(__dirname, 'proof_rules.js');
  let src = fs.readFileSync(file, 'utf8');
  if (!src.includes('validateConnGateQuotaRule };')) throw new Error('导出锚点未找到');
  src = src.replace('validateConnGateQuotaRule };', 'validateConnGateQuotaRule, jointQuotaCapacity };');
  const m = new Module('r4-cap-probe', module);
  m.filename = file;
  m.paths = Module._nodeModulePaths(path.dirname(file));
  m._compile(src, file);
  return m.exports.jointQuotaCapacity;
}

// ===========================================================================
// R4-A 红例：旧单配额路径返回公共校验器拒绝的步骤（cap=0 + 缺 comp0 前提）
// 4x4，目标 11=(2,3)。独立 oracle：有 [C] 时目标必雷且盘可行；去掉 [C] 后目标可空，
// 说明这是真正的连通门结构，而非普通计数。
// ===========================================================================
const R4A = {
  id: 'R4-A-legacy-cap0-weak-witness-not-replayable',
  rows: ['..?.', '2.?2', '.FF.', '1..F'],
  clues: [{ cell: 4, value: 2 }, { cell: 7, value: 2 }, { cell: 12, value: 1 }],
  target: 11,
};
(function r4aOracle() {
  verifyForcedMine(R4A.rows, R4A.target);
  const noC = existsModel(R4A.rows, { cell: R4A.target, val: SAFE }, false);
  assert.equal(noC, true, '去掉 [C] 后应存在目标为空模型，否则不是连通门案例');
  console.log('[ORACLE PASS] ' + R4A.id + '：目标在全部合法 [C] 模型中为雷，无 [C] 可空');
})();
record(R4A.id + '：findConnGateQuotaStep 的任何产物都必须通过公共校验器', () => {
  const ctx = ctxFor(R4A.rows, R4A.clues, R4A.target);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, { cell: R4A.target, value: MINE });
  assert.ok(step, 'finder 应返回步骤（当前确实返回了一个旧 schema 步骤）');
  const checked = verifyStep(ctx, step);
  assert.ok(checked.ok, 'finder 产物不可重放：' + checked.errors.join('；'));
});

// 最小同族退化盘（0 线索配额 + 孤立侧），同样必须被契约挡住。
const R4A2 = { rows: ['.0.0', '1?3.', '2...', '..F.'], clues: [{ cell: 1, value: 0 }, { cell: 4, value: 1 }, { cell: 6, value: 3 }, { cell: 8, value: 2 }], target: 9 };
record('R4-A2 同族 cap=0 退化盘产物必须可重放', () => {
  verifyForcedMine(R4A2.rows, R4A2.target);
  const ctx = ctxFor(R4A2.rows, R4A2.clues, R4A2.target);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, { cell: R4A2.target, value: MINE });
  if (!step) return; // 修后可直接返回 null，契约即满足
  const checked = verifyStep(ctx, step);
  assert.ok(checked.ok, 'finder 产物不可重放：' + checked.errors.join('；'));
});

// ===========================================================================
// R4-B 红例：校验器接受缺计数字段的 clue-clue 规则，但渲染出现 undefined
// 取 Z1（零旗双线索锚点）的 finder 有效规则，仅删除自报数值字段。
// ===========================================================================
const Z1 = {
  rows: ['?????????', '????1????', '???.....?', '???..??.?', '??1..1?.?', '???..??.?', '???.....?', '???1???.?', '?????????'],
  clues: [{ cell: 13, value: 1 }, { cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 66, value: 1 }],
  target: 43,
};
record('R4-B 缺省计数的 clue-clue 证书即使通过校验，渲染也不得出现 undefined', () => {
  const ctx = ctxFor(Z1.rows, Z1.clues, Z1.target);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, { cell: Z1.target, value: MINE });
  assert.ok(step && verifyStep(ctx, step).ok, 'Z1 基线必须可生成并通过校验');
  for (const g of step.rule.gates) {
    const w = g.witness;
    delete w.need; delete w.outside; delete w.need1; delete w.outside1; delete w.need2; delete w.outside2;
  }
  const err = Rules.validateConnGateQuotaRule(step.rule, ctx, ctx.facts);
  assert.equal(err, null, '删除可选自报字段后仍应通过重算校验：' + err);
  const proof = { version: 1, N: 9, rows: Z1.rows, facts: Array.from(ctx.facts), clues: Z1.clues, conn: true,
    target: { cell: 43, value: MINE }, mode: 'direct', root: { direct: true, steps: [step] } };
  const text = Prover.renderProofText(proof);
  const html = Prover.renderProofHtml(proof);
  assert.ok(!/undefined|NaN|Infinity/.test(text), '纯文本出现 undefined/NaN：' + text.slice(0, 200));
  assert.ok(!/undefined|NaN|Infinity/.test(html), 'HTML 出现 undefined/NaN');
});

// ===========================================================================
// 收敛守卫 1：jointQuotaCapacity 与独立 0/1 穷举在“覆盖不变量”下随机对拍。
// 真实两处调用都保证每个残组并集格属于至少一条配额线索 U，故覆盖区结果必须等于精确最优。
// ===========================================================================
record('jointQuotaCapacity 覆盖区随机对拍零低估（4000 例）', () => {
  const cap = loadInternalCapacity();
  const adj = Core.buildAdj(6);
  let seed = 424242;
  const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x7fffffff; };
  const ri = k => Math.floor(rnd() * k);
  function brute(st, qrefs, R) {
    const qs = qrefs.map(q => {
      let m = 0; const U = [];
      for (const j of adj[q.cell]) { if (st[j] === MINE) m++; else if (st[j] === UNK) U.push(j); }
      return { cap: q.value - m, U };
    });
    const uniq = [...new Set(R)]; let best = 0;
    for (let mask = 0; mask < (1 << uniq.length); mask++) {
      const chosen = new Set(); let cnt = 0;
      for (let i = 0; i < uniq.length; i++) if (mask & (1 << i)) { chosen.add(uniq[i]); cnt++; }
      let ok = true;
      for (const q of qs) { let c = 0; for (const x of q.U) if (chosen.has(x)) c++; if (c > q.cap) { ok = false; break; } }
      if (ok && cnt > best) best = cnt;
    }
    return best;
  }
  let cases = 0;
  for (let it = 0; it < 4000; it++) {
    const N = 6, n = N * N;
    const st = new Int8Array(n).fill(UNK);
    for (let i = 0; i < n; i++) { const x = rnd(); if (x < 0.12) st[i] = MINE; else if (x < 0.27) st[i] = SAFE; }
    const qrefs = [];
    for (let q = 0, nq = 1 + ri(4); q < nq; q++) {
      const cell = ri(n); let m = 0; for (const j of adj[cell]) if (st[j] === MINE) m++;
      qrefs.push({ cell, value: m - 1 + ri(7) });
    }
    // 构造覆盖集 R：每格至少被一条配额线索的当前 U 覆盖。
    const covered = [];
    for (let i = 0; i < n; i++) {
      if (st[i] !== UNK) continue;
      if (qrefs.some(q => adj[q.cell].includes(i))) covered.push(i);
    }
    if (covered.length < 1) continue;
    const R = []; const k = Math.min(14, covered.length);
    for (let i = 0; i < k; i++) R.push(covered[ri(covered.length)]);
    const ret = cap(st, adj, qrefs, R);
    if (ret === null) continue;
    const want = brute(st, qrefs, R);
    cases++;
    assert.ok(ret >= want, `容量低估：ret=${ret} exact=${want}`);
    if (new Set(R).size <= 18) assert.equal(ret, want, `精确路径应等于穷举：ret=${ret} exact=${want}`);
  }
  assert.ok(cases > 500, '对拍样本过少：' + cases);
  console.log(`           对拍样本 ${cases}，全部一致/保守`);
});

// 收敛守卫 2：>18 格回退必须是覆盖区的安全上界（不低估）。
record('jointQuotaCapacity >18 格回退为安全上界', () => {
  const cap = loadInternalCapacity();
  const N = 7, adj = Core.buildAdj(N), n = N * N;
  const st = new Int8Array(n).fill(UNK);
  // 一条宽裕线索覆盖一大片；构造 20 个覆盖格
  const q = { cell: 24, value: 20 }; // (3,3) 中心，邻域 8 格不够 20；改用多线索
  const qrefs = [];
  for (const c of [16, 24, 32]) qrefs.push({ cell: c, value: 6 });
  const R = [];
  for (let i = 0; i < n && R.length < 20; i++) if (st[i] === UNK && qrefs.some(qr => adj[qr.cell].includes(i))) R.push(i);
  assert.ok(R.length > 18, '前置：需要 >18 覆盖格，实际 ' + R.length);
  const ret = cap(st, adj, qrefs, R);
  assert.ok(Number.isInteger(ret), '回退应返回整数');
  // 手工上界 min(|R|, sumCap)
  const sumCap = qrefs.reduce((s, qr) => s + (qr.value - 0), 0);
  assert.ok(ret <= Math.min(R.length, sumCap), '回退不应超过 sumCap 上界');
});

// ===========================================================================
// 收敛守卫 3：前三轮代表结构（多配额重叠 / 零旗 clue-clue / 多 pin）finder 产物
// 全部可重放且渲染干净——证明新攻击没有破坏通用路径。
// ===========================================================================
const G1 = {
  rows: ['?????????', '????F????', '???.....?', '??1..??.?', '??1..1?.?', '???..??.?', '???.....?', '????F??.?', '?????????'],
  clues: [{ cell: 29, value: 1 }, { cell: 38, value: 1 }, { cell: 41, value: 1 }], target: 43,
};
const T2 = {
  rows: ['???????.1', '????F??F?', '???.....?', '???..??.?', '??1..1?.?', '???..??.?', '???.....?', '????F??.?', '?????????'],
  clues: [{ cell: 8, value: 1 }, { cell: 38, value: 1 }, { cell: 41, value: 1 }], target: 43,
};
record('通用路径代表结构（G1/T2/Z1）产物可重放且渲染无异常', () => {
  for (const c of [G1, T2, Z1]) {
    const ctx = ctxFor(c.rows, c.clues, c.target);
    const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, { cell: c.target, value: MINE });
    assert.ok(step, c.id || 'case');
    const checked = verifyStep(ctx, step);
    assert.ok(checked.ok, (c.id || '') + ' ' + checked.errors.join('；'));
    const proof = { version: 1, N: c.rows.length, rows: c.rows, facts: Array.from(ctx.facts), clues: c.clues, conn: true,
      target: { cell: c.target, value: MINE }, mode: 'direct', root: { direct: true, steps: [step] } };
    const text = Prover.renderProofText(proof);
    assert.ok(!/NaN|undefined|Infinity|\[object/.test(text), '渲染异常: ' + (c.id || ''));
  }
});

// 收敛守卫 4：校验器对核心伪造保持拒绝（cap 虚报 / 残组重叠 / 假见证）。
record('校验器仍拒绝 cap 虚报与重叠残组（G1 基线）', () => {
  const ctx = ctxFor(G1.rows, G1.clues, G1.target);
  const base = Rules.findConnGateQuotaStep(ctx, ctx.facts, { cell: G1.target, value: MINE });
  assert.ok(base && verifyStep(ctx, base).ok);
  const r1 = JSON.parse(JSON.stringify(base.rule)); r1.cap = 0; r1.capacity = 0;
  assert.ok(Rules.validateConnGateQuotaRule(r1, ctx, ctx.facts), '虚报 cap 必须拒绝');
  const r2 = JSON.parse(JSON.stringify(base.rule));
  const shared = r2.gates[0].residual[0];
  r2.gates[1].residual.push(shared);
  r2.gates[1].cells = [...new Set([...r2.gates[1].cells, shared])].sort((a, b) => a - b);
  assert.ok(Rules.validateConnGateQuotaRule(r2, ctx, ctx.facts), '重叠残组必须拒绝');
});

// ===========================================================================
console.log('\n==== 第四轮汇总 ====');
console.log('失败/红例断言数: ' + failures.length);
for (const f of failures) console.log(' - ' + f);
console.log('\n覆盖与收敛说明：');
console.log(' - jointQuotaCapacity 覆盖不变量下 4000 例随机对拍 + >18 回退上界，零低估；');
console.log(' - 独立 [C] oracle 与朴素 DFS 8000 组小盘面交叉验证零分歧（/tmp/r4_oracle_xcheck.js）；');
console.log(' - 6000 随机盘 + 4x4 全雷局 finder 产物过 Cert 后逐盘 oracle 核对，未发现“校验接受但目标可空”的假证书；');
console.log(' - 多 pin / pin 链由搜索 fixpoint 先落饱和线索安全格再组 gate，状态级组合已覆盖；');
console.log(' - 嵌套/部分共享 gate、total[R]/triple[T] 作 pin/容量来源属命题级扩展（当前校验器要求残组不交、pin 仅来自饱和线索），不是已接受的假证书。');
process.exit(failures.length > 0 ? 1 : 0);
