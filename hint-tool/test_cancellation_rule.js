'use strict';
// [N] 相消变体：checker 染色权重、带符号和 CNF、IHS 强制格与真实关卡定向用例。
const assert = require('node:assert/strict');
const fs = require('node:fs');
const E = require('./engine.js');
const I = require('./ihs.js');
const Core = require('./proof_core.js');
const P = require('./prover.js');

let passed = 0;
function test(name, fn) { fn(); passed++; console.log('  ok -', name); }

// ---------- 1. checker 颜色权重 / 符号 ----------
test('cancellationSign：偶色 +1、奇色 -1（含边界）', () => {
  assert.equal(E.cancellationSign(8, 0), 1);   // (0,0) 偶
  assert.equal(E.cancellationSign(8, 1), -1);  // (0,1) 奇
  assert.equal(E.cancellationSign(8, 8), -1);  // (1,0) 奇
  assert.equal(E.cancellationSign(8, 9), 1);   // (1,1) 偶
  assert.equal(E.cancellationSign(8, 63), 1);  // (7,7) 和 14 偶
  assert.equal(E.cancellationSign(8, 56), -1); // (7,0) 和 7 奇
  assert.throws(() => E.cancellationSign(8, 0, 'other'), /checker/);
});

// ---------- 2. 带符号和：正差、负差、绝对值、value=0、边界 ----------
test('cancellationSum 与 clueMatches：正负差 / 绝对值 / 0 / 边界', () => {
  const N = 8;
  // 线索 (0,1)=cell1：邻格 0(偶+),2(偶+),8(奇-),9(偶+),10(奇-)
  const board = new Uint8Array(N * N);
  board[0] = 1; board[2] = 1;
  assert.equal(E.cancellationSum(board, N, 1), 2);          // 两个偶色雷
  board[8] = 1;
  assert.equal(E.cancellationSum(board, N, 1), 1);          // +2-1
  board[10] = 1;
  assert.equal(E.cancellationSum(board, N, 1), 0);          // 两偶两奇
  board[0] = board[2] = 0;
  assert.equal(E.cancellationSum(board, N, 1), -2);         // 两个奇色雷
  // 角格 (0,0) 只计题板内 3 个邻格：1(奇-),8(奇-),9(偶+)
  const corner = new Uint8Array(N * N);
  corner[1] = 1; corner[8] = 1;
  assert.equal(E.cancellationSum(corner, N, 0), -2);
  corner[9] = 1;
  assert.equal(E.cancellationSum(corner, N, 0), -1);
  // 显示值是绝对值：± 带符号和都算满足
  assert.ok(E.clueMatches(2, 2, false, true));
  assert.ok(E.clueMatches(2, -2, false, true));
  assert.ok(!E.clueMatches(2, 1, false, true));
  assert.ok(E.clueMatches(0, 0, false, true));
  assert.ok(!E.clueMatches(0, 1, false, true));
  assert.ok(!E.clueMatches(0, -1, false, true));
  // 普通路径第 4 参缺省，旧语义不变
  assert.ok(E.clueMatches(2, 2));
  assert.ok(!E.clueMatches(2, 3));
});

// ---------- 3. CNF 与 checkConstraint 穷举一致 ----------
function assertCnfAgrees(N, cell, value) {
  const constraint = { kind: 'clue', cell, value, cancellation: true };
  const { varCount, enc } = E.encodeConstraints(N, [constraint]);
  const clauses = enc[0];
  const r = Math.floor(cell / N), c = cell % N, nb = [];
  for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
    if (!dr && !dc) continue;
    const rr = r + dr, cc = c + dc;
    if (rr >= 0 && rr < N && cc >= 0 && cc < N) nb.push(rr * N + cc);
  }
  for (let mask = 0; mask < (1 << nb.length); mask++) {
    const board = new Uint8Array(N * N);
    nb.forEach((u, k) => { if (mask & (1 << k)) board[u] = 1; });
    const expected = E.checkConstraint(constraint, board, N);
    const s = new E.SatSolver();
    for (let i = 0; i < varCount; i++) s.newVar();
    nb.forEach((u, k) => s.addClause([(mask & (1 << k)) ? u + 1 : -(u + 1)]));
    for (const cl of clauses) s.addClause(cl);
    const sat = s.ok && s.solve();
    assert.equal(sat, expected,
      `N=${N} cell=${cell} v=${value} mask=${mask} cnf=${sat} check=${expected}`);
  }
}

test('N=3 全部线索位置 × value 0..8：CNF 与 checkConstraint 穷举一致', () => {
  for (let cell = 0; cell < 9; cell++)
    for (let v = 0; v <= 8; v++) assertCnfAgrees(3, cell, v);
});

test('N=4 角/边/内线索 × value 0..8：CNF 与 checkConstraint 穷举一致', () => {
  for (const cell of [0, 1, 5, 6])
    for (let v = 0; v <= 8; v++) assertCnfAgrees(4, cell, v);
});

test('cancellation-clue 约束 kind 别名等价', () => {
  const a = E.encodeConstraints(3, [{ kind: 'cancellation-clue', cell: 4, value: 1 }]).enc[0];
  const b = E.encodeConstraints(3, [{ kind: 'clue', cell: 4, value: 1, cancellation: true }]).enc[0];
  assert.deepEqual(a, b);
  const board = Uint8Array.from({ length: 9 }, (_, i) => i === 0 || i === 2 ? 1 : 0);
  assert.equal(E.checkConstraint({ kind: 'cancellation-clue', cell: 4, value: 2 }, board, 3), true);
});

test('N CNF 不是普通 exact count：同一赋值两种语义结果可不同', () => {
  // 中心线索 (1,1)：两偶色邻雷 (0,0)/(0,2) + 一奇色邻雷 (0,1)
  // N 带符号和 = +1+1-1 = 1；普通雷数 = 3。
  const N = 3, board = new Uint8Array(9);
  board[0] = 1; board[2] = 1; board[1] = 1;
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 4, value: 1, cancellation: true }, board, N), true);
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 4, value: 1 }, board, N), false);
  // 反向：普通计数等于显示值时 N 也可能不满足（一偶一奇共 2 雷，带符号和为 0）
  const board2 = new Uint8Array(9);
  board2[0] = 1; board2[1] = 1; // 1 偶 1 奇，和为 0
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 4, value: 2 }, board2, N), true);
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 4, value: 2, cancellation: true }, board2, N), false);
});

// ---------- 4. IHS 最小 N 盘面：识别强制格；无 cancellation 不启用 ----------
test('IHS 最小双线索盘面：N 语义强制 4 格，普通语义无强制', () => {
  const rows = ['.3..', '2...', '....', '....'];
  const nOut = I.computeHintsJs(4, rows, { cancellation: true, conn: false, propagator: true });
  assert.ok(!nOut.err, nOut.err);
  const forced = new Map(nOut.backbone.map(b => [b.cell, b.value]));
  assert.deepEqual([...forced.entries()].sort((a, b) => a[0] - b[0]),
    [[0, 1], [2, 1], [5, 1], [6, 0]]);
  const pOut = I.computeHintsJs(4, rows, { conn: false, propagator: true });
  assert.ok(!pOut.err, pOut.err);
  assert.deepEqual(pOut.backbone, []);
  // buildCtx 确实携带开关
  const ctx = I.buildCtx(4, rows, { cancellation: true, conn: false });
  assert.ok(ctx.cands.every(c => c.kind !== 'clue' || c.cancellation === true));
  const plainCtx = I.buildCtx(4, rows, { conn: false });
  assert.ok(plainCtx.cands.every(c => !c.cancellation));
});

test('cancellation 与 M/L/W 互斥', () => {
  assert.throws(() => I.computeHintsJs(2, ['..', '..'], { cancellation: true, multi: true }), /\[N\]/);
  assert.throws(() => I.computeHintsJs(2, ['..', '..'], { cancellation: true, liar: true }), /\[N\]/);
  assert.throws(() => I.computeHintsJs(2, ['..', '..'], { cancellation: true, wall: true }), /\[N\]/);
});

// ---------- 5. 真实 [N] 关卡首轮局部定向用例（不含关卡 ID） ----------
const traceRows = ['.0.....1', '1...0...', '.....2..', '..2..2..', '11......', '.22.....', '........', '.....0..'];
const traceEvidence = [
  { kind: 'clue', cell: 32, value: 1 }, // (4,0)
  { kind: 'clue', cell: 33, value: 1 }, // (4,1)
  { kind: 'cancellation', coloring: 'checker' },
];
test('真实 N 首轮：仅 (4,0)/(4,1) 两条相消线索强制 (4,2) 安全', () => {
  const facts = Core.parseRows(8, traceRows, false);
  const constraints = traceEvidence
    .filter(e => e.kind === 'clue')
    .map(e => ({ ...e, cancellation: true }));
  const bb = I.computeBackbone(8, facts, constraints).backbone;
  assert.ok(bb.some(b => b.cell === 34 && b.value === 0), JSON.stringify(bb));
  // 完整 IHS 入口：目标证据恰为这两条线索
  const out = I.computeHintsJs(8, traceRows, { cancellation: true, conn: false, propagator: true });
  const hint = out.hints.find(h => h.cell === 34);
  assert.ok(hint, JSON.stringify(out.unfound));
  const ctx = I.buildCtx(8, traceRows, { cancellation: true, conn: false });
  assert.deepEqual(hint.evidence.map(i => ctx.cands[i].cell).sort((a, b) => a - b), [32, 33]);
});

test('真实 N 首轮数据与 /private/tmp 轨迹首行一致（若审计轨迹存在）', () => {
  const tracePath = '/private/tmp/n-cancel-audit/traces/rounds.jsonl';
  if (!fs.existsSync(tracePath)) { console.log('    (跳过：轨迹文件不在本机)'); return; }
  const first = JSON.parse(fs.readFileSync(tracePath, 'utf8').trim().split('\n')[0]);
  assert.deepEqual(first.rows, traceRows);
  assert.deepEqual(first.evidence.filter(e => e.kind === 'clue').map(e => [e.cell, e.value]), [[32, 1], [33, 1]]);
  assert.equal(first.targets[0].cell, 34);
  assert.equal(first.targets[0].value, 0);
});

// ---------- 6. 证明入口：N 专用算子产出公共校验通过的直接证书 ----------
test('proveHint 接入 n-pair-cancel：真实首轮 (4,2) 安全，证书可重放', () => {
  const input = { N: 8, rows: traceRows, evidence: traceEvidence, cancellation: true, coloring: 'checker', target: { cell: 34, value: 0 } };
  const res = P.proveHint(input, { alternatives: false });
  assert.equal(res.ok, true, res.error);
  assert.equal(res.proof.mode, 'direct');
  const checked = P.verifyProof(res.proof);
  assert.equal(checked.ok, true, checked.errors.join('；'));
  const step = res.proof.root.steps[0];
  assert.equal(step.kind, 'derive');
  assert.equal(step.rule.type, 'n-pair-cancel');
  assert.equal(step.rule.variant, 'balance');
  assert.ok(step.conclusions.some(c => c.cell === 34 && c.val === 0));
  // 仅 evidence 标记、无顶层开关也应识别并出证
  const resMarker = P.proveHint({ ...input, cancellation: undefined }, {});
  assert.equal(resMarker.ok, true, resMarker.error);
  assert.equal(P.verifyProof(resMarker.proof).ok, true);
  // 非强制目标走反例分支，不产出证书
  const free = P.proveHint({ ...input, target: { cell: 0, value: 1 } }, {});
  assert.equal(free.ok, false);
  assert.match(free.error, /存在反例盘面/);
  // 互斥组合直接拒绝
  const conflict = P.proveHint({ ...input, multi: true }, {});
  assert.equal(conflict.ok, false);
  assert.match(conflict.error, /\[N\]/);
});

test('proveUnifiedHint（atomicOnly）同样接入 N 算子', () => {
  const input = { N: 8, rows: traceRows, evidence: traceEvidence, cancellation: true, target: { cell: 34, value: 0 } };
  const res = P.proveHint(input, { atomicOnly: true });
  assert.equal(res.ok, true, res.error);
  assert.equal(P.verifyProof(res.proof).ok, true);
});

console.log(`\nPASS test_cancellation_rule：${passed} 组断言全部通过`);
