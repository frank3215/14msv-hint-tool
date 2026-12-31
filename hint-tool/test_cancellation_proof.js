'use strict';
// [N] 相消直接算子专项：真实代表、最小泛化/旋转、独立校验与关键负例。
// 所有样例均为坐标无关的棋盘字符串，不依赖关卡号或 /private 轨迹。
const assert = require('node:assert/strict');
const P = require('./prover.js');
const C = require('./cancellation_proof.js');
const Core = require('./proof_core.js');

let passed = 0;
function test(name, fn) { fn(); passed++; console.log('  ok -', name); }

const CANCEL = { kind: 'cancellation', coloring: 'checker' };
function clue(cell, value) { return { kind: 'clue', cell, value }; }

function prove(N, rows, evidence, cell, value, extra) {
  return P.proveHint({ N, rows, evidence: evidence.concat([CANCEL]), cancellation: true, coloring: 'checker',
    target: { cell, value }, ...(extra || {}) }, { preferences: { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true } });
}
function mustProve(N, rows, evidence, cell, value) {
  const r = prove(N, rows, evidence, cell, value);
  assert.equal(r.ok, true, r.error);
  const checked = P.verifyProof(r.proof);
  assert.equal(checked.ok, true, checked.errors.join('；'));
  assert.equal(r.proof.mode, 'direct');
  return r;
}
// Endpoint-only total certificates are backend diagnostics, never human cards.
function mustMachineProve(N, rows, evidence, cell, value) {
  const r = prove(N, rows, evidence, cell, value);
  assert.equal(r.status, 'readable_proof_unavailable');
  assert.equal(r.ok, false);
  assert.equal(r.proof, undefined);
  assert.equal(P.verifyProof(r.diagnostics.proof).ok, true);
  return { proof: r.diagnostics.proof };
}
function rotate(rows, dir) {
  const N = rows.length;
  const out = Array.from({ length: N }, () => Array(N).fill('.'));
  for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
    if (dir === 'CW') out[c][N - 1 - r] = rows[r][c];
    else out[N - 1 - c][r] = rows[r][c];
  }
  return out.map(a => a.join(''));
}
function mapCell(cell, N, dir) {
  const r = (cell / N) | 0, c = cell % N;
  if (dir === 'CW') return c * N + (N - 1 - r);
  return (N - 1 - c) * N + r;
}
function mapEvidence(ev, N, dir) {
  return ev.map(e => e.kind === 'clue' ? clue(mapCell(e.cell, N, dir), e.value) : e);
}

// ---------- n-clue-fill ----------
const fillRealRows = ['.0.....1', '1...0...', '.....2..', '..2..2..', '110.....', 'F22.....', '3F1.....', '.....0..'];
test('n-clue-fill 真实代表：角线索极值定格 (8,1) 雷、(8,2) 空', () => {
  const r = mustProve(8, fillRealRows, [clue(48, 3)], 56, 1);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.type, 'n-clue-fill');
  assert.ok(s.conclusions.some(c => c.cell === 56 && c.val === 1));
  assert.ok(s.conclusions.some(c => c.cell === 57 && c.val === 0));
  const text = P.renderProofText(r.proof);
  assert.match(text, /必为雷/);
  assert.doesNotMatch(text, /mask|枚举|分支/);
});

test('n-clue-fill 最小样例：N=4 角线索 2，深色两格全雷、浅色一格空', () => {
  const rows = ['2...', '....', '....', '....'];
  const rMine = mustProve(4, rows, [clue(0, 2)], 1, 1);
  assert.equal(rMine.proof.root.steps[0].rule.type, 'n-clue-fill');
  mustProve(4, rows, [clue(0, 2)], 4, 1);
  mustProve(4, rows, [clue(0, 2)], 5, 0);
});

test('n-clue-fill 旋转 90° 后结论随格旋转，算子仍命中', () => {
  const rows = rotate(['2...', '....', '....', '....'], 'CW');
  const ev = mapEvidence([clue(0, 2)], 4, 'CW');
  const tc = mapCell(1, 4, 'CW');
  const r = mustProve(4, rows, ev, tc, 1);
  assert.equal(r.proof.root.steps[0].rule.type, 'n-clue-fill');
});

// ---------- n-balance-cancel ----------
const balanceRows = ['.0.....1', '1...0...', '.....2..', '..2..2..', '11......', '.22.....', '........', '.....0..'];
const balanceEv = [clue(32, 1), clue(33, 1)];
test('n-balance-cancel 真实代表：等值日线索相消，(5,3) 安全', () => {
  const r = mustProve(8, balanceRows, balanceEv, 34, 0);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.type, 'n-pair-cancel');
  assert.equal(s.rule.variant, 'balance');
});

test('n-balance-cancel 最小合成盘：对称差仅目标一格', () => {
  const rows = ['0..0.', '011..', '0..0.', '.....', '.....'];
  const r = mustProve(5, rows, [clue(6, 1), clue(7, 1)], 8, 0);
  assert.equal(r.proof.root.steps[0].rule.variant, 'balance');
});

test('n-balance-cancel 旋转/镜像坐标无关', () => {
  for (const dir of ['CW', 'CCW']) {
    const rows = rotate(balanceRows, dir);
    const ev = mapEvidence(balanceEv, 8, dir);
    const tc = mapCell(34, 8, dir);
    const r = mustProve(8, rows, ev, tc, 0);
    assert.equal(r.proof.root.steps[0].rule.variant, 'balance');
  }
});

test('n-balance-cancel 固定偏移反号：目标可为雷（10797 R20）', () => {
  const rows = ['F?FF2F..', '3FF2FFF?', 'F0030?12', '?1FFF?F1', '......0?', '1FF10...', '22F0.F?0', '1F21.110'];
  const r = mustProve(8, rows, [clue(25, 1), clue(40, 1)], 34, 1);
  assert.equal(r.proof.root.steps[0].rule.variant, 'balance');
  assert.ok(r.proof.root.steps[0].conclusions.some(c => c.cell === 34 && c.val === 1));
});

// ---------- n-pair-cancel / sat-parity ----------
const satRows = ['....2...', '........', '..03..1.', '.1.....1', '......0.', '1..1....', '.......0', '1.21.11.'];
const satEv = [clue(56, 1), clue(58, 2)];
test('n-pair-cancel sat-parity 真实代表：饱和共享异色对 + 奇偶余量定 (7,1) 空', () => {
  const r = mustProve(8, satRows, satEv, 48, 0);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.type, 'n-pair-cancel');
  assert.equal(s.rule.variant, 'sat-parity');
  assert.equal(s.rule.parity.sharedMines, 1);
  const text = P.renderProofText(r.proof);
  assert.match(text, /恰有 1 颗雷/);
  assert.match(text, /奇偶/);
});

test('sat-parity 旋转后仍由生产入口找到并校验通过', () => {
  const rows = rotate(satRows, 'CW');
  const ev = mapEvidence(satEv, 8, 'CW');
  const tc = mapCell(48, 8, 'CW');
  const r = mustProve(8, rows, ev, tc, 0);
  assert.ok(['sat-parity', 'balance', 'capacity'].includes(r.proof.root.steps[0].rule.variant));
});

test('sat-parity 校验器独立重算：移除关键安全前提后必须拒绝', () => {
  const r = P.proveHint({ N: 8, rows: satRows, evidence: satEv.concat([CANCEL]), cancellation: true, target: { cell: 48, value: 0 } }, {});
  assert.equal(r.ok, true);
  const step = r.proof.root.steps[0];
  const ctx = { N: 8, clues: r.proof.clues, total: null, adj: Core.buildAdj(8), cancellation: true };
  const st = Core.parseRows(8, satRows, false);
  assert.equal(C.verifyStep(ctx, step, st), null);
  const broken = Int8Array.from(st);
  broken[59] = Core.UNK; // 关键的已开安全格不再安全，饱和前提被移除
  const err = C.verifyStep(ctx, step, broken);
  assert.ok(typeof err === 'string' && err.length, '应拒绝移除前提后的步骤');
});

// ---------- n-total-quota 后台证书（不作为人类证明） ----------
const totalRealRows = ['F11F111?', '2?01??F?', 'F3F2F00?', '?F2FFF01', '.F10300F', '.1FF?FF2', '.FF3F.12', '.?1F2.F?'];
test('n-total-quota 真实代表：总额 26 + 颜色容量定 (5,1) 等三格雷', () => {
  const r = mustMachineProve(8, totalRealRows, [clue(41, 1), { kind: 'total', value: 26 }], 32, 1);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.type, 'n-total-quota');
  for (const cell of [32, 40, 48]) assert.ok(s.conclusions.some(c => c.cell === cell && c.val === 1));
});

test('n-total-quota 最小合成盘：剩余名额紧时颜色组全满', () => {
  const rows = ['00000', 'F0.00', '.1.00', '0F0..', '.0000'];
  const ev = [clue(11, 1), { kind: 'total', value: 7 }];
  const r = mustMachineProve(5, rows, ev, 10, 1);
  assert.equal(r.proof.root.steps[0].rule.type, 'n-total-quota');
  assert.ok(r.proof.root.steps[0].conclusions.some(c => c.cell === 10 && c.val === 1));
});

test('n-total-quota 旋转后仍出证', () => {
  const rows = rotate(['00000', 'F0.00', '.1.00', '0F0..', '.0000'], 'CW');
  const ev = mapEvidence([clue(11, 1)], 5, 'CW').concat([{ kind: 'total', value: 7 }]);
  const tc = mapCell(10, 5, 'CW');
  const r = mustMachineProve(5, rows, ev, tc, 1);
  assert.equal(r.proof.root.steps[0].rule.type, 'n-total-quota');
});

// ---------- n-total-quota：结构化作用域候选（组件闭包 / 全线索） ----------
// 真实盘 11294 R17：目标连通组件恰为 8 条线索、未知并集 13 格，
// 任何 k≤5 子集都不含足够约束（穷尽 C(20,≤5) 仍 miss），必须用组件闭包+总额。
const b1Rows = ['.?0F010F', '.F?11F?0', '?.F2F2F?', '..?211F.', 'F.?1??1.', '.0..110F', '?.0.....', '..1?....'];
const b1Clues = [[2, 0], [4, 0], [5, 1], [6, 0], [11, 1], [12, 1], [15, 0], [19, 2], [21, 2], [27, 2],
  [28, 1], [29, 1], [35, 1], [38, 1], [41, 0], [44, 1], [45, 1], [46, 0], [50, 0], [58, 1]]
  .map(([cell, value]) => clue(cell, value));
const b1Evidence = b1Clues.concat([{ kind: 'total', value: 26 }]);

test('B1 组件闭包+total：8 线索闭包一卡钉定 #42 空与 #43 雷（>5 线索确实参与）', () => {
  const r = mustMachineProve(8, b1Rows, b1Evidence, 42, 0);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.type, 'n-total-quota');
  assert.equal(s.rule.clues.length, 8, '应恰好使用目标连通组件的 8 条线索');
  assert.ok(s.rule.clues.length > 5, '锁死组件候选而非 k≤5 枚举');
  assert.ok(s.conclusions.some(c => c.cell === 42 && c.val === 0));
  assert.ok(s.conclusions.some(c => c.cell === 43 && c.val === 1));
  // 同盘 #43 由同一闭包独立出证
  const r43 = mustMachineProve(8, b1Rows, b1Evidence, 43, 1);
  assert.ok(r43.proof.root.steps[0].conclusions.some(c => c.cell === 43 && c.val === 1));
});

test('B1 负例：去掉 [R] 总额后，组件闭包步骤被校验器拒绝', () => {
  const r = mustMachineProve(8, b1Rows, b1Evidence, 42, 0);
  const step = r.proof.root.steps[0];
  const ctxNoTotal = { N: 8, clues: r.proof.clues, total: null, adj: Core.buildAdj(8), cancellation: true };
  const st = Core.parseRows(8, b1Rows, false);
  assert.ok(C.verifyStep(ctxNoTotal, step, st), '缺总额前提必须拒绝该 n-total-quota 步骤');
});

// 真实盘 8932 R22：11 个未知格分处两个不相邻区域，组件闭包+总额不够，
// 必须把全部 29 条线索纳入总额联立；一张卡直接定下同盘 9 个缺口。
const b2Rows = ['.FF2F.2F', '.F010.F3', '.10F111F', '.FF11.1F', '.F01F.?2', 'FF10F?0F', '0F021.?1', '0FF10.0?'];
const b2Clues = [[3, 2], [6, 2], [10, 0], [11, 1], [12, 0], [15, 3], [17, 1], [18, 0], [20, 1], [21, 1],
  [22, 1], [27, 1], [28, 1], [30, 1], [34, 0], [35, 1], [39, 2], [42, 1], [43, 0], [46, 0], [48, 0],
  [50, 0], [51, 2], [52, 1], [55, 1], [56, 0], [59, 1], [60, 0], [62, 0]]
  .map(([cell, value]) => clue(cell, value));
const b2Evidence = b2Clues.concat([{ kind: 'total', value: 26 }]);
const B2_GAPS = [[5, 1], [13, 1], [29, 1], [53, 1], [61, 1], [37, 0], [8, 0], [16, 0], [24, 0]];

test('B2 全线索+total：一张全集卡覆盖同盘 9 个缺口且公共校验通过', () => {
  const r = mustMachineProve(8, b2Rows, b2Evidence, 5, 1);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.type, 'n-total-quota');
  assert.ok(s.rule.clues.length >= 20, '应使用全线索作用域，实际 ' + s.rule.clues.length);
  for (const [cell, val] of B2_GAPS) {
    assert.ok(s.conclusions.some(c => c.cell === cell && c.val === val), `全集卡应给出 (${cell})=${val}`);
  }
});

test('B2 负例：去掉总额或关键线索 (2,1)=cell17 后目标不再可证', () => {
  // 去掉总额：SAT 反例预检即判定目标不被强制
  const noTotal = prove(8, b2Rows, b2Clues, 5, 1);
  assert.equal(noTotal.ok, false);
  // 原证书在 total=null 上下文必须被校验器拒绝
  const r = mustMachineProve(8, b2Rows, b2Evidence, 5, 1);
  const step = r.proof.root.steps[0];
  const st = Core.parseRows(8, b2Rows, false);
  const ctxNoTotal = { N: 8, clues: r.proof.clues, total: null, adj: Core.buildAdj(8), cancellation: true };
  assert.ok(C.verifyStep(ctxNoTotal, step, st));
  // 移除左列容量界的关键线索 cell17（0 基 (2,1)）：上界放松后目标存在反例
  const withoutKey = b2Evidence.filter(e => e.cell !== 17);
  const dropped = prove(8, b2Rows, withoutKey, 5, 1);
  assert.equal(dropped.ok, false, '移除关键线索 cell17 后不应仍能推出目标');
  // 对照：移除一条非关键线索仍可由其余全集证明，说明负例确实绑定关键前提
  const withoutOther = b2Evidence.filter(e => e.cell !== 3);
  const kept = prove(8, b2Rows, withoutOther, 5, 1);
  assert.equal(kept.diagnostics.verified, true, '移除无关线索 cell3 不应破坏后台证书');
});

// ---------- 独立校验 / 关键负例 ----------
test('校验器不信任发现器：篡改结论取值被公共校验拒绝', () => {
  const rows = ['2...', '....', '....', '....'];
  const r = P.proveHint({ N: 4, rows, evidence: [clue(0, 2), CANCEL], cancellation: true, target: { cell: 1, value: 1 } }, {});
  assert.equal(r.ok, true);
  const proof = JSON.parse(JSON.stringify(r.proof));
  proof.root.steps[0].conclusions[0].val = 0; // 把雷改成空
  const checked = P.verifyProof(proof);
  assert.equal(checked.ok, false);
});

test('n-clue-fill 负例：移除已知雷贡献后原结论不再成立', () => {
  const r = P.proveHint({ N: 8, rows: fillRealRows, evidence: [clue(48, 3), CANCEL], cancellation: true, target: { cell: 56, value: 1 } }, {});
  const step = r.proof.root.steps[0];
  const ctx = { N: 8, clues: r.proof.clues, total: null, adj: Core.buildAdj(8), cancellation: true };
  const st = Core.parseRows(8, fillRealRows, false);
  assert.equal(C.verifyStep(ctx, step, st), null);
  const broken = Int8Array.from(st);
  broken[40] = Core.UNK; // 移除一颗贡献 -1 的已知雷
  assert.ok(C.verifyStep(ctx, step, broken));
});

test('n-balance 负例：把关键已知安全独有格改成未知后距离前提失效', () => {
  const r = P.proveHint({ N: 8, rows: balanceRows, evidence: balanceEv.concat([CANCEL]), cancellation: true, target: { cell: 34, value: 0 } }, {});
  const step = r.proof.root.steps[0];
  const ctx = { N: 8, clues: r.proof.clues, total: null, adj: Core.buildAdj(8), cancellation: true };
  const st = Core.parseRows(8, balanceRows, false);
  const broken = Int8Array.from(st);
  broken[42] = Core.UNK; // (5,2) 原是已开数字格（安全）
  assert.ok(C.verifyStep(ctx, step, broken));
});

test('n-total-quota 负例：证据缺少 [R] 总额时步骤被拒', () => {
  const r = mustMachineProve(8, totalRealRows, [clue(41, 1), { kind: 'total', value: 26 }], 32, 1);
  const step = r.proof.root.steps[0];
  const ctxNoTotal = { N: 8, clues: r.proof.clues, total: null, adj: Core.buildAdj(8), cancellation: true };
  const st = Core.parseRows(8, totalRealRows, false);
  assert.ok(C.verifyStep(ctxNoTotal, step, st));
});

test('图卡 HTML 含颜色组染色且不出现未知规则/NaN', () => {
  const r = mustProve(8, balanceRows, balanceEv, 34, 0);
  const html = P.renderProofHtml(r.proof);
  assert.ok(html.includes('wr-gold') || html.includes('wr-blue'));
  assert.ok(!html.includes('未知推导规则'));
  assert.ok(!/NaN|undefined/.test(html));
});

console.log(`\nPASS test_cancellation_proof：${passed} 组断言全部通过`);
