'use strict';
// [X] 十字线直接算子专项：zero / 角满额 / 共享臂段 / 多线索网络 / total /
// 旋转与边界 / 删前提与篡改拒绝。全部样例为内联棋盘，不依赖关卡号或 /private 轨迹。
const assert = require('node:assert/strict');
const P = require('./prover.js');
const CP = require('./cross_proof.js');
const Rules = require('./proof_rules.js');
const Core = require('./proof_core.js');

let passed = 0;
function test(name, fn) { fn(); passed++; console.log('  ok -', name); }

const PREFS = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const crossEv = () => ({ kind: 'cross', shape: 'plus-line', reach: 2 });
const clue = (cell, value) => ({ kind: 'clue', cell, value });

function prove(N, rows, evidence, cell, value) {
  return P.proveHint({ N, rows, evidence: evidence.concat([crossEv()]), cross: true, target: { cell, value } },
    { preferences: PREFS });
}
function mustProve(N, rows, evidence, cell, value) {
  const r = prove(N, rows, evidence, cell, value);
  assert.equal(r.ok, true, r.error);
  const checked = P.verifyProof(r.proof);
  assert.equal(checked.ok, true, checked.errors.join('；'));
  assert.equal(r.proof.mode, 'direct');
  assert.deepEqual(r.proof.selection?.unmet || [], []);
  return r;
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
  return dir === 'CW' ? c * N + (N - 1 - r) : (N - 1 - c) * N + r;
}

// ---------- x-clue-fill：单十字零 ----------
test('zero：N=5 边线索 0 把整条十字未知臂定空', () => {
  const rows = ['.....', '.....', '0....', '.....', '.....'];
  const r = mustProve(5, rows, [clue(10, 0)], 0, 0);
  assert.equal(r.proof.root.steps[0].rule.type, 'x-clue-fill');
  const s = r.proof.root.steps[0];
  for (const c of [0, 5, 11, 12, 15, 20])
    assert.ok(s.conclusions.some(x => x.cell === c && x.val === 0), `应定空 ${c}`);
  const text = P.renderProofText(r.proof);
  assert.match(text, /十字线/);
  assert.match(text, /全部为空/);
  assert.doesNotMatch(text, /枚举|排列|分类讨论/);
});

// ---------- x-clue-fill：角线索容量占满 ----------
test('角满额：N=5 角线索 4，四个未知臂全部为雷', () => {
  const rows = ['4....', '.....', '.....', '.....', '.....'];
  const r = mustProve(5, rows, [clue(0, 4)], 1, 1);
  assert.equal(r.proof.root.steps[0].rule.type, 'x-clue-fill');
  const s = r.proof.root.steps[0];
  for (const c of [1, 2, 5, 10])
    assert.ok(s.conclusions.some(x => x.cell === c && x.val === 1), `应定雷 ${c}`);
  const html = P.renderProofHtml(r.proof);
  assert.match(html, /x-cross-line/);
  assert.match(html, /容量占满|全部是雷/);
});

// ---------- 双线索共享臂段 ----------
// A=(2,1)=2 的十字除已知 0 外只剩共享臂 (3,1)(4,1)，必须全雷；
// B=(5,1)=2 已被这两颗共享雷占满，故 B 独有臂 (5,2)(5,3)(6,1) 全空。
const ARM_ROWS = ['0.....', '200...', '......', '......', '2.....', '......'];
const ARM_EV = [clue(6, 2), clue(24, 2)];
test('共享臂：两对齐线索的共有臂段占满，独有臂排空', () => {
  const r = mustProve(6, ARM_ROWS, ARM_EV, 25, 0);
  assert.equal(r.proof.root.steps[0].rule.type, 'x-network');
  const s = r.proof.root.steps[0];
  assert.ok(s.conclusions.some(c => c.cell === 12 && c.val === 1));
  assert.ok(s.conclusions.some(c => c.cell === 18 && c.val === 1));
  assert.ok(s.conclusions.some(c => c.cell === 25 && c.val === 0));
  assert.ok(s.conclusions.some(c => c.cell === 26 && c.val === 0));
  assert.ok(s.conclusions.some(c => c.cell === 30 && c.val === 0));
  const text = P.renderProofText(r.proof);
  assert.match(text, /共有臂段/);
});

// ---------- 多线索网络：三条缺一不可（10004 R3 真实代表，内联） ----------
const NET_ROWS = ['2FF.....', '1.......', '035.....', '2.......', '1.......', '........', '...443..', '.....2..'];
const NET_EV = [clue(18, 5), clue(24, 2), clue(32, 1)];
test('多线索网络：3 条线索合用才把 (4,3) 定雷，任两条都不能', () => {
  const r = mustProve(8, NET_ROWS, NET_EV, 26, 1);
  assert.equal(r.proof.root.steps[0].rule.type, 'x-network');
  assert.ok(r.proof.root.steps[0].conclusions.some(c => c.cell === 26 && c.val === 1));
  // 独立 CSP 复核：单条/任两条子集都不强制目标。
  const facts = Core.parseRows(8, NET_ROWS);
  const ctx = { N: 8, clues: NET_EV.map(c => ({ ...c, cross: true, reach: 2 })), reach: 2, total: null };
  const subsets = [[0], [1], [2], [0, 1], [0, 2], [1, 2]];
  for (const idx of subsets) {
    const refs = idx.map(i => ctx.clues[i]);
    const m = CP.buildModel(8, facts, refs, null, ctx);
    const f = CP.targetForce(m, 26);
    assert.notEqual(f, 1, `子集 ${idx.join(',')} 不应单独推出目标为雷`);
  }
});

// ---------- total 外部组 ----------
const TOT_ROWS = ['.F..', '.3..', '....', '....'];
test('total：线索+总额把十字线外部组夹到 0（安全方向）', () => {
  const r = mustProve(4, TOT_ROWS, [clue(5, 3), { kind: 'total', value: 3 }], 0, 0);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.type, 'x-network');
  assert.equal(s.rule.total, 3);
  assert.ok(s.conclusions.some(c => c.cell === 0 && c.val === 0));
  const text = P.renderProofText(r.proof);
  assert.match(text, /总额/);
});
test('total：外部组满额方向（雷）与纯总额整盘定格', () => {
  const rMine = mustProve(4, ['.F..', '.1..', '....', '....'], [clue(5, 1), { kind: 'total', value: 10 }], 0, 1);
  assert.ok(rMine.proof.root.steps[0].conclusions.some(c => c.cell === 0 && c.val === 1));
  // 纯 total（无线索）：已知 1 雷、总额 1，其余未知全空。
  const rOnly = mustProve(4, ['.F..', '.1..', '....', '....'], [{ kind: 'total', value: 1 }], 0, 0);
  assert.equal(rOnly.proof.root.steps[0].rule.type, 'x-network');
  assert.deepEqual(rOnly.proof.root.steps[0].rule.clues, []);
});

// ---------- 旋转 / 边界 ----------
test('旋转 90°：零十字结论随格旋转，算子仍命中', () => {
  const rows0 = ['.....', '.....', '0....', '.....', '.....'];
  const rows = rotate(rows0, 'CW');
  const clueCell = mapCell(10, 5, 'CW');
  const target = mapCell(0, 5, 'CW');
  const r = mustProve(5, rows, [clue(clueCell, 0)], target, 0);
  assert.equal(r.proof.root.steps[0].rule.type, 'x-clue-fill');
  assert.ok(r.proof.root.steps[0].conclusions.some(c => c.cell === target && c.val === 0));
});
test('边界裁剪：N=3 中心十字只有 5 格，对角格不在区域内', () => {
  // 中心 clue4=0：区域 [1,3,4,5,7]；角格 0 是八邻域但不是十字臂。
  const rows = ['...', '.0.', '...'];
  const r = mustProve(3, rows, [clue(4, 0)], 1, 0);
  assert.equal(r.proof.root.steps[0].rule.type, 'x-clue-fill');
  const cells = r.proof.root.steps[0].conclusions.map(c => c.cell).sort((a, b) => a - b);
  assert.deepEqual(cells, [1, 3, 5, 7]);
});

// ---------- 负例：删前提 / 篡改 / 门控 ----------
test('篡改结论：校验器拒绝', () => {
  const rows = ['.....', '.....', '0....', '.....', '.....'];
  const r = prove(5, rows, [clue(10, 0)], 0, 0);
  assert.equal(r.ok, true, r.error);
  const step = r.proof.root.steps[0];
  const bad = { ...step, conclusions: step.conclusions.map(c => c.cell === 0 ? { ...c, val: 1 } : c) };
  const ctx = { N: 5, clues: [{ cell: 10, value: 0 }], cross: true, reach: 2 };
  const st = Core.parseRows(5, rows);
  assert.ok(CP.verifyStep(ctx, bad, st), '翻转目标结论必须被拒绝');
});

test('篡改钉定计数：非端点/不被可行解支持时拒绝', () => {
  const r = prove(6, ARM_ROWS, ARM_EV, 25, 0);
  assert.equal(r.ok, true, r.error);
  const step = r.proof.root.steps[0];
  const rule = JSON.parse(JSON.stringify(step.rule));
  // 找到共有臂段满额钉，把 count 伪报成 1（不是组大小也不是 0）。
  const pin = rule.pins.find(p => rule.groups[p.g].cells.includes(12));
  assert.ok(pin);
  pin.count = 1;
  const badStep = { ...step, rule, conclusions: step.conclusions };
  const ctx = { N: 6, clues: ARM_EV, cross: true, reach: 2, total: null };
  const st = Core.parseRows(6, ARM_ROWS);
  assert.ok(CP.verifyStep(ctx, badStep, st), '伪造钉定计数必须被拒绝');
});

test('删除关键前提：把已知安全锚点改回未知，分组重算不一致即拒绝', () => {
  const r = prove(6, ARM_ROWS, ARM_EV, 25, 0);
  assert.equal(r.ok, true, r.error);
  const step = r.proof.root.steps[0];
  const ctx = { N: 6, clues: ARM_EV, cross: true, reach: 2, total: null };
  const st = Core.parseRows(6, ARM_ROWS);
  st[7] = Core.UNK; // 原是线索 A 横臂上的已知 0，删除该已知前提
  assert.ok(CP.verifyStep(ctx, step, st), '前提改变后旧证书必须被拒绝');
});

test('ctx.cross 门控：非 X 上下文拒绝 x-* 规则', () => {
  const rows = ['.....', '.....', '0....', '.....', '.....'];
  const st = Core.parseRows(5, rows);
  const step = { kind: 'derive', rule: { type: 'x-clue-fill', clue: { cell: 10, value: 0 } },
    conclusions: [{ cell: 0, val: 0 }] };
  const ctx = { N: 5, clues: [{ cell: 10, value: 0 }], cross: false, adj: Core.buildAdj(5) };
  const err = Rules.verifyDerive(ctx, step, st, null);
  assert.match(err || '', /十字线/);
});

test('伪证不带 cross 标记时公共校验器拒绝', () => {
  const rows = ['.....', '.....', '0....', '.....', '.....'];
  const r = prove(5, rows, [clue(10, 0)], 0, 0);
  assert.equal(r.ok, true, r.error);
  const forged = JSON.parse(JSON.stringify(r.proof));
  forged.cross = false;
  const checked = P.verifyProof(forged);
  assert.equal(checked.ok, false);
  assert.ok(checked.errors.some(e => /十字线/.test(e)));
});

// ---------- 通用短证修复：全局 shot + 贪心缩核 + 配额/星簇形状 ----------
function crossEvidence(pairs, total) {
  const ev = pairs.map(([cell, value]) => ({ kind: 'clue', cell, value }));
  if (total != null) ev.push({ kind: 'total', value: total });
  ev.push(crossEv());
  return ev;
}
function proveCross(N, rows, pairs, total, cell, value) {
  return P.proveHint({ N, rows, evidence: crossEvidence(pairs, total), cross: true, target: { cell, value } },
    { preferences: PREFS });
}
function storyOf(r, N, rows, total, cell) {
  const step = r.proof.root.steps.find(s => s.rule && s.rule.type === 'x-network') || r.proof.root.steps[0];
  const st = Core.parseRows(N, rows);
  const ctx = { N, clues: r.proof.clues, total: r.proof.total ?? total, targetCell: cell };
  return { step, model: CP.buildModel(N, st, step.rule.clues, step.rule.total ?? null, ctx),
    nar: CP.narration(step.rule, ctx, st, step.conclusions) };
}

// 最小合成簇 I：三条互不相交的私有段线索，定额 1+1+1 恰好占满剩余 3 名额。
const QUOTA3_ROWS = ['2F.??F.2', '.??????.', '.??????.', '??????.?', '????????', '.???????', 'F???????', '2..?????'];
const QUOTA3_PAIRS = [[0, 2], [7, 2], [56, 2]];
test('簇I推广：三条私有段合用才占满名额，任何两条都不能定空外部格', () => {
  const r = mustProve(8, QUOTA3_ROWS, crossEvidence(QUOTA3_PAIRS, 6), 30, 0);
  assert.equal(r.proof.root.steps.length, 1);
  const { nar } = storyOf(r, 8, QUOTA3_ROWS, 6, 30);
  assert.equal(nar.wiki.anchor, 'x-quota-fill');
  const text = P.renderProofText(r.proof);
  assert.match(text, /私有臂段/);
  assert.match(text, /占满/);
  assert.doesNotMatch(text, /NaN|undefined/);
  const html = P.renderProofHtml(r.proof);
  assert.match(html, /x-quota-fill/);
  // 公共 CSP 独立复核：任意两条线索（含 total）都不强制目标。
  const facts = Core.parseRows(8, QUOTA3_ROWS);
  const ctx = { N: 8, reach: 2, total: 6, clues: QUOTA3_PAIRS.map(([cell, value]) => ({ cell, value })) };
  for (const idx of [[0, 1], [0, 2], [1, 2]]) {
    const refs = idx.map(i => ctx.clues[i]);
    const m = CP.buildModel(8, facts, refs, 6, ctx);
    assert.notEqual(CP.targetForce(m, 30), 0, `两条线索 ${idx} 不应单独推出目标为空`);
  }
});

test('簇I拒绝前提：去掉 total 或删一条私有线索，闭合结论不再成立', () => {
  const noTotal = proveCross(8, QUOTA3_ROWS, QUOTA3_PAIRS, null, 30, 0);
  assert.equal(noTotal.ok, false, '去掉总额后目标不应被推出');
  const missing = proveCross(8, QUOTA3_ROWS, QUOTA3_PAIRS.slice(0, 2), 6, 30, 0);
  assert.equal(missing.ok, false, '删掉一条私有段线索后占满不成立');
  const flipped = proveCross(8, QUOTA3_ROWS, QUOTA3_PAIRS, 6, 30, 1);
  assert.equal(flipped.ok, false, '目标值篡改后 SAT 应拒绝');
});

// 最小合成簇 II：两片基数段 + 三叶等一星 + 唯一余量格，容量夹逼中心为空。
const STAR3_ROWS = ['2F..?????', '.??1?????', '.????????', '.1?.?????', '????????.', '???1?????', '????????.', '???.????F', '??????..2'];
const STAR3_PAIRS = [[28, 1], [12, 1], [48, 1], [0, 2], [80, 2]];
test('簇II推广：三叶等一星必须合用，任何两叶都不能夹出目标', () => {
  const r = mustProve(9, STAR3_ROWS, crossEvidence(STAR3_PAIRS, 7), 44, 0);
  const { nar } = storyOf(r, 9, STAR3_ROWS, 7, 44);
  assert.equal(nar.wiki.anchor, 'x-exactly-one-star');
  const text = P.renderProofText(r.proof);
  assert.match(text, /星簇/);
  assert.match(text, /装不下|填满/);
  assert.doesNotMatch(text, /NaN|undefined/);
  // 独立复核：任缺一条线索（尤其任一叶线索）都不强制余量格。
  const facts = Core.parseRows(9, STAR3_ROWS);
  const ctx = { N: 9, reach: 2, total: 7, clues: STAR3_PAIRS.map(([cell, value]) => ({ cell, value })) };
  for (const drop of [0, 1, 2, 3, 4]) {
    const refs = STAR3_PAIRS.filter((_, i) => i !== drop).map(([cell, value]) => ({ cell, value }));
    const m = CP.buildModel(9, facts, refs, 7, ctx);
    assert.notEqual(CP.targetForce(m, 44), 0, `删掉线索 ${drop} 后不应仍推出目标`);
  }
});

test('簇II拒绝前提：去掉 total 后等一星夹逼失效', () => {
  const r = proveCross(9, STAR3_ROWS, STAR3_PAIRS, null, 44, 0);
  assert.equal(r.ok, false);
});

// 真实代表 10088 r20（簇 I，7 线索核，一卡两目标）。
const R10088_ROWS = ['F23..F2.', 'F.F322?F', '32221113', 'FFFF.33.', '3.3.34FF', 'F44.4FF5', '.4FFF...', '.F..2...'];
const R10088_PAIRS = [[1, 2], [2, 3], [6, 2], [11, 3], [12, 2], [13, 2], [16, 3], [17, 2], [18, 2], [19, 2],
  [20, 1], [21, 1], [22, 1], [23, 3], [29, 3], [30, 3], [32, 3], [34, 3], [36, 3], [37, 4],
  [41, 4], [42, 4], [44, 4], [47, 5], [49, 4], [60, 2]];
test('真实 10088 簇I：全局+贪心压到 7 核 quota 卡，54/56 同卡定空', () => {
  const r = mustProve(8, R10088_ROWS, crossEvidence(R10088_PAIRS, 26), 54, 0);
  const step = r.proof.root.steps[0];
  assert.equal(step.rule.type, 'x-network');
  assert.ok(step.rule.clues.length <= 8, `簇 I 核应≤8，实际 ${step.rule.clues.length}`);
  assert.ok(step.conclusions.some(c => c.cell === 54 && c.val === 0));
  assert.ok(step.conclusions.some(c => c.cell === 56 && c.val === 0));
  const { nar } = storyOf(r, 8, R10088_ROWS, 26, 54);
  assert.equal(nar.wiki.anchor, 'x-quota-fill');
});

// 真实代表 10652 r25（簇 II，6 线索核一卡五目标）。
const R10652_ROWS = ['32F3....', 'FF333FF.', 'F43F2423', '.F24....', '??2F3F.F', '?22?1?.?', 'F3F43FF3', '.FFF33F1'];
const R10652_PAIRS = [[0, 3], [1, 2], [3, 3], [10, 3], [11, 3], [12, 3], [17, 4], [18, 3], [20, 2], [21, 4],
  [22, 2], [23, 3], [26, 2], [27, 4], [34, 2], [36, 3], [41, 2], [42, 2], [44, 1], [49, 3],
  [51, 4], [52, 3], [55, 3], [60, 3], [61, 3], [63, 1]];
test('真实 10652 簇II：6 核 star 卡同时推出 5 个缺口', () => {
  const r = mustProve(8, R10652_ROWS, crossEvidence(R10652_PAIRS, 26), 28, 0);
  const step = r.proof.root.steps[0];
  assert.equal(step.rule.clues.length, 6);
  for (const [cell, val] of [[4, 1], [24, 1], [28, 0], [46, 1], [56, 0]])
    assert.ok(step.conclusions.some(c => c.cell === cell && c.val === val), `应推出 ${cell}=${val}`);
  const { nar } = storyOf(r, 8, R10652_ROWS, 26, 28);
  assert.equal(nar.wiki.anchor, 'x-exactly-one-star');
  const html = P.renderProofHtml(r.proof);
  assert.match(html, /x-exactly-one-star/);
});

// 簇 III：10969 r2 必须联立 15+ 线索，作为全局网络长证兜底（不伪装短范式）。
const R10969_ROWS = ['........', '.3...4..', '...2.4..', '3.5.....', '..53..2.', '.3F..32.', '...2..11', '.?...2..'];
const R10969_PAIRS = [[9, 3], [13, 4], [19, 2], [21, 4], [24, 3], [26, 5], [34, 5], [35, 3], [38, 2],
  [41, 3], [45, 3], [46, 2], [51, 2], [54, 1], [55, 1], [61, 2]];
test('真实 10969 簇III：15 线索全局核兜底出证且标注长证', () => {
  const r = mustProve(8, R10969_ROWS, crossEvidence(R10969_PAIRS, 26), 11, 0);
  const text = P.renderProofText(r.proof);
  assert.doesNotMatch(text, /NaN|undefined/);
  assert.match(text, /全局网络卡（长证）/);
  assert.ok(r.proof.root.steps.some(s => (s.rule.clues || []).length >= 12));
});

// 真实代表 9408 r17（簇 II，7 核 star 卡覆盖并集外目标）。
const R9408_ROWS = ['123F..?.', '.F.4..4.', '.3.3....', '2.42..F.', '.4F3FFF5', '2F33?F4F', '.FF3332F', '..4FF312'];
const R9408_PAIRS = [[0, 1], [1, 2], [2, 3], [11, 4], [14, 4], [17, 3], [19, 3], [24, 2], [26, 4], [27, 2],
  [33, 4], [35, 3], [39, 5], [40, 2], [42, 3], [43, 3], [46, 4], [51, 3], [52, 3], [53, 3],
  [54, 2], [58, 4], [61, 3], [62, 1], [63, 2]];
test('真实 9408 簇II：7 核 star 卡推出并集外目标 (1,6) 为空', () => {
  const r = mustProve(8, R9408_ROWS, crossEvidence(R9408_PAIRS, 26), 5, 0);
  const step = r.proof.root.steps[0];
  assert.equal(step.rule.type, 'x-network');
  assert.ok(step.rule.clues.length <= 8);
  assert.ok(step.conclusions.some(c => c.cell === 5 && c.val === 0));
  const { nar } = storyOf(r, 8, R9408_ROWS, 26, 5);
  assert.equal(nar.wiki.anchor, 'x-exactly-one-star');
});

// 簇 III 另一代表 9055 r9：16 线索全局核兜底（雷方向）。
const R9055_ROWS = ['.F.2.211', '..42....', '.4.2.F5.', '...2..F3', 'F332...4', '....4F..', '..1.24..', '........'];
const R9055_PAIRS = [[3, 2], [5, 2], [6, 1], [7, 1], [10, 4], [11, 2], [17, 4], [19, 2], [22, 5], [27, 2],
  [31, 3], [33, 3], [34, 3], [35, 2], [39, 4], [44, 4], [50, 1], [52, 2], [53, 4]];
test('真实 9055 簇III：16 线索全局核兜底推出 (1,3) 为雷', () => {
  const r = mustProve(8, R9055_ROWS, crossEvidence(R9055_PAIRS, 26), 2, 1);
  assert.ok(r.proof.root.steps.some(s => (s.rule.clues || []).length >= 12));
  assert.doesNotMatch(P.renderProofText(r.proof), /NaN|undefined/);
});

// BigInt 掩码：33 线索真实盘 11274 r30（旧 1<<i 在 i=32 碰撞）必须可证。
const R11274_ROWS = ['F24FF221', '22F352F2', '1144F33F', '2FFFFF4?', '14FF.52.', '2FFF7FF5', '0144FF4F', '?2F?..3.'];
const R11274_PAIRS = [[1, 2], [2, 4], [5, 2], [6, 2], [7, 1], [8, 2], [9, 2], [11, 3], [12, 5], [13, 2],
  [15, 2], [16, 1], [17, 1], [18, 4], [19, 4], [21, 3], [22, 3], [24, 2], [30, 4], [32, 1],
  [33, 4], [37, 5], [38, 2], [40, 2], [44, 7], [47, 5], [48, 0], [49, 1], [50, 4], [51, 4],
  [54, 4], [57, 2], [62, 3]];
test('BigInt 掩码：33 线索盘 11274 r30 全局 shot 不再溢出误判', () => {
  assert.equal(R11274_PAIRS.length, 33);
  const r = mustProve(8, R11274_ROWS, crossEvidence(R11274_PAIRS, 26), 39, 1);
  assert.ok(r.proof.root.steps[0].conclusions.some(c => c.cell === 39 && c.val === 1));
  // 掩码位测试对 32+ 位正确，证书可 JSON 序列化并回读。
  assert.equal(CP.maskHas(1n << 32n, 32), true);
  assert.equal(CP.maskHas(1n << 32n, 0), false);
  const certMask = CP.maskToCert(1n << 32n);
  assert.equal(typeof certMask, 'string');
  JSON.stringify({ m: certMask });
});

test('篡改 x-network 分组掩码：公共校验器拒绝', () => {
  const r = proveCross(8, QUOTA3_ROWS, QUOTA3_PAIRS, 6, 30, 0);
  assert.equal(r.ok, true, r.error);
  const step = r.proof.root.steps[0];
  const badRule = JSON.parse(JSON.stringify(step.rule));
  badRule.groups[0].mask = 123456;
  const bad = { ...step, rule: badRule };
  const ctx = { N: 8, clues: QUOTA3_PAIRS.map(([cell, value]) => ({ cell, value })), total: 6, reach: 2 };
  const st = Core.parseRows(8, QUOTA3_ROWS);
  assert.ok(CP.verifyStep(ctx, bad, st), '分组掩码被篡改必须拒绝');
});

console.log(`\nPASS test_cross_proof：${passed} 组用例全部通过`);
