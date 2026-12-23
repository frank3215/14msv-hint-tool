'use strict';
// 两个新的 [D] 直接容量算子：
//   domino-partner-set-cap  搭档集合容量（domino-pair-clue-cap 的多候选推广，旧类型仅留重放）
//   domino-l-spill-safe      饱和 L 块的配对流向统一封锁目标邻格
// 覆盖：校验矩阵（正例/关 D/need 放宽/视野外候选/缺前提/篡改拒绝）、
//       A/B 真实代表四偏好全开端到端直证、最小泛化与旋转、端到端负例、证书篡改重放。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const { MINE, SAFE, UNK } = Core;

const prefs = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const clue = (cell, value) => ({ kind: 'clue', cell, value });
const bareClue = (cell, value) => ({ cell, value });

function ctxFor(N, clues, target) {
  return { N, n: N * N, domino: true, clues, conn: false, adj: Core.buildAdj(N), target };
}
function verifyDerive(ctx, st, rule, conclusions) {
  return Rules.verifyDerive(ctx, { kind: 'derive', rule, conclusions }, st, new Map());
}
function firstStep(rows, clues, target) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, clues, target);
  const step = Rules.createLocalRules(ctx).next(st, false, true);
  assert.ok(step && step.kind === 'derive', '生产生成器应产出直接推导步骤');
  return { N, st, ctx, step };
}
function rot90(rows) {
  const N = rows.length;
  return Array.from({ length: N }, (_, r) =>
    Array.from({ length: N }, (_, c) => rows[N - 1 - c][r]).join(''));
}
function mapCell(c, N) {
  const r = Math.floor(c / N), cc = c % N;
  return cc * N + (N - 1 - r);
}
function assertCleanRender(text, html, name) {
  assert.ok(!/[\u0001\u0002]|undefined|NaN|未知推导规则|尚未支持|未知 \[D\]/.test(text + html),
    name + ' 渲染不得含控制符/未支持规则');
}

// ================= A) domino-partner-set-cap：N=4 最小泛化 =================
// ["....","..1.","....","..?."]：C=6=1，T=10；T 正交邻 6(C)/9/11/14(安全)，P={9,11}。
const A4 = ['....', '..1.', '....', '..?.'];
const A4_CLUES = [bareClue(6, 1)];
const A4_TARGET = { cell: 10, value: SAFE };
{
  const { st, ctx, step } = firstStep(A4, A4_CLUES, A4_TARGET);
  assert.equal(step.rule.type, 'domino-partner-set-cap');
  assert.deepEqual(step.conclusions, [{ cell: 10, val: SAFE }]);
  assert.deepEqual(step.rule.partners, [9, 11]);
  assert.equal(step.rule.need, 1);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);

  // 关 D 拒绝。
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 缺线索拒绝。
  assert.ok(verifyDerive({ ...ctx, clues: [] }, st, step.rule, step.conclusions));
  // need 放宽到 2：成对两雷恰好等于需求，不能定 T 空。
  const looseClues = [bareClue(6, 2)];
  const looseRule = { ...step.rule, clue: bareClue(6, 2), need: 2 };
  assert.ok(verifyDerive({ ...ctx, clues: looseClues }, st, looseRule, step.conclusions));
  // 篡改自报 need。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, need: 0 }, step.conclusions));
  // 关键正交邻 14 由安全变未知：P 变成 {9,11,14}，原证书候选集不符。
  const st14 = st.slice(); st14[14] = UNK;
  assert.ok(verifyDerive(ctx, st14, step.rule, step.conclusions));
  // 视野外候选：把 14 纳入候选集（14 不在 C=6 的八邻 U 内）必须拒绝。
  const outRule = { ...step.rule, partners: [9, 11, 14] };
  assert.ok(verifyDerive(ctx, st14, outRule, step.conclusions));
  // T 存在已知雷正交邻 9 时，成对增量账不成立。
  const stMine = st.slice(); stMine[9] = MINE;
  assert.ok(verifyDerive(ctx, stMine, step.rule, step.conclusions));
  // 候选集被篡改（漏格/多格）。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, partners: [9] }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, partners: [9, 11, 6] }, step.conclusions));
  // 篡改结论值 / 结论格已定格。
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 10, val: MINE }]));
  const stFixed = st.slice(); stFixed[10] = SAFE;
  assert.ok(verifyDerive(ctx, stFixed, step.rule, step.conclusions));
  // 旧类型 domino-pair-clue-cap（P 恰 1 格）证书仍可独立重放。
  const oldRule = { type: 'domino-pair-clue-cap', target: 0, partner: 1,
    clue: bareClue(4, 1), neighbors: [1, 4], need: 1 };
  const oldSt = Core.parseRows(4, ['....', '....', '....', '....']);
  oldSt[4] = SAFE;
  const oldCtx = ctxFor(4, [bareClue(4, 1)]);
  assert.equal(verifyDerive(oldCtx, oldSt, oldRule, [{ cell: 0, val: SAFE }]), null);
}

// A 最小盘端到端 + 旋转：同一生产入口自行找到新类型，四偏好全满足。
function proveDirect(board, expectedRules, titleWords = []) {
  const input = {
    N: board.N, rows: board.rows, evidence: [...board.evidence, { kind: 'domino' }],
    target: board.target, domino: true,
  };
  const res = P.proveHint(input, { alternatives: false, preferences: prefs });
  assert.ok(res.ok, '应找到直接证明：' + (res.error || ''));
  const checked = P.verifyProof(res.proof);
  assert.ok(checked.ok, '证书必须通过公共重放：' + (checked.errors || []).join('；'));
  assert.equal(res.proof.mode, 'direct');
  assert.equal(res.proof.root.direct, true);
  assert.deepEqual(res.proof.selection?.unmet || [], [], '四偏好应全部满足');
  const rules = (res.proof.root.steps || []).map(s => s.rule.type);
  assert.deepEqual(rules, expectedRules, '规则序列不符：' + JSON.stringify(rules));
  const text = P.renderProofText(res.proof);
  const html = P.renderProofHtml(res.proof);
  for (const w of titleWords) {
    assert.ok(text.includes(w), '文本应含「' + w + '」：\n' + text);
    assert.ok(html.includes(w), 'HTML 应含「' + w + '」');
  }
  assertCleanRender(text, html, board.name || 'board');
  return res;
}

const aMin = proveDirect(
  { name: 'A4', N: 4, rows: A4, evidence: [clue(6, 1)], target: A4_TARGET },
  ['domino-partner-set-cap'], ['必为空', '名额']);
assert.deepEqual(aMin.proof.root.steps[0].rule.partners, [9, 11]);
{
  const rows = rot90(A4);
  proveDirect(
    { name: 'A4-rot', N: 4, rows, evidence: [clue(mapCell(6, 4), 1)], target: { cell: mapCell(10, 4), value: SAFE } },
    ['domino-partner-set-cap']);
}

// A 真实代表：[D]8x8-20-10566 R1 c40（P={32,48}）与 7005 R1 c50（P={49,51}）。
const A_REAL_10566 = {
  name: '10566-r1-c40', N: 8,
  rows: ['........', '........', '........', '........', '........', '.1......', '........', '........'],
  evidence: [clue(41, 1)], target: { cell: 40, value: SAFE },
};
const a1 = proveDirect(A_REAL_10566, ['domino-partner-set-cap'], ['必为空', '搭档']);
assert.deepEqual(a1.proof.root.steps[0].rule.partners, [32, 48]);
assert.equal(a1.proof.root.steps[0].rule.need, 1);

const A_REAL_7005 = {
  name: '7005-r1-c50', N: 8,
  rows: ['........', '........', '........', '........', '........', '..1.....', '........', '..2.....'],
  evidence: [clue(42, 1)], target: { cell: 50, value: SAFE },
};
const a2 = proveDirect(A_REAL_7005, ['domino-partner-set-cap'], ['必为空']);
assert.deepEqual(a2.proof.root.steps[0].rule.partners, [49, 51]);

// A 端到端负例：need=2 / 关 D / 关键正交邻未知，四偏好下不得给出直接满足证明。
function proveFails(name, board) {
  const res = P.proveHint(
    { N: board.N, rows: board.rows, evidence: [...board.evidence, { kind: 'domino' }], target: board.target, domino: true },
    { alternatives: false, preferences: prefs });
  assert.ok(!res.ok || !(res.proof?.root?.direct) || (res.proof.selection?.unmet || []).length > 0,
    name + ' 不应在四偏好下给出直接满足的证明');
}
proveFails('A need=2', {
  N: 4, rows: ['....', '..2.', '....', '..?.'], evidence: [clue(6, 2)], target: A4_TARGET });
proveFails('A 视野外候选(14未知)', {
  N: 4, rows: ['....', '..1.', '....', '....'], evidence: [clue(6, 1)], target: A4_TARGET });
{
  const res = P.proveHint(
    { N: 4, rows: A4, evidence: [clue(6, 1)], target: A4_TARGET, domino: false },
    { alternatives: false, preferences: prefs });
  assert.ok(!res.ok, 'A 关 D 不应找到证明');
}

// ================= B) domino-run-spill-safe（L 形）：N=5 最小泛化 =================
// C=18=4；旗 23/24；安全环 14/19/22；L 块 {12,13,17}（中心 12），
// 臂 13 的出口 P=8，目标 T=7 同时邻接中心 12 与 P=8。
const B5 = ['.....', '.....', '....?', '...4?', '..?FF'];
const B5_CLUES = [bareClue(18, 4)];
const B5_TARGET = { cell: 7, value: SAFE };
{
  const { st, ctx, step } = firstStep(B5, B5_CLUES, B5_TARGET);
  assert.equal(step.rule.type, 'domino-run-spill-safe');
  assert.equal(step.rule.shape, 'L');
  assert.deepEqual(step.conclusions, [{ cell: 7, val: SAFE }]);
  assert.deepEqual([step.rule.block, step.rule.center, step.rule.arm, step.rule.p, step.rule.target],
    [[12, 13, 17], 12, 13, 8, 7]);
  assert.equal(step.rule.r, 0);
  assert.equal(step.rule.saturation.source, 'clue');
  assert.equal(step.rule.saturation.need, 2);
  assert.deepEqual(step.rule.saturation.U, [12, 13, 17]);
  assert.deepEqual(step.rule.safeOut, [14, 18]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);

  // 关 D / 缺线索拒绝。
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  assert.ok(verifyDerive({ ...ctx, clues: [] }, st, step.rule, step.conclusions));
  // 饱和计数放松：C=3 => need=1，r+need=1 != 2。
  const looseClues = [bareClue(18, 3)];
  const looseRule = { ...step.rule,
    saturation: { ...step.rule.saturation, clue: bareClue(18, 3), need: 1, required: 1 } };
  assert.ok(verifyDerive({ ...ctx, clues: looseClues }, st, looseRule, step.conclusions));
  // 关键字段篡改。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, r: 1 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, shape: 'straight' }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, center: 13 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, target: 6 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, block: [12, 13, 16] }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, safeOut: [14] }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule,
    saturation: { ...step.rule.saturation, need: 1, required: 1 } }, step.conclusions));
  // 移除关键安全前提：臂的块外安全格 14 变未知（U 也随之扩大），必须拒绝。
  const stRing = st.slice(); stRing[14] = UNK;
  assert.ok(verifyDerive(ctx, stRing, step.rule, step.conclusions));
  // 把环格改成已知雷同样拒绝。
  const stMine = st.slice(); stMine[14] = MINE;
  assert.ok(verifyDerive(ctx, stMine, step.rule, step.conclusions));
  // 篡改结论值 / 目标已定格。
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 7, val: MINE }]));
  const stFixed = st.slice(); stFixed[7] = SAFE;
  assert.ok(verifyDerive(ctx, stFixed, step.rule, step.conclusions));
}

// B 最小盘端到端 + 旋转。
const bMin = proveDirect(
  { name: 'B5', N: 5, rows: B5, evidence: [clue(18, 4)], target: B5_TARGET },
  ['domino-run-spill-safe'], ['必为空', '搭档']);
assert.deepEqual(bMin.proof.root.steps[0].rule.target, 7);
{
  const rows = rot90(B5);
  proveDirect(
    { name: 'B5-rot', N: 5, rows, evidence: [clue(mapCell(18, 5), 4)], target: { cell: mapCell(7, 5), value: SAFE } },
    ['domino-run-spill-safe']);
}

// B 真实代表：[D]8x8-20-12223 R4 c36 / c43（同一饱和 L 块的两条臂出口）。
const B_REAL = {
  name: '12223-r4', N: 8,
  rows: ['........', '........', '........', '........', '........', '......1?', '.....4?1', '....?FF1'],
  evidence: [clue(53, 4)],
};
const b36 = proveDirect({ ...B_REAL, target: { cell: 36, value: SAFE } },
  ['domino-run-spill-safe'], ['必为空', '恰有两颗雷']);
assert.equal(b36.proof.root.steps[0].rule.shape, 'L');
assert.deepEqual([b36.proof.root.steps[0].rule.block, b36.proof.root.steps[0].rule.center,
  b36.proof.root.steps[0].rule.arm, b36.proof.root.steps[0].rule.p, b36.proof.root.steps[0].rule.target],
  [[44, 45, 52], 44, 45, 37, 36]);
const b43 = proveDirect({ ...B_REAL, target: { cell: 43, value: SAFE } },
  ['domino-run-spill-safe'], ['必为空']);
assert.deepEqual([b43.proof.root.steps[0].rule.arm, b43.proof.root.steps[0].rule.p,
  b43.proof.root.steps[0].rule.target], [52, 51, 43]);

// 用户截图 [D]5x5-8-10076：线索已看到一块内旗帜，卡片应直接讲两条配对路。
const B_USER_10076 = [
  '.....',
  '.....',
  '..4..',
  '2F...',
  '12...',
];
const bUser = proveDirect(
  { name: 'D-10076-r1', N: 5, rows: B_USER_10076, evidence: [clue(15, 2)], target: { cell: 6, value: SAFE } },
  ['domino-run-spill-safe'],
  ['恰有一颗雷', '已经有搭档的雷']);
assert.equal(bUser.proof.root.steps[0].rule.shape, 'L');
assert.equal(bUser.proof.root.steps[0].rule.r, 1);
assert.ok(!P.renderProofText(bUser.proof).includes('这个 L 形块'), '该常见分支不应再使用抽象容量文案');

// B 端到端负例：关键环格未知 / 关 D。
proveFails('B 环格14未知', {
  N: 5, rows: ['.....', '.....', '.....', '...4?', '..?FF'], evidence: [clue(18, 4)], target: B5_TARGET });
{
  const res = P.proveHint(
    { N: 5, rows: B5, evidence: [clue(18, 4)], target: B5_TARGET, domino: false },
    { alternatives: false, preferences: prefs });
  assert.ok(!res.ok, 'B 关 D 不应找到证明');
}

// ================= 证书篡改必须被公共校验器拒绝 =================
for (const [label, proof, mutate] of [
  ['A', aMin.proof, p => { p.root.steps[0].rule.need = 2; }],
  ['B', bMin.proof, p => { p.root.steps[0].rule.r = 1; }],
]) {
  const tampered = JSON.parse(JSON.stringify(proof));
  mutate(tampered);
  assert.ok(!P.verifyProof(tampered).ok, label + ' 篡改字段必须被拒绝');
  const tampered2 = JSON.parse(JSON.stringify(proof));
  tampered2.root.steps[0].conclusions[0].val = MINE;
  assert.ok(!P.verifyProof(tampered2).ok, label + ' 伪造结论值必须被拒绝');
}

// 旧类型证书仍可渲染（dispatch/Writer 兼容）。
{
  const legacy = JSON.parse(JSON.stringify(aMin.proof));
  legacy.root.steps[0].rule = {
    type: 'domino-pair-clue-cap', target: 10, partner: 9, clue: { cell: 6, value: 1 },
    neighbors: [6, 9, 11, 14], need: 1,
  };
  const text = P.renderProofText(legacy);
  assert.ok(text.includes('必为空') && text.includes('搭档'), '旧类型文案应仍可渲染');
  assertCleanRender(text, P.renderProofHtml(legacy), 'legacy');
}

// 旧类型 domino-l-spill-safe 证书仍可独立重放并渲染（推广后仅新生成器产出 run-spill）。
{
  const { st, ctx, step } = firstStep(B5, B5_CLUES, B5_TARGET);
  const oldRule = {
    type: 'domino-l-spill-safe', clue: { cell: 18, value: 4 },
    block: step.rule.block, center: 12, arm: 13, p: 8, target: 7,
    need: 2, r: 0, U: [12, 13, 17], armNeighbors: step.rule.armNeighbors, safeOut: [14, 18],
  };
  assert.equal(verifyDerive(ctx, st, oldRule, step.conclusions), null);
  const proof = JSON.parse(JSON.stringify(bMin.proof));
  proof.root.steps[0].rule = oldRule;
  proof.root.steps[0].conclusions = step.conclusions;
  assert.ok(P.verifyProof(proof).ok, '旧 l-spill 证书必须通过公共重放');
  const text = P.renderProofText(proof);
  assert.ok(text.includes('必为空') && text.includes('饱和'), '旧 l-spill 文案应仍可渲染');
  assertCleanRender(text, P.renderProofHtml(proof), 'legacy-l-spill');
}

// C) partner-deduction：线索名额减去已知雷的唯一搭档组后，剩余格恰好饱和 L 块。
{
  const rows = ['.....', '.?...', '..4..', '2F.3.', '12...'];
  const target = { cell: 3, value: SAFE };
  const pd = proveDirect(
    { name: 'D-10076-r2', N: 5, rows, evidence: [clue(12, 4)], target },
    ['domino-run-spill-safe'],
    ['搭档只能在', '恰有两颗雷']);
  const sat = pd.proof.root.steps[0].rule.saturation;
  assert.equal(sat.source, 'partner-deduction');
  assert.equal(sat.mine, 16);
  assert.deepEqual(sat.P, [11, 17]);
  assert.deepEqual(sat.residual, [7, 8, 13]);
  assert.equal(sat.q, 2);

  const { st, ctx, step } = firstStep(rows, [clue(12, 4)], target);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  const badP = { ...step.rule, saturation: { ...step.rule.saturation, P: [11] } };
  assert.ok(verifyDerive(ctx, st, badP, step.conclusions), '篡改搭档组 P 必须拒绝');
  const stNoMine = st.slice(); stNoMine[16] = SAFE;
  assert.ok(verifyDerive(ctx, stNoMine, step.rule, step.conclusions), '移除已知雷前提必须拒绝');
}

console.log('test_domino_set_spill: all assertions passed');
