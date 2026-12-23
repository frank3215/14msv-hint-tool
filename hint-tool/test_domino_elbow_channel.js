'use strict';
// 三个无反证、无分类、无枚举的 [D] 直接几何范式：
//   domino-elbow-anchor   拐角锚定（L 三格需 2 雷 + 低线索封住 Y-P 配对）
//   domino-l-corner-safe  L 角排除（2×2 角块 + 配对线索/容量线索），再接 clue-unit/partner-mine
//   domino-channel-mine   通道雷（已知雷搭档容量压 K，通道组 O 补雷，桥 D 被低线索逼配 T）
// 覆盖：公共校验器独立重放的正例与关键前提移除/放松容量/关 D/篡改拒绝；
//       三个真实代表的四偏好全开端到端直证；最小泛化、变长线索与旋转样例；端到端负例。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const { MINE, SAFE, UNK } = Core;

const N6 = 6;
const prefs = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const clue = (cell, value) => ({ kind: 'clue', cell, value });
const bareClue = (cell, value) => ({ cell, value });

function ctxFor(N, clues, target, extra = {}) {
  return { N, n: N * N, domino: true, clues, conn: false, adj: Core.buildAdj(N), target, ...extra };
}
function verifyDerive(ctx, st, rule, conclusions) {
  return Rules.verifyDerive(ctx, { kind: 'derive', rule, conclusions }, st, new Map());
}
// 用生产生成器取目标相关的首步（字段全部来自生成器，再交给校验器重放）。
function firstStep(rows, clues, target) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, clues, target);
  const LR = Rules.createLocalRules(ctx);
  const step = LR.next(st, false, true);
  assert.ok(step && step.kind === 'derive', '生成器应产出直接推导步骤');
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

// ---------- 紧凑最小盘（与 /tmp 数学审计同构，坐标不写死进规则） ----------
// A：L 拐角 T=14，臂 X=13/Y=20，Y 出口 P=21；高线索 19=2，低线索 26=1。
const A6 = ['......', '......', '?.....', '?2....', '??1?..', '.???..'];
const A6_GEN = ['......', '......', '?.....', '?2....', '??1?..', '.?....']; // 低线索多两个未知候选
const A_CLUES = [bareClue(19, 2), bareClue(26, 1)];
const A_TARGET = { cell: 14, value: MINE };
// B：2×2 块 A=13 X=14 / T=19 Z=20；配对线索 21=1，容量线索 8=1（含逃逸格 3/4）。
const B6 = ['.??...', '.?1?..', '?..??.', '?..1?.', '.????.', '......'];
const B_CLUES = [bareClue(8, 1), bareClue(21, 1)];
const B_TARGET = { cell: 19, value: MINE };
// C：M=2 旗，高线索 9=3，低线索 22=1；T=14，桥 D=15，出口 E=21，K={3,8}，O={14,15}。
const C6 = ['..F.?.', '...3?.', '....??', '....1?', '....??', '......'];
const C6_TAIL = ['..F.?.', '...3?.', '....??', '....1?', '.....?', '......']; // 低线索多一个尾未知格
const C_CLUES = [bareClue(9, 3), bareClue(22, 1)];
const C_TARGET = { cell: 14, value: MINE };

// ================= A) domino-elbow-anchor 校验矩阵 =================
{
  const { st, ctx, step } = firstStep(A6, A_CLUES, A_TARGET);
  assert.equal(step.rule.type, 'domino-elbow-anchor');
  assert.deepEqual(step.conclusions, [{ cell: 14, val: MINE }]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);

  // 关键字段与重算一致（生成器自报，校验器已独立核对）。
  assert.deepEqual([step.rule.anchor, step.rule.x, step.rule.y, step.rule.p], [14, 13, 20, 21]);
  assert.deepEqual(step.rule.U, [13, 14, 20]);

  // 关 D 拒绝。
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 删低线索（关键线索）拒绝。
  assert.ok(verifyDerive({ ...ctx, clues: A_CLUES.filter(c => c.cell !== 26) }, st, step.rule, step.conclusions));
  // 放松低线索容量：值 1 -> 2，Y、P 可以同雷配对。
  const looseClues = A_CLUES.map(c => c.cell === 26 ? { ...c, value: 2 } : c);
  const looseRule = { ...step.rule, low: { cell: 26, value: 2 } };
  assert.ok(verifyDerive({ ...ctx, clues: looseClues }, st, looseRule, step.conclusions));
  // 移除关键几何前提：Y 的安全正交邻 19（高线索格）改为未知 => Y 有三个未知正交邻。
  const stGeo = st.slice(); stGeo[19] = UNK;
  assert.ok(verifyDerive(ctx, stGeo, step.rule, step.conclusions));
  // 篡改自报 need 字段拒绝。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, need: 1 }, step.conclusions));
  // 篡改结论值拒绝。
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 14, val: SAFE }]));
  // 结论格步骤前不是未知格。
  const stFixed = st.slice(); stFixed[14] = MINE;
  assert.ok(verifyDerive(ctx, stFixed, step.rule, step.conclusions));
}

// ================= B) domino-l-corner-safe 校验矩阵 =================
{
  const { st, ctx, step } = firstStep(B6, B_CLUES, B_TARGET);
  assert.equal(step.rule.type, 'domino-l-corner-safe');
  assert.deepEqual(step.conclusions, [{ cell: 14, val: SAFE }]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.deepEqual([step.rule.x, step.rule.a, step.rule.z, step.rule.t], [14, 13, 20, 19]);

  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 删容量线索 C2=8。
  assert.ok(verifyDerive({ ...ctx, clues: B_CLUES.filter(c => c.cell !== 8) }, st, step.rule, step.conclusions));
  // 放松容量线索：1 -> 2，A、X 可同雷。
  const looseClues = B_CLUES.map(c => c.cell === 8 ? { ...c, value: 2 } : c);
  const looseRule = { ...step.rule, capClue: { cell: 8, value: 2 } };
  assert.ok(verifyDerive({ ...ctx, clues: looseClues }, st, looseRule, step.conclusions));
  // 配对线索容量放松：21=1 -> 2，X/Z 不再恰一雷。
  const pairLooseClues = B_CLUES.map(c => c.cell === 21 ? { ...c, value: 2 } : c);
  const pairLooseRule = { ...step.rule, pairClue: { cell: 21, value: 2 } };
  assert.ok(verifyDerive({ ...ctx, clues: pairLooseClues }, st, pairLooseRule, step.conclusions));
  // 几何前提移除：X 的块外安全正交邻 15 改为未知。
  const stGeo = st.slice(); stGeo[15] = UNK;
  assert.ok(verifyDerive(ctx, stGeo, step.rule, step.conclusions));
  // 篡改结论（说成雷）拒绝。
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 14, val: MINE }]));
  // 篡改 U1 字段拒绝。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, U1: [14, 19] }, step.conclusions));
}

// ================= C) domino-channel-mine 校验矩阵 =================
{
  const { st, ctx, step } = firstStep(C6, C_CLUES, C_TARGET);
  assert.equal(step.rule.type, 'domino-channel-mine');
  assert.deepEqual(step.conclusions, [{ cell: 14, val: MINE }]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.deepEqual([step.rule.mine, step.rule.target, step.rule.bridge, step.rule.alt], [2, 14, 15, 21]);
  assert.deepEqual(step.rule.K, [3, 8]);
  assert.deepEqual(step.rule.O, [14, 15]);

  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 删低线索。
  assert.ok(verifyDerive({ ...ctx, clues: C_CLUES.filter(c => c.cell !== 22) }, st, step.rule, step.conclusions));
  // 放松低线索容量：1 -> 2，D、E 可同雷配对。
  const looseClues = C_CLUES.map(c => c.cell === 22 ? { ...c, value: 2 } : c);
  const looseRule = { ...step.rule, low: { cell: 22, value: 2 } };
  assert.ok(verifyDerive({ ...ctx, clues: looseClues }, st, looseRule, step.conclusions));
  // 放松高线索容量：9=3 -> 2，needH=1，通道下界为 0。
  const highLooseClues = C_CLUES.map(c => c.cell === 9 ? { ...c, value: 2 } : c);
  const highLooseRule = { ...step.rule, high: { cell: 9, value: 2 } };
  assert.ok(verifyDerive({ ...ctx, clues: highLooseClues }, st, highLooseRule, step.conclusions));
  // 几何前提移除：D 的安全正交邻 16 改为未知 => D 有三个未知正交出口。
  const stGeo = st.slice(); stGeo[16] = UNK;
  assert.ok(verifyDerive(ctx, stGeo, step.rule, step.conclusions));
  // 篡改 lower 字段拒绝。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, lower: 2 }, step.conclusions));
  // 篡改结论值拒绝。
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 14, val: SAFE }]));
  // 依据雷格不是已知雷。
  const stNoMine = st.slice(); stNoMine[2] = SAFE;
  assert.ok(verifyDerive(ctx, stNoMine, step.rule, step.conclusions));
}

// ================= 端到端：真实代表（审计 trace 原盘） =================
const REAL_A = {
  N: 8,
  rows: ['........', '........', '.?......', 'F..3.2..', '?22?..?.', '113F4...', '?F?F?1..', '?F311?..'],
  evidence: [clue(44, 4), clue(53, 1)],
  target: { cell: 37, value: MINE },
};
const REAL_B = {
  N: 8,
  rows: ['........', '........', '........', '........', '........', '......1?', '.......1', '.......1'],
  evidence: [clue(46, 1), clue(63, 1)],
  target: { cell: 61, value: MINE },
};
const REAL_C = {
  N: 8,
  rows: ['....F.??', '.....4FF', '......?2', '......10', '......10', '......??', '........', '........'],
  evidence: [clue(13, 4), clue(30, 1)],
  target: { cell: 20, value: MINE },
};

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
  assert.ok(!/[\u0001\u0002]|undefined|NaN|未知推导规则|尚未支持|未知 \[D\]/.test(text + html),
    '渲染不得含控制符/未支持规则');
  return res;
}

const ra = proveDirect(REAL_A, ['domino-elbow-anchor'], ['必为雷', '拐角', '名额']);
const rb = proveDirect(REAL_B,
  ['domino-l-corner-safe', 'clue-unit', 'domino-partner-mine'], ['必为空', '必为雷']);
const rc = proveDirect(REAL_C, ['domino-channel-mine'], ['必为雷', '通道', '搭档']);

// B 链第一步结论与第二、三步的具体格子。
assert.deepEqual(rb.proof.root.steps[0].conclusions, [{ cell: 54, val: SAFE }]);
assert.equal(rb.proof.root.steps[0].rule.type, 'domino-l-corner-safe');
assert.deepEqual(rb.proof.root.steps[1].conclusions, [{ cell: 62, val: MINE }]);
assert.deepEqual(rb.proof.root.steps[2].conclusions, [{ cell: 61, val: MINE }]);
assert.deepEqual(ra.proof.root.steps[0].conclusions, [{ cell: 37, val: MINE }]);
assert.deepEqual(rc.proof.root.steps[0].conclusions, [{ cell: 20, val: MINE }]);

// ================= 最小泛化 / 变长线索 / 旋转（均由同一生产入口自行找到） =================
proveDirect({ N: N6, rows: A6, evidence: [clue(19, 2), clue(26, 1)], target: A_TARGET },
  ['domino-elbow-anchor'], ['L 形', '拐角']);
proveDirect({ N: N6, rows: A6_GEN, evidence: [clue(19, 2), clue(26, 1)], target: A_TARGET },
  ['domino-elbow-anchor']); // 低线索多出 Q/S 未知候选，不影响封堵
{
  const rows = rot90(A6);
  const ev = [clue(mapCell(19, N6), 2), clue(mapCell(26, N6), 1)];
  proveDirect({ N: N6, rows, evidence: ev, target: { cell: mapCell(14, N6), value: MINE } },
    ['domino-elbow-anchor']);
}
proveDirect({ N: N6, rows: B6, evidence: [clue(8, 1), clue(21, 1)], target: B_TARGET },
  ['domino-l-corner-safe', 'clue-unit', 'domino-partner-mine'], ['2×2']);
{
  const rows = rot90(B6);
  const ev = [clue(mapCell(8, N6), 1), clue(mapCell(21, N6), 1)];
  proveDirect({ N: N6, rows, evidence: ev, target: { cell: mapCell(19, N6), value: MINE } },
    ['domino-l-corner-safe', 'clue-unit', 'domino-partner-mine']);
}
proveDirect({ N: N6, rows: C6, evidence: [clue(9, 3), clue(22, 1)], target: C_TARGET },
  ['domino-channel-mine'], ['通道']);
proveDirect({ N: N6, rows: C6_TAIL, evidence: [clue(9, 3), clue(22, 1)], target: C_TARGET },
  ['domino-channel-mine']); // 低线索多一个尾未知格
// O 含第三个通道格 Q=4（R 非空）：needH=3 => 下界 2 > |R|=1，仍逼 T；检验可变 O/R 容量。
const C6_R = ['..F...', '...4?.', '....??', '....1?', '....??', '......'];
{
  const res = proveDirect({ N: N6, rows: C6_R, evidence: [clue(9, 4), clue(22, 1)], target: C_TARGET },
    ['domino-channel-mine'], ['至多 1 颗']);
  assert.deepEqual(res.proof.root.steps[0].rule.R, [4]);
  assert.equal(res.proof.root.steps[0].rule.lower, 2);
}
{
  const rows = rot90(C6);
  const ev = [clue(mapCell(9, N6), 3), clue(mapCell(22, N6), 1)];
  proveDirect({ N: N6, rows, evidence: ev, target: { cell: mapCell(14, N6), value: MINE } },
    ['domino-channel-mine']);
}

// ================= 端到端负例：关键线索删除/容量放松后目标不再被强制 =================
function proveFails(name, board) {
  const res = P.proveHint(
    { N: board.N, rows: board.rows, evidence: [...board.evidence, { kind: 'domino' }], target: board.target, domino: true },
    { alternatives: false, preferences: prefs });
  assert.ok(!res.ok || !(res.proof?.root?.direct) ||
    (res.proof.selection?.unmet || []).length > 0, name + ' 不应在四偏好下给出直接满足的证明');
}
proveFails('A 删低线索', { N: N6, rows: A6, evidence: [clue(19, 2)], target: A_TARGET });
proveFails('A 低线索=2', {
  N: N6, rows: A6.map((r, i) => i === 4 ? r.replace('1', '2') : r),
  evidence: [clue(19, 2), clue(26, 2)], target: A_TARGET,
});
proveFails('B 删容量线索', { N: N6, rows: B6, evidence: [clue(21, 1)], target: B_TARGET });
proveFails('C 删低线索', { N: N6, rows: C6, evidence: [clue(9, 3)], target: C_TARGET });
proveFails('C 低线索=2', {
  N: N6, rows: ['..F.?.', '...3?.', '....??', '....2?', '....??', '......'],
  evidence: [clue(9, 3), clue(22, 2)], target: C_TARGET,
});

// ================= 证书篡改必须被公共校验器拒绝 =================
{
  const tamper = JSON.parse(JSON.stringify(ra.proof));
  tamper.root.steps[0].rule.need = 1;
  assert.ok(!P.verifyProof(tamper).ok, 'A 篡改 need 必须拒绝');
}
{
  const tamper = JSON.parse(JSON.stringify(rb.proof));
  tamper.root.steps[0].rule.need2 = 0;
  assert.ok(!P.verifyProof(tamper).ok, 'B 篡改 need2 必须拒绝');
  const tamper2 = JSON.parse(JSON.stringify(rb.proof));
  tamper2.root.steps[2].conclusions[0].val = SAFE;
  assert.ok(!P.verifyProof(tamper2).ok, 'B 伪造目标结论必须拒绝');
}
{
  const tamper = JSON.parse(JSON.stringify(rc.proof));
  tamper.root.steps[0].rule.lower = 2;
  assert.ok(!P.verifyProof(tamper).ok, 'C 篡改 lower 必须拒绝');
}

console.log('test_domino_elbow_channel: all assertions passed');
