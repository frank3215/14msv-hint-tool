'use strict';
// domino-quota-overflow（[D-E]）覆盖：
//  1) 原盘代表 [D]8x8-20-11984 r5 c62：四偏好全开 -> 单步直接证明、unmet=[]；
//  2) 最小推广（竖直出口对 + 已知旗调名额 + 容量线索独有格）：两线索合用，任一单独不能定；
//  3) 关键前提移除 / 字段篡改 / 结论篡改 / 关闭 [D] 均被公共校验器拒绝；
//  4) atomicOnly 统一队列（bool.domino-quota-overflow）同样直接证明。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const { MINE, SAFE, UNK } = Core;

const prefs = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const clueEv = (cell, value) => ({ kind: 'clue', cell, value });
const ctxFor = (N, rows, clues, target, extra = {}) =>
  ({ N, n: N * N, rows, clues, adj: Core.buildAdj(N), facts: Array.from(Core.parseRows(N, rows)), domino: true, target, ...extra });

function e2e(rows, clues, target, extraEvidence = []) {
  const evidence = [...clues.map(c => clueEv(c.cell, c.value)), { kind: 'domino' }, ...extraEvidence];
  return P.proveHint({ N: rows.length, rows, evidence, target, domino: true },
    { alternatives: false, preferences: prefs });
}
function assertDirect(res, label) {
  assert.ok(res.ok, label + ' 应找到直接证明：' + (res.error || ''));
  assert.equal(res.proof.mode, 'direct', label + ' mode');
  assert.equal(res.proof.root.direct, true, label + ' direct');
  assert.deepEqual(res.proof.selection?.unmet || [], [], label + ' 四偏好应全满足');
  const checked = P.verifyProof(res.proof);
  assert.ok(checked.ok, label + ' 公共重放失败：' + (checked.errors || []).join('；'));
  return res;
}

// ---------- 1) 原盘代表 11984 r5 c62 ----------
const R11984 = [
  '.F3F....', '3.5.4...', '..F.....', '.?......',
  '........', '...211..', '....12..', '....1...',
];
const C45 = { cell: 45, value: 1 }, C53 = { cell: 53, value: 2 };
const T62 = { cell: 62, value: MINE };

{
  const res = assertDirect(e2e(R11984, [C45, C53], T62), '11984 两线索');
  assert.deepEqual(res.proof.root.steps.map(s => s.rule.type), ['domino-quota-overflow']);
  const rule = res.proof.root.steps[0].rule;
  assert.equal(rule.exit, 62); assert.equal(rule.anchor, 61);
  assert.deepEqual(rule.S, [46, 54]); assert.deepEqual(rule.B, [61, 62]);
  assert.equal(rule.gap, 1);
  const text = P.renderProofText(res.proof);
  for (const w of ['必为雷', '共有', '搭档']) assert.ok(text.includes(w), '文案缺「' + w + '」：\n' + text);
  assert.ok(!/undefined|NaN|未知 \[D\]/.test(text));
}
{
  // 补齐全盘线索 + total=20 的最饱满输入同样命中且 unmet=[]。
  const allClues = R11984.flatMap((row, rr) => [...row].map((ch, cc) =>
    /[0-9]/.test(ch) ? { cell: rr * 8 + cc, value: Number(ch) } : null).filter(Boolean));
  const res = assertDirect(e2e(R11984, allClues, T62, [{ kind: 'total', value: 20 }]), '11984 full');
  assert.ok(res.proof.root.steps.some(s => s.rule.type === 'domino-quota-overflow'));
}

// ---------- 2) 最小推广：竖直出口对 + 旗雷调名额 ----------
const MINI = [
  '........', '........', '........', '..????..',
  '.?.?2.?.' , '.?......', '.??2?...', '?FF??...',
];
const C51 = { cell: 51, value: 2 }, C36 = { cell: 36, value: 2 };
const T45 = { cell: 45, value: MINE };

{
  const res = assertDirect(e2e(MINI, [C51, C36], T45), 'mini 两线索');
  assert.deepEqual(res.proof.root.steps.map(s => s.rule.type), ['domino-quota-overflow']);
  const rule = res.proof.root.steps[0].rule;
  assert.equal(rule.anchor, 37); assert.equal(rule.exit, 45);
  assert.deepEqual(rule.S, [43, 44]); assert.deepEqual(rule.B, [37, 45]);
  assert.equal(rule.capNeed, 1); // C51=2 且邻域有一颗旗雷
  assert.equal(rule.cap, 1); assert.equal(rule.gap, 1);
}
// 任何一条线索单独都不能定 45：只给缺口线索时，43/44 可自成一对，45 可空。
{
  const onlyGap = e2e(MINI, [C36], T45);
  const forcedDirect = onlyGap.ok && onlyGap.proof?.mode === 'direct' &&
    onlyGap.proof.root?.steps?.some(s => s.conclusions?.some(c => c.cell === 45 && c.val === MINE));
  assert.ok(!forcedDirect, '单条缺口线索不应直接推出 45 为雷');
  const onlyCap = e2e(MINI, [C51], T45);
  const capForces = onlyCap.ok && onlyCap.proof?.mode === 'direct' &&
    onlyCap.proof.root?.steps?.some(s => s.conclusions?.some(c => c.cell === 45 && c.val === MINE));
  assert.ok(!capForces, '单条容量线索看不到 45，不应推出');
}
// 显式反例模型：只满足缺口线索 36 + [D]，45 为空、43/44 成对、旗雷 57/58 成对。
{
  const board = new Int8Array(64).fill(0);
  for (const f of [57, 58, 43, 44]) board[f] = 1;
  assert.ok(require('./engine').checkDomino(board, 8), '反例模型必须满足多米诺');
  const sum = c => Core.buildAdj(8)[36].reduce((n, x) => n + board[x], 0);
  assert.equal(sum(36), 2, '缺口线索在反例模型中恰为 2');
  assert.equal(board[45], 0);
}

// ---------- 3) 校验器拒绝矩阵 ----------
function verifyRule(rows, clues, target, rule, conclusions) {
  const st = Core.parseRows(8, rows);
  const ctx = ctxFor(8, rows, clues, target);
  return Rules.verifyDerive(ctx, { kind: 'derive', rule, conclusions }, st, new Map());
}
function goodRule() {
  return {
    type: 'domino-quota-overflow',
    capClue: { cell: 51, value: 2 }, clue: { cell: 36, value: 2 },
    S: [43, 44], B: [37, 45], anchor: 37, exit: 45,
    capNeed: 1, cap: 1, need: 2, gap: 1,
  };
}
const goodConcl = [{ cell: 45, val: MINE }];
assert.equal(verifyRule(MINI, [C51, C36], T45, goodRule(), goodConcl), null, '基线必须通过');
// 关闭 [D]
{
  const st = Core.parseRows(8, MINI);
  const ctx = { ...ctxFor(8, MINI, [C51, C36], T45), domino: false };
  assert.ok(Rules.verifyDerive(ctx, { kind: 'derive', rule: goodRule(), conclusions: goodConcl }, st, new Map()));
}
// 缺少容量线索
assert.ok(verifyRule(MINI, [C36], T45, goodRule(), goodConcl), '缺容量线索必须拒绝');
// 缺少缺口线索
assert.ok(verifyRule(MINI, [C51], T45, goodRule(), goodConcl), '缺缺口线索必须拒绝');
// 篡改结论格 / 值
assert.ok(verifyRule(MINI, [C51, C36], T45, goodRule(), [{ cell: 44, val: MINE }]), '篡改结论格必须拒绝');
assert.ok(verifyRule(MINI, [C51, C36], T45, goodRule(), [{ cell: 45, val: SAFE }]), '篡改结论值必须拒绝');
// 篡改见证字段
assert.ok(verifyRule(MINI, [C51, C36], T45, { ...goodRule(), cap: 2 }, goodConcl), 'cap 篡改必须拒绝');
assert.ok(verifyRule(MINI, [C51, C36], T45, { ...goodRule(), gap: 2 }, goodConcl), 'gap 篡改必须拒绝');
assert.ok(verifyRule(MINI, [C51, C36], T45, { ...goodRule(), S: [43] }, goodConcl), 'S 篡改必须拒绝');
// 关键前提：给锚格再留一个未知正交邻（把 29 从 ? 改成 .），唯一搭档前提失效。
{
  const mutated = MINI.map(r => r);
  mutated[3] = '..???...'; // (3,5)=29 由 ? 改为 .，成为 x=37 的第二个未知正交邻
  assert.equal(mutated[3].length, 8);
  const st = Core.parseRows(8, mutated);
  const ctx = ctxFor(8, mutated, [C51, C36], T45);
  assert.ok(Rules.verifyDerive(ctx, { kind: 'derive', rule: goodRule(), conclusions: goodConcl }, st, new Map()),
    '锚格存在第二个未知出口时必须拒绝');
}
// 端到端证书篡改必须被公共校验器拒绝
{
  const res = assertDirect(e2e(MINI, [C51, C36], T45), 'tamper baseline');
  const tampered = JSON.parse(JSON.stringify(res.proof));
  tampered.root.steps[0].rule.gap = 9;
  assert.ok(!P.verifyProof(tampered).ok, '篡改 gap 的证书必须拒绝');
  const tampered2 = JSON.parse(JSON.stringify(res.proof));
  tampered2.root.steps[0].conclusions[0].val = SAFE;
  assert.ok(!P.verifyProof(tampered2).ok, '伪造结论值必须拒绝');
}

// ---------- 4) atomicOnly 统一队列 ----------
{
  const res = P.proveHint(
    { N: 8, rows: R11984, evidence: [clueEv(45, 1), clueEv(53, 2), { kind: 'domino' }], target: T62, domino: true },
    { atomicOnly: true, preferences: prefs });
  assert.ok(res.ok, '统一队列应找到证明：' + res.error);
  const ops = JSON.stringify(res.proof.root.steps);
  assert.ok(ops.includes('bool.domino-quota-overflow'), '统一队列应使用 v2 算子：' + ops);
  assert.ok(P.verifyProof(res.proof).ok);
}

console.log('test_domino_quota_overflow: all assertions passed');
