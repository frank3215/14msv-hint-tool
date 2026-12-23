'use strict';
// 三组推广/新增 [D] 直接算子的覆盖：
//   domino-run-spill-safe      A：饱和三格块（直三连/L）单臂出口封锁，来源 clue/difference/known-count
//   domino-chain-saturation    B：全未知格为简单链且 k=3m-1 的唯一 MM. 排布
//   domino-partner-quota-fill   C：不交搭档组扣账后 R 占满/排空
// 每个算子覆盖：真实代表四偏好端到端直证、最小泛化/转弯/旋转、校验矩阵与负例、证书篡改。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const { MINE, SAFE, UNK } = Core;

const prefs = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const clue = (cell, value) => ({ kind: 'clue', cell, value });
const bareClue = (cell, value) => ({ cell, value });

function ctxFor(N, clues, target, total) {
  return { N, n: N * N, domino: true, clues, conn: false, adj: Core.buildAdj(N), target, total };
}
function verifyDerive(ctx, st, rule, conclusions) {
  return Rules.verifyDerive(ctx, { kind: 'derive', rule, conclusions }, st, new Map());
}
function firstStep(rows, clues, target, total) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, clues, target, total);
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
function proveDirect(board, expectedRules, titleWords = []) {
  const input = {
    N: board.N, rows: board.rows,
    evidence: [...board.evidence, { kind: 'domino' }],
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
function proveFails(name, board) {
  const res = P.proveHint(
    { N: board.N, rows: board.rows, evidence: [...board.evidence, { kind: 'domino' }], target: board.target, domino: true },
    { alternatives: false, preferences: prefs });
  assert.ok(!res.ok || !(res.proof?.root?.direct) || (res.proof.selection?.unmet || []).length > 0,
    name + ' 不应在四偏好下给出直接满足的证明');
}

// ================= A) domino-run-spill-safe =================
// A1 真实代表 10566 R6 c17=0：单线索 33=2，直三连块 {24,25,26}，臂 24 出口 16，T=17。
const A10566 = {
  name: '10566-r6-c17', N: 8,
  rows: ['........', '........', '........', '........', '?22.....', '113.....', '?F?.....', '?F3.....'],
  evidence: [clue(33, 2)], target: { cell: 17, value: SAFE },
};
{
  const { st, ctx, step } = firstStep(A10566.rows, [bareClue(33, 2)], A10566.target);
  assert.equal(step.rule.type, 'domino-run-spill-safe');
  assert.equal(step.rule.shape, 'straight');
  assert.deepEqual([step.rule.block, step.rule.center, step.rule.arm, step.rule.p, step.rule.target],
    [[24, 25, 26], 25, 24, 16, 17]);
  assert.equal(step.rule.saturation.source, 'clue');
  assert.equal(step.rule.saturation.need, 2);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 关 D 拒绝。
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 篡改 shape / 来源字段 / 结论值。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, shape: 'L' }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, saturation: { ...step.rule.saturation, need: 1 } }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 17, val: MINE }]));
  // 关键安全前提移除：臂 24 的安全邻 32 变未知，出现第二个出口。
  const stExit = st.slice(); stExit[32] = UNK;
  assert.ok(verifyDerive(ctx, stExit, step.rule, step.conclusions));
}
const a1 = proveDirect(A10566, ['domino-run-spill-safe'], ['必为空', '直三连', '饱和', '恰有两颗雷', '已有搭档']);
assert.equal(a1.proof.root.steps[0].rule.saturation.source, 'clue');

// A2 真实代表 7458 R2 c33=0：双线索差值，块 {40,41,42}，H=49=3、L=57=1，delta=2。
const A7458 = {
  name: '7458-r2-c33', N: 8,
  rows: ['........', '........', '........', '........', '........', '........', '13......', '01......'],
  evidence: [clue(49, 3), clue(57, 1)], target: { cell: 33, value: SAFE },
};
{
  const { st, ctx, step } = firstStep(A7458.rows, [bareClue(49, 3), bareClue(57, 1)], A7458.target);
  assert.equal(step.rule.type, 'domino-run-spill-safe');
  assert.equal(step.rule.shape, 'straight');
  assert.deepEqual([step.rule.block, step.rule.center, step.rule.arm, step.rule.p, step.rule.target],
    [[40, 41, 42], 41, 40, 32, 33]);
  assert.equal(step.rule.saturation.source, 'difference');
  assert.deepEqual([step.rule.saturation.high.cell, step.rule.saturation.low.cell], [49, 57]);
  assert.equal(step.rule.saturation.delta, 2);
  assert.deepEqual(step.rule.saturation.D, [40, 41, 42]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 低线索放松到 2：delta=1，不再饱和。
  const loose = [bareClue(49, 3), bareClue(57, 2)];
  const looseRule = { ...step.rule, saturation: { ...step.rule.saturation, low: bareClue(57, 2), needL: 2, delta: 1, required: 1 } };
  assert.ok(verifyDerive({ ...ctx, clues: loose }, st, looseRule, step.conclusions));
  // 篡改差值组。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, saturation: { ...step.rule.saturation, D: [40, 41, 43] } }, step.conclusions));
}
proveDirect(A7458, ['domino-run-spill-safe'], ['必为空', '作差']);

// A3 最小直三连（单线索）N=6 + 旋转。
const A6 = ['??????', '?..???', '?...??', '??2???', '??????', '??????'];
const A6_CLUES = [bareClue(20, 2)];
const A6_TARGET = { cell: 8, value: SAFE };
{
  const { st, ctx, step } = firstStep(A6, A6_CLUES, A6_TARGET);
  assert.equal(step.rule.type, 'domino-run-spill-safe');
  assert.deepEqual([step.rule.block, step.rule.arm, step.rule.p, step.rule.target],
    [[13, 14, 15], 13, 7, 8]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
proveDirect({ name: 'A6-straight', N: 6, rows: A6, evidence: [clue(20, 2)], target: A6_TARGET },
  ['domino-run-spill-safe'], ['必为空']);
{
  const rows = rot90(A6);
  proveDirect({ name: 'A6-rot', N: 6, rows, evidence: [clue(mapCell(20, 6), 2)], target: { cell: mapCell(8, 6), value: SAFE } },
    ['domino-run-spill-safe']);
}

// A4 最小差值直三连（d7458 同构 6x6）+ 旋转。
const AD6 = ['......', '......', '......', '......', '13....', '01....'];
const AD6_CLUES = [bareClue(25, 3), bareClue(31, 1)];
const AD6_TARGET = { cell: 13, value: SAFE };
{
  const { st, ctx, step } = firstStep(AD6, AD6_CLUES, AD6_TARGET);
  assert.equal(step.rule.saturation.source, 'difference');
  assert.deepEqual(step.rule.saturation.D, [18, 19, 20]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
proveDirect({ name: 'AD6-diff', N: 6, rows: AD6, evidence: [clue(25, 3), clue(31, 1)], target: AD6_TARGET },
  ['domino-run-spill-safe']);
{
  const rows = rot90(AD6);
  proveDirect({ name: 'AD6-rot', N: 6, rows,
    evidence: [clue(mapCell(25, 6), 3), clue(mapCell(31, 6), 1)],
    target: { cell: mapCell(13, 6), value: SAFE } },
    ['domino-run-spill-safe']);
}

// A5 r=1 已知雷的 clue 来源（原型 r1-known-mine）：块 [12(F),13,14]，线索 19=2。
{
  const rows = ['......', '......', 'F.....', '?2?...', '???...', '......'];
  const st = Core.parseRows(6, rows);
  const ctx = ctxFor(6, [bareClue(19, 2)], { cell: 7, value: SAFE });
  // 同盘可能先由更直观的 reverse-shared-partner 收束；这里显式校验 run-spill 证书本身。
  const step = Rules.createLocalRules(ctx).capacityCandidates(st)
    .find(s => s.rule.type === 'domino-run-spill-safe');
  assert.ok(step, '应生成 run-spill 步');
  assert.equal(step.rule.saturation.source, 'clue');
  assert.equal(step.rule.r, 1);
  assert.equal(step.rule.saturation.need, 1);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}

// A6 known-count 来源校验器接受（块内两已知雷、无未知格），篡改必须拒绝。
{
  // 块 {13(安全),14(F),15(F)}，臂 13 的唯一出口 P=7，T=8。
  const rows = ['??????', '?.????', '??FF??', '??????', '??????', '??????'];
  // 注：13=(2,1) 需为安全（'?'），14/15 为 F；上面字符串 c1='?' c2='F' c3='F'
  const st = Core.parseRows(6, rows);
  assert.equal(st[14], MINE); assert.equal(st[15], MINE); assert.equal(st[13], SAFE);
  const ctx = ctxFor(6, [], { cell: 8, value: SAFE });
  const rule = {
    type: 'domino-run-spill-safe', shape: 'straight', block: [13, 14, 15], center: 14,
    arm: 13, p: 7, target: 8, r: 2,
    saturation: { source: 'known-count', knownMines: 2, required: 0, total: 2 },
    armNeighbors: [7, 12, 14, 19], safeOut: [12, 19],
  };
  // 7/8 需为未知才能满足 p/t 未知前提（其余环格保持安全）。
  const stUnk = st.slice(); stUnk[7] = UNK; stUnk[8] = UNK;
  assert.equal(verifyDerive(ctx, stUnk, rule, [{ cell: 8, val: SAFE }]), null);
  assert.ok(verifyDerive(ctx, stUnk, { ...rule, saturation: { ...rule.saturation, required: 1 } }, [{ cell: 8, val: SAFE }]));
  assert.ok(verifyDerive({ ...ctx, domino: false }, stUnk, rule, [{ cell: 8, val: SAFE }]));
}

// A 端到端负例：need 放松 / 臂有两个未知出口。
proveFails('A need=1', {
  N: 6, rows: A6, evidence: [clue(20, 1)], target: A6_TARGET });
proveFails('A 双臂出口', {
  N: 6,
  rows: ['??????', '?..???', '?...??', '??2???', '???...', '??????'],
  evidence: [clue(20, 2)], target: A6_TARGET });

// ================= B) domino-chain-saturation =================
const B10110_ROWS = ['?2F???..', '1?F?2??.', '2F4FF2?.', '?F?24F?.', '????4F?.', '2?2FF?..', 'FF23????', '??1?FF1?'];
{
  const target = { cell: 6, value: MINE };
  const { st, ctx, step } = firstStep(B10110_ROWS, [], target, 20);
  assert.equal(step.rule.type, 'domino-chain-saturation');
  assert.equal(step.rule.m, 3);
  assert.equal(step.rule.k, 8);
  assert.equal(step.rule.knownMines, 14);
  assert.deepEqual(step.rule.chain, [6, 7, 15, 23, 31, 39, 47, 46]);
  assert.deepEqual(step.rule.endpoints, [6, 46]);
  assert.deepEqual(step.rule.gaps, [15, 39]);
  assert.deepEqual(step.conclusions, [
    { cell: 6, val: MINE }, { cell: 46, val: MINE },
    { cell: 15, val: SAFE }, { cell: 39, val: SAFE },
  ]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 关 D / 缺总雷数拒绝。
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  assert.ok(verifyDerive({ ...ctx, total: null }, st, step.rule, step.conclusions));
  // 篡改 m/k/端点/结论。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, m: 2 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, endpoints: [6, 47] }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 6, val: SAFE }]));
  // 链外出现未知邻格（14 变未知）拒绝。
  const stOut = st.slice(); stOut[14] = UNK;
  assert.ok(verifyDerive(ctx, stOut, step.rule, step.conclusions));
  // 链外出现已知雷邻拒绝。
  const stMine = st.slice(); stMine[14] = MINE;
  assert.ok(verifyDerive(ctx, stMine, step.rule, step.conclusions));
}
// 真实代表 c6 单步直证；同轮全部 8 个链上目标都必须在四偏好下 direct/unmet=[]。
const b6 = proveDirect({ name: '10110-r31-c6', N: 8, rows: B10110_ROWS, evidence: [{ kind: 'total', value: 20 }], target: { cell: 6, value: MINE } },
  ['domino-chain-saturation'], ['链两端必雷', '间隔点必空']);
assert.equal(b6.proof.root.steps[0].rule.m, 3);
for (const [cell, value] of [[7, 1], [15, 0], [23, 1], [31, 1], [39, 0], [46, 1], [47, 1]]) {
  const res = P.proveHint(
    { N: 8, rows: B10110_ROWS, evidence: [{ kind: 'total', value: 20 }, { kind: 'domino' }], target: { cell, value } },
    { alternatives: false, preferences: prefs });
  assert.ok(res.ok, '链上目标 ' + cell + ' 应可证：' + res.error);
  assert.ok(P.verifyProof(res.proof).ok);
  assert.equal(res.proof.root.direct, true);
  assert.deepEqual(res.proof.selection?.unmet || [], []);
}

// B 最小转弯链 k=5 m=2（L 形）+ 旋转。
const B5T = ['...???', '??.???', '??.???', '??????', '??????', '??????'];
{
  const { st, ctx, step } = firstStep(B5T, [], { cell: 0, value: MINE }, 4);
  assert.equal(step.rule.type, 'domino-chain-saturation');
  assert.deepEqual(step.rule.chain, [0, 1, 2, 8, 14]);
  assert.deepEqual(step.rule.endpoints, [0, 14]);
  assert.deepEqual(step.rule.gaps, [2]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
proveDirect({ name: 'B5-turn', N: 6, rows: B5T, evidence: [{ kind: 'total', value: 4 }], target: { cell: 0, value: MINE } },
  ['domino-chain-saturation']);
{
  const rows = rot90(B5T);
  proveDirect({ name: 'B5-turn-rot', N: 6, rows, evidence: [{ kind: 'total', value: 4 }],
    target: { cell: mapCell(0, 6), value: MINE } }, ['domino-chain-saturation']);
}
// B 平凡 m=1 k=2：两格链全雷。
{
  const rows = ['..??', '????', '????', '????'];
  const res = proveDirect({ name: 'B2-m1', N: 4, rows, evidence: [{ kind: 'total', value: 2 }], target: { cell: 0, value: MINE } },
    ['domino-chain-saturation']);
  assert.deepEqual(res.proof.root.steps[0].rule.endpoints, [0, 1]);
}
// B 负例：k=9、m=3 不满足 k=3m-1，排布不唯一，端点不被强制。
const B9 = ['.........', '?????????', '?????????', '?????????', '?????????', '?????????', '?????????', '?????????', '?????????'];
proveFails('B k=9 not tight', { name: 'B9', N: 9, rows: B9, evidence: [{ kind: 'total', value: 6 }], target: { cell: 0, value: MINE } });
// B 负例：未知格诱导图分叉（中心三臂）。
{
  const rows = ['?.????', '...???', '?.????', '??????', '??????', '??????'];
  const st = Core.parseRows(6, rows);
  const ctx = ctxFor(6, [], { cell: 1, value: MINE }, 4);
  const step = Rules.createLocalRules(ctx).next(st, false, true);
  assert.notEqual(step?.rule?.type, 'domino-chain-saturation', '分叉未知图不能命中链饱和');
}

// ================= C) domino-partner-quota-fill =================
const C8481_ROWS = [
  '1??.F.??', '2F33?4FF', '3F?.F.?2', 'F?????10',
  'F??...10', '3..F4.??', '.F5?4F2?', '??FF?.??'];
{
  const target = { cell: 37, value: MINE };
  const { st, ctx, step } = firstStep(C8481_ROWS, [], target, 20);
  assert.equal(step.rule.type, 'domino-partner-quota-fill');
  assert.equal(step.rule.known, 13);
  assert.equal(step.rule.m, 5);
  assert.equal(step.rule.q, 2);
  assert.equal(step.rule.mode, 'all-mine');
  assert.deepEqual(step.rule.R, [36, 37]);
  assert.deepEqual(step.conclusions, [{ cell: 36, val: MINE }, { cell: 37, val: MINE }]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 关 D / 无总雷数拒绝。
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  assert.ok(verifyDerive({ ...ctx, total: null }, st, step.rule, step.conclusions));
  // 篡改 q/R/m。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, q: 1 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, R: [37] }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 37, val: SAFE }]));
  // 候选组前提变化：M=43 的安全邻 51 变未知，组清单与重算不符。
  const stChange = st.slice(); stChange[51] = UNK;
  assert.ok(verifyDerive(ctx, stChange, step.rule, step.conclusions));
}
const c37 = proveDirect({ name: '8481-r23-c37', N: 8, rows: C8481_ROWS, evidence: [{ kind: 'total', value: 20 }], target: { cell: 37, value: MINE } },
  ['domino-partner-quota-fill'], ['必为雷', '搭档']);
assert.deepEqual(c37.proof.root.steps[0].rule.R, [36, 37]);
// R 另一格 36 同样单步直证。
proveDirect({ name: '8481-r23-c36', N: 8, rows: C8481_ROWS, evidence: [{ kind: 'total', value: 20 }], target: { cell: 36, value: MINE } },
  ['domino-partner-quota-fill']);

// C 最小不交组 + R 对（全雷）N=6 + 旋转。
const C6 = ['?.??..', '?F.???', '??????', '????.?', '????F.', '??????'];
{
  const { st, ctx, step } = firstStep(C6, [], { cell: 4, value: MINE }, 6);
  assert.equal(step.rule.type, 'domino-partner-quota-fill');
  assert.equal(step.rule.m, 2);
  assert.equal(step.rule.q, 2);
  assert.deepEqual(step.rule.R, [4, 5]);
  assert.deepEqual(step.rule.groups.map(g => [g.mine, g.P]), [[7, [1, 8]], [28, [22, 29]]]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
proveDirect({ name: 'C6-mine', N: 6, rows: C6, evidence: [{ kind: 'total', value: 6 }], target: { cell: 4, value: MINE } },
  ['domino-partner-quota-fill'], ['必为雷']);
{
  const rows = rot90(C6);
  proveDirect({ name: 'C6-rot', N: 6, rows, evidence: [{ kind: 'total', value: 6 }],
    target: { cell: mapCell(4, 6), value: MINE } }, ['domino-partner-quota-fill']);
}
// C 对称形式：q=0 => R 全空。
{
  const res = proveDirect({ name: 'C6-safe', N: 6, rows: C6, evidence: [{ kind: 'total', value: 4 }], target: { cell: 4, value: SAFE } },
    ['domino-partner-quota-fill'], ['必为空']);
  assert.equal(res.proof.root.steps[0].rule.mode, 'all-safe');
  assert.deepEqual(res.proof.root.steps[0].conclusions, [{ cell: 4, val: SAFE }, { cell: 5, val: SAFE }]);
}
// C 负例：配额不紧（q=1, |R|=2）校验器拒绝；端到端不给直接满足证明。
{
  const { st, ctx, step } = firstStep(C6, [], { cell: 4, value: MINE }, 6);
  const looseCtx = { ...ctx, total: 5 };
  const looseRule = { ...step.rule, total: 5, q: 1 };
  assert.ok(verifyDerive(looseCtx, st, looseRule, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, q: 1 }, step.conclusions));
}
proveFails('C 配额不紧', { name: 'C-loose', N: 6, rows: C6, evidence: [{ kind: 'total', value: 5 }], target: { cell: 4, value: MINE } });
// C 负例：两组候选相交，扣账不可加。
{
  const rows = ['?.?.?', '?F.F?', '?????', '?????', '?????'];
  const st = Core.parseRows(5, rows);
  const ctx = ctxFor(5, [], { cell: 7, value: SAFE }, 4);
  const badRule = { type: 'domino-partner-quota-fill', total: 4, known: 2, m: 2, q: 0, mode: 'all-safe', groups: [], R: [] };
  assert.ok(verifyDerive(ctx, st, badRule, [{ cell: 7, val: SAFE }]), '相交候选组必须被拒绝');
}

// ================= 证书篡改必须被公共校验器拒绝 =================
for (const [label, proof, mutate] of [
  ['A', a1.proof, p => { p.root.steps[0].rule.saturation.need = 0; }],
  ['B', b6.proof, p => { p.root.steps[0].rule.m = 4; }],
  ['C', c37.proof, p => { p.root.steps[0].rule.q = 1; }],
]) {
  const tampered = JSON.parse(JSON.stringify(proof));
  mutate(tampered);
  assert.ok(!P.verifyProof(tampered).ok, label + ' 篡改字段必须被拒绝');
  const tampered2 = JSON.parse(JSON.stringify(proof));
  tampered2.root.steps[0].conclusions[0].val = 1 - tampered2.root.steps[0].conclusions[0].val;
  assert.ok(!P.verifyProof(tampered2).ok, label + ' 伪造结论值必须被拒绝');
}

console.log('test_domino_run_chain_quota: all assertions passed');
