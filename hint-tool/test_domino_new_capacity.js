'use strict';
// 四个新增 [D] 通用直接容量算子的覆盖：
//   domino-block-cap-fill          D1 多不交 D 块容量缺口 + 块外余量（9986 R6 c3/c18）
//   domino-anchor-partner-fill    D2 锚雷搭档被唯一名额线索占用（12223 R17 c3 / 7924 局部同构）
//   domino-diff-l-spill-safe      D3 非包含作差饱和 L 块单臂外溢（7924 R3 c3）
//   domino-partner-cover-cap      D4 多线索分别覆盖每个搭档候选（7005 R18 c22）
// 每个算子覆盖：真实代表、最小泛化/旋转、关键前提移除与证书篡改拒绝。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const { MINE, SAFE, UNK } = Core;

const prefs = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const bare = (cell, value) => ({ cell, value });
const clueEv = (cell, value) => ({ kind: 'clue', cell, value });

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
  const api = Rules.createLocalRules(ctx);
  const step = api.next(st, false, true);
  return { N, st, ctx, api, step };
}
function candidates(rows, clues, target, total) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, clues, target, total);
  return { N, st, ctx, list: Rules.createLocalRules(ctx).capacityCandidates(st) };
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
function proveDirect(board, expectedRules, titleWords = []) {
  const evidence = [...board.clues.map(c => clueEv(c.cell, c.value)), { kind: 'domino' }];
  if (board.total != null) evidence.push({ kind: 'total', value: board.total });
  const res = P.proveHint(
    { N: board.N, rows: board.rows, evidence, target: board.target, domino: true },
    { alternatives: false, preferences: prefs });
  assert.ok(res.ok, board.name + ' 应找到直接证明：' + (res.error || ''));
  const checked = P.verifyProof(res.proof);
  assert.ok(checked.ok, board.name + ' 证书必须通过公共重放：' + (checked.errors || []).join('；'));
  assert.equal(res.proof.mode, 'direct');
  assert.equal(res.proof.root.direct, true);
  assert.deepEqual(res.proof.selection?.unmet || [], [], board.name + ' 四偏好应全满足');
  if (expectedRules) {
    const rules = (res.proof.root.steps || []).map(s => s.rule.type);
    assert.deepEqual(rules, expectedRules, board.name + ' 规则序列不符：' + JSON.stringify(rules));
  }
  const text = P.renderProofText(res.proof);
  const html = P.renderProofHtml(res.proof);
  for (const w of titleWords) {
    assert.ok(text.includes(w), board.name + ' 文本应含「' + w + '」：\n' + text);
    assert.ok(html.includes(w), board.name + ' HTML 应含「' + w + '」');
  }
  assert.ok(!/[\u0001\u0002]|undefined|NaN|未知推导规则|未知 \[D\]/.test(text + html),
    board.name + ' 渲染不得含控制符/未支持规则');
  return res;
}

// ================= D1) domino-block-cap-fill =================
// 真实代表 9986 R6：线索 11=5（F=20），C 的 U={2,3,4,10,12,18}，need=4。
// 块 [2,10,18] r0 cap2 + [4,12,20] r1 cap1，Σcap=3，R={3}；4>3+1-1=3 => c3 必雷。
const R9986 = [
  '........', '??.5....', '02.4F...', '13.3....',
  '........', '........', '........', '........',
];
{
  const clues = [bare(11, 5)];
  const { st, ctx, step } = firstStep(R9986, clues, { cell: 3, value: MINE });
  assert.equal(step.rule.type, 'domino-block-cap-fill');
  assert.deepEqual(step.rule.blocks, [[2, 10, 18], [4, 12, 20]]);
  assert.deepEqual(step.rule.K, [[2, 10, 18], [4, 12]]);
  assert.deepEqual(step.rule.r, [0, 1]);
  assert.deepEqual(step.rule.cap, [2, 1]);
  assert.equal(step.rule.sumCap, 3);
  assert.deepEqual(step.rule.R, [3]);
  assert.equal(step.rule.need, 4);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 关 D 拒绝。
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 篡改 cap 字段 / 结论值。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, cap: [1, 1] }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 3, val: SAFE }]));
  // 关键前提移除：F=20 变安全后第二块 r=0、cap=2，不等式不再紧且字段失配。
  const stMine = st.slice(); stMine[20] = SAFE;
  assert.ok(verifyDerive(ctx, stMine, step.rule, step.conclusions));
  // 精确不等式边界：线索值降到 4 => need=3，3 > 3+1-1=3 不成立，必须拒绝。
  const looseClue = bare(11, 4);
  const ctxLoose = ctxFor(8, [looseClue], { cell: 3, value: MINE });
  const looseRule = { ...step.rule, clue: { ...looseClue }, need: 3 };
  assert.ok(verifyDerive(ctxLoose, st, looseRule, step.conclusions), 'need=3 时严格不等式不成立');
}
// c18 由另一组不交块 [2,3,10]+[4,12,20] 命中，同一规则覆盖两个目标。
{
  const { st, ctx, step } = firstStep(R9986, [bare(11, 5)], { cell: 18, value: MINE });
  assert.equal(step.rule.type, 'domino-block-cap-fill');
  assert.deepEqual(step.rule.blocks, [[2, 3, 10], [4, 12, 20]]);
  assert.deepEqual(step.rule.R, [18]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
proveDirect({ name: '9986-r6-c3', N: 8, rows: R9986, clues: [bare(11, 5)], target: { cell: 3, value: MINE } },
  ['domino-block-cap-fill'], ['必为雷']);
proveDirect({ name: '9986-r6-c18', N: 8, rows: R9986, clues: [bare(11, 5)], target: { cell: 18, value: MINE } },
  ['domino-block-cap-fill'], ['必为雷']);

// D1 最小两块板（5x5）：F 在 (2,4)，其下方 (3,4) 是线索视野外的第二未知出口，
// 避免 partner-mine 闭包抢先；C=(1,3)=5，目标 T=(0,3)=3。
const D1_MINI = ['??...', '??.5.', '??.?F', '??.? .'.replace(' ', ''), '?????']; // = '??.?.'
const D1_CLUE = 8; // N=5 时 (1,3) 的 5
{
  const { st, ctx, step } = firstStep(D1_MINI, [bare(D1_CLUE, 5)], { cell: 3, value: MINE });
  assert.equal(step.rule.type, 'domino-block-cap-fill');
  assert.equal(step.rule.need, 4);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 关键负例：线索值 4（need=3）容量恰好相等，不触发。
  const { list } = candidates(D1_MINI, [bare(D1_CLUE, 4)], { cell: 3, value: MINE });
  assert.equal(list.some(s => s.rule.type === 'domino-block-cap-fill' && s.rule.target === 3), false);
}
proveDirect({ name: 'D1-mini', N: 5, rows: D1_MINI, clues: [bare(D1_CLUE, 5)], target: { cell: 3, value: MINE } },
  ['domino-block-cap-fill']);
{
  const rows = rot90(D1_MINI);
  const { st, ctx, step } = firstStep(rows, [bare(mapCell(D1_CLUE, 5), 5)],
    { cell: mapCell(3, 5), value: MINE });
  assert.equal(step.rule.type, 'domino-block-cap-fill');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  proveDirect({ name: 'D1-mini-rot', N: 5, rows, clues: [bare(mapCell(D1_CLUE, 5), 5)],
    target: { cell: mapCell(3, 5), value: MINE } }, ['domino-block-cap-fill']);
}

// ================= D2) domino-anchor-partner-fill =================
// 真实原型盘 12223 R17：C=12(1,4)=2，M=21(2,5)=F，P={13,20}⊆U，need=1，排空 {3,4,5,11}。
const R12223 = [
  '........', '....2.??', '...?.F?0', '..?F.21?',
  '....4?1?', '..?4FF1?', '.?FF44?1', '..???FF1',
];
{
  const clues = [bare(12, 2)];
  const { st, ctx, step } = firstStep(R12223, clues, { cell: 3, value: SAFE });
  assert.equal(step.rule.type, 'domino-anchor-partner-fill');
  assert.equal(step.rule.mine, 21);
  assert.deepEqual(step.rule.P, [13, 20]);
  assert.equal(step.rule.need, 1);
  assert.deepEqual(step.rule.cells, [3, 4, 5, 11]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, need: 2 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, P: [13] }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 3, val: SAFE }])); // 漏排空
  // 关键前提移除：M=21 的安全邻 22 变未知 => P 变大，字段失配。
  const stP = st.slice(); stP[22] = UNK;
  assert.ok(verifyDerive(ctx, stP, step.rule, step.conclusions));
}
proveDirect({ name: '12223-r17-c3', N: 8, rows: R12223, clues: [bare(12, 2)], target: { cell: 3, value: SAFE } },
  ['domino-anchor-partner-fill'], ['必为空', '搭档']);

// D2 最小板（5x5）：M=6 F，P={7,11}，C=12=2 need1，T=8。
const D2_MINI = ['???.?', '?F..?', '?.2??', '?????', '?????'];
{
  const { st, ctx, step } = firstStep(D2_MINI, [bare(12, 2)], { cell: 8, value: SAFE });
  assert.equal(step.rule.type, 'domino-anchor-partner-fill');
  assert.equal(step.rule.mine, 6);
  assert.deepEqual(step.rule.P, [7, 11]);
  assert.deepEqual(step.rule.cells, [8]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 负例：C=3 => need=2，唯一名额前提不成立。
  const { list } = candidates(D2_MINI, [bare(12, 3)], { cell: 8, value: SAFE });
  assert.equal(list.some(s => s.rule.type === 'domino-anchor-partner-fill'), false);
}
proveDirect({ name: 'D2-mini', N: 5, rows: D2_MINI, clues: [bare(12, 2)], target: { cell: 8, value: SAFE } },
  ['domino-anchor-partner-fill']);
{
  const rows = rot90(D2_MINI);
  const { st, ctx, step } = firstStep(rows, [bare(mapCell(12, 5), 2)],
    { cell: mapCell(8, 5), value: SAFE });
  assert.equal(step.rule.type, 'domino-anchor-partner-fill');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  proveDirect({ name: 'D2-mini-rot', N: 5, rows, clues: [bare(mapCell(12, 5), 2)],
    target: { cell: mapCell(8, 5), value: SAFE } }, ['domino-anchor-partner-fill']);
}
// D2 关键负例：M 多出一个在线索 U 外的未知正交邻（P⊆U 不成立）。
{
  const outside = ['?.???', '?.???', '??2.?', '??.F?', '???.?'];
  const { list } = candidates(outside, [bare(12, 2)], { cell: 6, value: SAFE });
  assert.equal(list.some(s => s.rule.type === 'domino-anchor-partner-fill' && s.rule.cells.includes(6)), false);
}

// ================= D3) domino-diff-l-spill-safe =================
// 真实代表 7924 R3 c3：H=9=4(need3)、L=16=2(need1)，A={1,2,10}=L 块，B={24}，
// delta=2=capA；臂 10 唯一出口 P=11，T=3 同时邻接中心 2 与 P。
const R7924 = [
  'F.......', '.4......', '2.4.....', '.F......',
  '........', '........', '........', '........',
];
{
  const clues = [bare(9, 4), bare(16, 2)];
  const { st, ctx, step } = firstStep(R7924, clues, { cell: 3, value: SAFE });
  assert.equal(step.rule.type, 'domino-diff-l-spill-safe');
  assert.deepEqual(step.rule.A, [1, 2, 10]);
  assert.deepEqual(step.rule.B, [24]);
  assert.equal(step.rule.delta, 2);
  assert.deepEqual([step.rule.block, step.rule.center, step.rule.arm, step.rule.p, step.rule.target],
    [[1, 2, 10], 2, 10, 11, 3]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, delta: 1 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, target: 4 }, [{ cell: 4, val: SAFE }]));
  // 关键前提移除：臂的安全邻 18 变未知，出现第二个出口。
  const stOut = st.slice(); stOut[18] = UNK;
  assert.ok(verifyDerive(ctx, stOut, step.rule, step.conclusions));
}
proveDirect({ name: '7924-r3-c3', N: 8, rows: R7924, clues: [bare(9, 4), bare(16, 2)], target: { cell: 3, value: SAFE } },
  ['domino-diff-l-spill-safe'], ['必为空', 'L']);

// D3 最小板（6x6）+ 旋转。
const D3_MINI = ['F...??', '.4..??', '2.????', '.F????', '??????', '??????'];
{
  const clues = [bare(7, 4), bare(12, 2)];
  const { st, ctx, step } = firstStep(D3_MINI, clues, { cell: 3, value: SAFE });
  assert.equal(step.rule.type, 'domino-diff-l-spill-safe');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 负例：低线索值 3 => needL=2，delta=1 ≠ capA=2，不饱和。
  const { list } = candidates(D3_MINI, [bare(7, 4), bare(12, 3)], { cell: 3, value: SAFE });
  assert.equal(list.some(s => s.rule.type === 'domino-diff-l-spill-safe'), false);
}
proveDirect({ name: 'D3-mini', N: 6, rows: D3_MINI, clues: [bare(7, 4), bare(12, 2)], target: { cell: 3, value: SAFE } },
  ['domino-diff-l-spill-safe']);
{
  const rows = rot90(D3_MINI);
  const clues = [bare(mapCell(7, 6), 4), bare(mapCell(12, 6), 2)];
  const { st, ctx, step } = firstStep(rows, clues, { cell: mapCell(3, 6), value: SAFE });
  assert.equal(step.rule.type, 'domino-diff-l-spill-safe');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  proveDirect({ name: 'D3-mini-rot', N: 6, rows, clues, target: { cell: mapCell(3, 6), value: SAFE } },
    ['domino-diff-l-spill-safe']);
}

// ================= D4) domino-partner-cover-cap =================
// 真实盘 7005 R18：T=22 的 P={14,23}，分别由 21=2(need1)、30=2(need1) 覆盖。
// 生产 next 因更专门的 l-corner 优先返回；这里直接从同一生产生成器取 D4 候选并校验。
const R7005 = [
  '1??....?', '?FF??...', '??5FF2..', '?FF?3?2?',
  'F4?1?F?0', 'F31??F2?', '?F2?.???', '?F2?....',
];
{
  const clues = [bare(21, 2), bare(30, 2)];
  const { st, ctx, list } = candidates(R7005, clues, { cell: 22, value: SAFE }, 20);
  const step = list.find(s => s.rule.type === 'domino-partner-cover-cap' && s.rule.target === 22);
  assert.ok(step, '7005 真实盘应由生产生成器产出 partner-cover-cap@22');
  assert.deepEqual(step.rule.P, [14, 23]);
  assert.deepEqual(step.rule.covers.map(c => [c.p, c.clue.cell, c.need]), [[14, 21, 1], [23, 30, 1]]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 篡改：覆盖线索 need 改 2（字段与重算不符）。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, covers: step.rule.covers.map((c, i) => i === 0 ? { ...c, need: 2 } : c) }, step.conclusions));
  // 关键前提移除：把覆盖线索 21 的值放宽到 3 => need=2，候选 14 不再被合格覆盖。
  const looseCtx = ctxFor(8, [bare(21, 3), bare(30, 2)], { cell: 22, value: SAFE }, 20);
  const looseList = Rules.createLocalRules(looseCtx).capacityCandidates(Core.parseRows(8, R7005));
  assert.equal(looseList.some(s => s.rule.type === 'domino-partner-cover-cap' && s.rule.target === 22), false);
}
// 7005 c22 与 c60 在四偏好下均有 direct/unmet=[] 的完整证书。
proveDirect({ name: '7005-r18-c22', N: 8, rows: R7005,
  clues: [bare(0, 1), bare(18, 5), bare(21, 2), bare(28, 3), bare(30, 2), bare(33, 4), bare(35, 1),
    bare(39, 0), bare(41, 3), bare(42, 1), bare(46, 2), bare(50, 2), bare(58, 2)],
  target: { cell: 22, value: SAFE }, total: 20 },
  ['domino-l-corner-safe'], ['必为空']);
{
  const res = proveDirect({ name: '7005-r18-c60', N: 8, rows: R7005,
    clues: [bare(0, 1), bare(18, 5), bare(21, 2), bare(28, 3), bare(30, 2), bare(33, 4), bare(35, 1),
      bare(39, 0), bare(41, 3), bare(42, 1), bare(46, 2), bare(50, 2), bare(58, 2)],
    target: { cell: 60, value: MINE }, total: 20 },
    null, ['必为雷']);
  assert.ok(res.proof.root.steps.length >= 1);
}

// D4 最小自洽板（7x7）：T=24，P={17,23}，分别由 C1=25、C2=31 覆盖，外部搭档出口保证有解。
const D4_MINI = ['???????', '???.???', '???.???', '?...1??', '???1???', '???????', '???????'];
{
  const clues = [bare(25, 1), bare(31, 1)];
  const { st, ctx, step } = firstStep(D4_MINI, clues, { cell: 24, value: SAFE });
  assert.equal(step.rule.type, 'domino-partner-cover-cap');
  assert.deepEqual(step.rule.P, [17, 23]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 篡改：覆盖项缺一个 p（候选未被一一覆盖），校验器必须拒绝。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, covers: step.rule.covers.slice(0, 1) }, step.conclusions));
  // 篡改 P 集合（新增一个不存在的候选）也必须拒绝。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, P: [17, 22, 23] }, step.conclusions));
}
proveDirect({ name: 'D4-mini', N: 7, rows: D4_MINI, clues: [bare(25, 1), bare(31, 1)], target: { cell: 24, value: SAFE } },
  ['domino-partner-cover-cap'], ['必为空']);
{
  const rows = rot90(D4_MINI);
  const clues = [bare(mapCell(25, 7), 1), bare(mapCell(31, 7), 1)];
  const { st, ctx, step } = firstStep(rows, clues, { cell: mapCell(24, 7), value: SAFE });
  assert.equal(step.rule.type, 'domino-partner-cover-cap');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  proveDirect({ name: 'D4-mini-rot', N: 7, rows, clues, target: { cell: mapCell(24, 7), value: SAFE } },
    ['domino-partner-cover-cap']);
}

// ================= 端到端证书篡改必须被公共校验器拒绝 =================
for (const [label, board, mutate] of [
  ['D1', { N: 5, rows: D1_MINI, clues: [bare(D1_CLUE, 5)], target: { cell: 3, value: MINE } },
    p => { p.root.steps[0].rule.sumCap = 9; }],
  ['D2', { N: 5, rows: D2_MINI, clues: [bare(12, 2)], target: { cell: 8, value: SAFE } },
    p => { p.root.steps[0].rule.need = 2; }],
  ['D3', { N: 6, rows: D3_MINI, clues: [bare(7, 4), bare(12, 2)], target: { cell: 3, value: SAFE } },
    p => { p.root.steps[0].rule.delta = 9; }],
  ['D4', { N: 7, rows: D4_MINI, clues: [bare(25, 1), bare(31, 1)], target: { cell: 24, value: SAFE } },
    p => { p.root.steps[0].rule.covers[0].need = 2; }],
]) {
  const res = P.proveHint(
    { N: board.N, rows: board.rows, evidence: [...board.clues.map(c => clueEv(c.cell, c.value)), { kind: 'domino' }],
      target: board.target, domino: true },
    { alternatives: false, preferences: prefs });
  assert.ok(res.ok, label + ' 基线应可证：' + res.error);
  const tampered = JSON.parse(JSON.stringify(res.proof));
  mutate(tampered);
  assert.ok(!P.verifyProof(tampered).ok, label + ' 篡改字段必须被拒绝');
  const tampered2 = JSON.parse(JSON.stringify(res.proof));
  tampered2.root.steps[0].conclusions[0].val = 1 - tampered2.root.steps[0].conclusions[0].val;
  assert.ok(!P.verifyProof(tampered2).ok, label + ' 伪造结论值必须被拒绝');
}

console.log('test_domino_new_capacity: all assertions passed');
