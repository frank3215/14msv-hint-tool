'use strict';
// 两个新增 [D] 通用直接算子：
//   domino-ladder-edge-safe  D5 封闭 3×2 梯短边恰一雷，配对占槽逼对边全空（11490 R28 c0/c1）
//   domino-total-region-fill D6 总雷配额=各配对封闭分量容量和时饱和定格（7005 R18 尾组、9332 R27 c62/63）
// 每个算子覆盖：真实代表、最小泛化、旋转、关键前提移除/篡改拒绝、端到端四偏好 direct。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const { MINE, SAFE } = Core;

const prefs = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const bare = (cell, value) => ({ cell, value });
const clueEv = (cell, value) => ({ kind: 'clue', cell, value });

function ctxFor(N, clues, target, total) {
  return { N, n: N * N, domino: true, clues, conn: false, adj: Core.buildAdj(N), target, total };
}
function verifyDerive(ctx, st, rule, conclusions) {
  return Rules.verifyDerive(ctx, { kind: 'derive', rule, conclusions }, st, new Map());
}
function candidates(rows, clues, target, total) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, clues, target, total);
  return { N, st, ctx, list: Rules.createLocalRules(ctx).capacityCandidates(st) };
}
function firstStep(rows, clues, target, total) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, clues, target, total);
  const step = Rules.createLocalRules(ctx).next(st, false, true);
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

// ================= D5) domino-ladder-edge-safe =================
// 真实代表 11490 R28：唯一证据线索 (3,1)=2，扣 1 旗后 U={16,17} need1；
// 6 个未知点 {0,1,8,9,16,17} 构成封闭 3×2 梯，对边 {0,1} 全空。
const R11490 = [
  '..3F4F3?',
  '..?F?F?F',
  '..??43?F',
  '?2FF3FF?',
  '???4F42?',
  'FF??F?00',
  '3??2?22?',
  '1FF?0?FF',
];
{
  const clues = [bare(25, 2)];
  const { st, ctx, step } = firstStep(R11490, clues, { cell: 0, value: SAFE });
  assert.equal(step.rule.type, 'domino-ladder-edge-safe');
  assert.deepEqual(step.rule.pair, [16, 17]);
  assert.deepEqual(step.rule.middle, [8, 9]);
  assert.deepEqual(step.rule.edge, [0, 1]);
  assert.equal(step.rule.need, 1);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  // 篡改对边结论。
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 0, val: MINE }, { cell: 1, val: SAFE }]));
  // 篡改几何字段必须拒绝。
  assert.ok(verifyDerive(ctx, st, { ...step.rule, edge: [0, 2] }, step.conclusions));
}
proveDirect({ name: '11490-r28-c0', N: 8, rows: R11490, clues: [bare(25, 2)], target: { cell: 0, value: SAFE } },
  ['domino-ladder-edge-safe'], ['必为空']);
proveDirect({ name: '11490-r28-c1', N: 8, rows: R11490, clues: [bare(25, 2)], target: { cell: 1, value: SAFE } },
  ['domino-ladder-edge-safe'], ['必为空']);

// D5 最小板（5x5，同朝向）：P=(2,0)(2,1)，梯向上到 (0,0)(0,1)。
const D5_MINI = ['..???', '..???', '..???', '?2FF?', '?????'];
{
  const { st, ctx, step } = firstStep(D5_MINI, [bare(16, 2)], { cell: 0, value: SAFE });
  assert.equal(step.rule.type, 'domino-ladder-edge-safe');
  assert.deepEqual(step.rule.edge, [0, 1]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
proveDirect({ name: 'D5-mini', N: 5, rows: D5_MINI, clues: [bare(16, 2)], target: { cell: 0, value: SAFE } },
  ['domino-ladder-edge-safe']);
{
  const rows = rot90(D5_MINI);
  const clue = mapCell(16, 5);
  const t = mapCell(0, 5);
  const { st, ctx, step } = firstStep(rows, [bare(clue, 2)], { cell: t, value: SAFE });
  assert.equal(step.rule.type, 'domino-ladder-edge-safe');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  proveDirect({ name: 'D5-mini-rot', N: 5, rows, clues: [bare(clue, 2)], target: { cell: t, value: SAFE } },
    ['domino-ladder-edge-safe']);
}
// D5 关键负例：拆除封闭（中排格 (1,2) 由安全变未知），梯外出现可配对出口，算子不得产出。
{
  const open = D5_MINI.map(r => r.split(''));
  open[1][2] = '.';
  const rows = open.map(a => a.join(''));
  const { list } = candidates(rows, [bare(16, 2)], { cell: 0, value: SAFE });
  assert.equal(list.some(s => s.rule.type === 'domino-ladder-edge-safe'), false);
}
// D5 负例：线索值 1 => need=0，短边不要求恰一雷。
{
  const { list } = candidates(D5_MINI, [bare(16, 1)], { cell: 0, value: SAFE });
  assert.equal(list.some(s => s.rule.type === 'domino-ladder-edge-safe'), false);
}
// D5 负例：线索未知邻扩大（(3,0) 变未知被线索看到），U 不再恰为短边。
{
  const enlarged = D5_MINI.map(r => r.split(''));
  enlarged[3][0] = '.';
  const rows = enlarged.map(a => a.join(''));
  const { list } = candidates(rows, [bare(16, 2)], { cell: 0, value: SAFE });
  assert.equal(list.some(s => s.rule.type === 'domino-ladder-edge-safe'), false);
}
// 关键前提移除后，已生成的证书步骤在新定格上必须被公共校验器拒绝。
{
  const base = firstStep(D5_MINI, [bare(16, 2)], { cell: 0, value: SAFE });
  const stOpen = base.st.slice();
  stOpen[7] = Core.UNK; // (1,2) 原安全 -> 未知，破坏封闭
  assert.ok(verifyDerive(base.ctx, stOpen, base.step.rule, base.step.conclusions));
}

// ================= D6) domino-total-region-fill =================
// 真实代表 7005 R18：无证据线索，仅 [R]=20+[D]。12 旗全已配对；未知分两块：
// 上方 9 格容量 4（多排法），底部 5 格链容量 4 且满容量排法唯一 ->
// 52/60/62/63 雷、61 空，正好覆盖该轮全部 5 个目标。
const R7005_TOTAL = [
  '1??....?',
  '?FF??...',
  '??5FF2..',
  '?FF?3?2?',
  'F4?1?F?0',
  'F31??F2?',
  '?F2?.???',
  '?F2?....',
];
{
  const { st, ctx, list } = candidates(R7005_TOTAL, [], { cell: 61, value: SAFE }, 20);
  const step = list.find(s => s.rule.type === 'domino-total-region-fill');
  assert.ok(step, '7005 R18 应由总区域算子产出');
  assert.equal(step.rule.need, 8);
  assert.equal(step.rule.capSum, 8);
  assert.deepEqual(step.conclusions.map(c => [c.cell, c.val]).sort(),
    [[52, MINE], [60, MINE], [61, SAFE], [62, MINE], [63, MINE]]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, capSum: 7 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 61, val: MINE }].concat(
    step.conclusions.filter(c => c.cell !== 61))));
}
for (const [cell, val] of [[52, MINE], [60, MINE], [61, SAFE], [62, MINE], [63, MINE]]) {
  proveDirect({ name: `7005-r18-c${cell}`, N: 8, rows: R7005_TOTAL, clues: [], total: 20,
    target: { cell, value: val } }, ['domino-total-region-fill'], ['容量']);
}

// 真实代表 9332 R27：两个孤旗 31/37 把三块连成大分量（容量 6），孤立封闭对 {62,63} 容量 2，
// need=8=6+2，封闭对唯一满排 -> 62/63 必雷。
const R9332_TOTAL = [
  '?1110?..',
  '??F32?..',
  'F4F4FF?.',
  'F??F??.F',
  '?33F4F.2',
  'FF??..2?',
  '?2?..2??',
  '???..1..',
];
for (const cell of [62, 63]) {
  proveDirect({ name: `9332-r27-c${cell}`, N: 8, rows: R9332_TOTAL, clues: [], total: 20,
    target: { cell, value: MINE } }, ['domino-total-region-fill'], ['容量']);
}
{
  const { st, ctx, list } = candidates(R9332_TOTAL, [], { cell: 62, value: MINE }, 20);
  const step = list.find(s => s.rule.type === 'domino-total-region-fill');
  assert.ok(step);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  // 总雷数改为 19 => need7 ≠ capSum8，算子不得产出。
  const loose = candidates(R9332_TOTAL, [], { cell: 62, value: MINE }, 19);
  assert.equal(loose.list.some(s => s.rule.type === 'domino-total-region-fill'), false);
}

// D6 最小泛化（6x6）：底行五格链（容量4、唯一满排）+ 左上角封闭对（容量2），总雷 6。
const D6_MINI = ['..????', '??????', '??????', '??????', '??????', '.....?'];
{
  const { st, ctx, step } = firstStep(D6_MINI, [], { cell: 32, value: SAFE }, 6);
  assert.equal(step.rule.type, 'domino-total-region-fill');
  assert.deepEqual(step.conclusions.map(c => [c.cell, c.val]).sort(),
    [[0, MINE], [1, MINE], [30, MINE], [31, MINE], [32, SAFE], [33, MINE], [34, MINE]]);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
proveDirect({ name: 'D6-mini-pair', N: 6, rows: D6_MINI, clues: [], total: 6,
  target: { cell: 0, value: MINE } }, ['domino-total-region-fill']);
proveDirect({ name: 'D6-mini-chain-safe', N: 6, rows: D6_MINI, clues: [], total: 6,
  target: { cell: 32, value: SAFE } }, ['domino-total-region-fill']);
{
  const rows = rot90(D6_MINI);
  const t = mapCell(32, 6);
  const { st, ctx, step } = firstStep(rows, [], { cell: t, value: SAFE }, 6);
  assert.equal(step.rule.type, 'domino-total-region-fill');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  proveDirect({ name: 'D6-mini-rot', N: 6, rows, clues: [], total: 6,
    target: { cell: t, value: SAFE } }, ['domino-total-region-fill']);
}
// D6 负例：总需求不等于容量和（total=5），不触发。
{
  const { list } = candidates(D6_MINI, [], { cell: 30, value: MINE }, 5);
  assert.equal(list.some(s => s.rule.type === 'domino-total-region-fill'), false);
}
// D6 关键前提移除：封闭对右侧安全格 (0,2) 变未知，配对分量合并、容量重算，旧证书必须被拒。
{
  const base = firstStep(D6_MINI, [], { cell: 0, value: MINE }, 6);
  const stOpen = base.st.slice();
  stOpen[2] = Core.UNK; // (0,2) 原安全 -> 未知，破坏 {0,1} 封闭
  assert.ok(verifyDerive(base.ctx, stOpen, base.step.rule, base.step.conclusions));
}

// ================= D7) domino-clue-cap-mine =================
// 真实代表 7924 R1：唯一线索 9=4，U 六格 need4；去掉 c0 后配对容量上界 3 < 4，c0 必雷。
const R7924_R1 = [
  '........', '.4......', '2.4.....', '........',
  '........', '........', '........', '........',
];
{
  const { st, ctx, step } = firstStep(R7924_R1, [bare(9, 4)], { cell: 0, value: MINE });
  assert.equal(step.rule.type, 'domino-clue-cap-mine');
  assert.equal(step.rule.target, 0);
  assert.equal(step.rule.need, 4);
  assert.equal(step.rule.cap, 3);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
  assert.ok(verifyDerive({ ...ctx, domino: false }, st, step.rule, step.conclusions));
  assert.ok(verifyDerive(ctx, st, { ...step.rule, cap: 9 }, step.conclusions));
  assert.ok(verifyDerive(ctx, st, step.rule, [{ cell: 0, val: SAFE }]));
}
proveDirect({ name: '7924-r1-c0', N: 8, rows: R7924_R1, clues: [bare(9, 4)], target: { cell: 0, value: MINE } },
  ['domino-clue-cap-mine'], ['必为雷']);
// 真实代表 8481 R5：线索 13=4 扣 1 旗 need3，c4 必雷。
const R8481_R5 = [
  '......??', '.....4FF', '......?2', '......10',
  '......10', '......??', '........', '........',
];
proveDirect({ name: '8481-r5-c4', N: 8, rows: R8481_R5, clues: [bare(13, 4)], target: { cell: 4, value: MINE } },
  ['domino-clue-cap-mine']);

// D7 最小板（5x5）+ 旋转：直接从 D7 候选入口验证泛化几何与公共校验（更简单的
// no-partner-safe 可能在生产队列里先触发，故这里定位 D7 候选本身）。
const D7_MINI = ['...??', '.4.??', '?.4??', '?????', '?????'];
function d7Candidate(rows, clueCell, targetCell, clueValue = 4) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, [bare(clueCell, clueValue)], { cell: targetCell, value: MINE });
  const step = Rules.createLocalRules(ctx).clueCapCandidates(st)
    .find(s => s.rule.type === 'domino-clue-cap-mine' && s.rule.target === targetCell);
  return { N, st, ctx, step };
}
{
  const { st, ctx, step } = d7Candidate(D7_MINI, 6, 0);
  assert.ok(step, '最小板应产出 D7 候选');
  assert.equal(step.rule.cap, 2);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
{
  const rows = rot90(D7_MINI);
  const clue = mapCell(6, 5), t = mapCell(0, 5);
  const { st, ctx, step } = d7Candidate(rows, clue, t);
  assert.ok(step, '旋转板应产出 D7 候选');
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
// D7 负例：线索值降到 2 => need2 ≤ cap2，不触发。
{
  const N = 5;
  const st = Core.parseRows(N, D7_MINI);
  const ctx = ctxFor(N, [bare(6, 2)], { cell: 0, value: MINE });
  const list = Rules.createLocalRules(ctx).clueCapCandidates(st);
  assert.equal(list.some(s => s.rule.type === 'domino-clue-cap-mine'), false);
}
// D7 关键前提移除：给叶子 11 增加 U 外未知出口 (3,1)=16，容量上界变化，旧证书被拒。
{
  const base = d7Candidate(D7_MINI, 6, 0);
  assert.ok(base.step);
  const stOpen = base.st.slice();
  stOpen[16] = Core.UNK; // (3,1) 原安全 -> 未知
  assert.ok(verifyDerive(base.ctx, stOpen, base.step.rule, base.step.conclusions));
}

// D7 9261 state3：容量见证把上界拆成“绑定目标的叶格 30 + L 三格块 25/26/32”，
// 卡面必须对着具体字母讲正向名额账，不再出现“先不算目标”的假设口吻。
const R9261 = [
  '?23F..', '.F..4.', '?2?...', '?23...', '......', '.3....',
];
const C9261 = [bare(1, 2), bare(2, 3), bare(10, 4), bare(13, 2), bare(19, 2), bare(20, 3), bare(31, 3)];
{
  const N = 6;
  const st = Core.parseRows(N, R9261);
  const ctx = ctxFor(N, C9261, { cell: 24, value: MINE }, 10);
  const step = Rules.createLocalRules(ctx).clueCapCandidates(st)
    .find(s => s.rule.type === 'domino-clue-cap-mine' && s.rule.target === 24);
  assert.ok(step, '9261 应产出 D7 候选');
  assert.equal(step.rule.need, 3);
  assert.equal(step.rule.cap, 2);
  assert.deepEqual(step.rule.witness.leaves, [30]);
  assert.equal(step.rule.witness.explainable, true);
  assert.deepEqual(step.rule.witness.blocks[0].cells, [25, 26, 32]);
  assert.equal(step.rule.witness.blocks[0].center, 26);
  assert.equal(verifyDerive(ctx, st, step.rule, step.conclusions), null);
}
{
  const res = proveDirect(
    { name: '9261-state3-c24', N: 6, rows: R9261, clues: C9261, target: { cell: 24, value: MINE }, total: 10 },
    ['domino-clue-cap-mine'],
    ['搭档只能是', '三格相连', '至多 2 颗雷']);
  const text = P.renderProofText(res.proof);
  assert.ok(!text.includes('先不算'), '卡面不应再用“先不算目标”的假设口吻：\n' + text);
  assert.ok(!text.includes('两个可复用限制'), '卡面不应再抽象罗列限制：\n' + text);
}

// ================= 端到端篡改必须被公共校验器拒绝 =================
for (const [label, board, mutate] of [
  ['D5', { N: 5, rows: D5_MINI, clues: [bare(16, 2)], target: { cell: 0, value: SAFE } },
    p => { p.root.steps[0].rule.edge = [9, 10]; }],
  ['D6', { N: 6, rows: D6_MINI, clues: [], total: 6, target: { cell: 0, value: MINE } },
    p => { p.root.steps[0].rule.capSum = 99; }],
]) {
  const evidence = [...board.clues.map(c => clueEv(c.cell, c.value)), { kind: 'domino' }];
  if (board.total != null) evidence.push({ kind: 'total', value: board.total });
  const res = P.proveHint(
    { N: board.N, rows: board.rows, evidence, target: board.target, domino: true },
    { alternatives: false, preferences: prefs });
  assert.ok(res.ok, label + ' 基线应可证：' + res.error);
  const tampered = JSON.parse(JSON.stringify(res.proof));
  mutate(tampered);
  assert.ok(!P.verifyProof(tampered).ok, label + ' 篡改字段必须被拒绝');
}

console.log('test_domino_ladder_total: all assertions passed');
