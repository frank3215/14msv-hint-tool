'use strict';
// [D] 直接容量算子：
// domino-no-partner-safe / domino-pair-clue-cap / domino-unique-exit-mine /
// domino-partner-subset-safe / domino-residual-run-fill。
// 每个算子至少一个正例与一个关键前提移除/篡改拒绝；并覆盖
// [D]8x8-20-10110 R6 c0、R8 c10/c11、R9 c19/c20/c21 真实代表的端到端直证链。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const { MINE, SAFE, UNK } = Core;

const N = 4;
const n = N * N;
const adj = Core.buildAdj(N);
const prefs = { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true };
const ctx = (clues = []) => ({ N, n, domino: true, clues, conn: false, adj });
const blank = () => new Array(n).fill(UNK);
const verify = (c, st, rule, conclusions) =>
  Rules.verifyDerive(c, { kind: 'derive', rule, conclusions }, st, new Map());
const clue = (cell, value) => ({ cell, value });

// ---------- 1) domino-no-partner-safe ----------
{
  // T=5(r1c1) 的四个正交邻格 1/4/6/9 全安全。
  const st = blank();
  for (const c of [1, 4, 6, 9]) st[c] = SAFE;
  const rule = { type: 'domino-no-partner-safe', target: 5, neighbors: [1, 4, 6, 9] };
  assert.equal(verify(ctx(), st, rule, [{ cell: 5, val: SAFE }]), null);

  // 前提移除：邻格 6 仍未知 => T 可能有搭档，拒绝。
  const stMissing = st.slice(); stMissing[6] = UNK;
  assert.ok(verify(ctx(), stMissing, rule, [{ cell: 5, val: SAFE }]));
  // 篡改结论值（说成雷）拒绝。
  assert.ok(verify(ctx(), st, rule, [{ cell: 5, val: MINE }]));
  // 结论格步骤前不是未知格。
  const stFixed = st.slice(); stFixed[5] = SAFE;
  assert.ok(verify(ctx(), stFixed, rule, [{ cell: 5, val: SAFE }]));
  // 关闭 [D] 拒绝。
  assert.ok(verify({ ...ctx(), domino: false }, st, rule, [{ cell: 5, val: SAFE }]));

  // 端到端：无线索，T=5 四邻全安全 => 单步直证且卡面可渲染。
  const e2e = P.proveHint({
    N: 4, rows: ['.?..', '?.?.', '.?..', '....'], evidence: [{ kind: 'domino' }],
    target: { cell: 5, value: 0 }, domino: true,
  }, { preferences: prefs });
  assert.ok(e2e.ok, e2e.error);
  assert.equal(e2e.proof.root.steps[0].rule.type, 'domino-no-partner-safe');
  assert.ok(P.verifyProof(e2e.proof).ok);
  assert.deepEqual(e2e.proof.selection?.unmet || [], []);
  const t1 = P.renderProofText(e2e.proof), h1 = P.renderProofHtml(e2e.proof);
  for (const rendered of [t1, h1.replace(/<[^>]*>/g, '')]) {
    assert.ok(rendered.includes('A为空'));
    assert.ok(rendered.includes('都已知为空') && rendered.includes('雷搭档'));
  }
  assert.ok(!/[\u0001\u0002]|undefined|NaN|未知推导规则/.test(t1 + h1));
}

// ---------- 2) domino-pair-clue-cap ----------
{
  // 角格 T=0：正交邻格 1(唯一未知 P) 与 4(线索格，安全)。C=4 值 1，need=1。
  const st = blank(); st[4] = SAFE;
  const c = clue(4, 1);
  const rule = { type: 'domino-pair-clue-cap', target: 0, partner: 1, clue: c, neighbors: [1, 4], need: 1 };
  assert.equal(verify(ctx([c]), st, rule, [{ cell: 0, val: SAFE }]), null);

  // need=0 也必须接受（名额为 0，成对两雷更超额）。
  const c0 = clue(4, 0);
  const rule0 = { ...rule, clue: c0, need: 0 };
  assert.equal(verify(ctx([c0]), st, rule0, [{ cell: 0, val: SAFE }]), null);

  // 内部格正例：T=5，唯一未知正交邻 P=6，其余 1/4/9 安全；C=2 值 1 同时看到 5、6。
  const st2 = blank();
  st2[1] = SAFE; st2[2] = SAFE; st2[4] = SAFE; st2[9] = SAFE;
  const c2 = clue(2, 1);
  const rule2 = { type: 'domino-pair-clue-cap', target: 5, partner: 6, clue: c2, neighbors: [1, 4, 6, 9], need: 1 };
  assert.equal(verify(ctx([c2]), st2, rule2, [{ cell: 5, val: SAFE }]), null);

  // 前提移除：T 的另一正交邻 1 也未知 => 不止一个未知邻格，拒绝。
  const stBad = st2.slice(); stBad[1] = UNK;
  assert.ok(verify(ctx([c2]), stBad, rule2, [{ cell: 5, val: SAFE }]));
  // 关键容量前提不成立：need=2（成对两雷恰好等于需求，不能定 T 空）。
  const cHi = clue(2, 2);
  const ruleHi = { ...rule2, clue: cHi, need: 2 };
  assert.ok(verify(ctx([cHi]), st2, ruleHi, [{ cell: 5, val: SAFE }]));
  // 篡改自报 need 与重算不符。
  assert.ok(verify(ctx([c2]), st2, { ...rule2, need: 0 }, [{ cell: 5, val: SAFE }]));
  // 线索看不到 P，拒绝。
  const cOther = clue(1, 1);
  assert.ok(verify(ctx([cOther]), st, { ...rule, clue: cOther }, [{ cell: 0, val: SAFE }]));
}

// ---------- 3) domino-unique-exit-mine ----------
{
  // C=1 值2，U={2,5,6}，k=2；X=2 只有 P=6 一个未知正交邻，1/3 安全；2>1。
  const st = blank();
  st[0] = SAFE; st[1] = SAFE; st[3] = SAFE; st[4] = SAFE;
  const c = clue(1, 2);
  const rule = { type: 'domino-unique-exit-mine', target: 6, x: 2, partner: 6, clue: c, U: [2, 5, 6], need: 2 };
  assert.equal(verify(ctx([c]), st, rule, [{ cell: 6, val: MINE }]), null);

  // 前提移除：X 的另一正交邻 3 也未知 => X 有两个未知出口，拒绝。
  const stMissing = st.slice(); stMissing[3] = UNK;
  assert.ok(verify(ctx([c]), stMissing, rule, [{ cell: 6, val: MINE }]));
  // 容量不等式不成立：C=1 值1 => k=1，1 不大于 |U|-2=1（字段自报一致），拒绝。
  const c1 = clue(1, 1);
  const rule1 = { ...rule, clue: c1, need: 1 };
  assert.ok(verify(ctx([c1]), st, rule1, [{ cell: 6, val: MINE }]));
  // P 不在 U：把 P 换成非线索邻格 7 并让 X=2 邻接... 直接篡改 target/partner 为 5（在 U 但非 X 唯一出口）。
  assert.ok(verify(ctx([c]), st, { ...rule, target: 5, partner: 5 }, [{ cell: 5, val: MINE }]));
  // 篡改结论值。
  assert.ok(verify(ctx([c]), st, rule, [{ cell: 6, val: SAFE }]));
}

// ---------- 4) domino-partner-subset-safe ----------
{
  // M=5 已知雷；C=2 值2，看到 M 与 U={6}，m=1 need=1；M 未知正交邻 {6,9} => 排空 9。
  const st = blank();
  st[1] = SAFE; st[2] = SAFE; st[3] = SAFE; st[4] = SAFE; st[5] = MINE; st[7] = SAFE;
  const c = clue(2, 2);
  const rule = { type: 'domino-partner-subset-safe', mine: 5, clue: c, S: [6], need: 1, cells: [9] };
  assert.equal(verify(ctx([c]), st, rule, [{ cell: 9, val: SAFE }]), null);

  // 前提移除：need=0（C 值1，M 已满足），拒绝。
  const c0 = clue(2, 1);
  const rule0 = { ...rule, clue: c0, need: 0 };
  assert.ok(verify(ctx([c0]), st, rule0, [{ cell: 9, val: SAFE }]));
  // S 不全是 M 的未知正交邻：让 C 的另一未知邻 7 进入 S（7 不邻接 M=5）。
  const stSub = st.slice(); stSub[7] = UNK;
  const ruleSub = { ...rule, S: [6, 7], cells: [9] };
  assert.ok(verify(ctx([c]), stSub, ruleSub, [{ cell: 9, val: SAFE }]));
  // 篡改排空集合（漏格/多格）拒绝。
  assert.ok(verify(ctx([c]), st, { ...rule, cells: [] }, []));
  assert.ok(verify(ctx([c]), st, { ...rule, cells: [9, 4] }, [{ cell: 9, val: SAFE }, { cell: 4, val: SAFE }]));
  // M 不是已知雷。
  const stNoMine = st.slice(); stNoMine[5] = SAFE;
  assert.ok(verify(ctx([c]), stNoMine, rule, [{ cell: 9, val: SAFE }]));
}

// ---------- 5) domino-residual-run-fill ----------
{
  // C=5 值3，m=1(雷1)，U={0,4,6}，k=2；块 [0,1,4] r=1 cap=1，O={6}，2=1+1 => 6 雷。
  const st = blank();
  st[1] = MINE; st[5] = SAFE;
  for (const c of [2, 8, 9, 10]) st[c] = SAFE;
  const c = clue(5, 3);
  const rule = { type: 'domino-residual-run-fill', clue: c, block: [0, 1, 4], U: [0, 4, 6], K: [0, 4], cap: 1, O: [6], need: 2 };
  assert.equal(verify(ctx([c]), st, rule, [{ cell: 6, val: MINE }]), null);

  // 容量等式不成立：C 值2 => k=1 != 1+1，拒绝。
  const c2 = clue(5, 2);
  const rule2 = { ...rule, clue: c2, need: 1 };
  assert.ok(verify(ctx([c2]), st, rule2, [{ cell: 6, val: MINE }]));
  // 块不是 D 三格块（斜向 [0,2,5]），拒绝。
  const badBlock = { ...rule, block: [0, 2, 5] };
  assert.ok(verify(ctx([c]), st, badBlock, [{ cell: 6, val: MINE }]));
  // K 不全在 U：把块内未知格换成线索邻域外的组合——直接篡改 K 字段与结论。
  assert.ok(verify(ctx([c]), st, { ...rule, K: [0, 4, 6], O: [] }, []));
  // 篡改结论值。
  assert.ok(verify(ctx([c]), st, rule, [{ cell: 6, val: SAFE }]));
}

// ---------- 端到端真实代表：四偏好全开，必须直证、已校验、偏好全满足 ----------
const R6 = ["...??...", "1...2?..", "2.4.....", "?.?24...", "..?.....", "........", "........", "........"];
const R8 = ["?2.??...", "1...2?..", "2.4.....", "?F?24...", "..?.....", "........", "........", "........"];
const R9 = ["?2.??...", "1.F?2?..", "2.4.....", "?F?24...", "..?.....", "........", "........", "........"];

function proveRep(name, rows, evidence, target, expectedRules, titleWord) {
  const input = { N: 8, rows, evidence: [...evidence, { kind: 'domino' }], target, domino: true };
  const res = P.proveHint(input, { alternatives: false, preferences: prefs });
  assert.ok(res.ok, name + ' 应找到证明：' + res.error);
  const checked = P.verifyProof(res.proof);
  assert.ok(checked.ok, name + ' 证书必须通过重放：' + (checked.errors || []).join('；'));
  assert.equal(res.proof.mode, 'direct', name + ' 应为 direct 模式');
  assert.equal(res.proof.root.direct, true, name + ' root.direct 应为 true');
  assert.deepEqual(res.proof.selection?.unmet || [], [], name + ' 四偏好应全满足');
  const rules = (res.proof.root.steps || []).map(s => s.rule.type);
  assert.deepEqual(rules, expectedRules, name + ' 规则序列不符：' + JSON.stringify(rules));
  const text = P.renderProofText(res.proof);
  const html = P.renderProofHtml(res.proof);
  assert.ok(text.includes(titleWord), name + ' 文本标题应含「' + titleWord + '」：\n' + text);
  assert.ok(html.includes(titleWord), name + ' HTML 标题应含「' + titleWord + '」');
  assert.ok(!/[\u0001\u0002]|undefined|NaN|未知推导规则/.test(text + html), name + ' 渲染不得有控制符/未支持规则');
  return res;
}

// R6 c0=0：partner-set-cap（P 仅 1 格的推广特例）单步。
proveRep('R6-c0', R6, [{ kind: 'clue', cell: 8, value: 1 }], { cell: 0, value: 0 },
  ['domino-partner-set-cap'], '必为空');

// R8 c10=1：unique-exit-mine；c11=0：先定格 c10 再 partner-subset-safe。
proveRep('R8-c10', R8, [{ kind: 'clue', cell: 1, value: 2 }], { cell: 10, value: 1 },
  ['domino-unique-exit-mine'], '必为雷');
const r8c11 = proveRep('R8-c11', R8, [{ kind: 'clue', cell: 1, value: 2 }], { cell: 11, value: 0 },
  ['domino-unique-exit-mine', 'domino-partner-subset-safe'], '为空');
assert.equal(r8c11.proof.root.steps[1].rule.mine, 10);
assert.deepEqual(r8c11.proof.root.steps[1].rule.cells, [11]);
assert.deepEqual(r8c11.proof.root.steps[1].conclusions, [{ cell: 11, val: 0 }]);

// R9 c19=1：residual-run-fill；c20/c21 由既有 partner closure 接续。
const r9c19 = proveRep('R9-c19', R9, [{ kind: 'clue', cell: 18, value: 4 }], { cell: 19, value: 1 },
  ['domino-residual-run-fill'], '必为雷');
assert.deepEqual(r9c19.proof.root.steps[0].conclusions, [{ cell: 19, val: 1 }]);
assert.ok([[9, 10, 17], [9, 17, 25]].some(b => JSON.stringify(b) === JSON.stringify(r9c19.proof.root.steps[0].rule.block)));
// R9 c21=0：residual-run-fill 定格 c19 后，反向共享（可行搭档只剩 c20）直接收口 c21。
proveRep('R9-c20', R9, [{ kind: 'clue', cell: 18, value: 4 }], { cell: 20, value: 1 },
  ['domino-residual-run-fill', 'domino-partner-mine'], '必为雷');
proveRep('R9-c21', R9, [{ kind: 'clue', cell: 18, value: 4 }], { cell: 21, value: 0 },
  ['domino-residual-run-fill', 'domino-reverse-shared-partner-safe'], '为空');

// 端到端篡改：改新规则字段后 verifyProof 必须拒绝。
{
  const input = { N: 8, rows: R6, evidence: [{ kind: 'clue', cell: 8, value: 1 }, { kind: 'domino' }], target: { cell: 0, value: 0 }, domino: true };
  const res = P.proveHint(input, { preferences: prefs });
  assert.ok(res.ok);
  const tampered = JSON.parse(JSON.stringify(res.proof));
  tampered.root.steps[0].rule.need = 2;
  assert.ok(!P.verifyProof(tampered).ok, '篡改 need 必须被拒绝');
  const tampered2 = JSON.parse(JSON.stringify(res.proof));
  tampered2.root.steps[0].conclusions[0].val = 1;
  assert.ok(!P.verifyProof(tampered2).ok, '伪造结论值必须被拒绝');
}

// ---------- 6) domino-shared-partner-safe：候选搭档被同一未配对已知雷的候选组包含 ----------
{
  const rows = ['.....', '?..F.', 'F33?.', 'F?2F?', '112F?'];
  const res = P.proveHint({
    N: 5, rows, evidence: [{ kind: 'domino' }], target: { cell: 4, value: SAFE }, domino: true,
  }, { alternatives: false, preferences: prefs });
  assert.ok(res.ok, res.error);
  assert.equal(res.proof.root.steps[0].rule.type, 'domino-shared-partner-safe');
  assert.ok(P.verifyProof(res.proof).ok);
  assert.deepEqual(res.proof.selection?.unmet || [], []);
  const rule = res.proof.root.steps[0].rule;
  assert.equal(rule.mine, 8);
  assert.deepEqual(rule.group, [3, 7, 9]);
  assert.deepEqual(rule.partners, [3, 9]);
  const text = P.renderProofText(res.proof), html = P.renderProofHtml(res.proof);
  assert.ok(text.includes('必为空') && html.includes('必为空'));
  assert.ok(!/[\u0001\u0002]|undefined|NaN|未知推导规则/.test(text + html));

  const st = Core.parseRows(5, rows);
  const ctx5 = { N: 5, n: 25, domino: true, clues: [], conn: false, adj: Core.buildAdj(5) };
  assert.equal(verify(ctx5, st, rule, [{ cell: 4, val: SAFE }]), null);

  // 移除关键前提：依据格不再是已知雷。
  const stNoMine = st.slice(); stNoMine[8] = SAFE;
  assert.ok(verify(ctx5, stNoMine, rule, [{ cell: 4, val: SAFE }]));
  // 依据雷已有已知雷搭档，不能再使用“未知候选组恰一雷”。
  const stPaired = st.slice(); stPaired[7] = MINE;
  assert.ok(verify(ctx5, stPaired, rule, [{ cell: 4, val: SAFE }]));
  // T 的候选格之一变成已知雷后，原候选集合不再成立。
  const stCandidateMine = st.slice(); stCandidateMine[3] = MINE;
  assert.ok(verify(ctx5, stCandidateMine, rule, [{ cell: 4, val: SAFE }]));
  // 篡改结论。
  assert.ok(verify(ctx5, st, rule, [{ cell: 4, val: MINE }]));
}

// ---------- 7) domino-shared-partner-safe 多雷分别覆盖候选 ----------
{
  const rows = ['..F..', '..?..', 'F....', '?....', '.....'];
  const st = Core.parseRows(5, rows);
  const ctx5 = { N: 5, n: 25, domino: true, clues: [], conn: false, adj: Core.buildAdj(5) };
  const step = Rules.createLocalRules(ctx5).capacityCandidates(st)
    .find(s => s.rule?.type === 'domino-shared-partner-safe' &&
      s.rule?.target === 0 && Array.isArray(s.rule.cover));
  assert.ok(step, '应生成多雷覆盖的共享搭档步');
  assert.deepEqual(step.rule.partners, [1, 5]);
  assert.deepEqual(step.rule.cover, [2, 10]);
  assert.equal(verify(ctx5, st, step.rule, step.conclusions), null);

  const badCover = { ...step.rule, cover: [2, 99] };
  assert.ok(verify(ctx5, st, badCover, step.conclusions), '错误覆盖雷必须拒绝');
  const stPaired = st.slice(); stPaired[11] = MINE;
  assert.ok(verify(ctx5, stPaired, step.rule, step.conclusions), '覆盖雷已有搭档时必须拒绝');
}

// ---------- 8) domino-corner-support-safe：角格配对会封死线索雷的唯一支持位 ----------
{
  const rows = ['......', '......', '..?...', '12?...', '?2F?..', '02F?..'];
  const st = Core.parseRows(6, rows);
  const ctx6 = { N: 6, n: 36, domino: true, clues: [{ cell: 18, value: 1 }], conn: false, adj: Core.buildAdj(6), target: { cell: 0, value: SAFE } };
  const step = Rules.createLocalRules(ctx6).capacityCandidates(st)
    .find(s => s.rule?.type === 'domino-corner-support-safe' && s.rule.target === 0);
  assert.ok(step, '应生成角格封锁步');
  assert.equal(step.rule.bridge, 1);
  assert.deepEqual(step.rule.support, [6, 7]);
  assert.deepEqual(step.rule.base, [12, 13]);
  assert.equal(verify(ctx6, st, step.rule, step.conclusions), null);

  const noClueCtx = { ...ctx6, clues: [] };
  assert.ok(Rules.createLocalRules(noClueCtx).capacityCandidates(st)
    .every(s => s.rule?.type !== 'domino-corner-support-safe'));
}

// ---------- 9) domino-reverse-shared-partner-safe：已知雷候选全部落入目标邻域 ----------
{
  const rows = ['?23F..', '.F....', '......', '......', '......', '......'];
  const st = Core.parseRows(6, rows);
  const ctxR = { N: 6, n: 36, domino: true, clues: [], conn: false, adj: Core.buildAdj(6), target: { cell: 10, value: SAFE } };
  const step = Rules.createLocalRules(ctxR).capacityCandidates(st)
    .find(s => s.rule?.type === 'domino-reverse-shared-partner-safe' && s.rule.target === 10);
  assert.ok(step, '应生成反向共享搭档步');
  assert.equal(step.rule.mine, 3);
  assert.deepEqual(step.rule.group, [4, 9]);
  assert.equal(verify(ctxR, st, step.rule, step.conclusions), null);

  const tampered = JSON.parse(JSON.stringify(step));
  tampered.rule.group = [4, 11];
  assert.ok(verify(ctxR, st, tampered.rule, tampered.conclusions), '篡改候选组必须拒绝');
}

// ---------- 9b) 可行搭档集：被另一颗已知雷占住的候选要剔除 ----------
// 5x5：锚点 M=12(2,2)，左邻 11 已安全；上邻 7 贴着另一颗旗 2，故 7 不可能配 M；
// 可行候选只剩 13、17，二者都邻接目标 T=18(3,3)。旧“全部未知候选”口径会因 7 不邻 T 而漏证。
{
  const rowsB = ['..F..', '.....', '.?F..', '.....', '.....'];
  const stB = Core.parseRows(5, rowsB);
  const ctxB = { N: 5, n: 25, domino: true, clues: [], conn: false, adj: Core.buildAdj(5), target: { cell: 18, value: SAFE } };
  const stepB = Rules.createLocalRules(ctxB).capacityCandidates(stB)
    .find(s => s.rule?.type === 'domino-reverse-shared-partner-safe' &&
      s.rule.mine === 12 && s.rule.target === 18);
  assert.ok(stepB, '剔除被占候选后应生成反向共享步');
  assert.deepEqual(stepB.rule.group, [13, 17]);
  assert.deepEqual(stepB.rule.blocked, [7]);
  assert.deepEqual(stepB.rule.candidates, [7, 13, 17]);
  assert.equal(verify(ctxB, stB, stepB.rule, stepB.conclusions), null);
  // 关键前提移除：拿掉挡住 7 的旗 2，则 7 重回可行集且不邻 T，旧证书必须被拒。
  const stOpen = stB.slice();
  stOpen[2] = UNK;
  assert.ok(verify(ctxB, stOpen, stepB.rule, stepB.conclusions), '移除“候选被其他已知雷占住”前提后必须拒绝');
}

// ---------- 10) domino-path-shield-safe：最小证据下的链端二路径护盾 ----------
{
  // 9261 state5：仅 clue20=3 + D（不含其他线索数值/总雷数）。
  const rowsPS = ['?23F..', '.F..4.', '?2?...', '?23...', 'F.....', '.3....'];
  const stPS = Core.parseRows(6, rowsPS);
  const ctxPS = { N: 6, n: 36, domino: true, clues: [{ cell: 20, value: 3 }], conn: false, adj: Core.buildAdj(6), target: { cell: 22, value: SAFE } };
  const stepPS = Rules.createLocalRules(ctxPS).next(stPS, false, true);
  assert.ok(stepPS && stepPS.rule.type === 'domino-path-shield-safe', '应生成路径护盾步，实际：' + (stepPS && stepPS.rule.type));
  assert.equal(stepPS.rule.target, 22);
  assert.equal(stepPS.rule.A, 15);
  assert.deepEqual(stepPS.rule.viableA, [16, 21]);
  assert.deepEqual(stepPS.rule.blockedA, [9]);
  assert.deepEqual(stepPS.rule.safeU, [21, 25, 27]);
  assert.deepEqual(stepPS.rule.shieldPair, [21, 27]);
  assert.equal(verify(ctxPS, stPS, stepPS.rule, stepPS.conclusions), null);
  // 关键前提移除：删掉已知旗 24，flagMate 不再成立，重算必须拒绝旧证书。
  const stNoFlag = stPS.slice();
  stNoFlag[24] = UNK;
  assert.ok(verify(ctxPS, stNoFlag, stepPS.rule, stepPS.conclusions), '移除旗24前提后必须拒绝');
  // 篡改封闭配对必须拒绝。
  const tampered = JSON.parse(JSON.stringify(stepPS));
  tampered.rule.shieldPair = [25, 26];
  assert.ok(verify(ctxPS, stPS, tampered.rule, tampered.conclusions), '篡改 shieldPair 必须拒绝');
}

// ---------- 11) domino-run-two-seal-safe：线索作差三连恰二封印 ----------
{
  const rowsRT = ['........', '...3....', '........', '...3..4.', '.3......', '........', '...4....', '...2....'];
  const stRT = Core.parseRows(8, rowsRT);
  const ctxRT = { N: 8, n: 64, domino: true, clues: [{ cell: 51, value: 4 }, { cell: 59, value: 2 }], conn: false, adj: Core.buildAdj(8), target: { cell: 35, value: SAFE } };
  const stepRT = Rules.createLocalRules(ctxRT).next(stRT, false, true);
  assert.ok(stepRT && stepRT.rule.type === 'domino-run-two-seal-safe', '应生成三连恰二封印，实际：' + (stepRT && stepRT.rule.type));
  assert.equal(stepRT.rule.middle, 43);
  assert.deepEqual(stepRT.rule.run, [42, 43, 44]);
  assert.equal(verify(ctxRT, stRT, stepRT.rule, stepRT.conclusions), null);
  // 删除小线索 => 差值不成立，必须拒绝。
  const ctxOne = { ...ctxRT, clues: [{ cell: 51, value: 4 }] };
  assert.ok(verify(ctxOne, stRT, stepRT.rule, stepRT.conclusions), '删除 (7,3)=2 后必须拒绝');
  // 篡改中格必须拒绝。
  const tampered = JSON.parse(JSON.stringify(stepRT));
  tampered.rule.middle = 42;
  assert.ok(verify(ctxRT, stRT, tampered.rule, tampered.conclusions), '篡改中格必须拒绝');
}

// ---------- 12) domino-partner-cap-mine：9261 state7 原盘端到端 + 篡改拒绝 ----------
{
  const rowsPC = ['?23F..', '.F..4.', '?2?...', '?23.?.', 'F.....', '.3....'];
  const stPC = Core.parseRows(6, rowsPC);
  const cluesPC = [{ cell: 20, value: 3 }, { cell: 31, value: 3 }];
  const ctxPC = { N: 6, n: 36, domino: true, clues: cluesPC, conn: false, adj: Core.buildAdj(6), target: { cell: 15, value: MINE } };

  // 生产生成器在原盘上给出算子步：两对（接触型 + 饥饿链型），定格 15。
  const stepPC = Rules.createLocalRules(ctxPC).partnerCapCandidates(stPC)
    .find(s => s.rule?.type === 'domino-partner-cap-mine' && s.rule.target === 15);
  assert.ok(stepPC, '应生成定格 15 的 partner-cap 步');
  assert.equal(verify(ctxPC, stPC, stepPC.rule, stepPC.conclusions), null);
  const kinds = stepPC.rule.pairs.map(p => p.witness.kind).sort();
  assert.deepEqual(kinds, ['known-mine-contact', 'partner-starvation']);
  assert.equal(stepPC.rule.capExcept, 2);
  assert.deepEqual(stepPC.conclusions, [{ cell: 15, val: MINE }]);

  // 端到端：只给两条证据线索 + [D]（不给 total=10），生产证明入口得到三步正向链。
  const res = P.proveHint({
    N: 6, rows: rowsPC,
    evidence: [
      { kind: 'clue', cell: 20, value: 3 },
      { kind: 'clue', cell: 31, value: 3 },
      { kind: 'domino' },
    ],
    target: { cell: 4, value: MINE }, domino: true,
  }, { alternatives: false, preferences: prefs });
  assert.ok(res.ok, res.error);
  assert.ok(P.verifyProof(res.proof).ok);
  assert.equal(res.proof.mode, 'direct');
  assert.deepEqual(res.proof.root.steps.map(s => s.rule.type),
    ['domino-partner-cap-mine', 'domino-run-cap', 'domino-partner-mine']);
  const text = P.renderProofText(res.proof), html = P.renderProofHtml(res.proof);
  assert.ok(!/[\u0001\u0002]|undefined|NaN|未知推导规则|尚未支持/.test(text + html));
  assert.ok(text.includes('至多一颗雷') && text.includes('找不到搭档'));
  // 饥饿链那对不能只落成纯色区：必须显式给出两个单格字母并与色区括号对应。
  assert.match(text, /([A-Z])、([A-Z])这对相邻未知格（[^）]*）至多一颗雷/);
  assert.ok(!/反证|反设|矛盾/.test(text), '卡面不应出现反证措辞');

  // —— 校验器拒绝测试：每种关键篡改/前提移除都必须非空 ——
  const rejectRule = (c, st, rule, concl) => assert.ok(verify(c, st, rule, concl), '应拒绝：' + JSON.stringify(rule && rule.type));
  rejectRule(ctxPC, stPC, { ...stepPC.rule, need: stepPC.rule.need + 1 }, stepPC.conclusions);
  rejectRule(ctxPC, stPC, { ...stepPC.rule, capExcept: 99 }, stepPC.conclusions);
  rejectRule(ctxPC, stPC, { ...stepPC.rule, U: stepPC.rule.U.filter(x => x !== 27).concat(22) }, stepPC.conclusions);
  const badCap = JSON.parse(JSON.stringify(stepPC.rule)); badCap.pairs[0].cap = 2;
  rejectRule(ctxPC, stPC, badCap, stepPC.conclusions);
  const badTarget = { ...stepPC.rule, target: 21, capExcept: 3 };
  rejectRule(ctxPC, stPC, badTarget, [{ cell: 21, val: MINE }]);

  // witness 字段逐项篡改。
  const tamperWitness = (mut) => {
    const r = JSON.parse(JSON.stringify(stepPC.rule));
    mut(r.pairs.find(p => p.witness.kind === 'partner-starvation').witness);
    rejectRule(ctxPC, stPC, r, stepPC.conclusions);
  };
  tamperWitness(w => { w.exit = 30; });
  tamperWitness(w => { w.sealed = w.sealed.concat(99); });
  tamperWitness(w => { w.exitSealed = w.exitSealed.concat(33); });
  tamperWitness(w => { w.anchor = 3; });
  tamperWitness(w => { w.supportClue = { cell: 20, value: 3 }; });
  tamperWitness(w => { w.bridge = 32; });

  // 关键前提移除：删支持线索31（饥饿链失效）。
  const ctxNo31 = { ...ctxPC, clues: cluesPC.filter(c => c.cell !== 31) };
  rejectRule(ctxNo31, stPC, stepPC.rule, stepPC.conclusions);
  // 删接触型所依赖的已知雷24。
  const stNoF24 = stPC.slice(); stNoF24[24] = UNK;
  rejectRule(ctxPC, stNoF24, stepPC.rule, stepPC.conclusions);
  // 关闭 [D] 拒绝。
  rejectRule({ ...ctxPC, domino: false }, stPC, stepPC.rule, stepPC.conclusions);
}

console.log('test_domino_partner_cap: all assertions passed');
