'use strict';
// [D] 正向配对闭包：domino-partner-mine / domino-partner-safe / domino-run-cap。
// 覆盖三种规则正例、边界角格、已知搭档、直三连/L 块、篡改拒绝，以及真实轨迹代表。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');
const E = require('./engine.js');
const { MINE, SAFE, UNK } = Core;

const N = 4;
const n = N * N;
const idx = (r, c) => r * N + c;

function stateFrom(rows) {
  const st = new Array(n).fill(UNK);
  rows.forEach((row, r) => {
    for (let c = 0; c < N; c++) {
      const ch = row[c], i = idx(r, c);
      if (ch === 'F') st[i] = MINE;
      else if (ch === '?' || /[0-9]/.test(ch)) st[i] = SAFE;
    }
  });
  return st;
}

function derive(ctx, st, rule, conclusions) {
  return Rules.verifyDerive(ctx, { kind: 'derive', rule, conclusions }, st, new Map());
}
const dctx = { N, n, domino: true, clues: [], conn: false };

// ---------- 1) domino-partner-mine：角格边界，其余邻格全安全，唯一未知即搭档 ----------
{
  // M=0 是角雷，正交邻格只有 1（已知安全）与 4（唯一未知）。
  const st = stateFrom(['F?..', '....', '....', '....']);
  assert.equal(st[0], MINE); assert.equal(st[1], SAFE); assert.equal(st[4], UNK);
  const rule = { type: 'domino-partner-mine', mine: 0, partner: 4, neighbors: [1, 4] };
  assert.equal(derive(dctx, st, rule, [{ cell: 4, val: MINE }]), null);

  // 端到端：搜索器在一步内给出该规则且校验通过。
  const input = { N, rows: ['F?..', '....', '....', '....'], evidence: [{ kind: 'domino' }], target: { cell: 4, value: 1 } };
  const res = P.proveHint(input);
  assert.ok(res.ok, res.error);
  assert.equal(res.proof.root.steps[0].rule.type, 'domino-partner-mine');
  assert.ok(P.verifyProof(res.proof).ok);

  // 关闭 [D] 后同一局面不再能直接推出 cell4（无任何线索约束它）。
  const plain = P.proveHint({ ...input, evidence: [] });
  assert.ok(!plain.ok && /反例/.test(plain.error), '无 D 时 cell4 不应被强制：' + plain.error);
}

// ---------- 2) domino-partner-safe：搭档已确定，其余未知邻格全空 ----------
{
  // M=0 与 P=1 是已知横搭档；M=0 的另一正交邻格 4 未知 => 4 空。
  const st = stateFrom(['FF..', '....', '....', '....']);
  const rule = { type: 'domino-partner-safe', mine: 0, partner: 1, neighbors: [1, 4], cells: [4] };
  assert.equal(derive(dctx, st, rule, [{ cell: 4, val: SAFE }]), null);

  const input = { N, rows: ['FF..', '....', '....', '....'], evidence: [{ kind: 'domino' }], target: { cell: 4, value: 0 } };
  const res = P.proveHint(input);
  assert.ok(res.ok, res.error);
  assert.equal(res.proof.root.steps[0].rule.type, 'domino-partner-safe');
  assert.deepEqual(res.proof.root.steps[0].conclusions, [{ cell: 4, val: 0 }]);
  assert.ok(P.verifyProof(res.proof).ok);

  // 多未知邻格必须一次全部排空：M=1 已有搭档 0，未知邻格 2、5。
  const st2 = stateFrom(['FF..', '....', '....', '....']);
  const rule2 = { type: 'domino-partner-safe', mine: 1, partner: 0, neighbors: [0, 2, 5], cells: [2, 5] };
  assert.equal(derive(dctx, st2, rule2, [{ cell: 2, val: SAFE }, { cell: 5, val: SAFE }]), null);
}

// ---------- 3) domino-run-cap：直三连与 L 块 ----------
{
  // 直三连 [0,4,8]，中心 4 未知，两臂 0、8 为雷 => 中心 4 空。
  const stStraight = new Array(n).fill(UNK);
  stStraight[0] = MINE; stStraight[8] = MINE; // 块 [0,4,8]：0 与 8 两雷，4 未知
  assert.ok(E.dominoRunBlocks(N).some(b => b.join(',') === '0,4,8'));
  const blockStraight = { type: 'domino-run-cap', block: [0, 4, 8], center: 4, cells: [4] };
  assert.equal(derive(dctx, stStraight, blockStraight, [{ cell: 4, val: SAFE }]), null);

  const inputStraight = {
    N, rows: ['F...', '....', 'F...', '....'], evidence: [{ kind: 'domino' }], target: { cell: 4, value: 0 },
  };
  const rStraight = P.proveHint(inputStraight);
  assert.ok(rStraight.ok, rStraight.error);
  assert.equal(rStraight.proof.root.steps[0].rule.type, 'domino-run-cap');
  assert.deepEqual(rStraight.proof.root.steps[0].rule.block, [0, 4, 8]);
  assert.ok(P.verifyProof(rStraight.proof).ok);

  // L 块 [0,1,4]：中心 0 未知，两臂 1、4 为雷 => 中心 0 空（端到端必须选中 run-cap 而非搭档规则）。
  const stL = new Array(n).fill(UNK);
  stL[1] = MINE; stL[4] = MINE;
  const blockL = { type: 'domino-run-cap', block: [0, 1, 4], center: 0, cells: [0] };
  assert.equal(derive(dctx, stL, blockL, [{ cell: 0, val: SAFE }]), null);
  const inputL = {
    N, rows: ['.F..', 'F...', '....', '....'], evidence: [{ kind: 'domino' }], target: { cell: 0, value: 0 },
  };
  const rL = P.proveHint(inputL);
  assert.ok(rL.ok, rL.error);
  assert.equal(rL.proof.root.steps[0].rule.type, 'domino-run-cap');
  assert.deepEqual(rL.proof.root.steps[0].rule.block, [0, 1, 4]);
  assert.ok(P.verifyProof(rL.proof).ok);

  // 未知格是 L 的一臂、中心与另一臂为雷：几何上仍成立（中心会有两个雷邻）。
  const stArmL = new Array(n).fill(UNK);
  stArmL[0] = MINE; stArmL[1] = MINE; // 中心 0、臂 1 雷，臂 4 未知
  const blockArmL = { type: 'domino-run-cap', block: [0, 1, 4], center: 0, cells: [4] };
  assert.equal(derive(dctx, stArmL, blockArmL, [{ cell: 4, val: SAFE }]), null);

  // 斜向三连不是 D 块：[0,2,5] 之类没有公共正交中心，校验必须拒绝。
  const stDiag = new Array(n).fill(UNK);
  stDiag[0] = MINE; stDiag[2] = MINE;
  const diagRule = { type: 'domino-run-cap', block: [0, 2, 5], cells: [5] };
  assert.ok(derive(dctx, stDiag, diagRule, [{ cell: 5, val: SAFE }]));
}

// ---------- 4) 篡改 / 缺前提拒绝 ----------
{
  // partner-mine：伪造结论值（说唯一未知是安全）
  const st = stateFrom(['F?..', '....', '....', '....']);
  const good = { type: 'domino-partner-mine', mine: 0, partner: 4, neighbors: [1, 4] };
  assert.ok(derive(dctx, st, good, [{ cell: 4, val: SAFE }]));
  // partner-mine：缺前提（另一邻格 1 也未知，不是“其余全安全”）
  const stMissing = new Array(n).fill(UNK); stMissing[0] = MINE;
  assert.ok(derive(dctx, stMissing, good, [{ cell: 4, val: MINE }]));
  // partner-mine：搭档不是正交邻格
  assert.ok(derive(dctx, st, { ...good, partner: 2 }, [{ cell: 2, val: MINE }]));
  // partner-mine：雷格本身不是已知雷
  const stNoMine = stateFrom(['.?..', '....', '....', '....']);
  assert.ok(derive(dctx, stNoMine, good, [{ cell: 4, val: MINE }]));
  // partner-mine：篡改 neighbors 清单
  assert.ok(derive(dctx, st, { ...good, neighbors: [1, 2, 4] }, [{ cell: 4, val: MINE }]));
  // 未启用 D
  assert.ok(derive({ ...dctx, domino: false }, st, good, [{ cell: 4, val: MINE }]));

  // partner-safe：缺已知搭档前提（partner 实际安全）
  const stNoPartner = stateFrom(['F?..', '....', '....', '....']); // 1 为 ? 安全
  const safeRule = { type: 'domino-partner-safe', mine: 0, partner: 1, neighbors: [1, 4], cells: [4] };
  assert.ok(derive(dctx, stNoPartner, safeRule, [{ cell: 4, val: SAFE }]));
  // partner-safe：M 有两个已知雷邻（不唯一），不能按“已有一个搭档”排空。
  const stTwo2 = new Array(n).fill(UNK); stTwo2[0] = MINE; stTwo2[1] = MINE; stTwo2[4] = MINE;
  assert.ok(derive(dctx, stTwo2, { ...safeRule, partner: 1, cells: [] }, []));
  // partner-safe：伪造漏格（cells 与实际未知邻格不符）
  const stOne = stateFrom(['FF..', '....', '....', '....']);
  assert.ok(derive(dctx, stOne, { ...safeRule, cells: [4, 2] }, [{ cell: 4, val: SAFE }, { cell: 2, val: SAFE }]));

  // run-cap：块里只有一雷（缺前提）
  const stOneMine = new Array(n).fill(UNK); stOneMine[0] = MINE;
  const capRule = { type: 'domino-run-cap', block: [0, 4, 8], center: 4, cells: [4] };
  assert.ok(derive(dctx, stOneMine, capRule, [{ cell: 4, val: SAFE }]));
  // run-cap：伪造结论（剩余格说成雷）
  const stTwoMines = new Array(n).fill(UNK); stTwoMines[0] = MINE; stTwoMines[8] = MINE;
  assert.ok(derive(dctx, stTwoMines, capRule, [{ cell: 4, val: MINE }]));
  // run-cap：中心字段与几何不符
  assert.ok(derive(dctx, stTwoMines, { ...capRule, center: 0 }, [{ cell: 4, val: SAFE }]));

  // 端到端篡改：真实证明改 rule/结论后 verifyProof 必须拒绝
  const input = { N, rows: ['F?..', '....', '....', '....'], evidence: [{ kind: 'domino' }], target: { cell: 4, value: 1 } };
  const res = P.proveHint(input);
  const tampered = JSON.parse(JSON.stringify(res.proof));
  tampered.root.steps[0].rule.partner = 2;
  assert.ok(!P.verifyProof(tampered).ok, '篡改 partner 必须被拒绝');
  const tampered2 = JSON.parse(JSON.stringify(res.proof));
  tampered2.root.steps[0].conclusions[0].val = 0;
  assert.ok(!P.verifyProof(tampered2).ok, '伪造结论值必须被拒绝');
}

// ---------- 5) 真实轨迹代表：[D]8x8-20-10110 R13 cell30=0 / R21 cell61=1 ----------
{
  // R13：M=cell29(r3c5 F) 与 cell37(r4c5 F) 是搭档，cell30(r3c6 '.' 隐藏) 是唯一其余未知邻格。
  const r13Rows = [
    '?2.???..', '1.F?2?..', '2.4FF2..', '?F?24F..',
    '..??4F..', '........', '........', '........',
  ];
  const r13 = P.proveHint({ N: 8, rows: r13Rows, evidence: [{ kind: 'domino' }], target: { cell: 30, value: 0 } },
    { preferences: { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true } });
  assert.ok(r13.ok, r13.error);
  assert.equal(r13.proof.root.steps[0].rule.type, 'domino-partner-safe');
  assert.equal(r13.proof.root.steps[0].rule.mine, 29);
  assert.equal(r13.proof.root.steps[0].rule.partner, 37);
  assert.deepEqual(r13.proof.root.steps[0].conclusions, [{ cell: 30, val: 0 }]);
  assert.ok(P.verifyProof(r13.proof).ok);
  const text13 = P.renderProofText(r13.proof);
  assert.ok(text13.includes('每颗雷只能有一个正交搭档'));
  assert.ok(!text13.includes('未知推导规则'));
  const html13 = P.renderProofHtml(r13.proof);
  assert.ok(!html13.includes('未知推导规则'));
  assert.ok(!/[\u0001\u0002]/.test(html13 + text13), '图卡不得残留引用控制符');

  // R21：M=cell60(r7c4 F)，正交邻 cell52、59 均为 '?' 已知安全，cell61 是唯一未知 => 雷。
  const r21Rows = [
    '?2.???..', '1.F?2??.', '2.4FF2?.', '?F?24F?.',
    '..??4F?.', '..2FF?..', '..23?...', '..1?F...',
  ];
  const r21 = P.proveHint({ N: 8, rows: r21Rows, evidence: [{ kind: 'domino' }], target: { cell: 61, value: 1 } },
    { preferences: { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true } });
  assert.ok(r21.ok, r21.error);
  assert.equal(r21.proof.root.steps[0].rule.type, 'domino-partner-mine');
  assert.equal(r21.proof.root.steps[0].rule.mine, 60);
  assert.equal(r21.proof.root.steps[0].rule.partner, 61);
  assert.deepEqual(r21.proof.root.steps[0].conclusions, [{ cell: 61, val: 1 }]);
  assert.ok(P.verifyProof(r21.proof).ok);
  const text21 = P.renderProofText(r21.proof);
  assert.ok(text21.includes('唯一能当搭档的就是'));
  assert.ok(!text21.includes('未知推导规则'));
}

// ---------- 6) 三种卡都能渲染出标题结论且 HTML/文本同源 ----------
{
  const cases = [
    { rows: ['F?..', '....', '....', '....'], target: { cell: 4, value: 1 }, title: '必为雷' },
    { rows: ['FF..', '....', '....', '....'], target: { cell: 4, value: 0 }, title: '为空' },
    { rows: ['F...', '....', 'F...', '....'], target: { cell: 4, value: 0 }, title: '为空' },
  ];
  for (const c of cases) {
    const res = P.proveHint({ N, rows: c.rows, evidence: [{ kind: 'domino' }], target: c.target });
    assert.ok(res.ok, res.error);
    const text = P.renderProofText(res.proof);
    const html = P.renderProofHtml(res.proof);
    assert.ok(text.includes(c.title), '文本标题应含结论：' + c.title + '\n' + text);
    assert.ok(html.includes(c.title), 'HTML 标题应含结论：' + c.title);
    assert.ok(!/[\u0001\u0002]|undefined|NaN/.test(text + html), '不得有控制符/undefined/NaN');
  }
}

console.log('test_domino_closure: all assertions passed');
