'use strict';
// [N] n-network-cancel 后台证书专项；网络端点不再是人类证明卡。
// 五个真实代表（三零相消链 / 链式容量相消 / 十线索链 / 十一线索网络 / 双端极值夹挤）、
// 旋转泛化、改变组宽的最小合成链，以及删线索/改饱和值/安全格改未知/关 cancellation/篡改证书负例。
// 所有样例都是坐标无关的棋盘字符串，生产代码不按关卡号或坐标匹配。
const assert = require('node:assert/strict');
const P = require('./prover.js');
const C = require('./cancellation_proof.js');
const Rules = require('./proof_rules.js');
const Core = require('./proof_core.js');

let passed = 0;
function test(name, fn) { fn(); passed++; console.log('  ok -', name); }

const CANCEL = { kind: 'cancellation', coloring: 'checker' };
const clue = (cell, value) => ({ kind: 'clue', cell, value });

function prove(N, rows, evidence, cell, value, extra) {
  const facts = Core.parseRows(N, rows, false);
  const ctx = { N, rows, clues: evidence.filter(e => e.kind === 'clue'),
    total: evidence.find(e => e.kind === 'total')?.value ?? null,
    adj: Core.buildAdj(N), cancellation: true, coloring: 'checker', ...(extra || {}) };
  const solved = C.solveGoal(ctx, facts, { cell, value });
  if (!solved) return { ok: false };
  const proof = { version: 1, N, rows, facts: Array.from(facts),
    clues: ctx.clues, total: ctx.total, cancellation: true,
    coloring: 'checker', target: { cell, value }, mode: 'direct',
    root: { assume: null, direct: true, steps: solved.steps } };
  return { ok: P.verifyProof(proof).ok, proof };
}
function mustProve(N, rows, evidence, cell, value) {
  const r = prove(N, rows, evidence, cell, value);
  assert.equal(r.ok, true, r.error);
  const checked = P.verifyProof(r.proof);
  assert.equal(checked.ok, true, checked.errors.join('；'));
  assert.equal(r.proof.mode, 'direct');
  const steps = r.proof.root.steps;
  assert.ok(steps.length >= 1);
  for (const s of steps) assert.equal(s.rule.type, 'n-network-cancel');
  const hit = steps.some(s => s.conclusions.some(c => c.cell === cell && c.val === value));
  assert.ok(hit, '目标应出现在某张网络卡片的结论中');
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
  if (dir === 'CW') return c * N + (N - 1 - r);
  return (N - 1 - c) * N + r;
}
function mapEvidence(ev, N, dir) {
  return ev.map(e => e.kind === 'clue' ? clue(mapCell(e.cell, N, dir), e.value) : e);
}

// ---------- 五个真实代表（行数据来自盘面，不含关卡匹配） ----------
const CASES = [
  {
    name: '10007 R7 c11 三零相消饱和链', N: 8, cell: 11, value: 1,
    rows: ['.0.....1', '1...0...', '.F0F.2..', '..2..2..', '110.....', 'F22?....', '3F1.....', 'F21..0..'],
    clues: [[1, 0], [18, 0], [34, 0]],
  },
  {
    name: '10007 R19 c28 三线索链式容量相消', N: 8, cell: 28, value: 1,
    rows: ['1011FF.1', '1FFF01..', 'FF0F12..', '..2..2..', '110F....', 'F22?F1F.', '3F12?2F.', 'F21?F01.'],
    clues: [[21, 2], [29, 2], [45, 1]],
  },
  {
    name: '10797 R10 c13 十线索链容量夹逼', N: 8, cell: 13, value: 1,
    rows: ['....2...', '.F..F...', '.0030.1.', '.1..F..1', '......0.', '1FF10...', '22F0.F?0', '1F21.110'],
    clues: [[17, 0], [19, 3], [20, 0], [25, 1], [31, 1], [38, 0], [40, 1], [43, 1], [44, 0], [55, 0]],
  },
  {
    name: '11303 R1 c31 十一线索颜色网络', N: 8, cell: 31, value: 1,
    rows: ['...01...', '..2..2..', '..2..0..', '...0....', '...20.2.', '.......0', '...1....', '..2....0'],
    clues: [[3, 0], [4, 1], [10, 2], [13, 2], [18, 2], [21, 0], [27, 0], [35, 2], [36, 0], [38, 2], [47, 0]],
  },
  {
    name: '12742 R2 c20 双端极值夹挤', N: 8, cell: 20, value: 1,
    rows: ['??.1...0', '01..3...', '?2......', '...0..0.', '...3.2..', '........', '........', '..2.1...'],
    clues: [[3, 1], [9, 1], [12, 3], [27, 0], [35, 3]],
  },
];

for (const tc of CASES) {
  const ev = tc.clues.map(([cell, value]) => clue(cell, value));
  test(tc.name, () => {
    const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
    for (const render of [P.renderProofText, P.renderProofHtml])
      assert.throws(() => render(r.proof), e => e.code === 'N_OPAQUE_ENDPOINT_CERTIFICATE');
  });

  test(tc.name + '：顺时针旋转后结论随格旋转，仍由网络算子出证', () => {
    const rows = rotate(tc.rows, 'CW');
    const rev = mapEvidence(ev, tc.N, 'CW');
    const tc2 = mapCell(tc.cell, tc.N, 'CW');
    const r = mustProve(tc.N, rows, rev, tc2, tc.value);
    assert.equal(r.proof.root.steps[0].rule.type, 'n-network-cancel');
  });
}

// ---------- 复杂网络有序分卡（2..4 张，目标在最后） ----------
test('10797 R10 十线索链拆成 3 张有序卡，目标在最后一张且全程校验通过', () => {
  const tc = CASES[2];
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  const steps = r.proof.root.steps;
  assert.ok(steps.length >= 2 && steps.length <= 4, '应拆成 2..4 张，实际 ' + steps.length);
  assert.equal(steps[steps.length - 1].conclusions.some(c => c.cell === tc.cell && c.val === tc.value), true);
  for (const s of steps) {
    assert.throws(() => P.renderProofText({ ...r.proof, root: { ...r.proof.root, steps: [s] } }),
      e => e.code === 'N_OPAQUE_ENDPOINT_CERTIFICATE');
  }
});
test('11303 R1 十一线索网络拆卡，前置卡只讲共有组、末卡讲目标', () => {
  const tc = CASES[3];
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  assert.ok(r.proof.root.steps.length >= 2);
  assert.equal(r.proof.root.steps[r.proof.root.steps.length - 1].conclusions.some(c => c.cell === tc.cell), true);
});

// ---------- 改变组宽的最小合成链：N=7 三零线索，含宽度 2 的满额组 ----------
const widthRows = ['..F0...', '.......', '...0...', '..F0...', '.......', '.......', '.......'];
const widthEv = [clue(3, 0), clue(17, 0), clue(24, 0)];
const WIDTH_TARGET = 31; // (5,4) 必为雷
test('合成三线索链（宽度 2 满额组）：生产入口出证且校验通过', () => {
  const r = mustProve(7, widthRows, widthEv, WIDTH_TARGET, 1);
  const step = r.proof.root.steps[0];
  const wideFull = step.rule.pins.map(p => step.rule.groups[p.g])
    .find(g => g.cells.length === 2 && step.rule.pins.find(p => p.g === step.rule.groups.indexOf(g)).count === 2);
  assert.ok(wideFull, '应存在宽度 2 且满额的钉定组');
});
test('合成宽组链旋转 90° 后仍出证（组宽不依赖朝向）', () => {
  const rows = rotate(widthRows, 'CW');
  const ev = mapEvidence(widthEv, 7, 'CW');
  const tc = mapCell(WIDTH_TARGET, 7, 'CW');
  mustProve(7, rows, ev, tc, 1);
});
test('三线索均不可少：删掉任一线索后生产入口找不到直接证明', () => {
  for (const drop of [3, 17, 24]) {
    const ev = widthEv.filter(c => c.cell !== drop);
    const r = prove(7, widthRows, ev, WIDTH_TARGET, 1);
    assert.equal(r.ok, false, `删除线索 ${drop} 不应仍出证`);
  }
});

// ---------- 13–21 线索整组件大网：资源门放开后的回归与缺一不可最小集 ----------
// 真实盘 8527 R3：21 条线索的目标连通组件、未知并集 39 格（旧门限 12 线索直接降级）。
const bigRows8527 = ['.....00.', '.1....1.', '0...2...', '..0.1.10', '....1.0.', '.....0?0', '2..0..F.', '.1.1011.'];
const bigClues8527 = [[5, 0], [6, 0], [9, 1], [14, 1], [16, 0], [20, 2], [26, 0], [28, 1], [30, 1], [31, 0],
  [36, 1], [38, 0], [45, 0], [47, 0], [48, 2], [51, 0], [57, 1], [59, 1], [60, 0], [61, 1], [62, 1]]
  .map(([cell, value]) => clue(cell, value));

test('8527 R3 大网（21 线索）：生产入口由 n-network-cancel 分两卡钉定 #37 空', () => {
  const r = mustProve(8, bigRows8527, bigClues8527, 37, 0);
  assert.ok(r.proof.root.steps.length >= 2, '应拆成前置卡+目标卡');
  for (const s of r.proof.root.steps) assert.equal(s.rule.clues.length, 21, '整组件 21 线索必须进入证书');
  const last = r.proof.root.steps.at(-1);
  assert.ok(last.conclusions.some(c => c.cell === 37 && c.val === 0));
});

test('8527 R3 同盘 #44 雷由同一整网证书钉定', () => {
  const r = mustProve(8, bigRows8527, bigClues8527, 44, 1);
  assert.ok(r.proof.root.steps.some(s => s.conclusions.some(c => c.cell === 44 && c.val === 1)));
});

// 贪心包含极小支持集（14 条）：整网 21 条中冗余线索不参与最小证书，
// 但这 14 条里任删一条，两个目标组的可行计数都重新变宽。
const min14 = [[5, 0], [6, 0], [14, 1], [20, 2], [28, 1], [31, 0], [36, 1], [38, 0], [45, 0],
  [48, 2], [51, 0], [57, 1], [59, 1], [60, 0]].map(([cell, value]) => ({ cell, value }));
function targetPinValue(rows, refs, cell) {
  const st = Core.parseRows(8, rows, false);
  const res = C.networkCSP(8, st, refs, { adj: Core.buildAdj(8) });
  assert.ok(!res.capped && !res.inconsistent, '留一检验的 CSP 不应封顶/不可行');
  for (let gi = 0; gi < res.groups.length; gi++) {
    if (!res.groups[gi].cells.includes(cell)) continue;
    const set = [...res.valueSets[gi]];
    if (set.length === 1) {
      const c = set[0];
      if (c === 0) return 0;
      if (c === res.groups[gi].cells.length) return 1;
    }
    return undefined; // 可行计数不唯一：目标不再被钉死
  }
  return undefined;
}
test('8527 R3 最小 14 线索集：两目标被钉，逐条删除后均失效（多线索缺一不可）', () => {
  assert.equal(targetPinValue(bigRows8527, min14, 37), 0);
  assert.equal(targetPinValue(bigRows8527, min14, 44), 1);
  for (const drop of min14) {
    const trial = min14.filter(c => c.cell !== drop.cell);
    assert.notEqual(targetPinValue(bigRows8527, trial, 37), 0, `删除线索 ${drop.cell} 后 #37 不应仍钉为空`);
    assert.notEqual(targetPinValue(bigRows8527, trial, 44), 1, `删除线索 ${drop.cell} 后 #44 不应仍钉为雷`);
  }
});

test('8527 R3 最小网络证书：公共校验通过，证据删去一条线索后被拒', () => {
  const st = Core.parseRows(8, bigRows8527, false);
  const ctx = { N: 8, clues: min14, adj: Core.buildAdj(8), cancellation: true };
  const step = C.networkStep(ctx, st, min14);
  assert.ok(step, '最小集应能构造网络步骤');
  assert.equal(C.verifyStep(ctx, step, st), null);
  const missing = { ...ctx, clues: min14.filter(c => c.cell !== 60) };
  assert.ok(C.verifyStep(missing, step, st), '证据缺少关键线索时必须拒绝');
});

// 真实盘 11786 R5：19 线索/34 未知并集的单钉大网，union 门限内直接整网出证。
const bigRows11786 = ['.10F3F..', '.F02F3..', '.0..2..0', '?.....0.', '..22?...', '......1F', '0..0.1.1', '0.1.1..0'];
const bigClues11786 = [[1, 1], [2, 0], [4, 3], [10, 0], [11, 2], [13, 3], [17, 0], [20, 2], [23, 0], [30, 0],
  [34, 2], [35, 2], [46, 1], [48, 0], [51, 0], [53, 1], [55, 1], [56, 0], [58, 1], [60, 1], [63, 0]]
  .map(([cell, value]) => clue(cell, value));
test('11786 R5 大网（19 线索/并集34）：生产入口单卡钉定 #52 空', () => {
  const r = mustProve(8, bigRows11786, bigClues11786, 52, 0);
  const s = r.proof.root.steps[0];
  assert.equal(s.rule.clues.length, 19);
  assert.ok(s.conclusions.some(c => c.cell === 52 && c.val === 0));
});

// ---------- 校验器独立重算与关键负例 ----------
function stepCtx(r, rows) {
  return { N: r.proof.N, clues: r.proof.clues, total: r.proof.total ?? null, adj: Core.buildAdj(r.proof.N), cancellation: true, targetCell: r.proof.target.cell };
}

test('负例：篡改结论取值被公共校验拒绝', () => {
  const tc = CASES[0];
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  const proof = JSON.parse(JSON.stringify(r.proof));
  let target = null;
  for (const s of proof.root.steps) {
    target = s.conclusions.find(c => c.cell === tc.cell);
    if (target) break;
  }
  assert.ok(target);
  target.val = 1 - target.val;
  const checked = P.verifyProof(proof);
  assert.equal(checked.ok, false);
});

test('负例：篡改证书分组格子，独立重算逐字段比对拒绝', () => {
  const tc = CASES[2]; // 十线索
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  const step = JSON.parse(JSON.stringify(r.proof.root.steps[0]));
  const ctx = stepCtx(r, tc.rows);
  const st = Core.parseRows(tc.N, tc.rows, false);
  assert.equal(C.verifyStep(ctx, step, st), null);
  step.rule.groups[0].cells[0] = (step.rule.groups[0].cells[0] + 1) % (tc.N * tc.N);
  assert.ok(typeof C.verifyStep(ctx, step, st) === 'string');
});

test('负例：证书删去一条线索但不改分组，分解比对拒绝', () => {
  const tc = CASES[0];
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  const step = JSON.parse(JSON.stringify(r.proof.root.steps[0]));
  const ctx = stepCtx(r, tc.rows);
  const st = Core.parseRows(tc.N, tc.rows, false);
  step.rule.clues = step.rule.clues.slice(0, 2);
  assert.ok(C.verifyStep(ctx, step, st)?.includes('不符') || C.verifyStep(ctx, step, st)?.includes('至少两条'));
});

test('负例：改动饱和线索显示值（证据值不一致）必须拒绝', () => {
  const tc = CASES[4]; // 12742 R2，含值 3 的饱和线索
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  const step = r.proof.root.steps[0];
  const st = Core.parseRows(tc.N, tc.rows, false);
  // 证书里把饱和值 3 改成 2，但 ctx 证据仍是 3：解析即失败
  const tampered = JSON.parse(JSON.stringify(step));
  const sat = tampered.rule.clues.find(c => c.value === 3);
  sat.value = 2;
  const ctx = stepCtx(r, tc.rows);
  assert.ok(C.verifyStep(ctx, tampered, st));
  // 证据侧把值改成 2：独立可行域不再支持原钉定
  const ctxBad = { ...ctx, clues: ctx.clues.map(c => c.cell === sat.cell ? { ...c, value: 2 } : c) };
  assert.ok(C.verifyStep(ctxBad, JSON.parse(JSON.stringify(step)), st));
});

test('负例：把关键已开安全邻格改成未知，分解/可行域变化后拒绝', () => {
  const tc = CASES[0];
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  const step = r.proof.root.steps[0];
  const ctx = stepCtx(r, tc.rows);
  const st = Core.parseRows(tc.N, tc.rows, false);
  // 找一个被网络线索看到的已开安全格（数字格或 ? 格），改成未知
  const networkCells = new Set(step.rule.clues.flatMap(c => Core.buildAdj(tc.N)[c.cell]));
  const victim = [...networkCells].find(x => st[x] === Core.SAFE);
  assert.ok(victim != null, '测试前提：网络邻域内应存在已知安全格');
  const broken = Int8Array.from(st);
  broken[victim] = Core.UNK;
  assert.ok(C.verifyStep(ctx, step, broken));
});

test('负例：同步改饱和线索显示值（盘面数字 3→2）后目标不再可证', () => {
  const tc = CASES[4]; // 12742 R2，线索 (2,5)=3 为双端极值之一
  const rows = tc.rows.slice();
  const line = rows[1].split('');
  assert.equal(line[4], '3');
  line[4] = '2';
  rows[1] = line.join('');
  const ev = tc.clues.map(([c, v]) => clue(c, c === 12 ? 2 : v));
  const r = prove(tc.N, rows, ev, tc.cell, tc.value);
  assert.equal(r.ok, false);
});

test('负例：关闭 cancellation 开关时公共 verifyDerive 拒绝 N 步骤', () => {
  const tc = CASES[1];
  const ev = tc.clues.map(([c, v]) => clue(c, v));
  const r = mustProve(tc.N, tc.rows, ev, tc.cell, tc.value);
  const step = r.proof.root.steps[0];
  const st = Core.parseRows(tc.N, tc.rows, false);
  const ctxOff = { N: tc.N, n: tc.N * tc.N, clues: r.proof.clues, adj: Core.buildAdj(tc.N), cancellation: false };
  const err = Rules.verifyDerive(ctxOff, step, st, new Map());
  assert.ok(/相消/.test(err || ''), '应提示相消变体开关关闭，实际：' + err);
});

test('校验器不信任发现器：networkCSP 与穷举单格掩码在小网络上一致', () => {
  // 用合成宽组链核对组计数 CSP 与单格枚举对目标的恒定性结论相同。
  const st = Core.parseRows(7, widthRows, false);
  const refs = widthEv;
  const res = C.networkCSP(7, st, refs);
  assert.equal(res.capped, false);
  assert.ok(res.vectors > 0 && res.vectors <= 200);
  const pins = C.extremePins(res);
  assert.ok(pins.some(p => res.groups[p.g].cells.includes(WIDTH_TARGET) && p.val === 1));
  // 单格掩码穷举（union <= 24）独立复核目标恒定为雷
  const union = res.union;
  let targetValues = new Set();
  for (let mask = 0; mask < (1 << union.length); mask++) {
    const board = Int8Array.from(st);
    union.forEach((cell, i) => { if (mask & (1 << i)) board[cell] = 1; });
    let ok = true;
    for (const ref of refs) {
      let s = 0;
      for (const x of Core.buildAdj(7)[ref.cell]) {
        if (board[x] === 1) s += C.sign(7, x);
      }
      if (s !== ref.value && s !== -ref.value) { ok = false; break; }
    }
    if (ok) targetValues.add(board[WIDTH_TARGET]);
  }
  assert.deepEqual([...targetValues], [1]);
});

// ---------- 束搜索极小网络核回归：10725 / 10919 / 7079（extra12 全量短证尾差） ----------
// 三盘 8x8 数据逐字来自真实截图盘面，自包含在本文件，不依赖 /private 审计轨迹；
// 生产代码只从盘面关系找核，不按关卡号或坐标匹配。每个权威核都覆盖多个目标，
// 且删去任意一条线索后所有目标的可行计数域都重新变宽（缺一不可）。
const coreBoards = [
  {
    name: '10725 R2',
    rows: ['........', '....1.0F', '.2....F3', '......1F', '1...3...', '111.....', '...0111.', '1.0..1..'],
    clues: [[12, 1], [14, 0], [17, 2], [23, 3], [30, 1], [32, 1], [36, 3], [40, 1], [41, 1],
      [42, 1], [51, 0], [52, 1], [53, 1], [54, 1], [56, 1], [58, 0], [61, 1]],
    core: [36, 41, 42, 51, 52, 53, 56, 58],
    goals: [[35, 0]],
    entry: [35, 0],
  },
  {
    name: '10919 R1',
    rows: ['.0..0..?', '.0...1..', '........', '.0.2.0.0', '..2.0...', '...0..1.', '....2..?', '.1......'],
    clues: [[1, 0], [4, 0], [9, 0], [13, 1], [25, 0], [27, 2], [29, 0], [31, 0], [34, 2],
      [36, 0], [43, 0], [46, 1], [52, 2], [57, 1]],
    core: [1, 9, 25, 34, 43],
    goals: [[24, 0], [32, 1], [41, 0], [44, 0], [50, 1], [51, 0]],
    entry: [44, 0], // 高负载下最易抖动的目标
  },
  {
    name: '7079 R2',
    rows: ['......2.', '........', '22.0.1..', '........', '0...1.0.', '.......0', '1.?.1...', '1.2..2..'],
    clues: [[6, 2], [16, 2], [17, 2], [19, 0], [21, 1], [32, 0], [36, 1], [38, 0], [47, 0],
      [48, 1], [52, 1], [56, 1], [58, 2], [61, 2]],
    core: [16, 32, 48, 56],
    goals: [[8, 0], [9, 1], [24, 0], [25, 1], [33, 1]],
    entry: [8, 0],
    forbiddenCoreCells: [17], // 17 是直接看见目标的冗余 seed，极小核必须舍弃
  },
];

for (const bd of coreBoards) {
  const ev = bd.clues.map(([cell, value]) => clue(cell, value));
  const valueOf = new Map(bd.clues.map(([cell, value]) => [cell, value]));
  const coreRefs = bd.core.map(cell => ({ cell, value: valueOf.get(cell) }));

  test(`${bd.name}：公共生产入口单卡找到 ${bd.core.length} 线索极小核并通过公共校验`, () => {
    const [cell, value] = bd.entry;
    const r = mustProve(8, bd.rows, ev, cell, value);
    const step = r.proof.root.steps[0];
    assert.equal(step.rule.type, 'n-network-cancel');
    assert.equal(step.rule.clues.length, bd.core.length,
      `应命中 ${bd.core.length} 线索紧凑核，实际 ${step.rule.clues.length}`);
    assert.ok(step.conclusions.some(c => c.cell === cell && c.val === value));
    // finder 在等价核间的具体选择不写死（如 7079 可用 56 或 58 两个四线索核）；
    // 但入口返回的核必须对该目标包含极小：任删一条都不再钉目标。
    const entryRefs = step.rule.clues.map(c => ({ cell: c.cell, value: c.value }));
    assert.equal(targetPinValue(bd.rows, entryRefs, cell), value);
    for (const drop of entryRefs) {
      const trial = entryRefs.filter(c => c.cell !== drop.cell);
      assert.notEqual(targetPinValue(bd.rows, trial, cell), value,
        `入口核删除 ${drop.cell} 后不应仍钉 #${cell}`);
    }
  });

  test(`${bd.name}：权威核一次构造覆盖全部 ${bd.goals.length} 个目标，证书独立重放通过`, () => {
    const st = Core.parseRows(8, bd.rows, false);
    const ctx = { N: 8, clues: coreRefs, total: 26, adj: Core.buildAdj(8), cancellation: true };
    const step = C.networkStep(ctx, st, coreRefs);
    assert.ok(step, '权威核应能构造网络步骤');
    assert.equal(C.verifyStep(ctx, step, st), null);
    for (const [cell, value] of bd.goals) {
      assert.equal(targetPinValue(bd.rows, coreRefs, cell), value,
        `核应把 #${cell} 钉为 ${value}`);
      assert.ok(step.conclusions.some(c => c.cell === cell && c.val === value),
        `证书结论应包含 #${cell}=${value}`);
    }
    for (const forbidden of bd.forbiddenCoreCells || []) {
      assert.ok(!coreRefs.some(r => r.cell === forbidden), `极小核不应含冗余 seed ${forbidden}`);
    }
  });

  test(`${bd.name}：逐条删除 ${bd.core.length} 条核线索后，全部目标都不再被钉死`, () => {
    for (const drop of bd.core) {
      const trial = coreRefs.filter(r => r.cell !== drop);
      for (const [cell, value] of bd.goals) {
        const pin = targetPinValue(bd.rows, trial, cell);
        assert.notEqual(pin, value, `删除线索 ${drop} 后 #${cell} 不应仍钉为 ${value}`);
      }
    }
  });
}

console.log(`\nPASS test_cancellation_network：${passed} 组断言全部通过`);
