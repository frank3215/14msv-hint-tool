'use strict';
// [X] 十字线变体：区域形状、CNF/checkConstraint 穷举一致、IHS 首轮定格、
// 无 cross 旧行为不变、与其它线索语义互斥、证明入口闸门。
const assert = require('node:assert/strict');
const E = require('./engine.js');
const I = require('./ihs.js');
const Core = require('./proof_core.js');
const P = require('./prover.js');

// ---------- 1. crossRegion 形状 / 边界 / 中心 / 排序去重 ----------
{
  const N = 8;
  assert.deepEqual(E.crossRegion(N, 27, 2), [11, 19, 25, 26, 27, 28, 29, 35, 43], '内部中心 reach=2 应为 9 格');
  assert.deepEqual(E.crossRegion(N, 0, 2), [0, 1, 2, 8, 16], '左上角裁剪后 5 格');
  assert.deepEqual(E.crossRegion(N, 3, 2), [1, 2, 3, 4, 5, 11, 19], '上边沿 7 格');
  assert.deepEqual(E.crossRegion(N, 63, 2), [47, 55, 61, 62, 63], '右下角裁剪');
  assert.deepEqual(E.crossRegion(N, 27, 1), [19, 26, 27, 28, 35], 'reach=1 为 5 格');
  assert.deepEqual(E.crossRegion(1, 0, 2), [0], '1x1 只有中心');

  // 与独立朴素参考实现逐格对比（N=1..9, reach=1..3），并校验严格递增去重。
  const ref = (N, cell, reach) => {
    const r = (cell / N) | 0, c = cell % N, out = new Set();
    for (let d = -reach; d <= reach; d++) {
      for (const [rr, cc] of [[r + d, c], [r, c + d]]) {
        if (rr >= 0 && rr < N && cc >= 0 && cc < N) out.add(rr * N + cc);
      }
    }
    return [...out].sort((a, b) => a - b);
  };
  for (let N = 1; N <= 9; N++) for (let cell = 0; cell < N * N; cell++) for (const reach of [1, 2, 3]) {
    const got = E.crossRegion(N, cell, reach), want = ref(N, cell, reach);
    assert.deepEqual(got, want, `区域不一致 N=${N} cell=${cell} reach=${reach}`);
    assert.equal(new Set(got).size, got.length, '区域必须去重');
    assert.deepEqual(got, [...got].sort((a, b) => a - b), '区域必须排序');
    assert.ok(got.includes(cell), '区域必须包含中心格');
  }
}

// ---------- 2. 小 N：cross CNF 与 checkConstraint 穷举一致 ----------
{
  const N = 3, n = 9, cell = 4; // 中心：十字线 = 第 1 行 + 第 1 列，共 5 格
  const region = E.crossRegion(N, cell, 2);
  assert.deepEqual(region, [1, 3, 4, 5, 7]);
  for (const kind of ['clue', 'cross-clue']) {
    for (let value = 0; value <= 5; value++) {
      const constraint = kind === 'cross-clue'
        ? { kind: 'cross-clue', cell, value, reach: 2 }
        : { kind: 'clue', cell, value, cross: true, reach: 2 };
      const { varCount, enc } = E.encodeConstraints(N, [constraint]);
      for (let mask = 0; mask < (1 << n); mask++) {
        const board = Uint8Array.from({ length: n }, (_, i) => (mask >> i) & 1);
        const expected = E.checkConstraint(constraint, board, N);
        const s = new E.SatSolver();
        for (let i = 0; i < varCount; i++) s.newVar();
        for (let i = 0; i < n; i++) s.addClause([board[i] ? i + 1 : -(i + 1)]);
        for (const cl of enc[0]) s.addClause(cl);
        const sat = s.ok && s.solve();
        assert.equal(sat, expected, `CNF/check 不一致 kind=${kind} v=${value} mask=${mask}`);
      }
    }
  }
  // 对角格在八邻域内但不在十字线上；距离两格的轴臂则相反。
  const board = new Uint8Array(9);
  board[0] = 1; // (0,0) 是中心 (1,1) 的对角邻格
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 4, value: 0, cross: true }, board, N), true);
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 4, value: 1, cross: true }, board, N), false);
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 4, value: 1 }, board, N), true);
  const board2 = new Uint8Array(9);
  board2[0] = 1; // 对边界线索 (2,0) 而言，(0,0) 是距离 2 的竖臂，普通邻域看不到
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 6, value: 0 }, board2, 3), true);
  assert.equal(E.checkConstraint({ kind: 'clue', cell: 6, value: 0, cross: true }, board2, 3), false);
}

// ---------- 3. 10004 首轮 R1：cell16 的 0 十字线定 6 个目标格全空 ----------
{
  const rows = ['........', '........', '0.......', '........', '........', '........', '...443..', '.....2..'];
  const six = [0, 8, 17, 18, 24, 32];
  const region16 = E.crossRegion(8, 16, 2);
  assert.deepEqual(region16, [0, 8, 16, 17, 18, 24, 32]);

  const out = I.computeHintsJs(8, rows, { cross: true, conn: false, propagator: true });
  assert.ok(!out.err, out.err);
  const backbone = new Map(out.backbone.map(b => [b.cell, b.value]));
  for (const cell of six) assert.equal(backbone.get(cell), 0, `R1 十字线 0 应定格 ${cell} 为空`);
  const h0 = out.hints.find(h => h.cell === 0);
  assert.ok(h0, 'cell0 应有最小证据提示');
  assert.equal(h0.value, 0);
  assert.deepEqual(h0.evidence, [0], 'cell0 的最小证据应只有 cands[0]=clue:16:0');

  // 对照：无 cross 时 clue16 的普通八邻域不含 cell0，cell0 不被该线索定空。
  const plain = I.computeHintsJs(8, rows, { conn: false, propagator: true });
  assert.ok(!plain.err, plain.err);
  const plainBackbone = new Map(plain.backbone.map(b => [b.cell, b.value]));
  assert.notEqual(plainBackbone.get(0), 0, '旧八邻域语义下 cell0 不应被 clue16 定空');
}

// ---------- 4. 小棋盘 IHS 对照：cross 把距离两格的臂也定空 ----------
{
  const rows = ['.....', '.....', '0....', '.....', '.....']; // clue@10=(2,0)
  const crossOut = I.computeHintsJs(5, rows, { cross: true, conn: false });
  assert.ok(!crossOut.err, crossOut.err);
  const cb = new Map(crossOut.backbone.map(b => [b.cell, b.value]));
  for (const cell of [0, 5, 10, 11, 12, 15, 20]) {
    if (cell === 10) continue; // 线索格本身是已知安全事实，不在 backbone
    assert.equal(cb.get(cell), 0, `cross 区域格 ${cell} 应定空`);
  }
  const plainOut = I.computeHintsJs(5, rows, { conn: false });
  assert.ok(!plainOut.err, plainOut.err);
  const pb = new Map(plainOut.backbone.map(b => [b.cell, b.value]));
  assert.notEqual(pb.get(0), 0, '普通邻域不含 (0,0)，cell0 不应定空');
  assert.equal(pb.get(5), 0, '普通邻域 (1,0) 仍应定空');
}

// ---------- 5. 互斥 ----------
{
  const rows = ['........', '........', '0.......', '........', '........', '........', '........', '........'];
  for (const bad of [{ multi: true }, { liar: true }, { wall: true }, { cancellation: true }, { domino: true }]) {
    assert.throws(() => I.buildCtx(8, rows, { cross: true, conn: false, ...bad }), /\[X\]/, `ihs 互斥应报错: ${JSON.stringify(bad)}`);
  }
  assert.throws(() => E.encodeConstraints(8, [{ kind: 'clue', cell: 16, value: 0, cross: true, liar: true }]), /\[X\]/);
  assert.throws(() => E.encodeConstraints(8, [{ kind: 'clue', cell: 16, value: 0, cross: true }, { kind: 'domino' }]), /\[X\]/);
  for (const bad of [{ multi: true }, { cancellation: true }, { domino: true }]) {
    const res = P.proveHint({ N: 8, rows, evidence: [{ kind: 'clue', cell: 16, value: 0 }, { kind: 'cross' }], cross: true, target: { cell: 0, value: 0 }, ...bad });
    assert.equal(res.ok, false);
    assert.match(res.error, /不能与/);
  }
  assert.ok(E.ruleFlags.includes('cross'), 'ruleFlags 含 cross');
}

// ---------- 6. 证明入口：X 算子已接入，SAT 仅预检，绝不产出旧八邻域伪证 ----------
{
  const rows = ['........', '........', '0.......', '........', '........', '........', '...443..', '.....2..'];
  const input = { N: 8, rows, evidence: [{ kind: 'clue', cell: 16, value: 0 }, { kind: 'cross', shape: 'plus-line', reach: 2 }], target: { cell: 0, value: 0 } };
  const r1 = P.proveHint(input);
  assert.equal(r1.ok, true, r1.error);
  assert.equal(r1.proof.mode, 'direct');
  assert.equal(r1.proof.root.steps[0].rule.type, 'x-clue-fill');
  const checked = P.verifyProof(r1.proof);
  assert.equal(checked.ok, true, checked.errors.join('；'));
  // 仅凭 input.cross 也能识别并出证
  const r2 = P.proveHint({ ...input, cross: true, evidence: [{ kind: 'clue', cell: 16, value: 0 }] });
  assert.equal(r2.ok, true, r2.error);
  assert.equal(r2.proof.root.steps[0].rule.type, 'x-clue-fill');
  // 目标在 cross 语义下不是结论时，SAT 反例优先报错（而不是伪证）
  const r3 = P.proveHint({ ...input, target: { cell: 0, value: 1 } });
  assert.equal(r3.ok, false);
  assert.match(r3.error, /反例|矛盾/);
  // 无 cross 的旧路径不被 X 算子污染：普通八邻域盘仍走旧搜索（这里只校验不出现 x-* 规则）。
  const plain = P.proveHint({ N: 3, rows: ['1..', '...', '...'], evidence: [{ kind: 'clue', cell: 0, value: 1 }], target: { cell: 1, value: 0 } });
  if (plain.ok) assert.ok(!JSON.stringify(plain.proof.root).includes('x-clue-fill'));
}

// ---------- 7. 证据校验：cross 允许最大 9，旧语义最大 8 ----------
{
  const rows = Array.from({ length: 8 }, () => '........');
  rows[2] = '?.......'; // cell16 为已知安全的问号，跳过盘面数字比对
  const facts = Core.parseRows(8, rows);
  assert.equal(Core.clueEvidenceError(8, rows, facts, [{ cell: 16, value: 9 }], false, false, false, false, true), null);
  assert.ok(Core.clueEvidenceError(8, rows, facts, [{ cell: 16, value: 10 }], false, false, false, false, true));
  assert.ok(Core.clueEvidenceError(8, rows, facts, [{ cell: 16, value: 9 }], false, false, false, false, false));
}

console.log('PASS: crossRegion 形状/边界、CNF-穷举一致性、10004-R1 六格定空、旧行为对照、互斥与证明入口已接入');
