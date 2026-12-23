'use strict';
// [D] 多米诺规则专项：语义判定、CNF 等价、IHS forced cell、证明上下文携带。
const assert = require('node:assert/strict');
const E = require('./engine.js');
const I = require('./ihs.js');
const P = require('./prover.js');

const N = 4;
const board = mines => {
  const b = new Uint8Array(N * N);
  for (const [r, c] of mines) b[r * N + c] = 1;
  return b;
};
const check = (mines, size = N) => E.checkConstraint({ kind: 'domino' }, board(mines), size);
const idx = (r, c) => r * N + c;

// ---- 合法布局 ----
assert.equal(check([[0, 0], [0, 1]]), true, '横多米诺合法');
assert.equal(check([[0, 0], [1, 0]]), true, '竖多米诺合法');
assert.equal(check([[0, 0], [0, 1], [1, 2], [1, 3]]), true, '斜向接触的两个多米诺合法');
assert.equal(check([[0, 0], [0, 1]], 2), true, '角格边界横多米诺合法');
assert.equal(check([[0, 3], [1, 3]]), true, '右边界竖多米诺合法');
// 边界只计板内邻格：角上两颗雷配对即可
assert.equal(E.checkDomino(board([[3, 3], [3, 2]]), N), true);

// ---- 非法布局 ----
assert.equal(check([[1, 1]]), false, '孤立雷拒绝');
assert.equal(check([[0, 0], [0, 1], [0, 2]]), false, '三雷直线拒绝');
// L 形：中间雷有两个正交邻雷（两邻不共线）
assert.equal(check([[1, 1], [0, 1], [1, 0]]), false, '中间雷有两个正交邻雷拒绝');
// 两个多米诺正交相邻（2x2 全雷）：每颗雷有两个正交邻雷
assert.equal(check([[0, 0], [0, 1], [1, 0], [1, 1]]), false, '两个多米诺正交相邻拒绝');
// 长竖段
assert.equal(check([[0, 1], [1, 1], [2, 1]]), false, '三雷竖线拒绝');
// 配对正确但另有一颗孤立雷
assert.equal(check([[0, 0], [0, 1], [3, 3]]), false, '合法多米诺外的孤立雷拒绝');

// ---- checkConstraint 入口与 ruleFlags ----
assert.equal(E.checkConstraint({ kind: 'domino' }, board([[0, 0], [0, 1]]), N), true);
assert.ok(E.ruleFlags.includes('domino'), 'ruleFlags 含 domino');
assert.equal(Array.isArray(E.dominoClauses(N)), true);

// ---- CNF 与 checkDomino 在 N=3 全部 512 种盘面上等价 ----
{
  const size = 3, n = size * size;
  const { varCount, enc } = E.encodeConstraints(size, [{ kind: 'domino' }]);
  assert.equal(varCount, n, 'domino 编码不需要新变量');
  const clauses = enc[0];
  let mismatches = 0;
  for (let mask = 0; mask < (1 << n); mask++) {
    const b = Uint8Array.from({ length: n }, (_, i) => (mask >> i) & 1);
    const expect = E.checkDomino(b, size);
    const s = new E.SatSolver();
    for (let i = 0; i < varCount; i++) s.newVar();
    for (let i = 0; i < n; i++) s.addClause([b[i] ? i + 1 : -(i + 1)]);
    for (const cl of clauses) s.addClause(cl);
    const sat = !!(s.ok && s.solve());
    if (sat !== expect) {
      mismatches++;
      if (mismatches <= 5) console.log('CNF mismatch', mask.toString(2), 'check=', expect, 'sat=', sat);
    }
  }
  assert.equal(mismatches, 0, 'N=3 穷举 CNF/checkDomino 不一致数应为 0');
}

// ---- IHS：2x2 单 F，D 唯一强制右下角安全 ----
{
  const rows = ['F.', '..'];
  const out = I.computeHintsJs(2, rows, { conn: false, domino: true, propagator: true });
  assert.equal(out.err, undefined);
  assert.deepEqual(out.backbone, [{ cell: 3, value: 0 }], 'D 应强制 (1,1) 安全');
  assert.ok(out.hints.some(h => h.cell === 3 && h.value === 0), '应给出 cell3=0 提示');
  // checkCandidate 能识别 domino kind
  assert.equal(I.checkCandidate({ kind: 'domino' }, Uint8Array.of(1, 1, 0, 0), 2), true);
  assert.equal(I.checkCandidate({ kind: 'domino' }, Uint8Array.of(1, 0, 0, 0), 2), false);
  // 未开启 domino 时不施加该约束：同样盘面在无 D 下 cell3 不被强制
  const plain = I.computeHintsJs(2, rows, { conn: false, propagator: true });
  assert.ok(!plain.backbone.some(h => h.cell === 3), '无 D 时不应强制 cell3');
}

// ---- SAT 预检必须包含 D：F 的四邻全部固定安全 => F 无法配对，矛盾 ----
{
  const input = {
    N: 3,
    rows: ['.?.', '?F?', '.?.'],
    evidence: [{ kind: 'domino' }],
    target: { cell: 0, value: 0 },
  };
  const res = P.proveHint(input);
  assert.equal(res.ok, false);
  assert.match(res.error, /矛盾/, '四邻皆安全的 F 应使 D 预检判矛盾，实际：' + res.error);
}

// ---- proof 对象携带 domino，verifyProof 在 ctx.domino 下重放且不拒未知字段 ----
{
  // 角线索 1：两邻为已知安全 ?，故中心格必雷；该结论不依赖 D，但 D 同时开启
  const rows = ['1??', '?..', '...'];
  const input = {
    N: 3, rows, domino: true,
    evidence: [{ kind: 'clue', cell: 0, value: 1 }, { kind: 'domino' }],
    target: { cell: 4, value: 1 },
  };
  const res = P.proveHint(input);
  assert.ok(res.ok, '应找到普通计数证明：' + res.error);
  assert.equal(res.proof.domino, true, 'proof 保留 domino');
  const checked = P.verifyProof(res.proof);
  assert.ok(checked.ok, '携带 domino 的证明应重放通过：' + checked.errors.join('；'));
  // 证据里只有 kind:'domino' 时也能识别
  const res2 = P.proveHint({ ...input, domino: undefined });
  assert.ok(res2.ok, 'evidence domino 应等价于 input.domino：' + res2.error);
  // 未知字段不得导致校验失败
  const weird = { ...res.proof, futureRule: { hello: [1, 2] }, domino: true };
  assert.ok(P.verifyProof(weird).ok, '未知字段不应使校验失败');
}

console.log('test_domino_rule: all assertions passed');
