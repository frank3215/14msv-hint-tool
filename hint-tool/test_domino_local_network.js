'use strict';
// [D] 完整“名额传播”算子 domino-local-network-fill（无 focus）已按产品要求移除。
// 本文件只保留删除契约与仍由原子算子接管的回归：
//   1) 生产队列不得再产出无 focus 的网络传播步；
//   2) 公共校验器拒绝重放无 focus 的完整网络规则；
//   3) 角格结构仍由 domino-corner-support-safe 直接证明。
const assert = require('node:assert/strict');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const P = require('./prover.js');

const clueEv = (cell, value) => ({ kind: 'clue', cell, value });

// 原网络算子的两个代表盘（8481 R9 c2 安全 / 10566 R4 c49 雷）。
const CHAIN_ROWS = [
  '....F.??',
  '...3?4FF',
  '....F.?2',
  '....??10',
  '......10',
  '......??',
  '........',
  '........',
];
const CHAIN_CLUES = [clueEv(11, 3), clueEv(13, 4)];
const CHAIN_TARGET = { cell: 2, value: 0 };

const MINE_ROWS = [
  '........', '........', '........', '........',
  '?.2.....', '113.....', '?.?.....', '........',
];
const MINE_CLUES = [clueEv(34, 2), clueEv(42, 3)];
const MINE_TARGET = { cell: 49, value: 1 };

function ctxFor(N, clues, target, domino = true) {
  return { N, n: N * N, domino, clues, conn: false, adj: Core.buildAdj(N), target, total: null,
    multi: false, liar: false, wall: false };
}

// 1) 队列跑到不动点，任何一步都不得是“无 focus 的完整网络传播”。
function collectQueueTypes(rows, clues, target) {
  const N = rows.length;
  const st = Core.parseRows(N, rows);
  const ctx = ctxFor(N, clues, target);
  const rules = Rules.createLocalRules(ctx);
  const types = [];
  for (let k = 0; k < 80; k++) {
    const step = rules.next(st, false, true);
    if (!step) break;
    types.push(step.rule?.type);
    if (step.rule?.type === 'domino-local-network-fill' && !Number.isInteger(step.rule.focus))
      return { types, illegal: step };
    for (const c of step.conclusions || []) st[c.cell] = c.val;
  }
  return { types, illegal: null };
}

for (const [name, rows, clues, target] of [
  ['8481-R9-c2', CHAIN_ROWS, CHAIN_CLUES, CHAIN_TARGET],
  ['10566-R4-c49', MINE_ROWS, MINE_CLUES, MINE_TARGET],
]) {
  const { illegal, types } = collectQueueTypes(rows, clues, target);
  assert.ok(!illegal, `${name}: 队列不得产出完整名额传播步：${JSON.stringify(types)}`);
}

// 2) 校验器必须拒绝重放无 focus 的完整网络规则（即使字段齐全）。
{
  const N = CHAIN_ROWS.length;
  const st = Core.parseRows(N, CHAIN_ROWS);
  const ctx = ctxFor(N, CHAIN_CLUES, CHAIN_TARGET);
  const fakeStep = {
    kind: 'derive',
    rule: { type: 'domino-local-network-fill', target: 2, region: [2], forcedSafe: [2] },
    conclusions: [{ cell: 2, val: Core.SAFE }],
  };
  const err = Rules.verifyDerive(ctx, fakeStep, st, new Map());
  assert.ok(err && /已移除/.test(err), '无 focus 网络规则应被拒绝：' + err);
}

// 3) 关闭 [D] 时不产出任何 D 步。
{
  const N = CHAIN_ROWS.length;
  const st = Core.parseRows(N, CHAIN_ROWS);
  const ctx = ctxFor(N, CHAIN_CLUES, CHAIN_TARGET, false);
  assert.equal(Rules.createLocalRules(ctx).next(st, false, true), null, '未启用多米诺时不得产出 D 步');
}

// 4) 12812 角格结构仍由更直观的 corner-support 算子直接证明。
{
  const FOLD_ROWS = ['.....', '.....', '..?..', '112..', '??1..'];
  const evidence = [clueEv(15, 1), { kind: 'domino' }];
  const res = P.proveHint(
    { N: 5, rows: FOLD_ROWS, evidence, target: { cell: 0, value: 0 }, domino: true },
    { alternatives: false, preferences: { avoidRefutation: true, avoidArithmetic: true, avoidCases: true, avoidImplications: true } });
  assert.ok(res.ok, 'corner-support 应仍可证明：' + (res.error || ''));
  const types = (res.proof.root.steps || []).map(s => s.rule.type);
  assert.deepEqual(types, ['domino-corner-support-safe']);
}

console.log('test_domino_local_network: deletion contract passed');
