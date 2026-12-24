'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const E = require('./engine.js');
const P = require('./snake_proof.js');
const S = require('./snake_core.js');

function boardOf(N, mines) {
  const board = new Uint8Array(N * N);
  for (const cell of mines) board[cell] = 1;
  return board;
}

function boardFromMask(N, mask) {
  return Uint8Array.from({ length: N * N }, (_, i) => (mask >> i) & 1);
}

function satWithBoard(clauses, N, board, variableCount) {
  const solver = new E.SatSolver();
  for (let i = 0; i < variableCount; i++) solver.newVar();
  for (const clause of clauses) solver.addClause(clause);
  for (let i = 0; i < N * N; i++)
    solver.addClause([board[i] ? i + 1 : -(i + 1)]);
  return solver.ok && solver.solve();
}

function assertLiteralsInRange(clauses, variableCount) {
  for (const clause of clauses) {
    for (const literal of clause) {
      assert.ok(Number.isInteger(literal) && literal !== 0, 'literal must be nonzero integer');
      assert.ok(Math.abs(literal) <= variableCount,
        'literal ' + literal + ' exceeds allocated variable ' + variableCount);
    }
  }
}

function hasClause(clauses, expected) {
  return clauses.some(clause =>
    clause.length === expected.length &&
    clause.every((literal, i) => literal === expected[i])
  );
}

/*
 * 仅用于本测试的小型四邻连通编码，验证 addClauses 的注入接口和 SAT 行为。
 * 生产实现由父代理提供，不能把这里的编码当成 engine.js 已经接入。
 *
 * root_v 表示选中的起点雷；R_t[v] 表示 v 是雷且距起点至多 t 步。
 * 固定盘面时，SAT 可满足当且仅当所有雷能从同一个起点沿正交边走到。
 */
function addConnected4ForTest(cls, N, newVar) {
  const n = N * N;
  const x = v => v + 1;
  const root = Array.from({ length: n }, () => newVar());
  cls.push(root.slice());
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++)
      cls.push([-root[i], -root[j]]);
  for (let v = 0; v < n; v++) cls.push([-root[v], x(v)]);

  let previous = root;
  for (let step = 1; step < n; step++) {
    const current = Array.from({ length: n }, () => newVar());
    for (let v = 0; v < n; v++) {
      const neighbors = P.orthNeighbors(N, v);
      cls.push([-current[v], x(v)]);
      cls.push([-current[v], previous[v], ...neighbors.map(u => previous[u])]);
      for (const source of [v, ...neighbors])
        cls.push([-x(v), -previous[source], current[v]]);
    }
    previous = current;
  }
  for (let v = 0; v < n; v++) cls.push([-x(v), previous[v]]);
}

// UMD: browser global imports HintSnakeProof and exports HintSnakeCore.
{
  const source = fs.readFileSync(require.resolve('./snake_core.js'), 'utf8');
  const context = { self: { HintSnakeProof: P } };
  vm.runInNewContext(source, context);
  assert.equal(typeof context.self.HintSnakeCore.check, 'function');
  assert.equal(typeof context.self.HintSnakeCore.addLocalClauses, 'function');
  assert.equal(typeof context.self.HintSnakeCore.addClauses, 'function');
}

// 合法短蛇：L 形 0-1-4，两个端点对角相邻仍合法；无 total 时奇偶路都接受。
{
  const N = 3;
  const oddBoard = boardOf(N, [0, 1, 4]);
  const odd = S.check(oddBoard, N);
  assert.equal(odd.ok, true, JSON.stringify(odd));
  assert.deepEqual(odd.endpoints, [0, 4]);
  assert.deepEqual(S.check(oddBoard, N, 3), odd);
  assert.equal(S.check(oddBoard, N, 2).reason, 'total');
  assert.equal(S.check(oddBoard, N, 4).reason, 'total');
  assert.deepEqual(S.check(Int8Array.from(oddBoard), N), odd);

  const evenBoard = boardOf(N, [0, 1, 4, 5]);
  assert.equal(S.check(evenBoard, N).ok, true);
  assert.equal(S.check(evenBoard, N, 4).ok, true);
  assert.equal(S.check(evenBoard, N, undefined).ok, true);
}

// 局部 CNF 的具体子句形状与端点分配：N=2 的角格没有盘外变量。
{
  let allocated = 4;
  const newVar = () => ++allocated;
  const clauses = [];
  let card = null;
  const addCard = (target, literals, k, allocator) => {
    card = {
      target,
      literals: literals.slice(),
      k,
      allocator,
      allocatedBefore: allocated,
      clausesBefore: target.length,
    };
    E.addEqualsKCard(target, literals, k, allocator);
  };
  S.addLocalClauses(clauses, 2, newVar, addCard);

  // 格 0 的两个正交邻按 orthNeighbors 顺序是格 2、1；盘外位置不出现。
  assert.ok(hasClause(clauses, [-1, 3, 2]));
  assert.ok(hasClause(clauses, [-5, 1]));          // e_0 -> x_0
  assert.ok(hasClause(clauses, [-5, 3, 2]));       // e_0 -> 至少一个雷邻
  assert.ok(hasClause(clauses, [-5, -3, -2]));     // e_0 -> 至多一个雷邻
  assert.ok(hasClause(clauses, [-1, -3, 2, 5]));   // x_0 与唯一雷邻 2 -> e_0
  assert.ok(hasClause(clauses, [-1, -2, 3, 5]));   // x_0 与唯一雷邻 1 -> e_0
  assert.ok(clauses.every(clause => clause.length > 0));

  assert.equal(card.target, clauses);
  assert.equal(card.allocator, newVar);
  assert.equal(card.k, 2);
  assert.deepEqual(card.literals, [5, 6, 7, 8]);
  assert.equal(card.allocatedBefore, 8);
  assert.equal(card.clausesBefore, 4 * 6);
  assertLiteralsInRange(clauses, allocated);
  assert.ok(allocated > 8, 'addEqualsKCard must allocate its own auxiliary variables');
}

// N=3 穷举：只用局部条件时，SAT 恰好对应 inspectSnake 在连通性之前的部分。
{
  const N = 3, n = 9;
  let allocated = n;
  const clauses = [];
  S.addLocalClauses(clauses, N, () => ++allocated, E.addEqualsKCard);
  assertLiteralsInRange(clauses, allocated);

  let localAccepted = 0, completeAccepted = 0;
  for (let mask = 0; mask < (1 << n); mask++) {
    const board = boardFromMask(N, mask);
    const info = S.check(board, N);
    const expectedLocal = info.ok || info.reason === 'connectivity';
    const actualLocal = satWithBoard(clauses, N, board, allocated);
    assert.equal(actualLocal, expectedLocal,
      'local mismatch at mask=' + mask + ' info=' + JSON.stringify(info));
    if (actualLocal) localAccepted++;
    if (info.ok) completeAccepted++;
  }
  assert.ok(localAccepted > 0 && completeAccepted > 0);
}

// 触自己：看似一条折返路径，末格 4 又贴住 1，使格 1 有三个雷邻。
{
  const N = 3;
  const board = boardOf(N, [0, 1, 2, 5, 4]);
  const info = S.check(board, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'degree');
  assert.equal(info.cell, 1);
  assert.equal(info.degree, 3);
}

// 分叉：中心格有四个正交雷邻。
{
  const N = 3;
  const board = boardOf(N, [1, 3, 4, 5, 7]);
  const info = S.check(board, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'degree');
  assert.equal(info.cell, 4);
  assert.equal(info.degree, 4);
}

// 环：四格都已有两个雷邻，端点数为 0，不满足恰有两个端点。
{
  const N = 3;
  const board = boardOf(N, [0, 1, 4, 3]);
  const info = S.check(board, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'endpoints');
  assert.equal(info.count, 0);
}

// 两条断开的小蛇一共有四个端点，局部编码的“恰两个端点”会拒绝它。
{
  const N = 5;
  const board = boardOf(N, [0, 1, 12, 13]);
  const info = S.check(board, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'endpoints');
  assert.equal(info.count, 4);

  let allocated = N * N;
  const clauses = [];
  S.addLocalClauses(clauses, N, () => ++allocated, E.addEqualsKCard);
  assert.equal(satWithBoard(clauses, N, board, allocated), false);
}

// 关键区别：一条短路径加一个独立环仍恰有两个端点，局部编码可满足；
// inspectSnake 判为不连通，注入四邻连通后才拒绝。
{
  const N = 4;
  const board = boardOf(N, [0, 1, 10, 11, 14, 15]);
  let localAllocated = N * N;
  const localClauses = [];
  S.addLocalClauses(localClauses, N, () => ++localAllocated, E.addEqualsKCard);
  assert.equal(satWithBoard(localClauses, N, board, localAllocated), true,
    'short path plus an independent ring must pass local degree/endpoint clauses');

  const info = S.check(board, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'connectivity');

  let fullAllocated = N * N;
  const fullClauses = [];
  S.addClauses(
    fullClauses,
    N,
    () => ++fullAllocated,
    E.addEqualsKCard,
    addConnected4ForTest
  );
  assertLiteralsInRange(fullClauses, fullAllocated);
  assert.equal(satWithBoard(fullClauses, N, board, fullAllocated), false,
    'connected4 injection must reject the disconnected path plus ring');
}

// addClauses 的顺序：先完成局部端点编码，再调用注入的四邻连通 helper。
{
  const N = 3;
  let allocated = N * N;
  const order = [];
  let connectedArgs = null;
  const newVar = () => ++allocated;
  const clauses = [];
  const addCard = (target, literals, k, allocator) => {
    order.push('local-card');
    E.addEqualsKCard(target, literals, k, allocator);
  };
  const addConnected4 = (target, actualN, allocator) => {
    order.push('connected4');
    connectedArgs = { target, actualN, allocator, clausesBefore: target.length };
    addConnected4ForTest(target, actualN, allocator);
  };
  S.addClauses(clauses, N, newVar, addCard, addConnected4);
  assert.deepEqual(order, ['local-card', 'connected4']);
  assert.equal(connectedArgs.target, clauses);
  assert.equal(connectedArgs.actualN, N);
  assert.equal(connectedArgs.allocator, newVar);
  assert.ok(connectedArgs.clausesBefore > 0);
}

// 边界：N=1 没有任何正交邻，不能形成蛇；N=2 穷举局部与完整编码。
{
  assert.equal(S.check(boardOf(1, []), 1).ok, false);
  assert.equal(S.check(boardOf(1, [0]), 1).ok, false);
  let allocated1 = 1;
  const clauses1 = [];
  S.addLocalClauses(clauses1, 1, () => ++allocated1, E.addEqualsKCard);
  assert.ok(hasClause(clauses1, [-1]));
  assert.equal(satWithBoard(clauses1, 1, boardOf(1, []), allocated1), false);
  assert.equal(satWithBoard(clauses1, 1, boardOf(1, [0]), allocated1), false);

  const N = 2;
  let allocated = N * N;
  const clauses = [];
  S.addClauses(
    clauses,
    N,
    () => ++allocated,
    E.addEqualsKCard,
    addConnected4ForTest
  );
  assertLiteralsInRange(clauses, allocated);
  let valid = 0;
  for (let mask = 0; mask < 16; mask++) {
    const board = boardFromMask(N, mask);
    const expected = S.check(board, N).ok;
    const actual = satWithBoard(clauses, N, board, allocated);
    assert.equal(actual, expected, 'N=2 mask=' + mask);
    if (actual) valid++;
  }
  assert.equal(valid, 8); // 4 条两格短蛇 + 4 条三格拐角短蛇
  assert.equal(S.check(boardOf(2, [0, 1]), 2).ok, true);
  assert.equal(S.check(boardOf(2, [0, 3]), 2).ok, false);
}

// 授权总雷数由外部普通约束加入；核心 addClauses 不暗含 total 或颜色奇偶。
{
  const N = 3;
  const board = boardOf(N, [0, 1, 4]);
  let allocated = N * N;
  const newVar = () => ++allocated;
  const clauses = [];
  S.addClauses(clauses, N, newVar, E.addEqualsKCard, addConnected4ForTest);

  const cellLiterals = Array.from({ length: N * N }, (_, i) => i + 1);
  const withAuthorizedTotal = clauses.map(clause => clause.slice());
  E.addEqualsKCard(withAuthorizedTotal, cellLiterals, 3, newVar);
  assert.equal(satWithBoard(withAuthorizedTotal, N, board, allocated), true);
  assert.equal(satWithBoard(withAuthorizedTotal, N, boardOf(N, [0, 1, 4, 5]), allocated), false);

  const wrongTotal = clauses.map(clause => clause.slice());
  E.addEqualsKCard(wrongTotal, cellLiterals, 2, newVar);
  assert.equal(satWithBoard(wrongTotal, N, board, allocated), false);
}

// 参数校验与辅助变量范围。
{
  assert.throws(() => S.check([], 0), /N/);
  assert.throws(() => S.check([], 2.5), /N/);
  assert.throws(() => S.check([0], 2), /board/);
  assert.throws(() => S.check([0, 2, 0, 0], 2), /board\[1\]/);
  assert.throws(() => S.check([0, 0, 0, 0], 2, -1), /total/);
  assert.throws(() => S.check([0, 0, 0, 0], 2, 5), /total/);
  assert.throws(() => S.check([0, 0, 0, 0], 2, 1.5), /total/);

  assert.throws(() => S.addLocalClauses(null, 3, () => 10, E.addEqualsKCard), /cls/);
  assert.throws(() => S.addLocalClauses([], 0, () => 10, E.addEqualsKCard), /N/);
  assert.throws(() => S.addLocalClauses([], 3, null, E.addEqualsKCard), /newVar/);
  assert.throws(() => S.addLocalClauses([], 3, () => 10, null), /addEqualsKCard/);
  assert.throws(() => S.addLocalClauses([], 3, () => 0, E.addEqualsKCard), /positive integer/);
  assert.throws(
    () => S.addLocalClauses([], 3, () => Number.MAX_SAFE_INTEGER + 1, E.addEqualsKCard),
    /positive integer/
  );

  const untouched = [];
  let allocations = 0;
  assert.throws(
    () => S.addClauses(untouched, 3, () => ++allocations, E.addEqualsKCard, null),
    /addConnected4/
  );
  assert.equal(allocations, 0);
  assert.deepEqual(untouched, []);
  assert.throws(() => S.addClauses(null, 3, () => 10, E.addEqualsKCard, addConnected4ForTest), /cls/);
  assert.throws(() => S.addClauses([], 3, null, E.addEqualsKCard, addConnected4ForTest), /newVar/);
  assert.throws(() => S.addClauses([], 3, () => 10, null, addConnected4ForTest), /addEqualsKCard/);
}

console.log('test_snake_core: all assertions passed');
