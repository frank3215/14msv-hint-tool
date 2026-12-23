'use strict';
const assert = require('node:assert/strict');
const S = require('./snake_proof.js');

const N = 5;
const UNK = S.UNK, SAFE = S.SAFE, MINE = S.MINE;
const pathMines = [0, 1, 6, 7, 8, 13];

function stateWith(mines = [], safe = []) {
  const st = Array(N * N).fill(UNK);
  for (const c of safe) st[c] = SAFE;
  for (const c of mines) st[c] = MINE;
  return st;
}

// 合法蛇形：0-1-6-7-8-13。
{
  const st = stateWith(pathMines, Array.from({ length: N * N }, (_, i) => i).filter(i => !pathMines.includes(i)));
  const info = S.inspectSnake(st, N, { total: pathMines.length });
  assert.equal(info.ok, true, JSON.stringify(info));
  assert.deepEqual(info.endpoints, [0, 13]);
}

// 度数 3 非法。
{
  const mines = [...pathMines, 2];
  const st = stateWith(mines);
  const info = S.inspectSnake(st, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'degree');
}

// 只有一个端点（环）非法。
{
  const st = stateWith([0, 1, 5, 6]);
  const info = S.inspectSnake(st, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'endpoints');
}

// 两条断开的路径会产生四个端点，先被端点约束拒绝。
{
  const st = stateWith([0, 1, 6, 7, 18, 19]);
  const info = S.inspectSnake(st, N);
  assert.equal(info.ok, false);
  assert.equal(info.reason, 'endpoints');
}

// 奇偶端点约束。
{
  const st = stateWith(pathMines, Array.from({ length: N * N }, (_, i) => i).filter(i => !pathMines.includes(i)));
  const even = S.inspectSnake(st, N, { total: 6 });
  assert.equal(even.ok, true, JSON.stringify(even));
  const oddPath = [0, 1, 6, 7, 8, 13, 14]; // 7 颗，端点 0 偶、14 偶
  const stOdd = stateWith(oddPath, Array.from({ length: N * N }, (_, i) => i).filter(i => !oddPath.includes(i)));
  const odd = S.inspectSnake(stOdd, N, { total: 7 });
  assert.equal(odd.ok, true, JSON.stringify(odd));
}

// 线索 0：所有未知邻格为空。
{
  const st = stateWith([], []);
  const clue = { cell: 12, value: 0 };
  const steps = S.findDirectSteps(st, N, [clue], { cell: 0, value: SAFE });
  const step = steps.find(s => s.rule.type === 'snake-clue-fill');
  assert.ok(step);
  assert.equal(step.conclusions.length, 8);
  assert.equal(S.verifyStep(st, N, [clue], step), null);
}

// 孤旗唯一未知搭档必雷。
{
  const st = stateWith([0], [5]);
  const step = S.findDirectSteps(st, N, [], { cell: 1, value: MINE })
    .find(s => s.rule.type === 'snake-partner-mine');
  assert.ok(step);
  assert.equal(step.rule.partner, 1);
  assert.equal(S.verifyStep(st, N, [], step), null);

  const tampered = JSON.parse(JSON.stringify(step));
  tampered.rule.partner = 3;
  assert.ok(S.verifyStep(st, N, [], tampered));
}

// 已有两个雷邻的蛇格，其余未知邻必须为空。
{
  const st = stateWith([12, 11, 13], [17]);
  const step = S.findDirectSteps(st, N, [])
    .find(s => s.rule.type === 'snake-degree-cap-safe');
  assert.ok(step);
  assert.deepEqual(step.rule.cells, [7]);
  assert.equal(S.verifyStep(st, N, [], step), null);

  const bad = JSON.parse(JSON.stringify(step));
  bad.conclusions[0].val = MINE;
  assert.ok(S.verifyStep(st, N, [], bad));
}

console.log('test_snake_proof: all assertions passed');
