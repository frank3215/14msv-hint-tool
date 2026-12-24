'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const Eye = require('./eye_core.js');
const E = require('./engine.js');

function boardWith(N, mines) {
  const board = new Uint8Array(N * N);
  for (const cell of mines) board[cell] = 1;
  return board;
}

function satForBoard(N, board, cell, value, includeClueSafe = true) {
  let varCount = N * N;
  const newVar = () => ++varCount;
  const clauses = [];
  if (includeClueSafe) clauses.push([-(cell + 1)]);
  Eye.addClue(clauses, N, cell, value, newVar, E.addEqualsKCard);

  const sat = new E.SatSolver();
  for (let i = 0; i < varCount; i++) sat.newVar();
  for (const clause of clauses) sat.addClause(clause);
  for (let i = 0; i < N * N; i++)
    sat.addClause([board[i] ? i + 1 : -(i + 1)]);
  return sat.ok && sat.solve();
}

// ---------- UMD and API ----------
{
  assert.deepEqual(Object.keys(Eye).sort(), ['addClue', 'clue', 'domain', 'rays']);
  const source = fs.readFileSync(path.join(__dirname, 'eye_core.js'), 'utf8');
  const sandbox = {};
  sandbox.self = sandbox;
  vm.runInNewContext(source, sandbox, { filename: 'eye_core.js' });
  assert.deepEqual(
    Object.keys(sandbox.HintEyeCore).sort(),
    ['addClue', 'clue', 'domain', 'rays']
  );
  assert.equal(sandbox.HintEyeCore.clue(boardWith(1, []), 1, 0), 1);
}

// ---------- Four-direction rays: N=1, corners, edge, center ----------
{
  assert.deepEqual(Eye.rays(1, 0), [[], [], [], []]);
  assert.deepEqual(Eye.rays(5, 0), [[], [], [5, 10, 15, 20], [1, 2, 3, 4]]);
  assert.deepEqual(Eye.rays(5, 4), [[], [3, 2, 1, 0], [9, 14, 19, 24], []]);
  assert.deepEqual(Eye.rays(5, 24), [[19, 14, 9, 4], [23, 22, 21, 20], [], []]);
  assert.deepEqual(Eye.rays(5, 2), [[], [1, 0], [7, 12, 17, 22], [3, 4]]);
  assert.deepEqual(Eye.rays(5, 12), [[7, 2], [11, 10], [17, 22], [13, 14]]);

  for (let cell = 0; cell < 25; cell++) {
    const rs = Eye.rays(5, cell);
    assert.equal(rs.length, 4);
    assert.equal(rs.reduce((sum, ray) => sum + ray.length, 0), 8);
    const seen = new Set(rs.flat());
    assert.equal(seen.size, 8);
    assert.ok(!seen.has(cell));
  }
}

// ---------- Complete-board clue semantics ----------
{
  const N = 5;
  assert.equal(Eye.clue(boardWith(N, []), N, 0), 9);  // corner, edge truncation
  assert.equal(Eye.clue(boardWith(N, []), N, 2), 9);  // edge
  assert.equal(Eye.clue(boardWith(N, []), N, 12), 9); // center

  // N=7 center (3,3): rays are up [17,10,3], left [23,22,21],
  // down [31,38,45], right [25,26,27].
  const M = 7, cell = 24;
  const baseMines = [10, 3, 23, 21, 26, 27];
  const boardA = boardWith(M, baseMines);
  const boardB = boardWith(M, [10, 23, 26, 4, 5, 48]); // changes lie after stops
  assert.equal(Eye.clue(boardA, M, cell), 6);
  assert.equal(Eye.clue(boardB, M, cell), 6);

  // The first mine ends a ray; removing it exposes one more safe cell.
  const boardC = boardWith(M, [3, 23, 21, 26, 27]);
  assert.equal(Eye.clue(boardC, M, cell), 7);

  // [E] is the four-ray total including self, not [E'] (the absolute
  // horizontal/vertical visible difference).
  const visible = Eye.rays(M, cell).map(ray => {
    let count = 0;
    while (count < ray.length && boardA[ray[count]] === 0) count++;
    return count;
  });
  assert.deepEqual(visible, [1, 0, 3, 1]);
  const cave2 = Math.abs((1 + visible[1] + visible[3]) - (1 + visible[0] + visible[2]));
  assert.equal(cave2, 3);
  assert.notEqual(Eye.clue(boardA, M, cell), cave2);
}

// ---------- domain: no rays, range, edges, and known-state limits ----------
{
  assert.deepEqual(Eye.domain(1, 0, 1, [-1]), [[0, 0, 0, 0]]);
  assert.deepEqual(
    Eye.domain(5, 12, 3, new Int8Array(25).fill(-1)).length,
    10
  );
  assert.deepEqual(
    Eye.domain(5, 12, 9, new Int8Array(25).fill(-1)),
    [[2, 2, 2, 2]]
  );
  assert.deepEqual(
    Eye.domain(5, 0, 9, new Int8Array(25).fill(-1)),
    [[0, 0, 4, 4]]
  );

  for (const tuple of Eye.domain(5, 12, 3, new Int8Array(25).fill(-1))) {
    assert.equal(tuple.length, 4);
    assert.equal(tuple.reduce((a, b) => a + b, 0), 2);
    assert.ok(tuple.every(len => len >= 0 && len <= 2));
  }

  // Corner cell 0 rays: down [5,10,15,20], right [1,2,3,4].
  // Known safe 1 and 5 force a visible cell; known mines at 10 and 3 cap the
  // rays. Known cells after those mines must not change the domain.
  const st = new Int8Array(25).fill(-1);
  st[0] = 0;
  st[1] = 0;
  st[3] = 1;
  st[4] = 0;
  st[5] = 0;
  st[10] = 1;
  st[15] = 0;
  st[20] = 0;
  assert.deepEqual(Eye.domain(5, 0, 1, st), []);
  assert.deepEqual(Eye.domain(5, 0, 3, st), [[0, 0, 1, 1]]);
  assert.deepEqual(Eye.domain(5, 0, 4, st), [[0, 0, 1, 2]]);
  assert.deepEqual(Eye.domain(5, 0, 5, st), []);

  const changedAfterMines = Int8Array.from(st);
  changedAfterMines[4] = 1;
  changedAfterMines[15] = 1;
  changedAfterMines[20] = 1;
  for (let value = 1; value <= 9; value++)
    assert.deepEqual(
      Eye.domain(5, 0, value, changedAfterMines),
      Eye.domain(5, 0, value, st)
    );

  // A ray cannot stop on a known safe cell. For N=3 corner 0, both right-ray
  // cells are known safe, so value 2 (one visible cell) is impossible.
  const blockedStop = new Int8Array(9).fill(-1);
  blockedStop[0] = 0;
  blockedStop[1] = 0;
  blockedStop[2] = 0;
  assert.deepEqual(Eye.domain(3, 0, 2, blockedStop), []);
  assert.deepEqual(Eye.domain(3, 0, 3, blockedStop), [[0, 0, 0, 2]]);

  // A known mine as the first ray cell fixes that direction to length zero.
  const firstMine = new Int8Array(9).fill(-1);
  firstMine[0] = 0;
  firstMine[3] = 1;
  firstMine[6] = 0;
  const sameAfterMine = Int8Array.from(firstMine);
  sameAfterMine[6] = 1;
  assert.deepEqual(Eye.domain(3, 0, 1, firstMine), [[0, 0, 0, 0]]);
  assert.deepEqual(
    Eye.domain(3, 0, 1, sameAfterMine),
    Eye.domain(3, 0, 1, firstMine)
  );
}

// The production domain projects length tuples directly. As a small test
// oracle, enumerate complete 3x3 boards consistent with one known state and
// compare their visible tuples with domain's projection.
{
  const N = 3, cell = 0;
  const st = new Int8Array(9).fill(-1);
  st[0] = 0;
  st[1] = 0;
  st[3] = 1;
  const unknown = [];
  for (let i = 0; i < 9; i++) if (st[i] === -1) unknown.push(i);
  const expected = new Map();

  for (let mask = 0; mask < (1 << unknown.length); mask++) {
    const board = new Uint8Array(9);
    for (let i = 0; i < 9; i++) if (st[i] === 1) board[i] = 1;
    for (let j = 0; j < unknown.length; j++)
      if (mask & (1 << j)) board[unknown[j]] = 1;
    const tuple = Eye.rays(N, cell).map(ray => {
      let visible = 0;
      while (visible < ray.length && board[ray[visible]] === 0) visible++;
      return visible;
    });
    const value = 1 + tuple.reduce((a, b) => a + b, 0);
    if (!expected.has(value)) expected.set(value, new Set());
    expected.get(value).add(tuple.join(','));
  }

  for (let value = 1; value <= 2 * N - 1; value++) {
    const fromBoards = [...(expected.get(value) || [])].sort();
    const fromDomain = Eye.domain(N, cell, value, st)
      .map(tuple => tuple.join(','))
      .sort();
    assert.deepEqual(fromDomain, fromBoards);
  }
}

// ---------- Prefix CNF structure and injected counter ----------
{
  let allocated = 0;
  let calls = 0;
  let prefixClauses = 0;
  let cardArgs = null;
  const newVar = () => ++allocated;
  const clauses = [];
  const addEqualsKCard = (cls, literals, k, allocator) => {
    calls++;
    prefixClauses = cls.length;
    cardArgs = {
      cls,
      literals: literals.slice(),
      k,
      allocator,
      allocatedBefore: allocated
    };
    E.addEqualsKCard(cls, literals, k, allocator);
  };

  Eye.addClue(clauses, 5, 2, 5, newVar, addEqualsKCard);
  assert.equal(calls, 1);
  assert.equal(cardArgs.cls, clauses);
  assert.equal(cardArgs.allocator, newVar);
  assert.equal(cardArgs.literals.length, 8); // 2 * (5 - 1) prefix vars
  assert.equal(cardArgs.k, 4);
  assert.equal(cardArgs.allocatedBefore, 8);
  assert.equal(prefixClauses, 21); // three nonempty rays: sum(3*len-1)

  let n1Alloc = 0, n1Card = null;
  const n1Clauses = [];
  Eye.addClue(n1Clauses, 1, 0, 1, () => ++n1Alloc, (cls, literals, k) => {
    n1Card = { len: literals.length, k, clauses: cls.length };
  });
  assert.deepEqual(n1Card, { len: 0, k: 0, clauses: 0 });
  assert.equal(n1Alloc, 0);
}

// ---------- SAT: same representative board, only the true count is SAT ----------
{
  const N = 7, cell = 24;
  const board = boardWith(N, [10, 3, 23, 21, 26, 27]);
  const actual = Eye.clue(board, N, cell);
  assert.equal(actual, 6);
  const results = [];
  for (let value = 1; value <= 2 * N - 1; value++)
    results.push(satForBoard(N, board, cell, value));
  assert.equal(results[actual - 1], true);
  assert.equal(results.filter(Boolean).length, 1);
  for (let value = 1; value <= 2 * N - 1; value++)
    assert.equal(results[value - 1], value === actual);
}

// ---------- SAT cross-validation of prefix CNF against the real clue() ----------
{
  let checks = 0;
  const exhaustive = (N, cells) => {
    for (const cell of cells) {
      for (let mask = 0; mask < (1 << (N * N)); mask++) {
        const board = Uint8Array.from(
          { length: N * N },
          (_, i) => (mask >> i) & 1
        );
        if (board[cell] !== 0) continue; // clue cells are known safe
        const actual = Eye.clue(board, N, cell);
        for (let value = 1; value <= 2 * N - 1; value++) {
          assert.equal(
            satForBoard(N, board, cell, value),
            actual === value,
            `N=${N} cell=${cell} mask=${mask} value=${value} actual=${actual}`
          );
          checks++;
        }
      }
    }
  };
  exhaustive(2, [0, 1, 2, 3]);
  exhaustive(3, [4]);
  assert.equal(checks, 96 + 1280);
}

// addClue follows engine.encodeConstraints: board facts stay outside the clue
// encoder. A caller carrying the clue cell as known safe adds [-(cell+1)].
{
  const N = 5, cell = 0;
  const safeOrigin = boardWith(N, [5, 2]);
  const actual = Eye.clue(safeOrigin, N, cell);
  const mineOrigin = Uint8Array.from(safeOrigin);
  mineOrigin[cell] = 1;
  assert.equal(satForBoard(N, safeOrigin, cell, actual, true), true);
  assert.equal(satForBoard(N, mineOrigin, cell, actual, false), true);
  assert.equal(satForBoard(N, mineOrigin, cell, actual, true), false);
  assert.equal(satForBoard(1, Uint8Array.of(0), 0, 1, true), true);
}

// ---------- Parameter checks ----------
{
  assert.throws(() => Eye.rays(0, 0), /N/);
  assert.throws(() => Eye.rays(2.5, 0), /N/);
  assert.throws(() => Eye.rays(3, -1), /cell/);
  assert.throws(() => Eye.rays(3, 9), /cell/);
  assert.throws(() => Eye.rays(3, 1.5), /cell/);

  assert.throws(() => Eye.clue([0], 2, 0), /board/);
  assert.throws(() => Eye.clue([0, 2, 0, 0], 2, 0), /board\[1\]/);
  assert.throws(() => Eye.clue(new Uint8Array(4), 2, 4), /cell/);

  const st = new Int8Array(9).fill(-1);
  assert.throws(() => Eye.domain(3, 0, 0, st), /value/);
  assert.throws(() => Eye.domain(3, 0, 6, st), /value/);
  assert.throws(() => Eye.domain(3, 0, 1.5, st), /value/);
  assert.throws(() => Eye.domain(3, 0, 1, new Int8Array(8)), /st/);
  const badState = Int8Array.from(st);
  badState[4] = 2;
  assert.throws(() => Eye.domain(3, 0, 1, badState), /st\[4\]/);

  assert.throws(
    () => Eye.addClue(null, 3, 0, 1, () => 10, E.addEqualsKCard),
    /cls/
  );
  assert.throws(
    () => Eye.addClue([], 3, 0, 1, null, E.addEqualsKCard),
    /newVar/
  );
  assert.throws(
    () => Eye.addClue([], 3, 0, 1, () => 10, null),
    /addEqualsKCard/
  );
  assert.throws(
    () => Eye.addClue([], 3, 0, 1, () => 0, E.addEqualsKCard),
    /positive integer/
  );
  assert.throws(
    () => Eye.addClue([], 3, 0, 6, () => 10, E.addEqualsKCard),
    /value/
  );
}

console.log(
  'PASS: [E] rays/clue/domain, linear prefix CNF, and 1376 SAT equivalence checks'
);
