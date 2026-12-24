'use strict';

const assert = require('node:assert/strict');
const P = require('./wall2_core.js');

const CLOCKWISE = [
  [-1, -1], [-1, 0], [-1, 1], [0, 1],
  [1, 1], [1, 0], [1, -1], [0, -1],
];

function boardOf(N, mines = []) {
  const board = new Uint8Array(N * N);
  for (const cell of mines) board[cell] = 1;
  return board;
}

// Independent reading from board coordinates and the circular definition.
function readingOfBoard(N, cell, board) {
  const r = Math.floor(cell / N), c = cell % N;
  const bits = CLOCKWISE.map(([dr, dc]) => {
    const rr = r + dr, cc = c + dc;
    if (rr < 0 || rr >= N || cc < 0 || cc >= N) return false;
    const value = board[rr * N + cc];
    return value === 1 || value === true;
  });
  if (!bits.some(Boolean)) return 0;
  let runs = 0;
  for (let k = 0; k < 8; k++) {
    if (bits[k] && !bits[(k + 7) & 7]) runs++;
  }
  return runs || 1;
}

function clauseHolds(clause, board) {
  for (const literal of clause) {
    const cell = Math.abs(literal) - 1;
    const required = literal > 0 ? 1 : 0;
    if (board[cell] === required) return true;
  }
  return false;
}

function cnfHolds(clauses, board) {
  return clauses.every(clause => clauseHolds(clause, board));
}

function assertClauseShape(clauses, N, inBoardRing) {
  const expectedCells = new Set(inBoardRing.filter(cell => cell >= 0));
  const keys = new Set();
  for (const clause of clauses) {
    assert.ok(Array.isArray(clause));
    const usedVariables = new Set();
    for (const literal of clause) {
      assert.ok(Number.isInteger(literal) && literal !== 0);
      const cell = Math.abs(literal) - 1;
      assert.ok(cell >= 0 && cell < N * N);
      assert.ok(expectedCells.has(cell), '非环上格不能出现在 P 的 CNF 中');
      assert.ok(!usedVariables.has(cell), '同一条子句不能重复边界变量');
      usedVariables.add(cell);
    }
    const key = clause.slice().sort((a, b) => a - b).join(',');
    assert.ok(!keys.has(key), '边界裁剪不能生成重复的完整赋值子句');
    keys.add(key);
  }
}

// ring: clockwise order, square grid, and -1 for every off-board slot.
assert.deepEqual(P.ring(3, 4), [0, 1, 2, 5, 8, 7, 6, 3]);
assert.deepEqual(P.ring(3, 0), [-1, -1, -1, 1, 4, 3, -1, -1]);
assert.deepEqual(P.ring(3, 1), [-1, -1, -1, 2, 5, 4, 3, 0]);
assert.deepEqual(P.ring(1, 0), Array(8).fill(-1));

// valueOfMask: empty, full ring, a run spanning 7->0, and four alternating runs.
assert.equal(P.valueOfMask(0), 0);
assert.equal(P.valueOfMask(255), 1);
assert.equal(P.valueOfMask(254), 1);
assert.equal(P.valueOfMask((1 << 7) | (1 << 0) | (1 << 1) | (1 << 3)), 2);
assert.equal(P.valueOfMask((1 << 1) | (1 << 2) | (1 << 5) | (1 << 6)), 2);
assert.equal(P.valueOfMask(0x55), 4);
assert.equal(P.valueOfMask(0xaa), 4);

// clue: all eight neighbours are mines, multiple runs, wrap-around, and clipping.
assert.equal(P.clue(boardOf(5, P.ring(5, 12)), 5, 12), 1);
// Ring slots 7, 0, 1 join across the wrap; slot 3 is a second run.
assert.equal(P.clue(boardOf(5, [11, 6, 7, 13]), 5, 12), 2);
// Corner N=4, cell 0 has only slots 3,4,5. Slots 3 and 5 stay separated
// because the clipped slots 6..2 are empty.
assert.equal(P.clue(boardOf(4, [1, 4]), 4, 0), 2);
assert.equal(P.clue(boardOf(4, [1, 4, 5]), 4, 0), 1);
// Edge N=5, cell 2 has five present slots 3..7; 10101 gives three runs.
assert.equal(P.clue(boardOf(5, [3, 7, 1]), 5, 2), 3);
assert.equal(P.clue(boardOf(5, [3, 8, 7, 6, 1]), 5, 2), 1);

// domain: boundary masks keep off-board bits zero; interior has two 4-run masks.
assert.deepEqual(
  P.domain(3, 0, 0, new Int8Array(9).fill(-1)),
  [0]
);
assert.deepEqual(
  P.domain(3, 0, 1, new Int8Array(9).fill(-1)),
  [8, 16, 24, 32, 48, 56]
);
assert.deepEqual(
  P.domain(5, 2, 3, new Int8Array(25).fill(-1)),
  [168]
);
assert.deepEqual(
  P.domain(5, 12, 4, new Int8Array(25).fill(-1)),
  [0x55, 0xaa]
);

// domain: -1 means unknown; 0 is known safe, covering both '?' and opened clues;
// 1 is a known mine/flag. A known flag blocks 0-run masks and fixes its bit.
{
  const st = new Int8Array(25).fill(-1);
  const ring = P.ring(5, 12);
  for (const cell of ring) if (cell >= 0) st[cell] = 0;
  st[6] = 1; // ring slot 0 is a known mine/flag
  assert.deepEqual(P.domain(5, 12, 0, st), []);
  assert.deepEqual(P.domain(5, 12, 1, st), [1]);

  st.fill(-1);
  st[6] = 1;
  st[7] = 0;  // slot 1 is known safe ('?')
  st[11] = 0; // slot 7 is known safe
  assert.deepEqual(P.domain(5, 12, 1, st), [1]);

  const allUnknown = new Int8Array(25).fill(-1);
  assert.ok(P.domain(5, 12, 1, allUnknown).length > 1);
}

// addClue: N=1 has no in-board neighbours. A 0 reading is automatic;
// a 1 reading is an empty, unsatisfiable clause rather than an invented variable.
{
  const clauses = [];
  P.addClue(clauses, 1, 0, 0);
  assert.deepEqual(clauses, []);
  P.addClue(clauses, 1, 0, 1);
  assert.deepEqual(clauses, [[]]);
}

// Boundary clauses only mention the present neighbours and never repeat a
// clipped boundary literal. A corner has three contiguous present slots:
// reading 1 forbids the empty assignment and the assignment with both ends
// mined and the middle safe (which reads 2).
{
  const clauses = [];
  P.addClue(clauses, 4, 0, 1);
  assert.equal(clauses.length, 2);
  assert.ok(clauses.every(clause => clause.length === 3));
  assert.ok(clauses.some(clause => clause.every(literal => literal > 0)));
  assert.ok(clauses.some(clause =>
    clause.length === 3 &&
    clause.filter(literal => literal < 0).length === 2 &&
    clause.filter(literal => literal > 0).length === 1
  ));

  const zeroClauses = [];
  P.addClue(zeroClauses, 4, 0, 0);
  assert.equal(zeroClauses.length, 7);
  assertClauseShape(zeroClauses, 4, P.ring(4, 0));
}

// Complete-board CNF check. For a corner, an edge and an interior cell,
// enumerate every ring assignment on a complete board with the clue cell safe.
// A clause set is satisfied exactly when the true rule's reading equals value.
for (const sample of [
  { name: 'corner', N: 4, cell: 0 },
  { name: 'edge', N: 5, cell: 2 },
  { name: 'interior', N: 5, cell: 12 },
]) {
  const { N, cell, name } = sample;
  const ring = P.ring(N, cell);
  const present = ring.filter(index => index >= 0);
  const clausesByValue = Array.from({ length: 5 }, (_, value) => {
    const clauses = [];
    P.addClue(clauses, N, cell, value);
    assertClauseShape(clauses, N, ring);
    return clauses;
  });

  for (let subset = 0; subset < (1 << present.length); subset++) {
    const board = new Uint8Array(N * N);
    for (let i = 0; i < present.length; i++) {
      if (subset & (1 << i)) board[present[i]] = 1;
    }
    assert.equal(board[cell], 0);
    const actual = readingOfBoard(N, cell, board);
    for (let value = 0; value <= 4; value++) {
      assert.equal(
        cnfHolds(clausesByValue[value], board),
        actual === value,
        `${name}: value=${value}, actual=${actual}, subset=${subset}`
      );
    }
  }
}

// Explicit illegal interior board keeps the complete-board check visible:
// two separated mines read 2, so the 1-run CNF must reject the board.
{
  const clauses = [];
  P.addClue(clauses, 5, 12, 1);
  const illegal = boardOf(5, [6, 8]); // ring slots 0 and 2, slot 1 is empty
  assert.equal(readingOfBoard(5, 12, illegal), 2);
  assert.equal(cnfHolds(clauses, illegal), false);
}

// Input and native-range validation.
assert.throws(() => P.ring(0, 0), /N/);
assert.throws(() => P.ring(3, 9), /cell/);
assert.throws(() => P.valueOfMask(256), /mask/);
assert.throws(() => P.valueOfMask(1.5), /mask/);
assert.throws(() => P.clue(new Uint8Array(8), 3, 0), /board/);
assert.throws(() => P.clue(new Int8Array(9).fill(-1), 3, 0), /board\[0\]/);
assert.throws(() => P.domain(3, 0, 5, new Int8Array(9)), /value/);
assert.throws(() => P.domain(3, 0, 0, new Int8Array(9).fill(2)), /st\[0\]/);
assert.throws(() => P.addClue({}, 3, 0, 0), /cls/);

console.log('test_wall2_core: all assertions passed');
