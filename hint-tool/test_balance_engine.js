'use strict';

/*
 * Focused acceptance for the [B] balanced rows/columns backend.
 *
 * Run once from the repository root:
 *   node hint-tool/test_balance_engine.js
 *
 * The test uses the downloaded normal-B corpus as read-only truth data and
 * never forwards a level's mine count as proof evidence unless total is
 * explicitly being tested as its own candidate.
 */

const assert = require('node:assert/strict');
const Balance = require('./balance_core.js');
const Engine = require('./engine.js');
const IHS = require('./ihs.js');
const Decoder = require('./game_clue_decoder.js');
const Levels = require('./scan_levels.js');

function independentBalanced(board, N) {
  const rows = new Array(N).fill(0);
  const columns = new Array(N).fill(0);
  for (let r = 0; r < N; r++) {
    for (let c = 0; c < N; c++) {
      if (board[r * N + c]) {
        rows[r]++;
        columns[c]++;
      }
    }
  }
  if (!rows.every(value => value === rows[0])) return false;
  if (!columns.every(value => value === columns[0])) return false;
  return rows[0] === columns[0];
}

function solveClauses(n, varCount, clauses, units = []) {
  const solver = new Engine.SatSolver();
  for (let variable = 0; variable < varCount; variable++) solver.newVar();
  for (const clause of clauses) solver.addClause(clause);
  for (const unit of units) solver.addClause([unit]);
  return solver.ok && solver.solve() ? solver : null;
}

function constraintSolver(N, constraints, units = []) {
  const encoded = Engine.encodeConstraints(N, constraints);
  return solveClauses(N * N, encoded.varCount, encoded.enc.flat(), units);
}

// ---------------------------------------------------------------------------
// 1. Exhaustive small-board equivalence between the mathematical definition
//    and the CNF at both the core and engine/IHS boundaries.
// ---------------------------------------------------------------------------
const exhaustive = [];
for (const N of [2, 3]) {
  const n = N * N;
  const { varCount, enc } = Engine.encodeConstraints(N, [{ kind: 'balance' }]);
  let accepted = 0;
  for (let mask = 0; mask < 1 << n; mask++) {
    const board = Uint8Array.from({ length: n }, (_, cell) => (mask >> cell) & 1);
    const expected = independentBalanced(board, N);
    if (expected) accepted++;

    assert.equal(Balance.check(board, N), expected, `core N=${N} mask=${mask}`);
    assert.equal(Engine.checkConstraint({ kind: 'balance' }, board, N), expected,
      `engine checkConstraint N=${N} mask=${mask}`);
    assert.equal(IHS.checkCandidate({ kind: 'balance' }, board, N), expected,
      `IHS checkCandidate N=${N} mask=${mask}`);

    const units = Array.from(board, (mine, cell) => mine ? cell + 1 : -(cell + 1));
    const solver = solveClauses(n, varCount, enc[0], units);
    assert.equal(Boolean(solver), expected, `CNF N=${N} mask=${mask}`);
  }
  exhaustive.push({ N, assignments: 1 << n, accepted });
}
assert.deepEqual(exhaustive, [
  { N: 2, assignments: 16, accepted: 4 },
  { N: 3, assignments: 512, accepted: 14 },
]);

// ---------------------------------------------------------------------------
// 2. Auxiliary isolation: one k selector is shared, while every row and every
//    column receives a disjoint block from the supplied allocator.
// ---------------------------------------------------------------------------
{
  const N = 4;
  const n = N * N;
  let next = n;
  const requested = [];
  const allocator = () => {
    const variable = ++next;
    requested.push(variable);
    return variable;
  };
  const clauses = [];
  const metadata = Balance.addClauses(clauses, N, allocator);

  assert.equal(metadata.kLits.length, N + 1);
  assert.equal(metadata.lines.length, 2 * N);
  assert.equal(metadata.aux.length, (N + 1) + 2 * N * N * (N + 1) / 2);
  assert.deepEqual(metadata.aux, requested);
  assert.equal(new Set(metadata.aux).size, metadata.aux.length,
    'allocated auxiliary variables must be unique');

  const lineAux = new Set();
  for (const line of metadata.lines) {
    assert.equal(line.aux.length, N * (N + 1) / 2);
    for (const variable of line.aux) {
      assert(!metadata.kLits.includes(variable), 'line aux must not alias k selector');
      assert(!lineAux.has(variable), `line auxiliary ${variable} reused on another line`);
      lineAux.add(variable);
    }
  }
  assert.equal(lineAux.size, metadata.aux.length - metadata.kLits.length);

  assert.deepEqual(metadata.lines[0], {
    ...metadata.lines[0],
    kind: 'row',
    index: 0,
    cells: [0, 1, 2, 3],
  });
  assert.deepEqual(metadata.lines.map(line => line.kind),
    ['row', 'row', 'row', 'row', 'column', 'column', 'column', 'column']);
  assert.deepEqual(metadata.lines[N].cells, [0, 4, 8, 12]);

  const usedAux = new Set();
  for (const clause of clauses) {
    for (const literal of clause) {
      const variable = Math.abs(literal);
      if (variable > n) usedAux.add(variable);
    }
  }
  assert.deepEqual([...usedAux].sort((a, b) => a - b), metadata.aux);

  // The same allocator advances across two encodings; no auxiliary is reused.
  const clauses2 = [];
  const before = next;
  const metadata2 = Balance.addClauses(clauses2, N, allocator);
  assert.equal(metadata2.aux[0], before + 1);
  assert(metadata2.aux.every(variable => !metadata.aux.includes(variable)));

  assert.throws(() => Balance.addClauses([], N, () => n), /greater than N\*N/);
  assert.throws(() => {
    let calls = 0;
    Balance.addClauses([], N, () => ++calls <= 1 ? n + 1 : n + 1);
  }, /reused/);

  // encodeConstraints advances the same allocator between two constraints.
  const combined = Engine.encodeConstraints(3, [{ kind: 'balance' }, { kind: 'conn' }]);
  const auxByConstraint = combined.enc.map(list => {
    const vars = new Set();
    for (const clause of list) {
      for (const literal of clause) {
        if (Math.abs(literal) > 9) vars.add(Math.abs(literal));
      }
    }
    return vars;
  });
  assert(auxByConstraint[0].size > 0 && auxByConstraint[1].size > 0);
  assert([...auxByConstraint[0]].every(variable => !auxByConstraint[1].has(variable)));
  const largest = Math.max(...auxByConstraint.flatMap(set => [...set]));
  assert.equal(combined.varCount, largest);
}

// ---------------------------------------------------------------------------
// 3. Without total, k ranges over 0..N. R is a separate IHS candidate, and
//    only an evidence set that selects it restricts the total.
// ---------------------------------------------------------------------------
{
  const N = 3;
  const n = N * N;
  let next = n;
  const clauses = [];
  const metadata = Balance.addClauses(clauses, N, () => ++next);
  for (let k = 0; k <= N; k++) {
    const solver = solveClauses(n, next, clauses, [metadata.kLits[k]]);
    assert(solver, `balance alone must allow k=${k}`);
    const selectedK = metadata.kLits
      .map((literal, value) => solver.val[Math.abs(literal)] === (literal > 0 ? 1 : -1) ? value : -1)
      .filter(value => value >= 0);
    assert.deepEqual(selectedK, [k], 'shared k selector must be one-hot');
  }

  const rows = ['FF.', '...', '...'];
  const withoutTotal = IHS.computeHintsJs(N, rows, { conn: false, balance: true });
  assert(!withoutTotal.err, withoutTotal.err);
  const ctxWithout = IHS.buildCtx(N, rows, { conn: false, balance: true });
  assert.deepEqual(ctxWithout.cands, [{ kind: 'balance' }]);
  assert(!withoutTotal.backbone.some(target => target.cell === 2),
    'balance alone must allow cell (0,2) to be either safe or a mine');

  // Two complete balanced truths for the same visible F,F prefix, with
  // different k and different values at (0,2).
  const k2 = Uint8Array.from('110101011', ch => Number(ch));
  const k3 = Uint8Array.from('111111111', ch => Number(ch));
  for (const [truth, value] of [[k2, 0], [k3, 1]]) {
    assert(independentBalanced(truth, N));
    assert.equal(truth[0], 1);
    assert.equal(truth[1], 1);
    assert.equal(truth[2], value);
    assert(constraintSolver(N, [{ kind: 'balance' }], [
      1, 2, value ? 3 : -3,
    ]));
  }

  const withTotal = IHS.buildCtx(N, rows, {
    conn: false,
    balance: true,
    total: 6,
  });
  assert.deepEqual(withTotal.cands, [
    { kind: 'balance' },
    { kind: 'total', value: 6 },
  ]);
  const restricted = IHS.computeHintsJs(N, rows, {
    conn: false,
    balance: true,
    total: 6,
  });
  assert(!restricted.err, restricted.err);
  const target = restricted.hints.find(hint => hint.cell === 2);
  assert.deepEqual(target, {
    cell: 2,
    value: 0,
    cost: 2,
    evidence: [0, 1],
  }, 'balance plus the independent total evidence must force k=2 and cell (0,2) safe');
  assert(restricted.lines.includes('H 2 2 0 balance total:6'));

  const totalOnly = IHS.computeHintsJs(N, rows, {
    conn: false,
    balance: true,
    total: 9,
  });
  const allMine = totalOnly.hints.find(hint => hint.cell === 2);
  assert.deepEqual(allMine, { cell: 2, value: 1, cost: 1, evidence: [1] });
}

// ---------------------------------------------------------------------------
// 4. Preserve P/E/S and number-reading guards around the new B option.
// ---------------------------------------------------------------------------
{
  const rows = ['0..', '...', '...'];
  assert.throws(
    () => IHS.buildCtx(3, rows, { p: true, multi: true, balance: true, conn: false }),
    /P.*E.*数字读法|\[P\]、\[E\]/,
  );
  assert.throws(
    () => IHS.buildCtx(3, rows, { e: true, wall: true, balance: true, conn: false }),
    /P.*E.*数字读法|\[P\]、\[E\]/,
  );
  assert.throws(
    () => Engine.encodeConstraints(3, [
      { kind: 'balance' },
      { kind: 'clue', cell: 0, value: 0, p: true, multi: true },
    ]),
    /\[P\]、\[E\]/,
  );

  const pCtx = IHS.buildCtx(3, rows, { p: true, balance: true, conn: false });
  assert.equal(pCtx.cands[0].kind, 'clue');
  assert.equal(pCtx.cands[0].p, true);
  assert(pCtx.cands.some(candidate => candidate.kind === 'balance'));

  assert.throws(
    () => Decoder.decodeLevel({
      id: '[B][P][M]3x3-0-1',
      encoded: 'QQQQQQQQQ',
      N: 3,
      total: 0,
    }),
    /不能与不同数字语义同时解释线索/,
  );
  assert.throws(
    () => Decoder.decodeLevel({
      id: '[B][E][L]3x3-0-1',
      encoded: 'QQQQQQQQQ',
      N: 3,
      total: 0,
    }),
    /不能与不同数字语义同时解释线索/,
  );
}

// ---------------------------------------------------------------------------
// 5. Downloaded normal-B data: authoritative no-exclamation counts, independent
//    row/column truth checking, and decoder B propagation.
// ---------------------------------------------------------------------------
const parsed = Levels.parseFile(Levels.DEFAULT_DATA_PATH);
const balanceMenu = Levels.BASE_MENU_SETS.find(entry => entry.symbol === 'B');
assert(balanceMenu);

const normalBStats = [];
let checkedTruths = 0;
for (const N of [5, 6, 7, 8]) {
  const available = parsed.bySet.get(`${balanceMenu.rules}-${N}x${N}`) || [];
  const normal = Levels.selectTier(available, 'normal', N, balanceMenu.includeVanilla, {
    maxResults: Number.MAX_SAFE_INTEGER,
  });
  const selected = Levels.selectTier(available, 'normal', N, balanceMenu.includeVanilla);

  assert.equal(normal.length, 100, `normal B N=${N} must have 100 no-exclamation levels`);
  assert.equal(selected.length, 100, `normal B N=${N} must select 100 levels`);
  assert.equal(new Set(selected.map(record => record.name)).size, 100);

  for (const record of normal) {
    const truth = Uint8Array.from(record.content, ch => ch === 'f' || ch === 'F' ? 1 : 0);
    const rows = new Array(N).fill(0);
    const columns = new Array(N).fill(0);
    for (let cell = 0; cell < N * N; cell++) {
      if (!truth[cell]) continue;
      rows[Math.floor(cell / N)]++;
      columns[cell % N]++;
    }
    const common = rows[0];
    assert(rows.every(value => value === common), `${record.name}: row totals`);
    assert(columns.every(value => value === common), `${record.name}: column totals`);
    assert.equal(common * N, record.mineCount, `${record.name}: true mine count`);
    checkedTruths++;

    const decoded = Decoder.decodeLevel({
      id: record.name,
      encoded: record.content,
      N,
      total: record.mineCount,
    });
    assert.deepEqual([...decoded.truth], [...truth], `${record.name}: decoded truth`);
    assert.equal(decoded.options.balance, true, `${record.name}: decoder balance option`);
    assert.equal(decoded.rows.length, N);
    assert(decoded.rows.every(row => row.length === N));
    assert.equal(Object.keys(decoded.options).filter(key => key !== 'coloring')
      .filter(key => decoded.options[key] === true).join(','), 'balance');
  }

  normalBStats.push({
    N,
    available: available.length,
    noExclamation: normal.length,
    selected: selected.length,
  });
}
assert.equal(checkedTruths, 400);

// B now enters the scanner/worker input path; full scan still waits for the
// parent proof/UI/audit integration to be reviewed and frozen.
assert.deepEqual(Decoder.validateRunnerOptions({ balance: true }), {
  ok: true,
  unsupported: [],
  errors: [],
});

// ---------------------------------------------------------------------------
// 6. Real normal-B 5x5 start: authoritative first selected record, decoded
//    initial rows, IHS #1 and its exact minimal evidence.  The level total is
//    deliberately absent from the primary run; adding it as an independent
//    candidate leaves #1's evidence unchanged.
// ---------------------------------------------------------------------------
const firstFive = Levels.selectTier(
  parsed.bySet.get('[B]-5x5') || [],
  'normal',
  5,
  balanceMenu.includeVanilla,
)[0];
assert.equal(firstFive.name, '[B]5x5-10-7172');
const realDecoded = Decoder.decodeLevel({
  id: firstFive.name,
  encoded: firstFive.content,
  N: 5,
  total: firstFive.mineCount,
});
assert.deepEqual(realDecoded.rows, ['..22?', '.....', '2....', '.....', '.....']);
assert(independentBalanced(realDecoded.truth, 5));
assert.equal(realDecoded.options.balance, true);

for (const solverOptions of [{}, { propagator: true }]) {
  const options = { ...realDecoded.options, ...solverOptions };
  const ctx = IHS.buildCtx(5, realDecoded.rows, options);
  assert.deepEqual(ctx.cands.map(candidate =>
    candidate.kind === 'clue' ? [candidate.kind, candidate.cell, candidate.value] : [candidate.kind]
  ), [
    ['clue', 2, 2],
    ['clue', 3, 2],
    ['clue', 10, 2],
    ['balance'],
  ]);
  const computed = IHS.computeHintsJs(5, realDecoded.rows, options);
  assert(!computed.err, computed.err);
  assert.deepEqual(computed.hints[0], {
    cell: 0,
    value: 1,
    cost: 2,
    evidence: [2, 3],
  });
  assert.deepEqual(computed.hints[0].evidence.map(index => ctx.cands[index]), [
    {
      kind: 'clue',
      cell: 10,
      value: 2,
      multi: false,
      liar: false,
      wall: false,
      cancellation: false,
      coloring: 'checker',
    },
    { kind: 'balance' },
  ]);
  assert.equal(computed.lines[1], 'H 2 0 1 clue:10:2 balance');
}

{
  const options = {
    ...realDecoded.options,
    total: firstFive.mineCount,
    propagator: true,
  };
  const ctx = IHS.buildCtx(5, realDecoded.rows, options);
  assert.equal(ctx.cands.length, 5);
  assert.deepEqual(ctx.cands[4], { kind: 'total', value: 10 });
  const computed = IHS.computeHintsJs(5, realDecoded.rows, options);
  assert.deepEqual(computed.hints[0], {
    cell: 0,
    value: 1,
    cost: 2,
    evidence: [2, 3],
  });
  assert(!computed.hints[0].evidence.includes(4),
    'IHS #1 must not add the independent total candidate');
  assert.equal(computed.lines[1], 'H 2 0 1 clue:10:2 balance');
}

console.log('PASS balance core');
console.log('  exhaustive CNF: ' + exhaustive.map(row =>
  `N=${row.N} ${row.accepted}/${row.assignments}`).join(', '));
console.log('  auxiliary variables: one shared k selector; disjoint per-line blocks');
console.log('  k without total: 0..' + 3 + '; total evidence independently tightens k');
console.log('  normal B no-exclamation stats: ' + JSON.stringify(normalBStats));
console.log(`  normal B truth checked: ${checkedTruths}`);
console.log('  real normalB5x5 [B]5x5-10-7172 #1: cell=0 value=1 cost=2 ' +
  'evidence=[2,3] clue:10:2 balance');
