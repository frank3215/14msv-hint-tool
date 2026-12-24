'use strict';

// Focused [B] scan wiring test. It reads the downloaded game database through
// the existing manifest/scanner/worker entry points and never starts a scan or
// rewrites the frozen manifest/trace tree.

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const vm = require('node:vm');

const Levels = require('./scan_levels');
const Runner = require('./scan_simple_direct');
const Worker = require('./scan_worker');
const Decoder = require('./game_clue_decoder');
const HintEngine = require('./engine');
const IHS = require('./ihs');
const Prover = require('./prover');

const RULE = 'B';
const FLAG = 'balance';
const SIZES = [5, 6, 7, 8];
const sha256 = file => crypto.createHash('sha256').update(fs.readFileSync(file)).digest('hex');
const hasOwn = (object, key) => Object.prototype.hasOwnProperty.call(object, key);

function expectedFromRecord(record, N) {
  const truth = Uint8Array.from(record.content, ch => ch === 'f' || ch === 'F' ? 1 : 0);
  const rowCounts = new Array(N).fill(0);
  const columnCounts = new Array(N).fill(0);
  for (let cell = 0; cell < truth.length; cell++) {
    if (!truth[cell]) continue;
    rowCounts[Math.floor(cell / N)]++;
    columnCounts[cell % N]++;
  }
  assert(rowCounts.every(value => value === rowCounts[0]), `${record.name}: rows must balance`);
  assert(columnCounts.every(value => value === rowCounts[0]), `${record.name}: columns must balance`);
  assert.equal(rowCounts[0] * N, record.mineCount, `${record.name}: balanced total`);

  const initial = Array.from({ length: N }, () => Array(N).fill('.'));
  const full = Array.from({ length: N }, () => Array(N).fill('.'));
  const clueCount = cell => {
    const r = Math.floor(cell / N);
    const c = cell % N;
    let count = 0;
    for (let dr = -1; dr <= 1; dr++) {
      for (let dc = -1; dc <= 1; dc++) {
        if (dr === 0 && dc === 0) continue;
        const rr = r + dr;
        const cc = c + dc;
        if (rr >= 0 && rr < N && cc >= 0 && cc < N && truth[rr * N + cc]) count++;
      }
    }
    return count;
  };
  for (let cell = 0; cell < truth.length; cell++) {
    const r = Math.floor(cell / N);
    const c = cell % N;
    const ch = record.content[cell];
    if (ch === 'f' || ch === 'F') {
      full[r][c] = 'F';
      if (ch === 'F') initial[r][c] = 'F';
    } else if (ch === 'q' || ch === 'Q') {
      full[r][c] = '?';
      if (ch === 'Q') initial[r][c] = '?';
    } else if (ch === 'o' || ch === 'O') {
      const display = String(clueCount(cell));
      full[r][c] = display;
      if (ch === 'O') initial[r][c] = display;
    } else {
      throw new Error(`${record.name}: unexpected raw [B] glyph ${JSON.stringify(ch)}`);
    }
  }
  return {
    truth,
    rows: initial.map(row => row.join('')),
    clueRows: full.map(row => row.join('')),
  };
}

function verifyDecoderRecord(record, decoded, expected) {
  assert.equal(record.ruleSymbol, RULE);
  assert.deepEqual([...decoded.truth], [...expected.truth], `${record.name}: truth`);
  assert.deepEqual(decoded.rows, expected.rows, `${record.name}: initial rows`);
  assert.deepEqual(decoded.clueRows, expected.clueRows, `${record.name}: decoded clue values`);
  assert.equal(decoded.options[FLAG], true, `${record.name}: balance option`);
  assert.deepEqual(
    Object.keys(decoded.options).filter(key => decoded.options[key] === true),
    [FLAG],
    `${record.name}: only the balance rule is enabled`,
  );
  assert.deepEqual(Decoder.validateRunnerOptions(decoded.options), {
    ok: true,
    unsupported: [],
    errors: [],
  });
}

function runRoundWithCapturedInput(request) {
  const originalProveHint = Prover.proveHint;
  const captured = [];
  Prover.proveHint = input => {
    captured.push(structuredClone(input));
    // B proof integration belongs to the parent change. This focused test
    // records only the exact input handed to the prover boundary.
    return { ok: false, error: 'B proof integration is outside this scan wiring test' };
  };
  try {
    const result = Worker.runRound(request);
    assert.equal(captured.length, 1);
    assert.deepEqual(captured[0], result.proofInput);
    return result;
  } finally {
    Prover.proveHint = originalProveHint;
  }
}

function verifyWorkerEvidenceBoundary() {
  assert.deepEqual(Worker.candidateToEvidence({ kind: FLAG, _ci: 7 }), { kind: FLAG });
  assert(!Decoder.RUNNER_UNSUPPORTED_FLAGS.includes(FLAG));
  assert.deepEqual(Decoder.validateRunnerOptions({ [FLAG]: true }), {
    ok: true,
    unsupported: [],
    errors: [],
  });

  const N = 3;
  const rows = ['0..', '...', '...'];
  const target = { cell: 1, value: 0 };
  const unrelatedOptions = {
    conn: true,
    outside: true,
    quad: true,
    triple: true,
    domino: true,
    snake: true,
    balance: true,
    total: 8,
  };

  const noEvidence = Worker.proveTarget({
    N,
    rows,
    target,
    evidence: [],
    options: unrelatedOptions,
  });
  assert.deepEqual(Object.keys(noEvidence).sort(), ['N', 'evidence', 'rows', 'target']);
  assert.equal(hasOwn(noEvidence, FLAG), false, 'empty evidence must not enable balance');
  assert.equal(hasOwn(noEvidence, 'total'), false, 'empty evidence must not pass total');

  const clueOnly = Worker.proveTarget({
    N,
    rows,
    target,
    evidence: [{ kind: 'clue', cell: 0, value: 0 }],
    options: unrelatedOptions,
  });
  assert.deepEqual(Object.keys(clueOnly).sort(), ['N', 'evidence', 'rows', 'target']);
  assert.equal(hasOwn(clueOnly, FLAG), false, 'options must not add balance to proverInput');
  assert.equal(hasOwn(clueOnly, 'total'), false, 'options must not add total to proverInput');

  const balanceOnly = Worker.proveTarget({
    N,
    rows,
    target,
    evidence: [{ kind: FLAG }],
    options: { balance: true, total: 8 },
  });
  assert.equal(balanceOnly[FLAG], true);
  assert.equal(hasOwn(balanceOnly, 'total'), false);

  const balanceAndTotal = Worker.proveTarget({
    N,
    rows,
    target,
    evidence: [{ kind: FLAG }, { kind: 'total', value: 4 }],
    options: { balance: true, total: 8 },
  });
  assert.equal(balanceAndTotal[FLAG], true);
  assert.equal(balanceAndTotal.total, 4, 'total must come from evidence, not options.total');

  const clueRound = runRoundWithCapturedInput({
    N,
    rows,
    options: Runner.normalizeRuleOptions({ rule: RULE }, 0).options,
    total: 0,
  });
  assert.equal(clueRound.kind, 'hint');
  assert.equal(clueRound.fallback, false);
  assert.deepEqual(clueRound.evidence, [{ kind: 'clue', cell: 0, value: 0 }]);
  assert.equal(hasOwn(clueRound.proofInput, FLAG), false,
    'worker must omit balance when this round evidence does not list it');
  assert.equal(hasOwn(clueRound.proofInput, 'total'), false,
    'worker must omit the level total when this round evidence does not list it');
  assert.deepEqual(
    Object.keys(clueRound.proofInput).sort(),
    ['N', 'evidence', 'rows', 'target'],
  );
}

function verifyDecoderAndRunnerSemantics() {
  assert(Levels.SCAN_RULES.includes(RULE));
  assert.deepEqual(Runner.parseArgs([
    '--manifest', '/tmp/b.json', '--out', '/tmp/b-out', '--rules', 'B',
  ]).rules, new Set([RULE]));
  assert.deepEqual(Runner.parseArgs([
    '--manifest', '/tmp/b.json', '--out', '/tmp/b-out', '--rules', 'balance',
  ]).rules, new Set([RULE]));

  for (const [rule, flag] of [[RULE, FLAG], ['P', 'p'], ['E', 'e'], ['S', 'snake']]) {
    const options = Runner.normalizeRuleOptions({ rule }, null).options;
    assert.equal(options[flag], true, `${rule} must map to ${flag}`);
    assert.deepEqual(Runner.activeRuleCodes(options, null, false), [rule]);
  }
  const bOptions = Runner.normalizeRuleOptions({ rule: RULE }, null).options;
  assert.deepEqual(
    Object.keys(bOptions).filter(key => bOptions[key] === true),
    [FLAG],
    'B must not enable another rule',
  );
  for (const flag of ['p', 'e', 'snake']) {
    assert.equal(Decoder.validateRunnerOptions({ [flag]: true }).ok, true);
  }
  assert.equal(Decoder.validateRunnerOptions({ p: true, wall: true }).ok, false);
}

function loadReviewModel() {
  const module = { exports: {} };
  const sandbox = { window: { HintEngine }, module, exports: module.exports };
  vm.runInNewContext(fs.readFileSync(require.resolve('./review.js'), 'utf8'), sandbox);
  return module.exports;
}

function verifyReviewArchiveReading() {
  const Review = loadReviewModel();
  const reviewSource = fs.readFileSync(require.resolve('./review.js'), 'utf8');
  assert.doesNotMatch(reviewSource, /\b1\s*<<\s*variantOrder\.length\b/,
    'review variants and names must be generated on demand rather than prebuilt exponentially');
  const record = fields => ({
    timestamp: '2026-12-24T00:00:00.000Z',
    source: 'proof',
    level: '',
    total: null,
    target: 0,
    clues: [],
    grid: ['.....', '.....', '.....', '.....', '.....'],
    ...fields,
  });
  const read = fields => Review.entries([record(fields)]);

  assert.equal(Review.normalizedVariant({ domino: true }), 'D');
  assert.equal(Review.normalizedVariant({ useCancellation: true }), 'N');
  assert.equal(Review.normalizedVariant({ cross: true, reach: 2 }), 'X');
  assert.equal(Review.normalizedVariant({ variant: 'DN' }), 'DN');
  for (const invalid of ['DX', 'NX', 'MX', 'WX', 'MN', 'PW', 'PEML']) {
    assert.equal(Review.normalizedVariant({ variant: invalid }), 'V', `${invalid} must be rejected`);
  }
  assert.equal(Review.variantOfRules([
    { kind: 'domino' }, { kind: 'cancellation' }, { kind: 'snake' }, { kind: 'balance' },
  ]), 'DNSB');
  assert.equal(Review.variantName('ML'), '多雷 + 误差');
  assert.equal(Review.variantName('DB'), '多米诺 + 行列平衡');
  assert.equal(Review.variantName('DX'), '普通');
  const plain = value => JSON.parse(JSON.stringify(value));

  assert.equal(Review.clueLimit('D'), 8);
  assert.equal(Review.clueLimit('N'), 8);
  assert.equal(Review.clueLimit('X'), 9);
  assert.equal(Review.clueLimit('P'), 4);
  assert.equal(Review.clueLimit('E'), 13);
  assert.equal(Review.clueLimit('M'), 12);
  assert.equal(Review.clueLimit('L'), 9);
  assert.equal(Review.clueLimit('ML'), 13);
  assert.equal(HintEngine.clueCode(13), 'D');
  assert.equal(HintEngine.clueCode(15), undefined, 'normal single-character clues end at 13');

  assert.equal(read({ variant: 'D', grid: ['8....', '.....', '.....', '.....', '.....'] }).length, 1);
  assert.equal(read({ variant: 'D', grid: ['9....', '.....', '.....', '.....', '.....'] }).length, 0);
  assert.equal(read({ variant: 'N', grid: ['8....', '.....', '.....', '.....', '.....'] }).length, 1);
  assert.equal(read({ variant: 'N', grid: ['9....', '.....', '.....', '.....', '.....'] }).length, 0);
  assert.equal(read({ variant: 'X', grid: ['9....', '.....', '.....', '.....', '.....'] }).length, 1);
  assert.equal(read({ variant: 'X', grid: ['A....', '.....', '.....', '.....', '.....'] }).length, 0);
  assert.equal(read({ variant: 'P', grid: ['4....', '.....', '.....', '.....', '.....'] }).length, 1);
  assert.equal(read({ variant: 'P', grid: ['5....', '.....', '.....', '.....', '.....'] }).length, 0);
  assert.equal(read({ variant: 'E', grid: ['D....', '.....', '.....', '.....', '.....'] }).length, 1);
  assert.equal(read({ variant: 'ML', grid: ['D....', '.....', '.....', '.....', '.....'] }).length, 1);
  assert.equal(read({ variant: 'M', grid: ['D....', '.....', '.....', '.....', '.....'] }).length, 0);
  assert.equal(read({ variant: 'L', grid: ['A....', '.....', '.....', '.....', '.....'] }).length, 0);
  assert.equal(read({ variant: 'N', coloring: 'striped' }).length, 0);
  assert.equal(read({ variant: 'X', reach: 0 }).length, 0);

  const dominoOnly = read({
    grid: ['1....', '.....', '.....', '.....', '.....'],
    domino: true, useDomino: true, balance: true, useBalance: false, clues: [0],
  })[0];
  assert.equal(dominoOnly.variant, 'DB');
  assert.equal(dominoOnly.label, '[DB] 多米诺 + 行列平衡');
  assert.deepEqual(plain(dominoOnly.rules.map(rule => [rule.kind, rule.used])), [
    ['domino', true], ['balance', false],
  ]);
  assert.deepEqual(plain(dominoOnly.evidence), [
    { kind: 'clue', cell: 0, value: 1 },
    { kind: 'domino' },
  ]);

  const cancellation = read({
    cancellation: true, useCancellation: true, coloring: 'checker',
  })[0];
  assert.equal(cancellation.label, '[N] 相消');
  assert.equal(cancellation.coloring, 'checker');
  assert.deepEqual(plain(cancellation.rules.map(rule => [rule.kind, rule.used, rule.coloring])), [
    ['cancellation', true, 'checker'],
  ]);
  assert.deepEqual(plain(cancellation.evidence), [{ kind: 'cancellation', coloring: 'checker' }]);

  const cross = read({
    cross: true, useCross: true, reach: 2,
  })[0];
  assert.equal(cross.label, '[X] 十字线');
  assert.equal(cross.reach, 2);
  assert.deepEqual(plain(cross.rules.map(rule => [rule.kind, rule.used, rule.reach])), [
    ['cross', true, 2],
  ]);
  assert.deepEqual(plain(cross.evidence), [{ kind: 'cross', shape: 'plus-line', reach: 2 }]);

  const dnxUnused = read({
    variant: 'DN', grid: ['1....', '.....', '.....', '.....', '.....'],
    domino: true, cancellation: true,
    useDomino: false, useCancellation: false, clues: [0],
  })[0];
  assert.deepEqual(plain(dnxUnused.evidence), [{ kind: 'clue', cell: 0, value: 1 }],
    'full-rule variant must not leak unused D/N/X into replay evidence');

  const pUsed = read({ variant: 'PB', p: true, useP: true, useBalance: true })[0];
  assert.deepEqual(plain(pUsed.evidence), [{ kind: 'p' }, { kind: 'balance' }]);
  const pUnused = read({ variant: 'P', p: true, useP: false })[0];
  assert.deepEqual(plain(pUnused.evidence), []);
  const pLegacy = read({ variant: 'P', p: true })[0];
  assert.equal(pLegacy.variant, 'P', 'display variant remains available for old P archives');
  assert.equal(pLegacy.useP, false, 'missing useP must not be treated as true');
  assert.deepEqual(plain(pLegacy.evidence), []);
  const pEvidence = read({ variant: 'P', evidence: [{ kind: 'p' }] })[0];
  assert.equal(pEvidence.useP, true);
  assert.deepEqual(plain(pEvidence.evidence), [{ kind: 'p' }]);
  const pLocalEvidence = read({
    variant: 'P', grid: ['1....', '.....', '.....', '.....', '.....'], clues: [0],
    evidence: [{ kind: 'clue', cell: 0, value: 1, p: true }],
  })[0];
  assert.equal(pLocalEvidence.useP, true);
  assert.deepEqual(plain(pLocalEvidence.evidence), [
    { kind: 'clue', cell: 0, value: 1 },
    { kind: 'p' },
  ]);
  const eLegacy = read({ variant: 'E', e: true })[0];
  assert.equal(eLegacy.variant, 'E');
  assert.equal(eLegacy.useE, false, 'missing useE must not be treated as true');
  assert.deepEqual(plain(eLegacy.evidence), []);
  const eEvidence = read({ variant: 'E', evidence: [{ kind: 'e' }] })[0];
  assert.equal(eEvidence.useE, true);
  assert.deepEqual(plain(eEvidence.evidence), [{ kind: 'e' }]);

  for (const variant of ['D', 'N', 'X', 'P', 'E', 'S', 'B']) {
    const item = read({ variant })[0];
    assert.equal(Review.compactBlocked(item), true, `[${variant}] must reject compact proof replay`);
    assert.equal(Review.canSimplify({
      target: 0,
      evidence: [{ kind: 'clue', cell: 0, value: 1 }, { kind: item.rules[0].kind }],
    }), false, `[${variant}] must not enter the generic simplification worker`);
  }
  assert.equal(Review.canSimplify({
    target: 0,
    evidence: [{ kind: 'clue', cell: 0, value: 1 }],
  }), true);
  assert.equal(Review.compactBlocked(read({ variant: 'COQT' })[0]), false);
  assert.equal(Review.compactBlocked({
    variant: 'V', evidence: [{ kind: 'clue', cell: 0, value: 1, cancellation: true, coloring: 'checker' }],
  }), true);
  assert.equal(Review.compactBlocked({
    variant: 'V', evidence: [{ kind: 'domino' }],
  }), true);

  console.log(
    'PASS review archive · D/N/X/P/E/S/B variants, evidence-only rebuild, ' +
    'ML=13 / E=13 / N=8 / X=9 guards, compact rejection',
  );
}

async function verifyAuthoritativeSelection(parsed, manifest) {
  const bGroups = manifest.groups.filter(group => group.rule === RULE);
  assert.equal(bGroups.length, SIZES.length);

  const selectedByLine = new Map();
  const selectedRecords = [];
  for (const N of SIZES) {
    const group = bGroups.find(item => item.size === N);
    assert(group, `missing normal B N=${N} group`);
    assert.equal(group.difficulty, 'normal');
    assert.equal(group.suffix, '');
    assert.equal(group.rules, `[${RULE}]`);
    assert.equal(group.identifier, `[${RULE}]${N}x${N}`);
    assert(!group.identifier.includes('!'));
    assert.equal(group.count, 100);
    assert.equal(group.complete, true);
    assert.equal(group.puzzles.length, 100);
    assert.equal(new Set(group.puzzles.map(puzzle => puzzle.name)).size, 100);
    assert(group.puzzles.every(puzzle => !puzzle.name.includes('!')));

    const records = parsed.bySet.get(`[${RULE}]-${N}x${N}`) || [];
    const selected = Levels.selectTier(records, 'normal', N, false);
    const matching = Levels.selectTier(records, 'normal', N, false, {
      maxResults: Number.MAX_SAFE_INTEGER,
    });
    assert.equal(matching.length, 100, `N=${N} normal matching count`);
    assert.equal(selected.length, 100, `N=${N} selected count`);
    assert.deepEqual(
      group.puzzles.map(puzzle => puzzle.name),
      selected.map(record => record.name),
      `N=${N} must keep native normal ranking and stable order`,
    );

    const recordsByLine = new Map(records.map(record => [record.lineNo, record]));
    for (const puzzle of group.puzzles) {
      const record = recordsByLine.get(puzzle.lineNo);
      assert(record);
      assert.equal(record.name, puzzle.name);
      const expected = expectedFromRecord(record, N);
      const decoded = Decoder.decodeLevel({
        id: record.name,
        encoded: record.content,
        N,
        total: record.mineCount,
      });
      verifyDecoderRecord(record, decoded, expected);
      const item = { N, record, decoded, expected };
      selectedByLine.set(record.lineNo, item);
      selectedRecords.push(item);
    }
  }
  assert.equal(selectedRecords.length, 400);
  assert.equal(new Set(selectedRecords.map(item => item.record.name)).size, 400);
  assert.equal(new Set(selectedRecords.map(item => item.record.lineNo)).size, 400);

  const bManifest = {
    ...manifest,
    scanRules: [RULE],
    reservedRules: [],
    groups: bGroups,
    summary: {
      groupCount: bGroups.length,
      expectedGroupCount: SIZES.length,
      totalPuzzles: 400,
      completeGroups: bGroups.length,
      incompleteGroups: 0,
    },
    gaps: [],
  };
  const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'scan-b-integration-'));
  let loaded;
  try {
    const temporaryManifest = path.join(temporary, 'b-manifest.json');
    fs.writeFileSync(temporaryManifest, JSON.stringify(bManifest));
    loaded = await Runner.loadManifest(temporaryManifest, 'reveal', true);
  } finally {
    fs.rmSync(temporary, { recursive: true, force: true });
  }
  assert.equal(loaded.levels.length, 400);
  assert.equal(new Set(loaded.levels.map(level => level.key)).size, 400);

  for (const N of SIZES) {
    const group = bGroups.find(item => item.size === N);
    const levels = loaded.levels.filter(level => level.groupId === group.id);
    assert.equal(levels.length, 100);
    for (const level of levels) {
      assert.equal(level.groupRule, RULE);
      assert.equal(level.N, N);
      assert.deepEqual(level.rules, [RULE]);
      assert.equal(level.options[FLAG], true);
      assert.deepEqual(
        Object.keys(level.options).filter(key => level.options[key] === true),
        [FLAG],
      );
      const selected = selectedByLine.get(level.lineNo);
      assert(selected);
      assert.equal(level.total, selected.record.mineCount);
      const handle = loaded.dataset.createPuzzleHandle(level.puzzleRef);
      assert.equal(handle.options[FLAG], true);
      assert.deepEqual(handle.ruleCodes, [RULE]);
      assert.deepEqual(handle.getInitialRows(), selected.decoded.rows);
      assert.equal(hasOwn(handle, 'truth'), false);
      assert.equal(hasOwn(handle, 'clueRows'), false);
    }
  }

  const firstFiveLevel = loaded.levels.find(level => level.N === 5);
  const firstFive = selectedByLine.get(firstFiveLevel.lineNo);
  assert(firstFive);
  assert.deepEqual(firstFive.expected.rows, ['..22?', '.....', '2....', '.....', '.....']);

  const solverOptions = {
    ...firstFiveLevel.options,
    total: firstFiveLevel.total,
    propagator: true,
  };
  const ctx = IHS.buildCtx(5, firstFive.decoded.rows, solverOptions);
  const computed = IHS.computeHintsJs(5, firstFive.decoded.rows, solverOptions);
  assert(!computed.err, computed.err);
  const hint = computed.hints[0];
  assert(hint, '真实 normal B 5x5 必须找到原生 #1');
  const expectedTarget = hint.targets && hint.targets.length
    ? { cell: hint.targets[0].cell, value: hint.targets[0].value }
    : { cell: hint.cell, value: hint.value };
  const expectedEvidence = hint.evidence.map(index =>
    Worker.candidateToEvidence(ctx.cands[index]));
  assert(expectedEvidence.some(item => item.kind === FLAG));

  const round = runRoundWithCapturedInput({
    N: 5,
    rows: firstFive.decoded.rows,
    options: firstFiveLevel.options,
    total: firstFiveLevel.total,
  });
  assert.equal(round.kind, 'hint');
  assert.equal(round.fallback, false);
  assert.deepEqual(round.target, expectedTarget);
  assert.deepEqual(round.target, { cell: 0, value: 1 });
  assert.deepEqual(round.evidenceIndices, hint.evidence);
  assert.equal(round.cost, hint.cost);
  assert.deepEqual(round.evidence, expectedEvidence);
  assert.deepEqual(round.evidence, [
    { kind: 'clue', cell: 10, value: 2 },
    { kind: FLAG },
  ]);
  assert.deepEqual(round.proofInput.evidence, round.evidence);
  assert.equal(round.proofInput[FLAG], true);
  assert.equal(hasOwn(round.proofInput, 'total'), false,
    '真实 #1 未选 total evidence 时，proverInput 不得携带关卡总雷数');
  assert.deepEqual(
    Object.keys(round.proofInput).sort(),
    ['N', 'balance', 'evidence', 'rows', 'target'],
  );

  console.log(
    `PASS normal [B] N=5 first #1 · target=${round.target.cell}=${round.target.value}` +
    ` · cost=${round.cost} · evidence=clue:10:2+balance` +
    ` · exact input checked, proof not asserted`,
  );
}

async function run() {
  assert(fs.existsSync(Levels.DEFAULT_DATA_PATH), `缺少真实关卡数据：${Levels.DEFAULT_DATA_PATH}`);
  const originalManifestSha = sha256(Levels.DEFAULT_MANIFEST_PATH);
  verifyDecoderAndRunnerSemantics();
  verifyWorkerEvidenceBoundary();
  verifyReviewArchiveReading();

  const parsed = Levels.parseFile(Levels.DEFAULT_DATA_PATH);
  const manifest = Levels.buildManifest({ dataPath: Levels.DEFAULT_DATA_PATH });
  assert.equal(manifest.summary.expectedGroupCount, Levels.SCAN_RULES.length * 4);
  await verifyAuthoritativeSelection(parsed, manifest);

  assert.equal(sha256(Levels.DEFAULT_MANIFEST_PATH), originalManifestSha);
  console.log(
    'PASS B scan integration · real all_puzzles_dedup N=5/6/7/8 × 100 no-! levels' +
    ' · 400 decoder boards checked · worker evidence-only balance/total boundary' +
    ' · frozen manifest unchanged · scan not started',
  );
}

module.exports = { run };

if (require.main === module) {
  assert.equal(process.argv.length, 2, '用法 node hint-tool/test_scan_balance_integration.js');
  run().catch(error => {
    console.error(error.stack || error);
    process.exitCode = 1;
  });
}
