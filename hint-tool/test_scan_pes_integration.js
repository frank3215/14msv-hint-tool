'use strict';
// Focused integration and supplemental manifest generation. No scan loop,
// auditor or scan_simple_direct.main is invoked.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const crypto = require('node:crypto');
const Levels = require('./scan_levels');
const Runner = require('./scan_simple_direct');
const Worker = require('./scan_worker');
const Decoder = require('./game_clue_decoder');
const IHS = require('./ihs');
const Prover = require('./prover');

const RULES = ['P', 'E', 'S'];
const FLAGS = { P: 'p', E: 'e', S: 'snake' };
const sha = file => crypto.createHash('sha256').update(fs.readFileSync(file)).digest('hex');
const sourceFirstHint = result => {
  const hint = result.hints[0];
  assert(hint, '真实 IHS 必须找到 #1，不能用 fallback 换目标');
  return { target: hint.targets?.length ? hint.targets[0] : { cell: hint.cell, value: hint.value },
    evidenceIndices: hint.evidence, cost: hint.cost };
};

function roundTests() {
  for (const [rule, rows, expectedEvidence, expectedTarget] of [
    ['P', ['0..', '...', '...'], [{ kind: 'clue', cell: 0, value: 0, p: true }], { cell: 1, value: 0 }],
    ['E', ['5..', '...', '...'], [{ kind: 'clue', cell: 0, value: 5, e: true }], { cell: 1, value: 0 }],
    ['S', ['F.', '??'], [{ kind: 'snake' }], { cell: 1, value: 1 }],
  ]) {
    const options = Runner.normalizeRuleOptions({ rule }, null).options, N = rows.length;
    const ctx = IHS.buildCtx(N, rows, options);
    const computed = IHS.computeHintsJs(N, rows, { ...options, propagator: true });
    assert(!computed.err, computed.err);
    const first = sourceFirstHint(computed);
    let selected;
    const result = Worker.runRound({ N, rows, options }, item => { selected = item; });
    assert.equal(result.kind, 'hint');
    assert.equal(result.fallback, false);
    assert.deepEqual(result.target, expectedTarget);
    assert.deepEqual(result.target, first.target);
    assert.deepEqual(result.evidenceIndices, first.evidenceIndices);
    assert.equal(result.cost, first.cost);
    assert.deepEqual(result.evidence, expectedEvidence);
    assert.deepEqual(result.evidence, first.evidenceIndices.map(i => Worker.candidateToEvidence(ctx.cands[i])));
    assert.deepEqual(result.proofInput.evidence, result.evidence);
    assert.deepEqual(selected.proofInput, result.proofInput);
    assert.equal(result.proofInput[FLAGS[rule]], true);
    assert.equal(result.proofInput.total, undefined);
    for (const flag of ['conn', 'outside', 'quad', 'triple', 'domino'])
      assert.equal(result.proofInput[flag], undefined);
    assert.equal(result.proverResult.ok, true, result.proverResult.error);
    assert.equal(result.check.ok, true, result.check.errors.join(' / '));
    const clues = result.certificate.clues.map(c => ({ cell: c.cell, value: c.value }));
    assert.deepEqual(clues, expectedEvidence.filter(e => e.kind === 'clue')
      .map(e => ({ cell: e.cell, value: e.value })));
    const verified = Prover.verifyProof(result.certificate);
    assert(verified.ok, verified.errors.join(' / '));
    assert(verified.trace.steps.length > 0);
    console.log(`PASS ${rule} 真实回合 #1 · cost=${first.cost} · 最小 evidence 原样进入默认 proof`);
  }

  // A real S board also has a clue-only #1. The enabled S option must not
  // inject its global candidate into that round's smaller proof evidence.
  const options = Runner.normalizeRuleOptions({ rule: 'S' }, null).options;
  const rows = ['0..', '...', '...'];
  assert(IHS.buildCtx(3, rows, options).cands.some(c => c.kind === 'snake'));
  const round = Worker.runRound({ N: 3, rows, options });
  assert.equal(round.kind, 'hint');
  assert.equal(round.fallback, false);
  assert.deepEqual(round.target, { cell: 1, value: 0 });
  assert.deepEqual(round.evidence, [{ kind: 'clue', cell: 0, value: 0 }]);
  assert.equal(round.proofInput.snake, undefined);
  assert.deepEqual(round.proofInput.evidence, round.evidence);
  assert.equal(round.certificate.snake, undefined);
  assert.equal(round.check.ok, true);

  const unrelatedOptions = { conn: true, outside: true, quad: true, triple: true,
    domino: true, snake: true, total: 8 };
  const evidence = [{ kind: 'clue', cell: 0, value: 0 }];
  const input = Worker.proveTarget({ N: 3, rows, target: { cell: 1, value: 0 },
    evidence, options: unrelatedOptions });
  assert.deepEqual(Object.keys(input).sort(), ['N', 'rows', 'target', 'evidence'].sort());
  assert.deepEqual(input.evidence, evidence);
  assert.equal(Worker.proveTarget({ N: 3, rows, target: { cell: 1, value: 1 },
    evidence: [{ kind: 'snake' }], options: { snake: false } }).snake, true);
  for (const flag of ['p', 'e']) {
    const semantic = Worker.proveTarget({ N: 3, rows, target: { cell: 1, value: 0 },
      evidence, options: { [flag]: true, snake: true } });
    assert.equal(semantic[flag], true);
    assert.equal(semantic.snake, undefined);
    assert.deepEqual(semantic.evidence, evidence);
  }
  assert.deepEqual(Worker.candidateToEvidence({ kind: 'snake', _ci: 12 }), { kind: 'snake' });
  console.log('PASS S 全局只随当轮 evidence · options 未添加规则、总雷数或额外线索');
}

function capabilityTests() {
  assert(RULES.every(rule => Levels.SCAN_RULES.includes(rule)));
  assert.deepEqual(Levels.RESERVED_RULES, {});
  for (const [rule, glyph] of [['P', 'S'], ['E', 'I'], ['S', 'O']]) {
    const decoded = Decoder.decodeLevel({ id: `[${rule}]1x1-0-1`, N: 1, total: 0, encoded: glyph });
    assert.equal(decoded.options[FLAGS[rule]], true);
    assert.equal(Decoder.validateRunnerOptions(decoded.options).ok, true);
    assert.doesNotThrow(() => Decoder.assertRunnerOptions(decoded.options));
    const opts = Runner.normalizeRuleOptions({ options: decoded.options }, 0).options;
    assert.equal(opts[FLAGS[rule]], true);
    assert.deepEqual(Runner.activeRuleCodes(opts, 0, false), [rule]);
  }
  assert.deepEqual([...Runner.parseArgs(['--manifest', '/tmp/pes.json', '--out', '/tmp/pes-out',
    '--rules', 'P,E,S']).rules], RULES);
  assert.deepEqual([...Runner.parseArgs(['--manifest', '/tmp/pes.json', '--out', '/tmp/pes-out',
    '--rules', 'p,e,snake']).rules], RULES);
  assert.throws(() => Runner.normalizeRuleOptions({ rule: "E'" }, null), /不支持/);
  for (const options of [{ p: true, e: true }, { e: true, wall: true }, { p: true, cross: true }])
    assert.equal(Decoder.validateRunnerOptions(options).ok, false);
  console.log('PASS decoder / scanner 规则映射 P/E/S · 保留不兼容数字读法检查');
}

function supplementalManifest() {
  const full = Levels.buildManifest();
  const groups = full.groups.filter(g => RULES.includes(g.rule));
  assert.equal(groups.length, 12);
  for (const group of groups) {
    assert.equal(group.count, 100);
    assert.equal(group.difficulty, 'normal');
    assert.equal(group.suffix, '');
    assert(!group.identifier.includes('!'));
    assert(group.puzzles.every(puzzle => !puzzle.name.includes('!')));
    assert.equal(new Set(group.puzzles.map(p => p.name)).size, 100);
  }
  const puzzles = groups.flatMap(g => g.puzzles);
  const parsed = Levels.parseFile();
  const stats = groups.map(group => {
    const cfg = Levels.BASE_MENU_SETS.find(c => c.symbol === group.rule);
    const records = parsed.bySet.get(`${group.rules}-${group.size}x${group.size}`) || [];
    const uniqueNames = new Set(records.map(r => r.name));
    const selected = Levels.selectTier(records, 'normal', group.size, cfg.includeVanilla);
    assert.deepEqual(group.puzzles.map(p => p.name), selected.map(r => r.name),
      '必须保持原生 normal 排名、稳定顺序和取前 100 的选择');
    const audit = full.audit.baseMenu.find(g => g.rule === group.rule && g.size === group.size);
    return { groupId: group.id, rule: group.rule, size: group.size,
      sourceRows: records.length, sourceUniqueNames: uniqueNames.size,
      sourceDuplicateNames: records.length - uniqueNames.size,
      matchingBeforeTake: audit.normal.matchingBeforeTake,
      selectedRows: group.count, selectedUniqueNames: new Set(group.puzzles.map(p => p.name)).size,
      selectedDuplicateNames: group.count - new Set(group.puzzles.map(p => p.name)).size };
  });
  // Existing groups are still selected in exactly the same order.
  const existing = JSON.parse(fs.readFileSync(Levels.DEFAULT_MANIFEST_PATH, 'utf8'));
  for (const group of existing.groups)
    assert.deepEqual(full.groups.find(g => g.id === group.id).puzzles, group.puzzles);
  return {
    format: full.format, version: full.version, source: full.source,
    selection: full.selection, scanRules: RULES, reservedRules: [], groups,
    summary: { groupCount: 12, expectedGroupCount: 12, totalPuzzles: puzzles.length,
      completeGroups: 12, incompleteGroups: 0 },
    gaps: [],
    audit: { baseMenu: full.audit.baseMenu.filter(g => RULES.includes(g.rule))
      .map(({ hard, nightmare, ...normal }) => normal), extraSingleRuleSets: [] },
    supplemental: {
      purpose: 'P/E/S normal menu selections only; no scan execution',
      baseManifest: Levels.DEFAULT_MANIFEST_PATH,
      baseManifestSha256: sha(Levels.DEFAULT_MANIFEST_PATH),
      identity: 'Full puzzle name includes rule, size, mine count and seed; seed alone is not a deduplication key.',
      deduplication: {
        sourceRows: stats.reduce((n, s) => n + s.sourceRows, 0),
        sourceUniqueNames: stats.reduce((n, s) => n + s.sourceUniqueNames, 0),
        sourceDuplicateNames: stats.reduce((n, s) => n + s.sourceDuplicateNames, 0),
        selectedRows: puzzles.length, selectedUniqueNames: new Set(puzzles.map(p => p.name)).size,
        selectedDuplicateNames: puzzles.length - new Set(puzzles.map(p => p.name)).size,
        selectedUniqueLineNumbers: new Set(puzzles.map(p => p.lineNo)).size,
        groups: stats,
      },
      scanStarted: false,
    },
  };
}

async function manifestTests(manifest, file) {
  const loaded = await Runner.loadManifest(file, 'reveal', true);
  const recordsByName = new Map(Levels.parseFile().records.map(record => [record.name, record]));
  assert.equal(loaded.levels.length, 1200);
  assert.equal(new Set(loaded.levels.map(level => level.key)).size, 1200);
  for (const group of manifest.groups) {
    const entry = loaded.levels.find(level => level.groupId === group.id);
    assert(entry);
    assert.equal(entry.options[FLAGS[group.rule]], true);
    assert.deepEqual(entry.rules, [group.rule]);
    const handle = Levels.createPuzzleHandle(loaded.dataset, entry.puzzleRef);
    assert.equal(handle.getOptions()[FLAGS[group.rule]], true);
    assert.deepEqual(handle.ruleCodes, [group.rule]);
    const rows = handle.getInitialRows();
    assert.equal(rows.length, group.size);
    assert(rows.every(row => row.length === group.size));
    const record = recordsByName.get(entry.puzzleRef.name);
    const decoded = Decoder.decodeLevel({ id: record.name, encoded: record.content,
      N: record.size, total: record.mineCount });
    assert.deepEqual(rows, decoded.rows);
    assert(Decoder.validateRunnerOptions(decoded.options).ok);
    assert(!('truth' in handle) && !('clueRows' in handle),
      '扫描 handle 不能泄漏全盘雷布局或未翻开的数字');
    if (group.size === 5) {
      // One original normal puzzle per rule exercises the actual reader,
      // total candidate, IHS #1 and worker path, without running a scan loop.
      const options = { ...entry.options, total: entry.total, propagator: true };
      const ctx = IHS.buildCtx(group.size, rows, options);
      const computed = IHS.computeHintsJs(group.size, rows, options);
      assert(!computed.err, computed.err);
      const first = sourceFirstHint(computed);
      const result = Worker.runRound({ N: group.size, rows, options: entry.options, total: entry.total });
      assert.equal(result.kind, 'hint');
      assert.equal(result.fallback, false);
      assert.deepEqual(result.target, first.target);
      assert.deepEqual(result.evidenceIndices, first.evidenceIndices);
      assert.deepEqual(result.evidence, first.evidenceIndices.map(i =>
        Worker.candidateToEvidence(ctx.cands[i])));
      assert.equal(result.cost, first.cost);
      assert.deepEqual(result.proofInput.evidence, result.evidence);
      assert.equal(result.proofInput.snake === true, result.evidence.some(e => e.kind === 'snake'));
      assert.equal(result.proofInput.total !== undefined, result.evidence.some(e => e.kind === 'total'));
      assert.equal(result.proofInput[FLAGS[group.rule]] === true,
        group.rule !== 'S' || result.evidence.some(e => e.kind === 'snake'));
      const authorized = result.evidence.filter(e => e.kind === 'clue')
        .map(e => ({ cell: e.cell, value: e.value }));
      if (result.certificate) assert.deepEqual(result.certificate.clues
        .map(e => ({ cell: e.cell, value: e.value })), authorized);
      // Human-proof coverage and the audit decision remain separate from
      // whether this round preserves the IHS-selected target and evidence.
      console.log(`PASS normal ${entry.name} #1 · cost=${first.cost} · evidence 未扩大` +
        ` · proof=${result.proverResult.ok ? 'found' : 'not-found'}`);
    }
  }
  console.log('PASS supplemental manifest · 12 normal 组 × 100 · authoritative loader / handle 不泄漏隐藏盘面');
}

async function run(outputPath) {
  const originalSha = sha(Levels.DEFAULT_MANIFEST_PATH);
  capabilityTests();
  roundTests();
  const manifest = supplementalManifest();
  assert.equal(manifest.supplemental.deduplication.selectedDuplicateNames, 0);
  assert.equal(manifest.supplemental.deduplication.selectedUniqueLineNumbers, 1200);
  const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'scan-pes-test-'));
  try {
    const testFile = path.join(temporary, 'supplemental.json');
    fs.writeFileSync(testFile, JSON.stringify(manifest));
    await manifestTests(manifest, testFile);
  } finally {
    fs.rmSync(temporary, { recursive: true, force: true });
  }
  assert.equal(sha(Levels.DEFAULT_MANIFEST_PATH), originalSha);
  if (outputPath) {
    const file = path.resolve(outputPath);
    assert.notEqual(file, path.resolve(Levels.DEFAULT_MANIFEST_PATH), '不得覆盖既有 scan_manifest');
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, JSON.stringify(manifest, null, 2) + '\n');
    console.log(`MANIFEST ${file}`);
  }
  assert.equal(sha(Levels.DEFAULT_MANIFEST_PATH), originalSha);
  const stats = manifest.supplemental.deduplication;
  console.log(`PASS P/E/S 扫描专项 · source=${stats.sourceRows} · selected=${stats.selectedRows}` +
    ` · duplicateNames=${stats.selectedDuplicateNames} · 既有 manifest 未改 · 未启动扫描`);
  return manifest;
}
module.exports = { run, supplementalManifest };
if (require.main === module) {
  const args = process.argv.slice(2);
  assert(args.length === 0 || args.length === 2 && args[0] === '--manifest',
    '用法 node hint-tool/test_scan_pes_integration.js [--manifest supplemental绝对路径]');
  run(args[1]).catch(error => { console.error(error.stack || error); process.exitCode = 1; });
}
