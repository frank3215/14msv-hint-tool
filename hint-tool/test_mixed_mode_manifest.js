'use strict';

/*
 * Narrow acceptance test for mixed_mode_manifest.js.
 * Reads the frozen puzzle database, replays deterministic normal-tier
 * GetPuzzles selection, checks the IL-derived [+] menu -> row-tag mapping,
 * rule scopes/coloring, 5..8 x 100 feasibility, ! exclusion, configurable
 * budgets, explicit unsupported behaviour, and real entry decoding.
 * It never runs proof search or modifies the frozen database.
 */

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const crypto = require('node:crypto');
const M = require('./mixed_mode_manifest.js');
const SL = require('./scan_levels.js');

const checks = [];
function ok(name, detail = '') {
  checks.push(name);
  console.log(`[PASS] ${name}${detail ? `: ${detail}` : ''}`);
}

function combo(meta) {
  const found = M.COMBINATIONS.find(c => c.rowMetadata === meta);
  assert.ok(found, `missing combo ${meta}`);
  return found;
}

function assertNoBang(value, where) {
  assert.ok(!String(value).includes('!'), `unexpected ! in ${where}: ${value}`);
}

function run() {
  assert.equal(M.FROZEN_DATA_SHA256,
    '2e729c6287bd1e4c421692c63dea1dc5f2c67543511cea2bf830cc03bc808fa5');
  const dataBytes = fs.readFileSync(M.DEFAULT_DATA_PATH);
  const actualSha = crypto.createHash('sha256').update(dataBytes).digest('hex');
  assert.equal(actualSha, M.FROZEN_DATA_SHA256);
  const lines = dataBytes.toString('utf8').split('\n');
  ok('source SHA-256 matches frozen database', actualSha);

  const manifest = M.buildMixedModeManifest({countPerGroup: 2});
  assert.equal(manifest.format, M.FORMAT);
  assert.equal(manifest.source.sha256, M.FROZEN_DATA_SHA256);
  ok('deterministic manifest built with small budget', `groups=${manifest.groups.length}, selected=${manifest.summary.selectedPuzzles}`);

  // -------------------------------------------------------------------------
  // 1. IL-derived menu -> row-tag mapping and legal matrix.
  // -------------------------------------------------------------------------
  assert.equal(M.COMBINATIONS.length, 154);
  const groupCounts = {};
  for (const c of M.COMBINATIONS) groupCounts[c.menuGroup] = (groupCounts[c.menuGroup] || 0) + 1;
  assert.deepEqual(groupCounts, {
    'base-plus': 49,
    'base-plus-hash': 7,
    'extra-combination': 11,
    'gallery-extra': 87,
  });
  assert.equal(new Set(M.COMBINATIONS.map(c => c.rowMetadata)).size, 154);

  const parsed = SL.parseFile(M.DEFAULT_DATA_PATH);
  const observedTwoRule = new Set();
  let literalPlusRows = 0;
  for (const rec of parsed.records) {
    if (rec.metadata.includes('[+]')) literalPlusRows++;
    const ruleTags = [...rec.metadata.matchAll(/\[([^\]]+)\]/g)]
      .map(m => m[1]).filter(tag => tag !== '@c');
    if (ruleTags.length === 2) observedTwoRule.add(rec.metadata);
  }
  assert.equal(literalPlusRows, 0);
  assert.deepEqual([...observedTwoRule].sort(), M.COMBINATIONS.map(c => c.rowMetadata).sort());
  ok('row tags match all 154 IL-derived combinations',
    '49 base [+] + 7 [+][#] + 11 appendix + 87 gallery; literal [+]=0');

  // base 49
  const leftBase = M.IL_SETS.LEFT_SETS.slice(1);
  const rightBase = M.IL_SETS.RIGHT_SETS.slice(1, -1);
  assert.equal(leftBase.length * rightBase.length, 49);
  const expectedBase = [];
  for (const l of leftBase) for (const r of rightBase) {
    expectedBase.push(`[${l}][${r}]${['M', 'N', '#', "#'"].includes(l) || ['M', 'N', '#', "#'"].includes(r) ? '[@c]' : ''}`);
  }
  assert.deepEqual(
    M.COMBINATIONS.filter(c => c.menuGroup === 'base-plus').map(c => c.rowMetadata),
    expectedBase,
  );
  for (const c of M.COMBINATIONS.filter(x => x.menuGroup === 'base-plus')) {
    assert.equal(c.tagPlacement, undefined);
    assert.equal(M.comboMenuKey(c, 5), '[+]5x5');
    assert.equal(M.comboMenuKey(c, 8), '[+]8x8');
    assert.equal(c.includeVanilla, false);
    assert.equal(c.shiftedIndex, false);
    assert.equal(c.scopes.globalRules.length, 1);
    assert.equal(c.scopes.localReadingRules.length, 1);
    assert.equal(c.scopes.coloring.present, ['M', 'N'].includes(c.tags[1]));
    assertNoBang(M.comboMenuKey(c, 8), 'base menu key');
  }
  assert.deepEqual(combo('[Q][M][@c]').tags, ['Q', 'M']);
  assert.equal(combo('[Q][M][@c]').displayTags, '[Q][M]');
  assert.equal(combo('[Q][M][@c]').rowMetadata, '[Q][M][@c]');
  assert.ok(!observedTwoRule.has('[Q][M]'));
  ok('base [+] menu maps to [G][L R][@c] row tags',
    '[+]5x5..8x8 <- 49 combos; display key omits [@c]');

  // base hash 7
  const expectedHash = leftBase.map(l => `[${l}][#][@c]`);
  assert.deepEqual(
    M.COMBINATIONS.filter(c => c.menuGroup === 'base-plus-hash').map(c => c.rowMetadata),
    expectedHash,
  );
  for (const c of M.COMBINATIONS.filter(x => x.menuGroup === 'base-plus-hash')) {
    assert.equal(M.comboMenuKey(c, 5), '[+][#]5x5');
    assert.equal(c.includeVanilla, false);
    assert.equal(c.shiftedIndex, true);
    assert.deepEqual(c.scopes.coloring.requiredBy, ['#']);
    assert.deepEqual(c.scopes.localReadingRules, ['#']);
    assertNoBang(M.comboMenuKey(c, 8), 'hash menu key');
  }
  ok('[+][#] menu maps to 7 [G][#][@c] row tags',
    'shifted normal complexity index max(5,size-1)');

  // extra 11
  const extraList = M.IL_SETS.EXTRA_LEFT_COMBINATIONS;
  assert.deepEqual(extraList, ['CD', 'CQ', 'CT', 'OQ', 'OT', 'QT', 'LM', 'MX', 'MN', 'NX', 'UW']);
  const extraCombos = M.COMBINATIONS.filter(c => c.menuGroup === 'extra-combination');
  assert.equal(extraCombos.length, 11);
  for (let i = 0; i < extraList.length; i++) {
    const code = extraList[i];
    const expected = `[${code[0]}][${code[1]}]${['M', 'N', '#', "#'"].includes(code[0]) || ['M', 'N', '#', "#'"].includes(code[1]) ? '[@c]' : ''}`;
    assert.equal(extraCombos[i].rowMetadata, expected);
    assert.equal(extraCombos[i].includeVanilla, true);
    assert.equal(extraCombos[i].shiftedIndex, false);
  }
  for (const meta of ['[C][D]', '[C][Q]', '[C][T]', '[O][Q]', '[O][T]', '[Q][T]']) {
    const c = combo(meta);
    assert.equal(c.scopes.globalRules.length, 2);
    assert.equal(c.scopes.localReadingRules.length, 0);
    assert.equal(c.scopes.coloring.present, false);
    assert.equal(c.scopes.baselineReading, 'V');
  }
  for (const meta of ['[L][M][@c]', '[M][X][@c]', '[M][N][@c]', '[N][X][@c]']) {
    const c = combo(meta);
    assert.equal(c.scopes.globalRules.length, 0);
    assert.equal(c.scopes.localReadingRules.length, 2);
    assert.equal(c.scopes.coloring.present, true);
    assert.ok(['M', 'N'].includes(c.scopes.coloring.requiredBy[0]));
  }
  assert.equal(combo('[U][W]').rowMetadata, '[U][W]');
  assert.deepEqual(combo('[U][W]').scopes.globalRules, ['U']);
  assert.deepEqual(combo('[U][W]').scopes.localReadingRules, ['W']);
  assert.equal(combo('[U][W]').scopes.coloring.present, false);
  assert.equal(M.comboMenuKey(combo('[L][M][@c]'), 5), '[L][M]5x5');
  assert.ok(!observedTwoRule.has('[L][M]'));
  ok('appendix EXTRA_LEFT_COMBINATIONS map to 11 row tags',
    '6 global+global, 4 local+local with @c, 1 U+W; includeVanilla=true');

  // gallery 87
  const gallerySet = new Set();
  for (const l of M.IL_SETS.LEFT_SETS_WITH_EXTRA.slice(1)) {
    for (const r of M.IL_SETS.RIGHT_SETS_WITH_EXTRA.slice(1)) {
      if (leftBase.includes(l) && (rightBase.includes(r) || r === '#')) continue;
      gallerySet.add(`[${l}][${r}]${['M', 'N', '#', "#'"].includes(l) || ['M', 'N', '#', "#'"].includes(r) ? '[@c]' : ''}`);
    }
  }
  const galleryCombos = M.COMBINATIONS.filter(c => c.menuGroup === 'gallery-extra');
  assert.equal(galleryCombos.length, 87);
  assert.deepEqual(galleryCombos.map(c => c.rowMetadata).sort(), [...gallerySet].sort());
  for (const c of galleryCombos) {
    assert.equal(c.includeVanilla, false);
    assert.equal(c.shiftedIndex, c.tags[1] === '#');
    assert.equal(c.scopes.coloring.present, c.tags.some(t => ['M', 'N', '#', "#'"].includes(t)));
    assert.equal(c.inGallery, true);
    assert.ok(!c.displayTags.includes('[@c]'));
    assertNoBang(M.comboMenuKey(c, 6), 'gallery menu key');
  }
  assert.equal(M.comboMenuKey(combo('[A][#][@c]'), 5), '[A][#]5x5');
  ok('gallery extra menu maps to 87 row tags',
    'left/right extra sets, right # shifted, normal keys omit @c');

  // -------------------------------------------------------------------------
  // 2. Rule scopes, coloring and decoder/runner support matrix.
  // -------------------------------------------------------------------------
  const qm = combo('[Q][M][@c]');
  assert.deepEqual(qm.scopes.globalRules, ['Q']);
  assert.deepEqual(qm.scopes.localReadingRules, ['M']);
  assert.equal(qm.scopes.baselineReading, null);
  assert.equal(qm.scopes.coloring.present, true);
  assert.deepEqual(qm.scopes.coloring.requiredBy, ['M']);
  assert.equal(qm.scopes.expectedOptions.quad, true);
  assert.equal(qm.scopes.expectedOptions.multi, true);
  assert.equal(qm.scopes.expectedOptions.coloring, 'checker');

  const lm = combo('[L][M][@c]');
  assert.deepEqual(lm.scopes.globalRules, []);
  assert.deepEqual(lm.scopes.localReadingRules, ['L', 'M']);
  assert.equal(lm.scopes.expectedOptions.liar, true);
  assert.equal(lm.scopes.expectedOptions.multi, true);
  assert.equal(lm.scopes.expectedOptions.coloring, 'checker');

  const cd = combo('[C][D]');
  assert.deepEqual(cd.scopes.globalRules, ['C', 'D']);
  assert.deepEqual(cd.scopes.localReadingRules, []);
  assert.equal(cd.scopes.baselineReading, 'V');
  assert.equal(cd.scopes.expectedOptions.conn, true);
  assert.equal(cd.scopes.expectedOptions.domino, true);
  assert.equal(cd.scopes.expectedOptions.coloring, undefined);
  ok('global/local/coloring scopes separated',
    'Q+M @c, L+M @c, C+D baseline V/no @c, U+W, A+#@c');

  assert.equal(manifest.feasibility.combinations, 154);
  assert.equal(manifest.feasibility.full100Count, 149);
  assert.equal(manifest.feasibility.short100Count, 5);
  assert.equal(manifest.feasibility.supportedCombinations, 55);
  assert.equal(manifest.feasibility.supportedFull100Count, 53);
  assert.deepEqual([...manifest.feasibility.supportedShort100].sort(), ['[S][L]', '[S][N][@c]']);
  assert.equal(manifest.unsupported.count, 99);
  assert.equal(manifest.unsupported.decoderUnsupported, 95);
  assert.equal(manifest.unsupported.runnerUnsupported, 4);
  assert.equal(manifest.summary.totalLegalCombinationsInRegistry, 154);
  assert.equal(manifest.summary.supportedCombinations, 55);

  const expectedShort = {
    '[S][L]': {5: 78, 6: 100, 7: 100, 8: 64},
    '[S][N][@c]': {5: 23, 6: 71, 7: 47, 8: 28},
    '[S][K]': {5: 97, 6: 100, 7: 100, 8: 68},
    '[B][K]': {5: 100, 6: 100, 7: 74, 8: 38},
    "[H][W']": {5: 100, 6: 100, 7: 76, 8: 47},
  };
  assert.deepEqual(
    manifest.feasibility.short100.map(s => s.rowMetadata).sort(),
    Object.keys(expectedShort).sort(),
  );
  for (const s of manifest.feasibility.short100) {
    for (const size of [5, 6, 7, 8]) {
      assert.equal(s.perSize[size].matching, expectedShort[s.rowMetadata][size]);
      assert.equal(s.perSize[size].canFill100, expectedShort[s.rowMetadata][size] >= 100);
    }
  }
  for (const meta of ['[Q][M][@c]', '[L][M][@c]', '[C][D]']) {
    const entry = manifest.combinations.find(c => c.rowMetadata === meta);
    assert.ok(entry, `missing manifest matrix entry ${meta}`);
    assert.equal(entry.support.supported, true);
    for (const size of [5, 6, 7, 8]) {
      assert.equal(entry.feasibility[size].matching, 100);
      assert.equal(entry.feasibility[size].canFill100, true);
    }
  }
  const unsupportedByMeta = new Map(manifest.unsupported.combinations.map(u => [u.rowMetadata, u]));
  assert.deepEqual(unsupportedByMeta.get('[Q][#][@c]').support.unsupported, ['#']);
  assert.deepEqual(unsupportedByMeta.get('[A][#][@c]').support.unsupportedTags, ['A', '#']);
  assert.deepEqual(unsupportedByMeta.get('[U][W]').support.unsupportedTags, ['U']);
  assert.deepEqual(unsupportedByMeta.get('[S][K]').support.unsupportedTags, ['K']);
  assert.deepEqual(unsupportedByMeta.get("[H][W']").support.unsupportedTags, ['H', "W'"]);
  assert.deepEqual(unsupportedByMeta.get('[D][X]').support.unsupported, ['cross+domino']);
  assert.deepEqual(unsupportedByMeta.get('[M][X][@c]').support.unsupported, ['cross+multi']);
  assert.deepEqual(unsupportedByMeta.get('[M][N][@c]').support.unsupported, ['cancellation+multi']);
  assert.deepEqual(unsupportedByMeta.get('[N][X][@c]').support.unsupported, ['cross+cancellation']);
  assert.equal(unsupportedByMeta.has('[Q][M][@c]'), false);
  assert.equal(manifest.integrity.schema, 'sha256-canonical-json-v1');
  assert.match(manifest.integrity.sha256, /^[0-9a-f]{64}$/);
  assert.equal(manifest.feasibility.pairStats.totalPairs, 616);
  assert.equal(manifest.feasibility.pairStats.corpusRawFull100, 614);
  assert.equal(manifest.feasibility.pairStats.officialNormalFull100, 604);
  assert.equal(manifest.feasibility.pairStats.rawButNotNormalShort, 10);
  assert.equal(manifest.feasibility.pairStats.rawUnder100, 2);
  assert.equal(manifest.feasibility.pairStats.vanillaAffected, 0);
  assert.deepEqual(
    manifest.feasibility.pairStats.rawUnder100Pairs.map(p => [p.rowMetadata, p.size, p.corpusRawPool, p.officialNormalMenuPool]),
    [["[H][W']", 7, 88, 76], ["[H][W']", 8, 63, 47]],
  );
  const sn5 = manifest.feasibility.sn5;
  assert.equal(sn5.corpusRawPool, 123);
  assert.equal(sn5.vanillaFlagRows, 0);
  assert.equal(sn5.officialNormalMenuPool, 23);
  assert.equal(sn5.officialNormalMenuIncludeAllVanilla, 23);
  assert.equal(sn5.hardMenuPool, 100);
  assert.equal(sn5.nightmareMenuPool, 0);
  assert.equal(sn5.manifestSelected, 2);
  const sn5Short = manifest.feasibility.short100.find(s => s.rowMetadata === '[S][N][@c]');
  assert.equal(sn5Short.perSize[5].corpusRawPool, 123);
  assert.equal(sn5Short.perSize[5].officialNormalMenuPool, 23);
  assert.equal(sn5Short.perSize[5].hardMenuPool, 100);
  assert.equal(sn5Short.perSize[5].vanillaFlagRows, 0);
  ok('normal 5..8 x 100 feasibility and explicit support matrix',
    'official normal 604/616, corpus raw 614/616; 149/154 fill normal 100; 55 supported (53 full, 2 short), 99 explicit unsupported (95 decoder + 4 runner); SN5 123 raw = 23 normal + 100 hard, V;=0');

  // -------------------------------------------------------------------------
  // 3. No ! tier, raw line/source preservation, no answer/evidence injection.
  // -------------------------------------------------------------------------
  assert.equal(manifest.tier.name, 'normal');
  assert.equal(manifest.tier.suffix, '');
  assert.equal(manifest.tier.bang, false);
  assert.deepEqual(manifest.tier.excludedSuffixes, ['!', '!!']);
  assert.equal(manifest.boundary.truthIncluded, false);
  assert.equal(manifest.boundary.solutionSummaryIncluded, false);
  assert.equal(manifest.boundary.evidenceIncluded, false);
  for (const group of manifest.groups) {
    assert.equal(group.difficulty, 'normal');
    assert.equal(group.tier, 'normal');
    assert.equal(group.suffix, '');
    assert.equal(group.bang, false);
    assertNoBang(group.id, 'group id');
    assertNoBang(group.menuKey, 'group menuKey');
    assertNoBang(group.rowMetadata, 'group rowMetadata');
    assert.equal(group.puzzles.length, group.selected);
    assert.equal(group.selected, 2);
    assert.equal(group.complete, true);
    for (const puzzle of group.puzzles) {
      assert.equal(puzzle.metadata, group.rowMetadata);
      const line = lines[puzzle.lineNo];
      assert.equal(line, puzzle.rawLine);
      assert.equal(puzzle.sourceSha256, manifest.source.sha256);
      assertNoBang(puzzle.rawLine, 'raw puzzle line');
      assert.equal(Object.prototype.hasOwnProperty.call(puzzle, 'truth'), false);
      assert.equal(Object.prototype.hasOwnProperty.call(puzzle, 'solutionSummary'), false);
      assert.equal(Object.prototype.hasOwnProperty.call(puzzle, 'evidence'), false);
      assert.ok(puzzle.key.startsWith(`${group.id}/`));
    }
  }
  ok('manifest preserves raw lines/source hash and excludes ! entries',
    `220 groups x 2 puzzles verified at original lineNo; normal suffix=""`);

  assert.throws(() => M.buildMixedModeManifest({tier: 'hard'}), err => err.code === 'BANG_TIER_EXCLUDED');
  assert.throws(() => M.buildMixedModeManifest({difficulty: 'nightmare'}), err => err.code === 'BANG_TIER_EXCLUDED');
  assert.throws(() => M.buildMixedModeManifest({suffix: '!'}), err => err.code === 'BANG_TIER_EXCLUDED');
  assert.throws(() => M.buildMixedModeManifest({includeBang: true}), err => err.code === 'BANG_TIER_EXCLUDED');
  assert.throws(() => M.comboMenuKey(qm, 5, '!'), err => err.code === 'BANG_TIER_EXCLUDED');
  assert.equal(M.isExcludedBangRecord({name: '[Q][M][@c]!5x5-10-1', metadata: '[Q][M][@c]', id: '1'}), true);
  assert.equal(M.isExcludedBangRecord({name: '[Q][M][@c]5x5-10-1', metadata: '[Q][M][@c]', id: '1'}), false);
  ok('hard/nightmare and ! options are rejected explicitly');

  // -------------------------------------------------------------------------
  // 4. Configurable budget (not capped by original 100 example), determinism.
  // -------------------------------------------------------------------------
  const opts = {combos: ['[Q][M][@c]', '[L][M][@c]'], sizes: [5], countPerGroup: 2};
  const m1 = M.buildMixedModeManifest(opts);
  const m2 = M.buildMixedModeManifest(opts);
  assert.equal(JSON.stringify(m1), JSON.stringify(m2));
  assert.equal(m1.groups.length, 2);
  assert.equal(m1.summary.selectedPuzzles, 4);
  assert.deepEqual(m1.groups.map(g => g.puzzles.length), [2, 2]);

  const mTotal = M.buildMixedModeManifest({
    combos: ['[Q][M][@c]', '[L][M][@c]'], sizes: [5], countPerGroup: 5, totalBudget: 3,
  });
  assert.equal(mTotal.summary.selectedPuzzles, 3);
  assert.deepEqual(mTotal.groups.map(g => g.puzzles.length), [3, 0]);
  assert.equal(mTotal.groups[0].allowedByBudget, 3);
  assert.equal(mTotal.groups[1].allowedByBudget, 0);
  assert.equal(mTotal.groups[0].shortfall, 2);
  assert.equal(mTotal.groups[1].shortfall, 5);

  const mZero = M.buildMixedModeManifest({
    combos: ['[Q][M][@c]'], sizes: [5], countPerGroup: 0,
  });
  assert.equal(mZero.summary.selectedPuzzles, 0);
  assert.equal(mZero.groups[0].requested, 0);
  assert.equal(mZero.groups[0].complete, true);

  // Synthetic 150-matching dataset: verify budget 120 is not clamped at 100.
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'mixed-mode-'));
  try {
    const tmpFile = path.join(tmpDir, 'all_puzzles_dedup.txt');
    const syntheticLines = ['!!CLEARED'];
    const content = 'f'.repeat(10) + 'q'.repeat(15);
    for (let i = 0; i < 150; i++) {
      syntheticLines.push(`[C][D]5x5-10-${9000 + i}\t${content}\t2x1`);
    }
    fs.writeFileSync(tmpFile, syntheticLines.join('\n') + '\n', 'utf8');
    const tmpSha = crypto.createHash('sha256').update(fs.readFileSync(tmpFile)).digest('hex');
    const mBig = M.buildMixedModeManifest({
      dataPath: tmpFile,
      expectedSourceSha256: tmpSha,
      combos: ['[C][D]'],
      sizes: [5],
      countPerGroup: 120,
    });
    assert.equal(mBig.groups.length, 1);
    assert.equal(mBig.groups[0].pages.matchingBeforeTake, 150);
    assert.equal(mBig.groups[0].selected, 120);
    assert.equal(mBig.groups[0].puzzles.length, 120);
    assert.equal(mBig.groups[0].canFill100, true);
    assert.equal(mBig.groups[0].shortfall, 0);
    assert.equal(mBig.groups[0].puzzles[0].rawLine, syntheticLines[1]);
    ok('budget is configurable/deterministic and not capped at 100',
      'real normal data budget 2/3/0; synthetic 150-match combo budget 120 selected 120');
  } finally {
    fs.rmSync(tmpDir, {recursive: true, force: true});
  }

  // -------------------------------------------------------------------------
  // 5. Loader roundtrip.
  // -------------------------------------------------------------------------
  const tmpDir2 = fs.mkdtempSync(path.join(os.tmpdir(), 'mixed-mode-load-'));
  try {
    const smallPath = path.join(tmpDir2, 'manifest.json');
    const smallManifest = M.buildMixedModeManifest({
      combos: ['[L][M][@c]'], sizes: [5], countPerGroup: 3,
    });
    fs.writeFileSync(smallPath, JSON.stringify(smallManifest, null, 2) + '\n', 'utf8');
    const loaded = M.loadMixedModeManifest(smallPath, {dataPath: M.DEFAULT_DATA_PATH});
    assert.equal(loaded.verifiedPuzzles, 3);
    assert.equal(loaded.verifiedGroups, 1);
    assert.equal(loaded.sourceSha256, M.FROZEN_DATA_SHA256);
    assert.equal(loaded.integrityVerified, true);
    assert.equal(loaded.canonicalSelectionVerified, true);
    assert.equal(loaded.manifest.groups[0].puzzles.length, 3);

    const writeT = (name, mutate) => {
      const copy = JSON.parse(JSON.stringify(smallManifest));
      mutate(copy);
      const file = path.join(tmpDir2, `${name}.json`);
      fs.writeFileSync(file, JSON.stringify(copy, null, 2) + '\n', 'utf8');
      return file;
    };
    const expectLoadReject = (name, mutate, expectedCode) => {
      const file = writeT(name, mutate);
      assert.throws(
        () => M.loadMixedModeManifest(file, {dataPath: M.DEFAULT_DATA_PATH}),
        err => {
          assert.ok(err && err.code, `${name}: missing error code`);
          if (expectedCode) assert.equal(err.code, expectedCode, `${name}: ${err.code} ${err.message}`);
          return true;
        },
      );
    };
    expectLoadReject('source_sha_missing', m => { delete m.source.sha256; }, 'SOURCE_SHA256_MISMATCH');
    expectLoadReject('source_sha_wrong', m => { m.source.sha256 = '0'.repeat(64); }, 'SOURCE_SHA256_MISMATCH');
    expectLoadReject('puzzle_source_sha', m => { m.groups[0].puzzles[0].sourceSha256 = 'deadbeef'; }, 'PUZZLE_SOURCE_SHA_MISMATCH');
    expectLoadReject('puzzle_size', m => { m.groups[0].puzzles[0].size = 6; }, 'MANIFEST_ENTRY_MISMATCH');
    expectLoadReject('puzzle_metadata', m => { m.groups[0].puzzles[0].metadata = '[X][Y]'; }, 'MANIFEST_ENTRY_MISMATCH');
    expectLoadReject('group_metadata', m => {
      m.groups[0].rowMetadata = '[A][B]'; m.groups[0].combo = '[A][B]';
    }, 'CANONICAL_MENU_MISMATCH');
    expectLoadReject('group_menu_key', m => { m.groups[0].menuKey = '[L][M][@c]5x5'; }, 'CANONICAL_MENU_MISMATCH');
    expectLoadReject('group_include_vanilla', m => { m.groups[0].includeVanilla = false; }, 'CANONICAL_MENU_MISMATCH');
    expectLoadReject('coordinated_line_swap', m => {
      const other = SL.parsePuzzleLine(lines[1], 1);
      const p = m.groups[0].puzzles[0];
      p.lineNo = 1; p.rawLine = lines[1]; p.name = other.name; p.id = other.id;
      p.size = other.size; p.mines = other.mineCount; p.metadata = other.metadata;
      p.vanillaFlag = other.vanillaFlag;
    }, 'MANIFEST_ENTRY_MISMATCH');
    const lmRecords = parsed.bySet.get('[L][M][@c]-5x5') || [];
    const selectedLineNos = new Set(smallManifest.groups[0].puzzles.map(p => p.lineNo));
    const unselected = lmRecords.find(rec => !selectedLineNos.has(rec.lineNo));
    assert.ok(unselected);
    expectLoadReject('coordinated_same_metadata_swap_no_integrity', m => {
      const p = m.groups[0].puzzles[0];
      p.lineNo = unselected.lineNo;
      p.rawLine = lines[unselected.lineNo];
      p.name = unselected.name; p.id = unselected.id;
      p.size = unselected.size; p.mines = unselected.mineCount;
      p.metadata = unselected.metadata; p.vanillaFlag = unselected.vanillaFlag;
      delete m.integrity;
    }, 'MANIFEST_ENTRY_MISMATCH');
    expectLoadReject('duplicate_puzzle', m => {
      m.groups[0].puzzles.push(JSON.parse(JSON.stringify(m.groups[0].puzzles[0])));
    }, 'MANIFEST_ENTRY_MISMATCH');
    expectLoadReject('duplicate_group', m => {
      m.groups.push(JSON.parse(JSON.stringify(m.groups[0])));
    }, 'DUPLICATE_GROUP');
    expectLoadReject('tier_hard', m => {
      m.tier.name = 'hard'; m.tier.suffix = '!';
      m.groups[0].tier = 'hard'; m.groups[0].suffix = '!';
    }, 'BANG_TIER_EXCLUDED');
    expectLoadReject('group_tier_hard', m => {
      m.groups[0].tier = 'hard'; m.groups[0].suffix = '!';
    }, 'BANG_TIER_EXCLUDED');
    expectLoadReject('budget_negative_count', m => { m.budget.countPerGroup = -1; }, 'INVALID_OPTIONS');
    expectLoadReject('budget_negative_total', m => { m.budget.totalBudget = -1; }, 'INVALID_OPTIONS');
    expectLoadReject('budget_size_4', m => { m.budget.sizes = [4]; }, 'INVALID_OPTIONS');
    expectLoadReject('budget_supported_only_string', m => { m.budget.supportedOnly = 'yes'; }, 'INVALID_OPTIONS');
    expectLoadReject('integrity_sha_tamper', m => { m.integrity.sha256 = '0'.repeat(64); }, 'MANIFEST_INTEGRITY_MISMATCH');
    assert.throws(
      () => M.loadMixedModeManifest(smallPath, {dataPath: M.DEFAULT_DATA_PATH, verifyLines: false}),
      err => err.code === 'INVALID_OPTIONS',
    );
    const legacyPath = writeT('legacy_no_integrity', m => { delete m.integrity; });
    const legacyLoaded = M.loadMixedModeManifest(legacyPath, {dataPath: M.DEFAULT_DATA_PATH});
    assert.equal(legacyLoaded.verifiedPuzzles, 3);
    assert.equal(legacyLoaded.integrityVerified, false);
    assert.equal(legacyLoaded.canonicalSelectionVerified, true);
    const oldManifestPath = path.join(path.dirname(M.DEFAULT_DATA_PATH), 'dsh-true-plus-data-manifest.json');
    if (fs.existsSync(oldManifestPath)) {
      const oldLoaded = M.loadMixedModeManifest(oldManifestPath, {dataPath: M.DEFAULT_DATA_PATH});
      assert.equal(oldLoaded.verifiedPuzzles, 21711);
      assert.equal(oldLoaded.integrityVerified, false);
    }
    ok('loadMixedModeManifest verifies raw lines, source hash and canonical selection; rejects tamper/duplicates/tier/budget',
      'legacy canonical manifest accepted; 20+ tamper cases rejected with explicit codes');
  } finally {
    fs.rmSync(tmpDir2, {recursive: true, force: true});
  }

  // -------------------------------------------------------------------------
  // 6. Real-combination entry collection and decoding (no proof search).
  // -------------------------------------------------------------------------
  const collected = M.collectRealCombinationSamples();
  assert.equal(collected.source.sha256, M.FROZEN_DATA_SHA256);
  const sampleById = new Map(collected.samples.map(s => [s.id, s]));
  assert.deepEqual(collected.samples.map(s => s.id), M.SAMPLE_SPECS.map(s => s.id));

  for (const id of ['base-q-m', 'extra-l-m', 'promotion-c-d']) {
    const sample = sampleById.get(id);
    assert.equal(sample.decode.ok, true, `${id} decode failed: ${sample.decode.code}`);
    assert.equal(sample.decode.supported, true);
    assert.equal(sample.decode.fallbackToV, false);
    assert.equal(sample.task.rawLine, lines[sample.task.lineNo]);
    assert.equal(sample.task.sourceSha256, M.FROZEN_DATA_SHA256);
    assert.equal(sample.decode.decoded.rows.length, sample.task.size);
    assert.match(sample.decode.decoded.rows.join(''), /^[0-9.?F]+$/);
    const expected = sample.decode.combo.scopes.expectedOptions;
    for (const flag of ['conn', 'outside', 'quad', 'triple', 'domino', 'multi', 'liar',
      'wall', 'cancellation', 'cross', 'p', 'e', 'snake', 'balance']) {
      assert.equal(Boolean(sample.decode.decoded.options[flag]), Boolean(expected[flag]));
    }
    assert.equal(sample.decode.decoded.options.coloring, expected.coloring);
    const proof = sample.decode.proofBoard;
    assert.ok(proof);
    assert.equal(proof.evidence, null);
    assert.equal(proof.targets, null);
    assert.equal(proof.truthIncluded, false);
    assert.equal(proof.clueRowsIncluded, false);
    assert.equal(proof.solutionIncluded, false);
    assert.equal(proof.rawLineIncluded, false);
    assert.equal(Object.prototype.hasOwnProperty.call(proof, 'truth'), false);
    assert.equal(Object.prototype.hasOwnProperty.call(proof, 'clueRows'), false);
    assert.equal(Object.prototype.hasOwnProperty.call(proof, 'solutionSummary'), false);
    assert.ok(!JSON.stringify(proof).includes(sample.task.rawLine));
  }
  const baseSample = sampleById.get('base-q-m');
  assert.equal(baseSample.rowMetadata, '[Q][M][@c]');
  assert.equal(baseSample.task.vanillaFlag, false);
  assert.equal(baseSample.decode.decoded.options.quad, true);
  assert.equal(baseSample.decode.decoded.options.multi, true);
  assert.equal(baseSample.decode.decoded.options.coloring, 'checker');
  assert.deepEqual(baseSample.decode.scopes.globalRules, ['Q']);
  assert.deepEqual(baseSample.decode.scopes.localReadingRules, ['M']);

  const lmSample = sampleById.get('extra-l-m');
  assert.equal(lmSample.rowMetadata, '[L][M][@c]');
  assert.equal(lmSample.task.vanillaFlag, true);
  assert.equal(lmSample.decode.decoded.options.liar, true);
  assert.equal(lmSample.decode.decoded.options.multi, true);
  assert.equal(lmSample.decode.decoded.options.coloring, 'checker');
  assert.deepEqual(lmSample.decode.scopes.globalRules, []);
  assert.deepEqual(lmSample.decode.scopes.localReadingRules, ['L', 'M']);

  const cdSample = sampleById.get('promotion-c-d');
  assert.equal(cdSample.rowMetadata, '[C][D]');
  assert.equal(cdSample.task.size, 6);
  assert.equal(cdSample.decode.decoded.options.conn, true);
  assert.equal(cdSample.decode.decoded.options.domino, true);
  assert.equal(cdSample.decode.decoded.options.coloring, undefined);
  assert.deepEqual(cdSample.decode.scopes.globalRules, ['C', 'D']);
  assert.deepEqual(cdSample.decode.scopes.localReadingRules, []);
  assert.equal(cdSample.decode.scopes.baselineReading, 'V');
  assert.ok(collected.promotion.changedKeyConditions.length >= 3);
  assert.equal(collected.promotion.summary.fromCombos, true);
  assert.equal(collected.promotion.summary.toCombos, true);

  const validTask = baseSample.task;
  const expectDecodeReject = (task, opts, expectedCode) => {
    const result = M.decodeMixedTask(task, opts);
    assert.equal(result.ok, false, `expected reject ${expectedCode}`);
    assert.equal(result.fallbackToV, false);
    assert.equal(result.proofBoard, null);
    assert.equal(result.decoded, null);
    assert.ok(Array.isArray(result.unsupported) && result.unsupported.length > 0);
    if (expectedCode) assert.equal(result.code, expectedCode, `${result.code}: ${result.message}`);
    return result;
  };
  expectDecodeReject(validTask, {sourceSha256: '0'.repeat(64)}, 'SOURCE_SHA256_MISMATCH');
  expectDecodeReject({...validTask, sourceSha256: 'deadbeef'}, {}, 'SOURCE_SHA256_MISMATCH');
  expectDecodeReject({...validTask, sourceSha256: '0'.repeat(64)}, {sourceSha256: M.FROZEN_DATA_SHA256},
    'SOURCE_SHA256_MISMATCH');
  expectDecodeReject({
    rawLine: validTask.rawLine, lineNo: validTask.lineNo, size: 8, metadata: '[X][Y]',
  }, {sourceSha256: M.FROZEN_DATA_SHA256}, 'TASK_FIELD_MISMATCH');
  expectDecodeReject({
    rawLine: validTask.rawLine.replace('\t', '!\t'),
    lineNo: validTask.lineNo,
  }, {sourceSha256: M.FROZEN_DATA_SHA256}, 'BANG_TIER_EXCLUDED');
  expectDecodeReject({...validTask, tier: 'hard'}, {sourceSha256: M.FROZEN_DATA_SHA256},
    'BANG_TIER_EXCLUDED');
  expectDecodeReject({...validTask, suffix: '!'}, {sourceSha256: M.FROZEN_DATA_SHA256},
    'BANG_TIER_EXCLUDED');
  expectDecodeReject({...validTask, lineNo: 0}, {sourceSha256: M.FROZEN_DATA_SHA256},
    'TASK_LOCATION_MISMATCH');
  const noHashTask = {...validTask};
  delete noHashTask.sourceSha256;
  expectDecodeReject(noHashTask, {}, 'SOURCE_SHA256_REQUIRED');
  expectDecodeReject({...validTask, countPerGroup: -1}, {sourceSha256: M.FROZEN_DATA_SHA256},
    'INVALID_OPTIONS');
  ok('real entries collected and decoded via new entry',
    'base [Q][M][@c]5x5, extra [L][M][@c]5x5, promotion [C][D]6x6; source/hash/line/field/tier/!/budget tamper rejected with proofBoard=null, fallbackToV=false');

  const unsupportedHash = sampleById.get('unsupported-q-hash');
  assert.equal(unsupportedHash.decode.ok, false);
  assert.equal(unsupportedHash.decode.code, 'UNSUPPORTED_MODE');
  assert.ok(unsupportedHash.decode.unsupported.includes('#'));
  assert.equal(unsupportedHash.decode.fallbackToV, false);
  assert.equal(unsupportedHash.decode.proofBoard, null);
  assert.equal(unsupportedHash.decode.decoded, null);
  assert.equal(unsupportedHash.decode.diagnostic, null);

  const runnerUnsupported = sampleById.get('runner-unsupported-m-x');
  assert.equal(runnerUnsupported.decode.ok, false);
  assert.equal(runnerUnsupported.decode.code, 'UNSUPPORTED_RUNNER_OPTIONS');
  assert.ok(runnerUnsupported.decode.unsupported.includes('cross+multi'));
  assert.equal(runnerUnsupported.decode.fallbackToV, false);
  assert.equal(runnerUnsupported.decode.proofBoard, null);
  assert.equal(runnerUnsupported.decode.decoded, null);
  assert.equal(runnerUnsupported.decode.diagnostic.options.multi, true);
  assert.equal(runnerUnsupported.decode.diagnostic.options.cross, true);
  assert.equal(runnerUnsupported.decode.diagnostic.options.coloring, 'checker');
  ok('unsupported combinations fail explicitly with no V fallback',
    '[Q][#][@c] -> UNSUPPORTED_MODE [#]; [M][X][@c] -> UNSUPPORTED_RUNNER_OPTIONS [cross+multi]');

  // A non-combination [V] row must be rejected by the combination entry.
  const vRow = parsed.records.find(rec => rec.metadata === '[V]');
  assert.ok(vRow);
  const vDecode = M.decodeMixedTask({
    rawLine: lines[vRow.lineNo], lineNo: vRow.lineNo, name: vRow.name,
  }, {sourceSha256: M.FROZEN_DATA_SHA256});
  assert.equal(vDecode.ok, false);
  assert.equal(vDecode.code, 'UNSUPPORTED_COMBINATION');
  assert.equal(vDecode.fallbackToV, false);
  assert.equal(vDecode.proofBoard, null);
  ok('lone [V] row rejected by combination entry (no implicit fallback)');

  console.log(`\nPASS mixed_mode_manifest (${checks.length} checks: 154 legal combos; 149/154 fill normal 5..8 x100; 55 supported, 99 explicit unsupported; 3 decoded samples + 2 explicit unsupported)`);
}

try {
  run();
} catch (error) {
  console.error(error && error.stack ? error.stack : String(error));
  process.exitCode = 1;
}
