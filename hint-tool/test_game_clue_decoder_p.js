'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const D = require('./game_clue_decoder.js');
const Levels = require('./scan_levels.js');

// Count runs in the raw truth ring by cutting at an empty position, then
// matching maximal strings of mines. Do not call wall2_core or engine here.
function rawPValue(encoded, N, cell) {
  const r = Math.floor(cell / N), c = cell % N;
  const around = [
    [r - 1, c - 1], [r - 1, c], [r - 1, c + 1], [r, c + 1],
    [r + 1, c + 1], [r + 1, c], [r + 1, c - 1], [r, c - 1],
  ].map(([rr, cc]) =>
    rr >= 0 && rr < N && cc >= 0 && cc < N && /[fF]/.test(encoded[rr * N + cc])
      ? '1' : '0'
  ).join('');
  const cut = around.indexOf('0');
  if (cut < 0) return 1;
  const linear = around.slice(cut) + around.slice(0, cut);
  return (linear.match(/1+/g) || []).length;
}

function factsOf(rows) {
  return [...rows.join('')].map(ch => ch === '.' ? -1 : ch === 'F' ? 1 : 0);
}

function checkRawP(input) {
  const decoded = D.decodeLevel(input);
  const expectedInitial = [];
  const expectedFull = [];
  const expectedFacts = [];
  const expectedTruth = [];
  for (let cell = 0; cell < input.encoded.length; cell++) {
    const ch = input.encoded[cell];
    assert.ok('sSfFqQ'.includes(ch), '代表盘必须使用原生 P 字形');
    const mine = ch === 'f' || ch === 'F';
    expectedTruth.push(Number(mine));
    let full;
    if (mine) full = 'F';
    else if (ch === 'q' || ch === 'Q') full = '?';
    else {
      const value = rawPValue(input.encoded, input.N, cell);
      assert.ok(value >= 0 && value <= 4);
      full = String(value);
      assert.equal(decoded.truth[cell], 0, '所有 P 线索自身安全');
    }
    expectedFull.push(full);
    expectedInitial.push(ch === ch.toUpperCase() ? full : '.');
    expectedFacts.push(ch === 'F' ? 1 : ch === 'S' || ch === 'Q' ? 0 : -1);
  }
  assert.deepEqual([...decoded.truth], expectedTruth, input.id + ' rawmodel');
  assert.equal(decoded.truth.reduce((a, b) => a + b, 0), input.total);
  const rowsOf = chars => Array.from({ length: input.N }, (_, r) =>
    chars.slice(r * input.N, (r + 1) * input.N).join(''));
  assert.deepEqual(decoded.rows, rowsOf(expectedInitial), input.id + ' 初始逐格值');
  assert.deepEqual(decoded.clueRows, rowsOf(expectedFull), input.id + ' 全翻开逐格值');
  assert.deepEqual(factsOf(decoded.rows), expectedFacts, input.id + ' 已知雷/空/未知');
  const clueCount = (input.encoded.match(/[sS]/g) || []).length;
  const visibleCount = (input.encoded.match(/S/g) || []).length;
  assert.equal((decoded.clueRows.join('').match(/[0-4]/g) || []).length, clueCount);
  assert.equal((decoded.rows.join('').match(/[0-4]/g) || []).length, visibleCount);
  assert.equal(decoded.options.p, true);
  for (const flag of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'snake'])
    assert.equal(decoded.options[flag], false);
  const runner = D.validateRunnerOptions(decoded.options);
  assert.equal(runner.ok, false);
  assert.deepEqual(runner.unsupported, ['p']);
  assert.deepEqual(runner.errors, []);
  return { decoded, clueCount, visibleCount,
    knownSafe: expectedFacts.filter(value => value === 0).length,
    knownMine: expectedFacts.filter(value => value === 1).length };
}

// The existing manifest audits P in baseMenu, but does not yet put P in scan
// groups. Reuse its source and the existing native normal-tier selector.
// Parse the corpus once; only decode one selected P level per board size.
const manifest = JSON.parse(fs.readFileSync(Levels.DEFAULT_MANIFEST_PATH, 'utf8'));
const parsed = Levels.parseFile(manifest.source.path);
const config = Levels.BASE_MENU_SETS.find(entry => entry.symbol === 'P');
assert.ok(config);
for (const N of [5, 6, 7, 8]) {
  const audit = manifest.audit.baseMenu.find(entry => entry.rule === 'P' && entry.size === N);
  assert.ok(audit, 'manifest 必须记录 P/' + N);
  assert.equal(audit.rules, config.rules);
  const records = parsed.bySet.get(`${audit.rules}-${N}x${N}`);
  assert.equal(records.length, audit.available);
  const selected = Levels.selectTier(records, 'normal', N, config.includeVanilla);
  assert.equal(selected.length, audit.normal.selected);
  const record = selected[0];
  assert.ok(record && record.metadata === '[P]' && !record.demo);
  const result = checkRawP({
    id: record.name, encoded: record.content, N, total: record.mineCount,
  });
  assert.ok(result.clueCount > result.visibleCount, '代表盘须包含隐藏 P 线索');
  console.log(`${record.name}: clues=${result.clueCount}, visible=${result.visibleCount}, ` +
    `knownSafe=${result.knownSafe}, knownMine=${result.knownMine}`);
}

// Two separated corner mines read 2. Hidden s/f/q remain unknown, while S/F/Q
// remain visible; every opened clue and blank is safe.
{
  const { decoded } = checkRawP({
    id: '[P]3x3-3-1', N: 3, total: 3, encoded: 'SfQfqFsqQ',
  });
  assert.deepEqual(decoded.rows, ['2.?', '..F', '..?']);
  assert.deepEqual(decoded.clueRows, ['2F?', 'F?F', '1??']);
}

// Eight mines around S read 1, while ordinary counting would read 8 and W
// would encode one length-8 run. Repeat only to change the clue's visibility.
for (const glyph of ['S', 's']) {
  const { decoded } = checkRawP({
    id: '[P]3x3-8-2', N: 3, total: 8, encoded: `FfFf${glyph}fFfF`,
  });
  assert.deepEqual(decoded.clueRows, ['FFF', 'F1F', 'FFF']);
  assert.deepEqual(decoded.rows, ['F.F', glyph === 'S' ? '.1.' : '...', 'F.F']);
}

// Range endpoints are still ordinary row characters, with P semantics in p.
for (const [encoded, total, expected] of [
  ['QQQQSQQQQ', 0, '0'],
  ['FQFQSQFQF', 4, '4'],
]) {
  const { decoded } = checkRawP({ id: '[P]', encoded, N: 3, total });
  assert.equal(decoded.rows[1][1], expected);
}

// Reject every requested mixture both at decode time and at the runner option
// boundary. No dependence on ordering of the rule tags or on checker coloring.
for (const [tag, flag] of [
  ['M', 'multi'], ['L', 'liar'], ['W', 'wall'], ['N', 'cancellation'], ['X', 'cross'],
]) {
  for (const id of [`[P][${tag}]`, `[${tag}][P]`]) {
    assert.throws(
      () => D.decodeLevel({ id, encoded: 'SQQQQQQQQ', N: 3, total: 0 }),
      error => error.code === 'UNSUPPORTED_MODE' && error.unsupported.includes(`p+${flag}`),
    );
  }
  const result = D.validateRunnerOptions({ p: true, [flag]: true, coloring: 'checker' });
  assert.equal(result.ok, false);
  assert.ok(result.unsupported.includes(`p+${flag}`));
}
assert.ok(D.DECODED_RULES.includes('P'));
assert.ok(D.RUNNER_UNSUPPORTED_FLAGS.includes('p'));
assert.ok(D.RUNNER_UNSUPPORTED_FLAGS.includes('snake'));
assert.throws(
  () => D.assertRunnerOptions({ p: true }),
  error => error.code === 'UNSUPPORTED_RUNNER_OPTIONS' && error.unsupported.includes('p'),
);
assert.equal(D.validateRunnerOptions({ p: false }).ok, true);
assert.ok(D.validateRunnerOptions({ p: 'true' }).errors.some(error => error.includes('布尔值')));

// The whole-board p option cannot describe a mixture of raw reading glyphs.
for (const glyph of ['O', 'T', 'M', 'N', 'G', 'L', 'Z']) {
  assert.throws(
    () => D.decodeLevel({ id: '[P]', encoded: glyph + 'QQQQQQQQ', N: 3, total: 0 }),
    error => error.code === 'UNSUPPORTED_CLUE_GLYPH',
  );
}
assert.throws(
  () => D.decodeLevel({ id: '[V]', encoded: 'SQQQQQQQQ', N: 3, total: 0 }),
  error => error.code === 'UNSUPPORTED_CLUE_GLYPH',
);

// Small compatibility checks reuse the existing decoder's ordinary, W and
// snake conventions. No repetition of its previous 52-combination audit.
for (const [id, glyph, expected, flag] of [
  ['[V]', 'O', '8', null], ['[W]', 'T', '8', 'wall'], ['[S]', 'O', '8', 'snake'],
]) {
  const decoded = D.decodeLevel({ id, encoded: `FfFf${glyph}fFfF`, N: 3, total: 8 });
  assert.equal(decoded.rows[1][1], expected);
  assert.equal(decoded.options.p, false);
  if (flag) assert.equal(decoded.options[flag], true);
}
assert.deepEqual(D.validateRunnerOptions({ snake: true }).unsupported, ['snake']);

console.log('test_game_clue_decoder_p: all assertions passed (4 native levels + focused synthetic checks)');
