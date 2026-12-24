'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const D = require('./game_clue_decoder.js');
const Levels = require('./scan_levels.js');

const CODES = '0123456789ABCD';
const reversed = text => [...text].reverse().join('');

// Independent raw-model oracle. Slice the row/column into four outward
// strings; only the substring before the first f/F contributes to the clue.
// Do not call eye_core, engine, or any production geometry helper here.
function rawEValue(encoded, N, cell) {
  const r = Math.floor(cell / N), c = cell % N;
  const row = encoded.slice(r * N, (r + 1) * N);
  const column = Array.from({ length: N }, (_, rr) => encoded[rr * N + c]).join('');
  const outward = [
    reversed(row.slice(0, c)), row.slice(c + 1),
    reversed(column.slice(0, r)), column.slice(r + 1),
  ];
  return 1 + outward.reduce((sum, text) => sum + text.split(/[fF]/)[0].length, 0);
}

function checkRawE(input) {
  const decoded = D.decodeLevel(input);
  const expectedInitial = [];
  const expectedFull = [];
  const expectedFacts = [];
  const expectedTruth = [];
  const values = [];
  for (let cell = 0; cell < input.encoded.length; cell++) {
    const ch = input.encoded[cell];
    assert.ok('iIfFqQ'.includes(ch), '代表盘必须使用原生 E 字形');
    const mine = ch === 'f' || ch === 'F';
    expectedTruth.push(Number(mine));
    let full;
    if (mine) full = 'F';
    else if (ch === 'q' || ch === 'Q') full = '?';
    else {
      const value = rawEValue(input.encoded, input.N, cell);
      assert.ok(value >= 1 && value <= 13, 'normal E 的数字编码范围');
      full = CODES[value];
      values.push(value);
      assert.equal(decoded.truth[cell], 0, 'E 线索本身安全');
    }
    expectedFull.push(full);
    expectedInitial.push(ch === ch.toUpperCase() ? full : '.');
    expectedFacts.push(ch === 'F' ? 1 : ch === 'I' || ch === 'Q' ? 0 : -1);
  }
  const rowsOf = chars => Array.from({ length: input.N }, (_, r) =>
    chars.slice(r * input.N, (r + 1) * input.N).join(''));
  assert.deepEqual([...decoded.truth], expectedTruth, input.id + ' rawmodel');
  assert.equal(decoded.truth.reduce((a, b) => a + b, 0), input.total);
  assert.deepEqual(decoded.rows, rowsOf(expectedInitial), input.id + ' 初始逐格值');
  assert.deepEqual(decoded.clueRows, rowsOf(expectedFull), input.id + ' 全翻开逐格值');
  const facts = [...decoded.rows.join('')].map(ch => ch === '.' ? -1 : ch === 'F' ? 1 : 0);
  assert.deepEqual(facts, expectedFacts, input.id + ' 已知雷/安全/未知');
  const clueCount = (input.encoded.match(/[iI]/g) || []).length;
  const visibleCount = (input.encoded.match(/I/g) || []).length;
  assert.equal((decoded.clueRows.join('').match(/[1-9A-D]/g) || []).length, clueCount);
  assert.equal((decoded.rows.join('').match(/[1-9A-D]/g) || []).length, visibleCount);
  assert.equal(decoded.options.e, true);
  for (const flag of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'snake'])
    assert.equal(decoded.options[flag], false);
  const runner = D.validateRunnerOptions(decoded.options);
  assert.equal(runner.ok, false);
  assert.deepEqual(runner.unsupported, ['e']);
  assert.deepEqual(runner.errors, []);
  return { decoded, clueCount, visibleCount, values,
    knownSafe: expectedFacts.filter(value => value === 0).length,
    knownMine: expectedFacts.filter(value => value === 1).length };
}

// Read the existing manifest's E menu audit and source once. Reuse the
// native normal-tier selector; only decode one selected level per size.
const manifest = JSON.parse(fs.readFileSync(Levels.DEFAULT_MANIFEST_PATH, 'utf8'));
const parsed = Levels.parseFile(manifest.source.path);
const config = Levels.BASE_MENU_SETS.find(entry => entry.symbol === 'E');
assert.ok(config);
for (const N of [5, 6, 7, 8]) {
  const audit = manifest.audit.baseMenu.find(entry => entry.rule === 'E' && entry.size === N);
  assert.ok(audit, 'manifest 必须记录 E/' + N);
  assert.equal(audit.rules, config.rules);
  const records = parsed.bySet.get(`${audit.rules}-${N}x${N}`);
  assert.equal(records.length, audit.available);
  const selected = Levels.selectTier(records, 'normal', N, config.includeVanilla);
  assert.equal(selected.length, audit.normal.selected);
  const record = selected[0];
  assert.ok(record && record.metadata === '[E]' && !record.demo);
  const result = checkRawE({
    id: record.name, encoded: record.content, N, total: record.mineCount,
  });
  assert.ok(result.clueCount > result.visibleCount, '代表盘须包含隐藏 E 线索');
  console.log(`${record.name}: clues=${result.clueCount}, visible=${result.visibleCount}, ` +
    `knownSafe=${result.knownSafe}, knownMine=${result.knownMine}, ` +
    `values=${Math.min(...result.values)}..${Math.max(...result.values)}`);
}

// Minimal N=3 reaches one cell beyond a first mine. I at the top-left sees
// itself and two safe cells downwards. Changing the cell behind east F from
// hidden safe q to hidden mine f leaves that reading and initial facts equal.
{
  const a = checkRawE({ id: '[E]3x3-1-1', N: 3, total: 1, encoded: 'IFqQqqqQq' }).decoded;
  const b = checkRawE({ id: '[E]3x3-2-2', N: 3, total: 2, encoded: 'IFfQqqqQq' }).decoded;
  assert.deepEqual(a.rows, ['3F.', '?..', '.?.']);
  assert.deepEqual(b.rows, a.rows);
  assert.equal(a.clueRows[0][0], '3');
  assert.equal(b.clueRows[0][0], '3');
  assert.equal(a.truth[2], 0);
  assert.equal(b.truth[2], 1);
  assert.equal(a.clueRows[0][2], '?');
  assert.equal(b.clueRows[0][2], 'F');
}

// I/i have the same actual display while the lowercase clue starts unknown.
for (const glyph of ['I', 'i']) {
  const { decoded } = checkRawE({
    id: '[E]3x3-1-3', N: 3, total: 1, encoded: glyph + 'FqQqqqQq',
  });
  assert.equal(decoded.rows[0][0], glyph === 'I' ? '3' : '.');
  assert.equal(decoded.clueRows[0][0], '3');
}

// Include self even with no rays. Existing 10..13 row codes remain A..D;
// both visible and hidden numeric clues are safe.
for (const glyph of ['I', 'i']) {
  const { decoded } = checkRawE({ id: '[E]', N: 1, total: 0, encoded: glyph });
  assert.deepEqual(decoded.rows, [glyph === 'I' ? '1' : '.']);
  assert.deepEqual(decoded.clueRows, ['1']);
}
for (let value = 10; value <= 13; value++) {
  const cells = Array(49).fill('q');
  cells[0] = 'I';
  cells[48] = 'i';
  const mines = value < 13 ? 1 : 0;
  if (mines) cells[value - 6] = 'f'; // shorten only the right ray of cell 0
  const { decoded } = checkRawE({ id: '[E]', N: 7, total: mines, encoded: cells.join('') });
  assert.equal(decoded.rows[0][0], CODES[value]);
  assert.equal(decoded.truth[0], 0);
  assert.equal(decoded.truth[48], 0);
}
// Normal's single-character alphabet ends at 13. Reject an unencodable
// full 8x8 cave reading of 15 instead of truncating or changing its meaning.
assert.throws(
  () => D.decodeLevel({ id: '[E]', N: 8, total: 0, encoded: 'I' + 'q'.repeat(63) }),
  error => error.code === 'DECODE_FAILED',
);

// E' remains a separate unsupported rule, regardless of a familiar raw glyph.
for (const id of ["[E']", "[E][E']"]) {
  assert.throws(
    () => D.decodeLevel({ id, N: 1, total: 0, encoded: 'I' }),
    error => error.code === 'UNSUPPORTED_MODE' && error.unsupported.includes("E'"),
  );
}

// E cannot share another numeric meaning; P/E cannot share either. Both
// tag orders and direct option validation must explicitly reject each pair.
for (const [tag, flag] of [
  ['M', 'multi'], ['L', 'liar'], ['W', 'wall'], ['N', 'cancellation'], ['X', 'cross'],
  ['P', 'p'],
]) {
  const conflict = flag === 'p' ? 'p+e' : `e+${flag}`;
  for (const id of [`[E][${tag}]`, `[${tag}][E]`]) {
    assert.throws(
      () => D.decodeLevel({ id, N: 1, total: 0, encoded: 'I' }),
      error => error.code === 'UNSUPPORTED_MODE' && error.unsupported.includes(conflict),
    );
  }
  const result = D.validateRunnerOptions({ e: true, [flag]: true, coloring: 'checker' });
  assert.equal(result.ok, false);
  assert.ok(result.unsupported.includes(conflict));
}
for (const glyph of ['o', 'O', 't', 'T', 's', 'S', 'm', 'M', 'n', 'N', 'g', 'G', 'l', 'L', 'z', 'Z']) {
  assert.throws(
    () => D.decodeLevel({ id: '[E]', encoded: glyph, N: 1, total: 0 }),
    error => error.code === 'UNSUPPORTED_CLUE_GLYPH',
  );
}
for (const [id, glyph] of [['[V]', 'I'], ['[V]', 'i'], ['[P]', 'I'], ['[P]', 'i']]) {
  assert.throws(
    () => D.decodeLevel({ id, encoded: glyph, N: 1, total: 0 }),
    error => error.code === 'UNSUPPORTED_CLUE_GLYPH',
  );
}
assert.ok(D.DECODED_RULES.includes('E'));
assert.ok(!D.DECODED_RULES.includes("E'"));
for (const flag of ['snake', 'p', 'e']) {
  assert.ok(D.RUNNER_UNSUPPORTED_FLAGS.includes(flag));
  assert.deepEqual(D.validateRunnerOptions({ [flag]: true }).unsupported, [flag]);
}
assert.throws(
  () => D.assertRunnerOptions({ e: true }),
  error => error.code === 'UNSUPPORTED_RUNNER_OPTIONS' && error.unsupported.includes('e'),
);
assert.equal(D.validateRunnerOptions({ e: false }).ok, true);
assert.ok(D.validateRunnerOptions({ e: 1 }).errors.some(error => error.includes('布尔值')));

console.log('test_game_clue_decoder_e: all assertions passed (4 native levels + focused synthetic checks)');
