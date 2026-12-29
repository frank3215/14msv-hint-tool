'use strict';
/*
 * Integration test for the legacy coordinate-only proof debug output in
 * index.html.  It serves this checkout on an ephemeral loopback port, drives
 * the real page in Chrome, checks the immutable generation-time snapshot
 * around renderProofText(), and replays the captured original prover input
 * with the production prover and public verifyProof().
 *
 * Optional: --product-dir <dir> writes complete debug texts, original inputs,
 * public replay results and real browser screenshots for review.
 */
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');
const P = require('./prover.js');

let chromium;
try { ({ chromium } = require('playwright')); }
catch (_) { ({ chromium } = require('/home/cgf/node_modules/playwright')); }

const ROOT = __dirname;
const productDirArg = process.argv.indexOf('--product-dir');
const PRODUCT_DIR = productDirArg >= 0 ? path.resolve(process.argv[productDirArg + 1] || '')
  : (process.env.LEGACY_PROOF_PRODUCT_DIR ? path.resolve(process.env.LEGACY_PROOF_PRODUCT_DIR) : null);

const FACTORY_PREFERENCES = Object.freeze({
  avoidRefutation: true, avoidArithmetic: true, avoidCases: true,
  avoidImplications: true, avoidAttention: true,
  excludeMisc: false, forceRefutation: false,
});
const BOARD_A = {
  level: 'issue2-A 三连雷五窗口',
  rows: ['...a...', '.g.....', '...c...', '.c.....', '.c.....', '...1...', '.......'],
  target: 35,
  clues: [29, 38],
  total: 20, // archive metadata only; useTotal is false and must not enter evidence/proverInput
};
const TRIPLE_FIXTURE = {
  level: '专项 [T] 无三连最小证据',
  variant: 'T', rows: ['.FF', '???', '???'], target: 0, clues: [], useTriple: true,
};
const TOTAL_FIXTURE = {
  level: '专项 [R] 总雷数最小证据',
  variant: 'V', rows: ['F..', '...', '...'], target: 4, clues: [], total: 9, useTotal: true,
};

function sha256(buffer) {
  return crypto.createHash('sha256').update(buffer).digest('hex');
}
function sha256File(file) {
  return sha256(fs.readFileSync(file));
}
function writeJson(file, value) {
  if (!PRODUCT_DIR) return;
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, JSON.stringify(value, null, 2) + '\n');
}
function writeText(file, text) {
  if (!PRODUCT_DIR) return;
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
}
function productPath(name) {
  return PRODUCT_DIR ? path.join(PRODUCT_DIR, name) : null;
}
function clone(value) {
  return JSON.parse(JSON.stringify(value));
}

function serve(root) {
  const types = {
    '.html': 'text/html; charset=utf-8',
    '.js': 'application/javascript; charset=utf-8',
    '.css': 'text/css; charset=utf-8',
    '.json': 'application/json; charset=utf-8',
    '.png': 'image/png',
    '.jpg': 'image/jpeg',
    '.svg': 'image/svg+xml',
    '.ico': 'image/x-icon',
  };
  const served = new Map();
  const server = http.createServer((req, res) => {
    const pathname = decodeURIComponent(new URL(req.url, 'http://127.0.0.1').pathname);
    const name = pathname === '/' ? 'index.html' : pathname.replace(/^\/+/, '');
    const file = path.resolve(root, name);
    if (!file.startsWith(path.resolve(root) + path.sep) || !fs.existsSync(file) || !fs.statSync(file).isFile()) {
      res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
      res.end('not found');
      return;
    }
    const body = fs.readFileSync(file);
    served.set(name, sha256(body));
    res.writeHead(200, { 'Content-Type': types[path.extname(file).toLowerCase()] || 'application/octet-stream' });
    res.end(body);
  });
  return new Promise(resolve => server.listen(0, '127.0.0.1', () => resolve({ server, port: server.address().port, served })));
}

function chromePath() {
  for (const candidate of [process.env.CHROME_PATH, '/usr/bin/google-chrome', '/usr/bin/chromium',
    '/usr/bin/chromium-browser', '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome']) {
    if (candidate && fs.existsSync(candidate)) return candidate;
  }
  return undefined;
}

function combinedDebugText(humanText, snapshotText, auditText) {
  return [
    '=== 旧版纯文字坐标证明（renderProofText 人类正文，非 JSON） ===',
    humanText,
    '',
    '=== 复现快照（生成时不可变，不是证明正文） ===',
    snapshotText,
    '',
    '=== traits / audit（独立元数据） ===',
    auditText,
  ].join('\n');
}

function snapshotCore(snapshot) {
  return {
    N: snapshot.N,
    rows: snapshot.rows,
    rules: snapshot.rules,
    semanticFlags: snapshot.semanticFlags,
    localClueFlags: snapshot.localClueFlags,
    target: snapshot.target,
    evidence: snapshot.evidence,
    proverInput: snapshot.proverInput,
    factoryPreferences: snapshot.factoryPreferences,
    actualPreferences: snapshot.actualPreferences,
  };
}
function snapshotInputCore(snapshot) {
  return {
    N: snapshot.N,
    rows: snapshot.rows,
    rules: snapshot.rules,
    semanticFlags: snapshot.semanticFlags,
    localClueFlags: snapshot.localClueFlags,
    target: snapshot.target,
    evidence: snapshot.evidence,
    proverInput: snapshot.proverInput,
  };
}

function assertRuleSummaryConsistency(snapshot) {
  const flags = snapshot.semanticFlags;
  for (const key of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'domino', 'conn', 'outside', 'quad', 'triple'])
    assert.equal(typeof flags[key], 'boolean', 'semanticFlags.' + key + ' must be a boolean');
  assert.ok(Object.prototype.hasOwnProperty.call(flags, 'total'));
  assert.ok(flags.total === null || Number.isInteger(flags.total));
  assert.ok(Object.prototype.hasOwnProperty.call(flags, 'coloring'));
  assert.ok(Object.prototype.hasOwnProperty.call(flags, 'reach'));
  for (const key of ['p', 'e', 'snake', 'balance'])
    assert.equal(Object.prototype.hasOwnProperty.call(flags, key), false, 'W does not support ' + key);
  for (const key of ['conn', 'outside', 'quad', 'triple', 'total', 'p', 'e', 'snake', 'balance'])
    assert.equal(Object.prototype.hasOwnProperty.call(snapshot.proverInput, key), false,
      'exact proverInput must not gain top-level ' + key);
  assert.deepEqual(Object.keys(snapshot.proverInput).sort(),
    ['N', 'rows', 'evidence', 'multi', 'liar', 'wall', 'cancellation', 'coloring', 'cross', 'reach', 'domino', 'target'].sort(),
    'proverInput keeps the exact production input keys');
  const evidence = snapshot.evidence;
  const kinds = new Set(evidence.filter(item => item && item.kind !== 'clue').map(item => item.kind));
  for (const key of ['conn', 'outside', 'quad', 'triple'])
    assert.equal(flags[key], kinds.has(key), 'semanticFlags.' + key + ' must match evidence rules');
  for (const key of ['multi', 'liar', 'wall'])
    assert.equal(flags[key], snapshot.proverInput[key] === true, 'semanticFlags.' + key + ' must match input flag');
  for (const key of ['cancellation', 'cross', 'domino'])
    assert.equal(flags[key], snapshot.proverInput[key] === true || kinds.has(key),
      'semanticFlags.' + key + ' must match input flag or evidence rule');
  const totalItems = evidence.filter(item => item && item.kind === 'total');
  assert.equal(flags.total, totalItems.length === 1 ? totalItems[0].value : null,
    'semanticFlags.total is evidence metadata only, never a board total');
  for (const item of evidence.filter(entry => entry && entry.kind !== 'clue')) {
    assert.ok(snapshot.rules.some(rule => rule.kind === item.kind &&
      (item.kind !== 'total' || rule.value === item.value)), 'rules missing evidence rule ' + item.kind);
  }
  for (const key of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'domino']) {
    if (snapshot.proverInput[key] === true)
      assert.ok(snapshot.rules.some(rule => rule.kind === key), 'rules missing input flag ' + key);
  }
  assert.deepEqual(snapshot.localClueFlags, {
    cancellation: evidence.filter(item => item && item.kind === 'clue' && item.cancellation === true)
      .map(item => item.cell).sort((a, b) => a - b),
    cross: evidence.filter(item => item && item.kind === 'clue' && item.cross === true)
      .map(item => item.cell).sort((a, b) => a - b),
  });
}

function assertSnapshotShape(snapshot, audit, options = {}) {
  const expectProofHtml = options.expectProofHtml !== false;
  const expectProofText = options.expectProofText !== false;
  assert.ok(Array.isArray(snapshot.rows) && snapshot.rows.length === snapshot.N);
  assert.ok(snapshot.rows.every(row => typeof row === 'string' && row.length === snapshot.N));
  assert.equal(snapshot.target.cell >= 0 && snapshot.target.cell < snapshot.N * snapshot.N, true);
  assert.equal(snapshot.rows[Math.floor(snapshot.target.cell / snapshot.N)][snapshot.target.cell % snapshot.N], '.');
  assert.ok(snapshot.target.value === 0 || snapshot.target.value === 1);
  assert.deepEqual(snapshot.proverInput.N, snapshot.N);
  assert.deepEqual(snapshot.proverInput.rows, snapshot.rows);
  assert.deepEqual(snapshot.proverInput.target, snapshot.target);
  assert.deepEqual(snapshot.proverInput.evidence, snapshot.evidence);
  assert.deepEqual(snapshot.factoryPreferences, FACTORY_PREFERENCES);
  assertRuleSummaryConsistency(snapshot);
  assert.ok(snapshot.method && typeof snapshot.method === 'string');
  assert.equal(typeof snapshot.methodIndex, 'number');
  assert.equal(snapshot.methodIdentifier, `${snapshot.method} [${snapshot.methodIndex}]`);
  assert.equal(snapshot.methodChoice, snapshot.methodIndex === 0 ? 'default' : 'alternative');
  assert.deepEqual(snapshot.missing, []);
  assert.equal(audit.proofPresent, true);
  assert.deepEqual(audit.publicVerifyProof, { ok: true, errors: [] });
  assert.equal(audit.proofVerifiedFlag, true);
  assert.deepEqual(audit.proofVerifyErrors, []);
  assert.ok(audit.complexity && audit.complexity.steps >= 1);
  assert.equal(audit.traits, null);
  assert.equal(audit.traitsMissing, true);
  assert.match(audit.traitsNote, /未提供 traits/);
  assert.ok(audit.missing.includes('traits'));
  if (expectProofHtml) {
    assert.equal(audit.proofHtmlAttempted, true);
    assert.equal(audit.proofHtmlPresent, true);
    assert.equal(audit.proofHtmlError, null);
    assert.ok(!audit.missing.includes('proofHtml'));
  } else {
    assert.equal(audit.proofHtmlAttempted, true);
    assert.equal(audit.proofHtmlPresent, false);
    assert.equal(typeof audit.proofHtmlError, 'string');
    assert.ok(audit.proofHtmlError.length > 0);
    assert.ok(audit.missing.includes('proofHtml'));
  }
  if (expectProofText) {
    assert.equal(audit.proofTextPresent, true);
    assert.equal(audit.renderTextError, null);
    assert.ok(!audit.missing.includes('proofText'));
  } else {
    assert.equal(audit.proofTextPresent, false);
    assert.equal(typeof audit.renderTextError, 'string');
    assert.ok(audit.renderTextError.length > 0);
    assert.ok(audit.missing.includes('proofText'));
  }
}

function verifyDownloadedProof(payload, humanText, snapshot, audit, fileName, options = {}) {
  assert.equal(payload.schema, 'legacy-proof-reproduction-v1');
  assert.match(fileName, new RegExp(`^legacy-proof-debug-N${snapshot.N}-cell${snapshot.target.cell}\\.json$`));
  if (options.expectProofText === false) {
    assert.equal(payload.proofText, null);
    assert.match(humanText, /缺少：本次未生成证明正文/);
    assert.equal(typeof P.renderProofText(payload.proof), 'string');
  } else {
    assert.equal(payload.proofText, humanText);
    assert.equal(P.renderProofText(payload.proof), humanText, 'human debug text is renderProofText(proof) verbatim');
  }
  assert.deepEqual(payload.debugSnapshot, snapshot);
  assert.deepEqual(payload.audit, audit);
  const checked = P.verifyProof(payload.proof);
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  assert.equal(payload.proof.N, snapshot.N);
  assert.deepEqual(payload.proof.rows, snapshot.rows);
  assert.deepEqual(payload.proof.target, snapshot.target);
}

function replayInNode(input, preferences, expectedMethod) {
  const res = P.proveHint(clone(input), { alternatives: true, preferences: clone(preferences) });
  assert.equal(res.ok, true, res.error || 'production proveHint failed on original input');
  const candidates = [{ method: res.method, proof: res.proof }, ...(res.alternatives || [])];
  const selected = candidates.find(item => item.method === expectedMethod) || candidates[0];
  const checked = P.verifyProof(selected.proof);
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  return {
    input: clone(input),
    preferences: clone(preferences),
    proveHint: {
      ok: res.ok,
      defaultMethod: res.method,
      alternativeMethods: (res.alternatives || []).map(item => item.method),
      foundExpectedMethod: Boolean(expectedMethod && candidates.some(item => item.method === expectedMethod)),
    },
    selectedMethod: selected.method,
    verifyProof: { ok: checked.ok, errors: checked.errors || [] },
    renderProofText: P.renderProofText(selected.proof),
  };
}

async function waitSnapshot(page, boxSelector, predicate, timeout = 30000) {
  const source = predicate.toString();
  await page.waitForFunction(({ boxSelector, source }) => {
    const pre = document.querySelector(boxSelector + ' .proof-debug-snapshot-pre');
    if (!pre) return false;
    try {
      const snapshot = JSON.parse(pre.textContent);
      return Boolean(new Function('snapshot', `return (${source})(snapshot);`)(snapshot));
    } catch (_) { return false; }
  }, { boxSelector, source }, { timeout });
}

async function waitProofOk(page, boxSelector, timeout = 30000) {
  await page.waitForFunction(selector => {
    const el = document.querySelector(selector + ' .proof-status');
    return Boolean(el && /已通过形式化校验/.test(el.textContent));
  }, boxSelector, { timeout });
}

async function readDebug(page, boxSelector) {
  const details = page.locator(boxSelector + ' .proof-debug');
  await details.waitFor({ timeout: 20000 });
  if (!(await details.evaluate(el => el.open))) await details.locator('summary').click();
  const humanText = await details.locator('.proof-debug-text').textContent();
  const snapshotText = await details.locator('.proof-debug-snapshot-pre').textContent();
  const auditText = await details.locator('.proof-debug-audit-pre').textContent();
  const snapshot = JSON.parse(snapshotText);
  const audit = JSON.parse(auditText);
  return { details, humanText, snapshotText, auditText, snapshot, audit,
    combined: combinedDebugText(humanText, snapshotText, auditText) };
}

async function copyAndCompare(page, boxSelector, debug) {
  await page.locator(boxSelector + ' .proof-debug-copy').click();
  await page.waitForFunction(selector => {
    const status = document.querySelector(selector + ' .proof-debug-status');
    return Boolean(status && /已复制调试信息/.test(status.textContent));
  }, boxSelector, { timeout: 10000 });
  const clipboard = await page.evaluate(() => navigator.clipboard.readText());
  assert.equal(clipboard, debug.combined, 'clipboard equals the visible human + snapshot + audit debug text');
  assert.ok(clipboard.includes(debug.humanText));
  assert.ok(clipboard.includes(debug.snapshotText));
  assert.ok(clipboard.includes(debug.auditText));
}

async function downloadAndVerify(page, boxSelector, debug, options = {}) {
  const [download] = await Promise.all([
    page.waitForEvent('download', { timeout: 15000 }),
    page.locator(boxSelector + ' .proof-debug-download').click(),
  ]);
  const file = await download.path();
  const payload = JSON.parse(fs.readFileSync(file, 'utf8'));
  const fileName = download.suggestedFilename();
  verifyDownloadedProof(payload, debug.humanText, debug.snapshot, debug.audit, fileName, options);
  return { payload, fileName };
}

function assertCoreEqual(left, right, label) {
  assert.deepEqual(snapshotCore(left), snapshotCore(right), label + ': generation-time core snapshot changed');
}
function assertInputCoreEqual(left, right, label) {
  assert.deepEqual(snapshotInputCore(left), snapshotInputCore(right), label + ': original input snapshot changed');
}

(async () => {
  if (PRODUCT_DIR) fs.mkdirSync(PRODUCT_DIR, { recursive: true });
  const sourceHashBefore = sha256File(path.join(ROOT, 'index.html'));
  const { server, port, served } = await serve(ROOT);
  const origin = `http://127.0.0.1:${port}`;
  const browser = await chromium.launch({
    headless: true, executablePath: chromePath(),
    args: ['--no-sandbox', '--disable-dev-shm-usage', '--force-color-profile=srgb'], timeout: 60000,
  });
  const publicReplay = {};
  const browserRun = { origin, sourceHashBefore, viewport: { width: 1400, height: 1200 }, screenshots: [] };
  try {
    const context = await browser.newContext({
      viewport: { width: 1400, height: 1200 }, deviceScaleFactor: 1,
      colorScheme: 'dark', locale: 'zh-CN', acceptDownloads: true,
    });
    try { await context.grantPermissions(['clipboard-read', 'clipboard-write'], { origin }); } catch (_) {}
    const page = await context.newPage();
    page.setDefaultTimeout(20000);
    const pageErrors = [];
    page.on('pageerror', error => pageErrors.push(String(error && error.stack || error)));
    await page.route('http://127.0.0.1:8765/**', route => route.fulfill({
      status: 404, headers: { 'Access-Control-Allow-Origin': origin }, body: '',
    }));

    // 1. Main page: real sample screenshot -> production hints -> production proof.
    await page.goto(origin + '/index.html', { waitUntil: 'load', timeout: 60000 });
    await page.waitForFunction(() => document.querySelectorAll('.hint-item[data-hi]').length > 0, null, { timeout: 60000 });
    await page.waitForFunction(() => /已算出/.test(document.getElementById('parseMsg').textContent), null, { timeout: 30000 });
    const activeHintText = await page.locator('.hint-item.active').innerText();
    assert.match(activeHintText, /\(2,1\)=3 \+ \(2,5\)=3 \+ \[C\] 八连通/);
    await page.locator('.hint-proof').first().click();
    await waitProofOk(page, '#proofBox');
    const summary = await page.locator('#proofBox .proof-debug summary').innerText();
    assert.match(summary, /旧版纯文字坐标证明（无图）/);
    assert.match(summary, /复现快照/);

    const mainDebug = await readDebug(page, '#proofBox');
    assert.match(mainDebug.humanText, /^定理：/);
    assert.match(mainDebug.humanText, /证明/);
    assert.doesNotMatch(mainDebug.humanText, /"debugSnapshot"|"proverInput"/);
    const mainSnapshot = mainDebug.snapshot;
    const mainAudit = mainDebug.audit;
    assertSnapshotShape(mainSnapshot, mainAudit);
    assert.equal(mainSnapshot.N, 8);
    assert.deepEqual(mainSnapshot.target, { cell: 9, value: 1 });
    assert.deepEqual(mainSnapshot.rules, [{ kind: 'conn' }]);
    assert.deepEqual(mainSnapshot.semanticFlags, {
      multi: false, liar: false, wall: false, cancellation: false, cross: false, domino: false,
      conn: true, outside: false, quad: false, triple: false,
      total: null, coloring: 'checker', reach: 2,
    });
    assert.deepEqual(mainSnapshot.localClueFlags, { cancellation: [], cross: [] });
    assert.deepEqual(mainSnapshot.evidence, [
      { kind: 'clue', cell: 8, value: 3 },
      { kind: 'clue', cell: 12, value: 3 },
      { kind: 'conn' },
    ]);
    assert.equal(mainSnapshot.semanticFlags.conn, true, 'conn comes from evidence and matches rules');
    assert.equal(Object.prototype.hasOwnProperty.call(mainSnapshot.proverInput, 'conn'), false,
      'conn must not be injected as a top-level proverInput key');
    assert.equal(Object.prototype.hasOwnProperty.call(mainSnapshot.proverInput, 'total'), false);
    assert.equal(mainSnapshot.evidence.some(item => item.kind === 'total'), false);
    assert.equal(mainSnapshot.evidence.filter(item => item.kind === 'clue').length, 2,
      'only the minimal hint evidence clues are recorded, not other visible clue digits');
    assert.equal(mainSnapshot.method, '连通性');
    assert.equal(mainSnapshot.methodIndex, 0);
    assert.equal(mainSnapshot.methodChoice, 'default');
    assert.deepEqual(mainSnapshot.actualPreferences, FACTORY_PREFERENCES);
    assert.match(await page.locator('#proofBox .proof-method').innerText(), /证法：连通性/);
    assert.equal(mainAudit.mode, 'direct');
    assert.equal(mainAudit.direct, true);
    assert.deepEqual(mainAudit.selection.preferences, {
      avoidRefutation: true, avoidCases: true, avoidAttention: true,
      avoidImplications: true, avoidArithmetic: true, excludeMisc: false, forceRefutation: false,
    });

    await copyAndCompare(page, '#proofBox', mainDebug);
    const mainDownload = await downloadAndVerify(page, '#proofBox', mainDebug);
    assert.equal(mainDownload.payload.proof.total, null);
    assert.deepEqual(mainDownload.payload.proof.clues.map(({ cell, value }) => ({ cell, value })), [
      { cell: 8, value: 3 }, { cell: 12, value: 3 },
    ]);
    publicReplay.main = {
      browserProof: {
        verifyProof: P.verifyProof(mainDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(mainDownload.payload.proof) === mainDebug.humanText,
        total: mainDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(mainSnapshot.proverInput, mainSnapshot.actualPreferences, mainSnapshot.method),
    };
    assert.equal(publicReplay.main.browserProof.verifyProof, true);
    assert.equal(publicReplay.main.browserProof.renderProofTextMatchesHuman, true);
    assert.equal(publicReplay.main.fromOriginalInput.proveHint.foundExpectedMethod, true);
    assert.equal(publicReplay.main.fromOriginalInput.renderProofText, mainDebug.humanText,
      'public replay from the captured original input reproduces the same human proof text');
    writeText(productPath('main.debug.txt'), mainDebug.combined);
    writeJson(productPath('main.snapshot.json'), mainSnapshot);
    writeJson(productPath('main.audit.json'), mainAudit);
    writeJson(productPath('main.original-input.json'), mainSnapshot.proverInput);
    writeJson(productPath('main.proof.json'), mainDownload.payload.proof);
    writeText(productPath('main.human-proof.txt'), mainDebug.humanText);
    writeJson(productPath('main.download.json'), mainDownload.payload);

    // Real screenshot of the actual old page with the debug details expanded.
    if (PRODUCT_DIR) {
      const mainShot = productPath('screenshot-main-legacy-proof-debug.png');
      await page.screenshot({ path: mainShot, fullPage: true });
      browserRun.screenshots.push({ file: path.basename(mainShot), sha256: sha256File(mainShot), viewport: { width: 1400, height: 1200 }, fullPage: true });
      const panelShot = productPath('screenshot-main-proof-panel.png');
      await page.locator('#proofPanel').screenshot({ path: panelShot });
      browserRun.screenshots.push({ file: path.basename(panelShot), sha256: sha256File(panelShot), selector: '#proofPanel' });
      const boardShot = productPath('screenshot-main-board-panel.png');
      await page.locator('#boardPanel').screenshot({ path: boardShot });
      browserRun.screenshots.push({ file: path.basename(boardShot), sha256: sha256File(boardShot), selector: '#boardPanel' });
    }

    // Preference change regenerates with the new actual preferences while
    // keeping the captured original input and the factory defaults distinct.
    await page.locator('#proofBox input[data-preference="avoidAttention"]').click();
    await waitSnapshot(page, '#proofBox', s => s.actualPreferences.avoidAttention === false && s.method === '连通性');
    await waitProofOk(page, '#proofBox');
    const toggledDebug = await readDebug(page, '#proofBox');
    assert.equal(toggledDebug.snapshot.factoryPreferences.avoidAttention, true);
    assert.equal(toggledDebug.snapshot.actualPreferences.avoidAttention, false);
    assertInputCoreEqual(toggledDebug.snapshot, mainSnapshot, 'preference toggle');
    assert.deepEqual(toggledDebug.snapshot.factoryPreferences, FACTORY_PREFERENCES);
    assert.equal(toggledDebug.audit.publicVerifyProof.ok, true);
    await page.locator('#proofBox input[data-preference="avoidAttention"]').click();
    await waitSnapshot(page, '#proofBox', s => s.actualPreferences.avoidAttention === true && s.method === '连通性');
    await waitProofOk(page, '#proofBox');
    const restoredDebug = await readDebug(page, '#proofBox');
    assertCoreEqual(restoredDebug.snapshot, mainSnapshot, 'preference restore');
    assert.equal(restoredDebug.audit.publicVerifyProof.ok, true);

    // 1b. Main page HTML writer fault: production proveHint succeeds and
    //     public verifyProof passes, then renderProofHtml throws. The error
    //     and immutable generation-time snapshot must still be shown.
    await page.evaluate(() => {
      window.__savedLegacyRenderProofHtml = HintProver.renderProofHtml;
      HintProver.renderProofHtml = () => { throw new Error('专项模拟：主页面 HTML writer 故障'); };
    });
    await page.locator('.hint-proof').first().click();
    await page.waitForFunction(() => {
      const err = document.querySelector('#proofBox .proof-html-err');
      const dbg = document.querySelector('#proofBox .proof-debug');
      const pre = document.querySelector('#proofBox .proof-debug-snapshot-pre');
      if (!err || !dbg || !pre) return false;
      try { return JSON.parse(pre.textContent).method === '连通性'; } catch (_) { return false; }
    }, null, { timeout: 30000 });
    await page.waitForFunction(() => {
      const el = document.querySelector('#proofBox .proof-status');
      return Boolean(el && /已通过形式化校验/.test(el.textContent) && /HTML 图卡渲染失败/.test(el.textContent));
    }, null, { timeout: 30000 });
    const mainHtmlErrorDebug = await readDebug(page, '#proofBox');
    assertSnapshotShape(mainHtmlErrorDebug.snapshot, mainHtmlErrorDebug.audit, { expectProofHtml: false });
    assertCoreEqual(mainHtmlErrorDebug.snapshot, mainSnapshot, 'main HTML writer fault');
    assert.equal(mainHtmlErrorDebug.audit.proofPresent, true);
    assert.equal(mainHtmlErrorDebug.audit.proofVerifiedFlag, true);
    assert.deepEqual(mainHtmlErrorDebug.audit.publicVerifyProof, { ok: true, errors: [] });
    assert.match(mainHtmlErrorDebug.audit.proofHtmlError, /专项模拟：主页面 HTML writer 故障/);
    assert.equal(mainHtmlErrorDebug.audit.proofTextPresent, true);
    assert.equal(mainHtmlErrorDebug.audit.renderTextError, null);
    assert.ok(mainHtmlErrorDebug.audit.missing.includes('proofHtml'));
    assert.ok(!mainHtmlErrorDebug.audit.missing.includes('proofText'));
    assert.match(mainHtmlErrorDebug.humanText, /^定理：/);
    assert.match(await page.locator('#proofBox .proof-html-err').innerText(), /HTML 证明图卡渲染失败/);
    assert.match(await page.locator('#proofBox .proof-html-err').innerText(), /专项模拟：主页面 HTML writer 故障/);
    await copyAndCompare(page, '#proofBox', mainHtmlErrorDebug);
    const mainHtmlErrorDownload = await downloadAndVerify(page, '#proofBox', mainHtmlErrorDebug);
    assert.equal(mainHtmlErrorDownload.payload.proof.total, null);
    publicReplay.mainHtmlError = {
      browserProof: {
        verifyProof: P.verifyProof(mainHtmlErrorDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(mainHtmlErrorDownload.payload.proof) === mainHtmlErrorDebug.humanText,
        total: mainHtmlErrorDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(mainHtmlErrorDebug.snapshot.proverInput, mainHtmlErrorDebug.snapshot.actualPreferences, mainHtmlErrorDebug.snapshot.method),
      proofHtmlPresent: false,
      proofHtmlError: mainHtmlErrorDebug.audit.proofHtmlError,
    };
    assert.equal(publicReplay.mainHtmlError.browserProof.verifyProof, true);
    assert.equal(publicReplay.mainHtmlError.browserProof.renderProofTextMatchesHuman, true);
    assert.equal(publicReplay.mainHtmlError.fromOriginalInput.proveHint.foundExpectedMethod, true);
    assert.equal(publicReplay.mainHtmlError.fromOriginalInput.renderProofText, mainHtmlErrorDebug.humanText);
    writeText(productPath('main-html-error.debug.txt'), mainHtmlErrorDebug.combined);
    writeJson(productPath('main-html-error.snapshot.json'), mainHtmlErrorDebug.snapshot);
    writeJson(productPath('main-html-error.audit.json'), mainHtmlErrorDebug.audit);
    writeJson(productPath('main-html-error.original-input.json'), mainHtmlErrorDebug.snapshot.proverInput);
    writeJson(productPath('main-html-error.proof.json'), mainHtmlErrorDownload.payload.proof);
    writeJson(productPath('main-html-error.download.json'), mainHtmlErrorDownload.payload);
    writeText(productPath('main-html-error.human-proof.txt'), mainHtmlErrorDebug.humanText);
    if (PRODUCT_DIR) {
      const shot = productPath('screenshot-main-html-error.png');
      await page.screenshot({ path: shot, fullPage: true });
      browserRun.screenshots.push({ file: path.basename(shot), sha256: sha256File(shot), fullPage: true, scenario: 'main HTML writer fault' });
      const panelShot = productPath('screenshot-main-html-error-panel.png');
      await page.locator('#proofPanel').screenshot({ path: panelShot });
      browserRun.screenshots.push({ file: path.basename(panelShot), sha256: sha256File(panelShot), selector: '#proofPanel', scenario: 'main HTML writer fault' });
    }
    // Restore the real HTML writer and confirm the same proof renders normally.
    await page.evaluate(() => {
      HintProver.renderProofHtml = window.__savedLegacyRenderProofHtml;
      delete window.__savedLegacyRenderProofHtml;
    });
    await page.locator('.hint-proof').first().click();
    await waitProofOk(page, '#proofBox');
    const mainRecoveredDebug = await readDebug(page, '#proofBox');
    assert.equal(await page.locator('#proofBox .proof-html-err').count(), 0);
    assertSnapshotShape(mainRecoveredDebug.snapshot, mainRecoveredDebug.audit);
    assertCoreEqual(mainRecoveredDebug.snapshot, mainSnapshot, 'main recovery after HTML writer fault');
    assert.equal(mainRecoveredDebug.humanText, mainDebug.humanText);

    // 2. Apply one hint, then still view the original proof through the
    //    existing review archive entry. The snapshot must stay the original
    //    pre-apply board/evidence, not the changed main board.
    await page.waitForFunction(() => {
      try { return JSON.parse(localStorage.getItem('14msv-review-problems-v1') || '[]').length > 0; }
      catch (_) { return false; }
    }, null, { timeout: 10000 });
    await page.locator('.hint-apply').first().click();
    await page.waitForFunction(() => {
      const panel = document.getElementById('proofPanel');
      return panel && panel.style.display === 'none' && document.getElementById('proofBox').textContent === '';
    }, null, { timeout: 15000 });
    await page.waitForFunction(() => /已算出/.test(document.getElementById('parseMsg').textContent), null, { timeout: 30000 });
    assert.equal(await page.locator(`#board .cell[data-i="${mainSnapshot.target.cell}"].mark-mine, #board .cell[data-i="${mainSnapshot.target.cell}"].mark-empty`).count(), 1);
    const archived = await page.evaluate(() => JSON.parse(localStorage.getItem('14msv-review-problems-v1') || '[]'));
    assert.equal(archived.length >= 1, true);
    const archivedProblem = archived.find(item => item.target === mainSnapshot.target.cell);
    assert.ok(archivedProblem);
    assert.deepEqual(archivedProblem.grid, mainSnapshot.rows, 'review archive stores the original pre-apply rows');

    await page.goto(origin + '/index.html#review', { waitUntil: 'load', timeout: 60000 });
    await page.locator('.rv-row').first().waitFor({ timeout: 20000 });
    await page.locator('.rv-row').first().click();
    await page.locator('#reviewProofButton').click();
    await waitProofOk(page, '#reviewProofBox');
    const afterApplyDebug = await readDebug(page, '#reviewProofBox');
    assertSnapshotShape(afterApplyDebug.snapshot, afterApplyDebug.audit);
    assertCoreEqual(afterApplyDebug.snapshot, mainSnapshot, 'review original proof after applying one hint');
    assert.equal(afterApplyDebug.snapshot.method, mainSnapshot.method);
    assert.equal(afterApplyDebug.humanText, mainDebug.humanText);
    await copyAndCompare(page, '#reviewProofBox', afterApplyDebug);
    const afterApplyDownload = await downloadAndVerify(page, '#reviewProofBox', afterApplyDebug);
    publicReplay.reviewOriginalAfterApply = {
      browserProof: {
        verifyProof: P.verifyProof(afterApplyDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(afterApplyDownload.payload.proof) === afterApplyDebug.humanText,
        total: afterApplyDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(afterApplyDebug.snapshot.proverInput, afterApplyDebug.snapshot.actualPreferences, afterApplyDebug.snapshot.method),
    };
    writeText(productPath('review-original-after-apply.debug.txt'), afterApplyDebug.combined);
    writeJson(productPath('review-original-after-apply.snapshot.json'), afterApplyDebug.snapshot);
    writeJson(productPath('review-original-after-apply.original-input.json'), afterApplyDebug.snapshot.proverInput);
    if (PRODUCT_DIR) {
      const shot = productPath('screenshot-review-original-after-apply.png');
      await page.screenshot({ path: shot, fullPage: true });
      browserRun.screenshots.push({ file: path.basename(shot), sha256: sha256File(shot), fullPage: true });
      const panelShot = productPath('screenshot-review-original-after-apply-panel.png');
      await page.locator('#reviewProofPanel').screenshot({ path: panelShot });
      browserRun.screenshots.push({ file: path.basename(panelShot), sha256: sha256File(panelShot), selector: '#reviewProofPanel' });
    }
    assert.deepEqual(pageErrors, []);
    await context.close();

    // 3. Review page fixture from issue2 board A ([W], 7x7, target 35, two
    //    minimal clues, total=20 metadata not used): three real methods,
    //    switching methods, copy/download, and preference regeneration.
    const reviewContext = await browser.newContext({
      viewport: { width: 1400, height: 1200 }, deviceScaleFactor: 1,
      colorScheme: 'dark', locale: 'zh-CN', acceptDownloads: true,
    });
    try { await reviewContext.grantPermissions(['clipboard-read', 'clipboard-write'], { origin }); } catch (_) {}
    await reviewContext.addInitScript(record => {
      try {
        localStorage.removeItem('14msv-proof-preferences');
        localStorage.setItem('14msv-review-problems-v1', JSON.stringify([record]));
      } catch (_) {}
    }, {
      source: 'proof', variant: 'W', wall: true, level: BOARD_A.level,
      target: BOARD_A.target, clues: BOARD_A.clues, total: BOARD_A.total,
      useTotal: false, grid: BOARD_A.rows, timestamp: '2026-12-26T12:00:00.000Z',
    });
    const reviewPage = await reviewContext.newPage();
    reviewPage.setDefaultTimeout(20000);
    const reviewErrors = [];
    reviewPage.on('pageerror', error => reviewErrors.push(String(error && error.stack || error)));
    await reviewPage.route('http://127.0.0.1:8765/**', route => route.fulfill({
      status: 404, headers: { 'Access-Control-Allow-Origin': origin }, body: '',
    }));
    await reviewPage.goto(origin + '/index.html#review', { waitUntil: 'load', timeout: 60000 });
    await reviewPage.locator('.rv-row').first().waitFor({ timeout: 20000 });
    await reviewPage.locator('.rv-row').filter({ hasText: BOARD_A.level }).first().click();
    await reviewPage.locator('#reviewProofButton').click();
    await waitProofOk(reviewPage, '#reviewProofBox');
    const select = reviewPage.locator('#reviewProofBox .proof-method select');
    const methodLabels = await select.locator('option').allTextContents();
    assert.equal(methodLabels.length, 3);
    assert.match(methodLabels[0], /共有区计数（默认）/);
    assert.match(methodLabels[1], /雷段排布/);
    assert.match(methodLabels[2], /雷段定位/);

    const defaultDebug = await readDebug(reviewPage, '#reviewProofBox');
    assertSnapshotShape(defaultDebug.snapshot, defaultDebug.audit);
    assert.equal(defaultDebug.snapshot.N, 7);
    assert.deepEqual(defaultDebug.snapshot.rows, BOARD_A.rows);
    assert.deepEqual(defaultDebug.snapshot.target, { cell: 35, value: 1 });
    assert.deepEqual(defaultDebug.snapshot.evidence, [
      { kind: 'clue', cell: 29, value: 13 },
      { kind: 'clue', cell: 38, value: 1 },
    ]);
    assert.deepEqual(defaultDebug.snapshot.rules, [{ kind: 'wall' }]);
    assert.deepEqual(defaultDebug.snapshot.semanticFlags, {
      multi: false, liar: false, wall: true, cancellation: false, cross: false, domino: false,
      conn: false, outside: false, quad: false, triple: false,
      total: null, coloring: 'checker', reach: 2,
    });
    assert.deepEqual(defaultDebug.snapshot.localClueFlags, { cancellation: [], cross: [] });
    assert.equal(defaultDebug.snapshot.evidence.some(item => item.kind === 'total'), false,
      'archive total:20 metadata with useTotal:false must not be added to evidence');
    assert.equal(defaultDebug.snapshot.semanticFlags.total, null,
      'archive total:20 must not enter semanticFlags.total');
    assert.equal(Object.prototype.hasOwnProperty.call(defaultDebug.snapshot.proverInput, 'total'), false,
      'prover input has no top-level total key');
    assert.deepEqual(defaultDebug.snapshot.proverInput, {
      N: 7, rows: BOARD_A.rows,
      evidence: [{ kind: 'clue', cell: 29, value: 13 }, { kind: 'clue', cell: 38, value: 1 }],
      multi: false, liar: false, wall: true, cancellation: false,
      coloring: 'checker', cross: false, reach: 2, domino: false,
      target: { cell: 35, value: 1 },
    });
    assert.equal(defaultDebug.snapshot.method, '共有区计数');
    assert.equal(defaultDebug.snapshot.methodIndex, 0);
    assert.deepEqual(defaultDebug.snapshot.actualPreferences, FACTORY_PREFERENCES);
    await copyAndCompare(reviewPage, '#reviewProofBox', defaultDebug);
    const defaultDownload = await downloadAndVerify(reviewPage, '#reviewProofBox', defaultDebug);
    assert.equal(defaultDownload.payload.proof.total, null,
      'archive total:20 with useTotal:false did not enter evidence/proverInput/proof');
    publicReplay.boardADefault = {
      browserProof: {
        verifyProof: P.verifyProof(defaultDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(defaultDownload.payload.proof) === defaultDebug.humanText,
        total: defaultDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(defaultDebug.snapshot.proverInput, defaultDebug.snapshot.actualPreferences, defaultDebug.snapshot.method),
    };
    assert.equal(publicReplay.boardADefault.fromOriginalInput.proveHint.foundExpectedMethod, true);
    assert.equal(publicReplay.boardADefault.fromOriginalInput.renderProofText, defaultDebug.humanText);
    writeText(productPath('review-A.default.debug.txt'), defaultDebug.combined);
    writeJson(productPath('review-A.default.snapshot.json'), defaultDebug.snapshot);
    writeJson(productPath('review-A.default.original-input.json'), defaultDebug.snapshot.proverInput);
    writeJson(productPath('review-A.default.audit.json'), defaultDebug.audit);
    writeJson(productPath('review-A.default.proof.json'), defaultDownload.payload.proof);
    writeText(productPath('review-A.default.human-proof.txt'), defaultDebug.humanText);

    // Switch to a real alternative method; core snapshot must stay frozen and
    // method identity/text/audit must follow the selected certificate.
    await select.selectOption('1');
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.methodIndex === 1);
    await waitProofOk(reviewPage, '#reviewProofBox');
    const altDebug = await readDebug(reviewPage, '#reviewProofBox');
    assertSnapshotShape(altDebug.snapshot, altDebug.audit);
    assertCoreEqual(altDebug.snapshot, defaultDebug.snapshot, 'method switch');
    assert.equal(altDebug.snapshot.method, '雷段排布');
    assert.equal(altDebug.snapshot.methodIndex, 1);
    assert.equal(altDebug.snapshot.methodChoice, 'alternative');
    assert.notEqual(altDebug.humanText, defaultDebug.humanText);
    assert.notEqual(altDebug.snapshot.methodIdentifier, defaultDebug.snapshot.methodIdentifier);
    await copyAndCompare(reviewPage, '#reviewProofBox', altDebug);
    const altDownload = await downloadAndVerify(reviewPage, '#reviewProofBox', altDebug);
    assert.notEqual(JSON.stringify(altDownload.payload.proof.root), JSON.stringify(defaultDownload.payload.proof.root));
    publicReplay.boardAMethod1 = {
      browserProof: {
        verifyProof: P.verifyProof(altDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(altDownload.payload.proof) === altDebug.humanText,
        total: altDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(altDebug.snapshot.proverInput, altDebug.snapshot.actualPreferences, altDebug.snapshot.method),
    };
    assert.equal(publicReplay.boardAMethod1.fromOriginalInput.proveHint.foundExpectedMethod, true);
    assert.equal(publicReplay.boardAMethod1.fromOriginalInput.renderProofText, altDebug.humanText);
    writeText(productPath('review-A.method1.debug.txt'), altDebug.combined);
    writeJson(productPath('review-A.method1.snapshot.json'), altDebug.snapshot);
    writeJson(productPath('review-A.method1.original-input.json'), altDebug.snapshot.proverInput);
    writeJson(productPath('review-A.method1.audit.json'), altDebug.audit);
    writeJson(productPath('review-A.method1.proof.json'), altDownload.payload.proof);
    writeText(productPath('review-A.method1.human-proof.txt'), altDebug.humanText);
    if (PRODUCT_DIR) {
      const shot = productPath('screenshot-review-method-switch.png');
      await reviewPage.screenshot({ path: shot, fullPage: true });
      browserRun.screenshots.push({ file: path.basename(shot), sha256: sha256File(shot), fullPage: true });
      const panelShot = productPath('screenshot-review-method-switch-panel.png');
      await reviewPage.locator('#reviewProofPanel').screenshot({ path: panelShot });
      browserRun.screenshots.push({ file: path.basename(panelShot), sha256: sha256File(panelShot), selector: '#reviewProofPanel' });
    }

    await select.selectOption('2');
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.methodIndex === 2);
    await waitProofOk(reviewPage, '#reviewProofBox');
    const alt2Debug = await readDebug(reviewPage, '#reviewProofBox');
    assertCoreEqual(alt2Debug.snapshot, defaultDebug.snapshot, 'method switch 2');
    assert.equal(alt2Debug.snapshot.method, '雷段定位');
    assert.equal(alt2Debug.snapshot.methodIndex, 2);
    assert.equal(alt2Debug.audit.publicVerifyProof.ok, true);

    await select.selectOption('0');
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.methodIndex === 0);
    await waitProofOk(reviewPage, '#reviewProofBox');
    const backDebug = await readDebug(reviewPage, '#reviewProofBox');
    assertCoreEqual(backDebug.snapshot, defaultDebug.snapshot, 'method switch back');
    assert.equal(backDebug.snapshot.method, '共有区计数');
    assert.equal(backDebug.humanText, defaultDebug.humanText);

    // Preference toggle in the review proof panel: actual preferences change,
    // factory defaults stay recorded, input snapshot stays frozen.
    await reviewPage.locator('#reviewProofBox input[data-preference="avoidAttention"]').click();
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.actualPreferences.avoidAttention === false);
    await waitProofOk(reviewPage, '#reviewProofBox');
    const prefDebug = await readDebug(reviewPage, '#reviewProofBox');
    assert.equal(prefDebug.snapshot.factoryPreferences.avoidAttention, true);
    assert.equal(prefDebug.snapshot.actualPreferences.avoidAttention, false);
    assertInputCoreEqual(prefDebug.snapshot, defaultDebug.snapshot, 'review preference toggle');
    assert.deepEqual(prefDebug.snapshot.factoryPreferences, FACTORY_PREFERENCES);
    assert.equal(prefDebug.audit.publicVerifyProof.ok, true);
    await reviewPage.locator('#reviewProofBox input[data-preference="avoidAttention"]').click();
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.actualPreferences.avoidAttention === true);
    await waitProofOk(reviewPage, '#reviewProofBox');
    const prefBackDebug = await readDebug(reviewPage, '#reviewProofBox');
    assertCoreEqual(prefBackDebug.snapshot, defaultDebug.snapshot, 'review preference restore');
    assert.equal(prefBackDebug.audit.publicVerifyProof.ok, true);

    // 3b. Review page HTML writer fault: fresh production proveHint succeeds
    //     and public verifyProof passes, then renderProofHtml throws. Error
    //     plus immutable input/target/evidence/method snapshot must remain.
    await reviewPage.evaluate(() => {
      window.__savedReviewRenderProofHtml = HintProver.renderProofHtml;
      HintProver.renderProofHtml = () => { throw new Error('专项模拟：复习页 HTML writer 故障'); };
    });
    await reviewPage.locator('#reviewProofBox input[data-preference="avoidAttention"]').click();
    await reviewPage.waitForFunction(() => {
      const box = document.querySelector('#reviewProofBox');
      const err = box.querySelector('.proof-html-err');
      const pre = box.querySelector('.proof-debug-snapshot-pre');
      if (!err || !pre) return false;
      try {
        const snapshot = JSON.parse(pre.textContent);
        return snapshot.actualPreferences.avoidAttention === false && snapshot.method === '共有区计数';
      } catch (_) { return false; }
    }, null, { timeout: 30000 });
    await reviewPage.waitForFunction(() => {
      const el = document.querySelector('#reviewProofBox .proof-status');
      return Boolean(el && /已通过形式化校验/.test(el.textContent) && /HTML 图卡渲染失败/.test(el.textContent));
    }, null, { timeout: 30000 });
    const reviewHtmlErrorDebug = await readDebug(reviewPage, '#reviewProofBox');
    assertSnapshotShape(reviewHtmlErrorDebug.snapshot, reviewHtmlErrorDebug.audit, { expectProofHtml: false });
    assertInputCoreEqual(reviewHtmlErrorDebug.snapshot, defaultDebug.snapshot, 'review HTML writer fault');
    assert.equal(reviewHtmlErrorDebug.snapshot.method, '共有区计数');
    assert.equal(reviewHtmlErrorDebug.snapshot.methodIndex, 0);
    assert.equal(reviewHtmlErrorDebug.snapshot.actualPreferences.avoidAttention, false);
    assert.equal(reviewHtmlErrorDebug.snapshot.factoryPreferences.avoidAttention, true);
    assert.equal(reviewHtmlErrorDebug.audit.proofPresent, true);
    assert.equal(reviewHtmlErrorDebug.audit.publicVerifyProof.ok, true);
    assert.match(reviewHtmlErrorDebug.audit.proofHtmlError, /专项模拟：复习页 HTML writer 故障/);
    assert.equal(reviewHtmlErrorDebug.audit.proofTextPresent, true);
    assert.match(reviewHtmlErrorDebug.humanText, /定理：/);
    assert.match(await reviewPage.locator('#reviewProofBox .proof-html-err').innerText(), /HTML 证明图卡渲染失败/);
    assert.match(await reviewPage.locator('#reviewProofBox .proof-html-err').innerText(), /专项模拟：复习页 HTML writer 故障/);
    await copyAndCompare(reviewPage, '#reviewProofBox', reviewHtmlErrorDebug);
    const reviewHtmlErrorDownload = await downloadAndVerify(reviewPage, '#reviewProofBox', reviewHtmlErrorDebug);
    assert.equal(reviewHtmlErrorDownload.payload.proof.total, null);
    publicReplay.boardAHtmlError = {
      browserProof: {
        verifyProof: P.verifyProof(reviewHtmlErrorDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(reviewHtmlErrorDownload.payload.proof) === reviewHtmlErrorDebug.humanText,
        total: reviewHtmlErrorDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(reviewHtmlErrorDebug.snapshot.proverInput, reviewHtmlErrorDebug.snapshot.actualPreferences, reviewHtmlErrorDebug.snapshot.method),
      proofHtmlPresent: false,
      proofHtmlError: reviewHtmlErrorDebug.audit.proofHtmlError,
    };
    assert.equal(publicReplay.boardAHtmlError.browserProof.verifyProof, true);
    assert.equal(publicReplay.boardAHtmlError.fromOriginalInput.proveHint.foundExpectedMethod, true);
    assert.equal(publicReplay.boardAHtmlError.fromOriginalInput.renderProofText, reviewHtmlErrorDebug.humanText);
    writeText(productPath('review-A.html-error.debug.txt'), reviewHtmlErrorDebug.combined);
    writeJson(productPath('review-A.html-error.snapshot.json'), reviewHtmlErrorDebug.snapshot);
    writeJson(productPath('review-A.html-error.audit.json'), reviewHtmlErrorDebug.audit);
    writeJson(productPath('review-A.html-error.original-input.json'), reviewHtmlErrorDebug.snapshot.proverInput);
    writeJson(productPath('review-A.html-error.proof.json'), reviewHtmlErrorDownload.payload.proof);
    writeJson(productPath('review-A.html-error.download.json'), reviewHtmlErrorDownload.payload);
    writeText(productPath('review-A.html-error.human-proof.txt'), reviewHtmlErrorDebug.humanText);
    if (PRODUCT_DIR) {
      const shot = productPath('screenshot-review-html-error.png');
      await reviewPage.screenshot({ path: shot, fullPage: true });
      browserRun.screenshots.push({ file: path.basename(shot), sha256: sha256File(shot), fullPage: true, scenario: 'review HTML writer fault' });
      const panelShot = productPath('screenshot-review-html-error-panel.png');
      await reviewPage.locator('#reviewProofPanel').screenshot({ path: panelShot });
      browserRun.screenshots.push({ file: path.basename(panelShot), sha256: sha256File(panelShot), selector: '#reviewProofPanel', scenario: 'review HTML writer fault' });
    }
    // Restore the HTML writer, restore the preference, and confirm the same
    // proof and a subsequent real method switch render normally.
    await reviewPage.evaluate(() => {
      HintProver.renderProofHtml = window.__savedReviewRenderProofHtml;
      delete window.__savedReviewRenderProofHtml;
    });
    await reviewPage.locator('#reviewProofBox input[data-preference="avoidAttention"]').click();
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.actualPreferences.avoidAttention === true && s.method === '共有区计数');
    await waitProofOk(reviewPage, '#reviewProofBox');
    const reviewRecoveredDebug = await readDebug(reviewPage, '#reviewProofBox');
    assert.equal(await reviewPage.locator('#reviewProofBox .proof-html-err').count(), 0);
    assertSnapshotShape(reviewRecoveredDebug.snapshot, reviewRecoveredDebug.audit);
    assertCoreEqual(reviewRecoveredDebug.snapshot, defaultDebug.snapshot, 'review recovery after HTML fault');
    assert.equal(reviewRecoveredDebug.humanText, defaultDebug.humanText);
    await select.selectOption('1');
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.methodIndex === 1);
    await waitProofOk(reviewPage, '#reviewProofBox');
    const afterFaultSwitchDebug = await readDebug(reviewPage, '#reviewProofBox');
    assert.equal(await reviewPage.locator('#reviewProofBox .proof-html-err').count(), 0);
    assertSnapshotShape(afterFaultSwitchDebug.snapshot, afterFaultSwitchDebug.audit);
    assertCoreEqual(afterFaultSwitchDebug.snapshot, defaultDebug.snapshot, 'switch method after restoring HTML writer');
    assert.equal(afterFaultSwitchDebug.snapshot.method, '雷段排布');
    assert.equal(afterFaultSwitchDebug.snapshot.methodIndex, 1);
    assert.equal(afterFaultSwitchDebug.humanText, altDebug.humanText);

    // 3c. Both HTML and text writers fail: keep the immutable input, target,
    //     evidence, method and proof, report both specific missing pieces,
    //     never fabricate a human proof body, and still allow copy/download.
    await reviewPage.evaluate(() => {
      window.__savedReviewRenderProofHtml2 = HintProver.renderProofHtml;
      window.__savedReviewRenderProofText = HintProver.renderProofText;
      HintProver.renderProofHtml = () => { throw new Error('专项模拟：复习页 HTML writer 故障2'); };
      HintProver.renderProofText = () => { throw new Error('专项模拟：复习页 TEXT writer 故障'); };
    });
    await select.selectOption('2');
    await reviewPage.waitForFunction(() => {
      const box = document.querySelector('#reviewProofBox');
      const err = box.querySelector('.proof-html-err');
      const pre = box.querySelector('.proof-debug-snapshot-pre');
      if (!err || !pre) return false;
      try { return JSON.parse(pre.textContent).methodIndex === 2; } catch (_) { return false; }
    }, null, { timeout: 30000 });
    const bothWritersDebug = await readDebug(reviewPage, '#reviewProofBox');
    assertSnapshotShape(bothWritersDebug.snapshot, bothWritersDebug.audit,
      { expectProofHtml: false, expectProofText: false });
    assertCoreEqual(bothWritersDebug.snapshot, defaultDebug.snapshot, 'both writers fault');
    assert.equal(bothWritersDebug.snapshot.method, '雷段定位');
    assert.equal(bothWritersDebug.audit.proofPresent, true);
    assert.equal(bothWritersDebug.audit.publicVerifyProof.ok, true);
    assert.match(bothWritersDebug.audit.proofHtmlError, /HTML writer 故障2/);
    assert.match(bothWritersDebug.audit.renderTextError, /TEXT writer 故障/);
    assert.equal(bothWritersDebug.audit.proofTextPresent, false);
    assert.ok(bothWritersDebug.audit.missing.includes('proofHtml'));
    assert.ok(bothWritersDebug.audit.missing.includes('proofText'));
    assert.match(bothWritersDebug.humanText, /缺少：本次未生成证明正文/);
    await copyAndCompare(reviewPage, '#reviewProofBox', bothWritersDebug);
    const bothWritersDownload = await downloadAndVerify(reviewPage, '#reviewProofBox', bothWritersDebug,
      { expectProofText: false });
    assert.equal(bothWritersDownload.payload.proofText, null);
    assert.equal(bothWritersDownload.payload.proof.total, null);
    assert.equal(P.renderProofText(bothWritersDownload.payload.proof), alt2Debug.humanText,
      'underlying verified proof still has real text when writers are restored outside the browser');
    publicReplay.boardABothWritersError = {
      browserProof: {
        verifyProof: P.verifyProof(bothWritersDownload.payload.proof).ok,
        total: bothWritersDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(bothWritersDebug.snapshot.proverInput, bothWritersDebug.snapshot.actualPreferences, bothWritersDebug.snapshot.method),
      proofHtmlPresent: false,
      proofHtmlError: bothWritersDebug.audit.proofHtmlError,
      proofTextPresent: false,
      renderTextError: bothWritersDebug.audit.renderTextError,
    };
    assert.equal(publicReplay.boardABothWritersError.browserProof.verifyProof, true);
    assert.equal(publicReplay.boardABothWritersError.fromOriginalInput.proveHint.foundExpectedMethod, true);
    writeText(productPath('review-A.both-writers-error.debug.txt'), bothWritersDebug.combined);
    writeJson(productPath('review-A.both-writers-error.snapshot.json'), bothWritersDebug.snapshot);
    writeJson(productPath('review-A.both-writers-error.audit.json'), bothWritersDebug.audit);
    writeJson(productPath('review-A.both-writers-error.original-input.json'), bothWritersDebug.snapshot.proverInput);
    writeJson(productPath('review-A.both-writers-error.proof.json'), bothWritersDownload.payload.proof);
    writeJson(productPath('review-A.both-writers-error.download.json'), bothWritersDownload.payload);
    writeText(productPath('review-A.both-writers-error.human-proof.txt'), bothWritersDebug.humanText);
    if (PRODUCT_DIR) {
      const shot = productPath('screenshot-review-both-writers-error.png');
      await reviewPage.screenshot({ path: shot, fullPage: true });
      browserRun.screenshots.push({ file: path.basename(shot), sha256: sha256File(shot), fullPage: true, scenario: 'review HTML+text writer fault' });
      const panelShot = productPath('screenshot-review-both-writers-error-panel.png');
      await reviewPage.locator('#reviewProofPanel').screenshot({ path: panelShot });
      browserRun.screenshots.push({ file: path.basename(panelShot), sha256: sha256File(panelShot), selector: '#reviewProofPanel', scenario: 'review HTML+text writer fault' });
    }
    await reviewPage.evaluate(() => {
      HintProver.renderProofHtml = window.__savedReviewRenderProofHtml2;
      HintProver.renderProofText = window.__savedReviewRenderProofText;
      delete window.__savedReviewRenderProofHtml2;
      delete window.__savedReviewRenderProofText;
    });
    await select.selectOption('0');
    await waitSnapshot(reviewPage, '#reviewProofBox', s => s.methodIndex === 0);
    await waitProofOk(reviewPage, '#reviewProofBox');
    const recoveredAfterBothDebug = await readDebug(reviewPage, '#reviewProofBox');
    assert.equal(await reviewPage.locator('#reviewProofBox .proof-html-err').count(), 0);
    assertSnapshotShape(recoveredAfterBothDebug.snapshot, recoveredAfterBothDebug.audit);
    assertCoreEqual(recoveredAfterBothDebug.snapshot, defaultDebug.snapshot, 'recovery after both writers fault');
    assert.equal(recoveredAfterBothDebug.snapshot.method, '共有区计数');
    assert.equal(recoveredAfterBothDebug.snapshot.methodIndex, 0);
    assert.equal(recoveredAfterBothDebug.humanText, defaultDebug.humanText);

    // Missing context is reported explicitly, never fabricated.
    await reviewPage.evaluate(() => {
      window.__savedLegacyProveHint = HintProver.proveHint;
      HintProver.proveHint = () => ({ ok: false, error: '专项模拟：本次未出证' });
    });
    await reviewPage.locator('#reviewProofBox input[data-preference="avoidAttention"]').click();
    await reviewPage.locator('#reviewProofBox .proof-err').filter({ hasText: '专项模拟：本次未出证' }).waitFor({ timeout: 20000 });
    const failDetails = reviewPage.locator('#reviewProofBox .proof-debug');
    await failDetails.waitFor();
    if (!(await failDetails.evaluate(el => el.open))) await failDetails.locator('summary').click();
    const failHuman = await failDetails.locator('.proof-debug-text').textContent();
    const failSnapshot = JSON.parse(await failDetails.locator('.proof-debug-snapshot-pre').textContent());
    const failAudit = JSON.parse(await failDetails.locator('.proof-debug-audit-pre').textContent());
    assert.match(failHuman, /缺少：本次未生成证明正文/);
    assert.equal(failSnapshot.method, null);
    assert.equal(failSnapshot.methodIndex, null);
    assert.equal(failSnapshot.methodIdentifier, null);
    assert.ok(failSnapshot.missing.includes('method'));
    assert.deepEqual(failAudit.attemptedTargetValues, [1, 0],
      'when target direction is not pre-chosen, both real attempted inputs are recorded');
    assert.equal(failAudit.attemptedInputs.length, 2);
    assert.deepEqual(failAudit.attemptedInputs[0], { ...defaultDebug.snapshot.proverInput, target: { cell: 35, value: 1 } });
    assert.deepEqual(failAudit.attemptedInputs[1], { ...defaultDebug.snapshot.proverInput, target: { cell: 35, value: 0 } });
    assert.deepEqual(failSnapshot.proverInput, failAudit.attemptedInputs[1]);
    assertRuleSummaryConsistency(failSnapshot);
    assert.equal(failAudit.proofPresent, false);
    assert.equal(failAudit.proofHtmlAttempted, false);
    assert.equal(failAudit.proofHtmlPresent, false);
    assert.equal(failAudit.proofHtmlError, null);
    assert.equal(failAudit.proofTextPresent, false);
    assert.equal(failAudit.renderTextError, null);
    assert.ok(failAudit.missing.includes('proof'));
    assert.ok(failAudit.missing.includes('proofHtml'));
    assert.ok(failAudit.missing.includes('proofText'));
    assert.ok(failAudit.missing.includes('method'));
    assert.ok(failAudit.missing.includes('traits'));
    assert.match(failAudit.error, /专项模拟：本次未出证/);
    assert.equal(failAudit.publicVerifyProof, null);
    await reviewPage.evaluate(() => {
      HintProver.proveHint = window.__savedLegacyProveHint;
      delete window.__savedLegacyProveHint;
    });
    await reviewPage.locator('#reviewProofBox input[data-preference="avoidAttention"]').click();
    await waitProofOk(reviewPage, '#reviewProofBox');
    assert.deepEqual(reviewErrors, []);
    await reviewContext.close();

    // 4. Evidence-type rule metadata fixtures: [T] 无三连 and [R] 总雷数
    //    minimal evidence. semanticFlags/rules must match the real input and
    //    original evidence without injecting top-level keys or board totals.
    const rulesContext = await browser.newContext({
      viewport: { width: 1400, height: 1200 }, deviceScaleFactor: 1,
      colorScheme: 'dark', locale: 'zh-CN', acceptDownloads: true,
    });
    try { await rulesContext.grantPermissions(['clipboard-read', 'clipboard-write'], { origin }); } catch (_) {}
    await rulesContext.addInitScript(records => {
      try {
        localStorage.removeItem('14msv-proof-preferences');
        localStorage.setItem('14msv-review-problems-v1', JSON.stringify(records));
      } catch (_) {}
    }, [
      { source: 'proof', variant: TRIPLE_FIXTURE.variant, useTriple: true, level: TRIPLE_FIXTURE.level,
        target: TRIPLE_FIXTURE.target, clues: TRIPLE_FIXTURE.clues, grid: TRIPLE_FIXTURE.rows,
        timestamp: '2026-12-26T12:10:00.000Z' },
      { source: 'proof', variant: TOTAL_FIXTURE.variant, total: TOTAL_FIXTURE.total, useTotal: true,
        level: TOTAL_FIXTURE.level, target: TOTAL_FIXTURE.target, clues: TOTAL_FIXTURE.clues,
        grid: TOTAL_FIXTURE.rows, timestamp: '2026-12-26T12:11:00.000Z' },
    ]);
    const rulesPage = await rulesContext.newPage();
    rulesPage.setDefaultTimeout(20000);
    const rulesErrors = [];
    rulesPage.on('pageerror', error => rulesErrors.push(String(error && error.stack || error)));
    await rulesPage.route('http://127.0.0.1:8765/**', route => route.fulfill({
      status: 404, headers: { 'Access-Control-Allow-Origin': origin }, body: '',
    }));
    await rulesPage.goto(origin + '/index.html#review', { waitUntil: 'load', timeout: 60000 });
    await rulesPage.locator('.rv-row').first().waitFor({ timeout: 20000 });
    const openRuleProof = async level => {
      await rulesPage.locator('.rv-row').filter({ hasText: level }).first().click();
      await rulesPage.waitForFunction(() => document.getElementById('reviewProofPanel').hidden === true);
      await rulesPage.locator('#reviewProofButton').click();
      await waitProofOk(rulesPage, '#reviewProofBox');
      return readDebug(rulesPage, '#reviewProofBox');
    };

    const tripleDebug = await openRuleProof(TRIPLE_FIXTURE.level);
    assertSnapshotShape(tripleDebug.snapshot, tripleDebug.audit);
    assert.equal(tripleDebug.snapshot.N, 3);
    assert.deepEqual(tripleDebug.snapshot.rows, TRIPLE_FIXTURE.rows);
    assert.deepEqual(tripleDebug.snapshot.target, { cell: 0, value: 0 });
    assert.deepEqual(tripleDebug.snapshot.evidence, [{ kind: 'triple' }]);
    assert.deepEqual(tripleDebug.snapshot.rules, [{ kind: 'triple' }]);
    assert.equal(tripleDebug.snapshot.semanticFlags.triple, true);
    assert.equal(tripleDebug.snapshot.semanticFlags.conn, false);
    assert.equal(tripleDebug.snapshot.semanticFlags.outside, false);
    assert.equal(tripleDebug.snapshot.semanticFlags.quad, false);
    assert.equal(tripleDebug.snapshot.semanticFlags.total, null);
    assert.deepEqual(tripleDebug.snapshot.localClueFlags, { cancellation: [], cross: [] });
    assert.equal(Object.prototype.hasOwnProperty.call(tripleDebug.snapshot.proverInput, 'triple'), false);
    assert.deepEqual(tripleDebug.snapshot.proverInput.evidence, [{ kind: 'triple' }]);
    assert.equal(tripleDebug.audit.proofPresent, true);
    assert.deepEqual(tripleDebug.audit.publicVerifyProof, { ok: true, errors: [] });
    await copyAndCompare(rulesPage, '#reviewProofBox', tripleDebug);
    const tripleDownload = await downloadAndVerify(rulesPage, '#reviewProofBox', tripleDebug);
    assert.equal(tripleDownload.payload.proof.triple, true);
    assert.equal(tripleDownload.payload.proof.total, null);
    publicReplay.semanticTriple = {
      browserProof: {
        verifyProof: P.verifyProof(tripleDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(tripleDownload.payload.proof) === tripleDebug.humanText,
        total: tripleDownload.payload.proof.total,
        triple: tripleDownload.payload.proof.triple,
      },
      fromOriginalInput: replayInNode(tripleDebug.snapshot.proverInput, tripleDebug.snapshot.actualPreferences, tripleDebug.snapshot.method),
    };
    assert.equal(publicReplay.semanticTriple.browserProof.verifyProof, true);
    assert.equal(publicReplay.semanticTriple.fromOriginalInput.proveHint.foundExpectedMethod, true);
    assert.equal(publicReplay.semanticTriple.fromOriginalInput.renderProofText, tripleDebug.humanText);
    writeText(productPath('semantic-triple.debug.txt'), tripleDebug.combined);
    writeJson(productPath('semantic-triple.snapshot.json'), tripleDebug.snapshot);
    writeJson(productPath('semantic-triple.audit.json'), tripleDebug.audit);
    writeJson(productPath('semantic-triple.original-input.json'), tripleDebug.snapshot.proverInput);
    writeJson(productPath('semantic-triple.proof.json'), tripleDownload.payload.proof);
    writeText(productPath('semantic-triple.human-proof.txt'), tripleDebug.humanText);

    const totalDebug = await openRuleProof(TOTAL_FIXTURE.level);
    assertSnapshotShape(totalDebug.snapshot, totalDebug.audit);
    assert.equal(totalDebug.snapshot.N, 3);
    assert.deepEqual(totalDebug.snapshot.rows, TOTAL_FIXTURE.rows);
    assert.deepEqual(totalDebug.snapshot.target, { cell: 4, value: 1 });
    assert.deepEqual(totalDebug.snapshot.evidence, [{ kind: 'total', value: 9 }]);
    assert.deepEqual(totalDebug.snapshot.rules, [{ kind: 'total', value: 9 }]);
    assert.equal(totalDebug.snapshot.semanticFlags.total, 9);
    assert.equal(totalDebug.snapshot.semanticFlags.triple, false);
    assert.equal(totalDebug.snapshot.semanticFlags.conn, false);
    assert.equal(totalDebug.snapshot.semanticFlags.outside, false);
    assert.equal(totalDebug.snapshot.semanticFlags.quad, false);
    assert.deepEqual(totalDebug.snapshot.localClueFlags, { cancellation: [], cross: [] });
    assert.equal(Object.prototype.hasOwnProperty.call(totalDebug.snapshot.proverInput, 'total'), false);
    assert.deepEqual(totalDebug.snapshot.proverInput.evidence, [{ kind: 'total', value: 9 }]);
    assert.equal(totalDebug.audit.proofPresent, true);
    assert.deepEqual(totalDebug.audit.publicVerifyProof, { ok: true, errors: [] });
    await copyAndCompare(rulesPage, '#reviewProofBox', totalDebug);
    const totalDownload = await downloadAndVerify(rulesPage, '#reviewProofBox', totalDebug);
    assert.equal(totalDownload.payload.proof.total, 9, 'total is present only because original evidence contains it');
    publicReplay.semanticTotal = {
      browserProof: {
        verifyProof: P.verifyProof(totalDownload.payload.proof).ok,
        renderProofTextMatchesHuman: P.renderProofText(totalDownload.payload.proof) === totalDebug.humanText,
        total: totalDownload.payload.proof.total,
      },
      fromOriginalInput: replayInNode(totalDebug.snapshot.proverInput, totalDebug.snapshot.actualPreferences, totalDebug.snapshot.method),
    };
    assert.equal(publicReplay.semanticTotal.browserProof.verifyProof, true);
    assert.equal(publicReplay.semanticTotal.fromOriginalInput.proveHint.foundExpectedMethod, true);
    assert.equal(publicReplay.semanticTotal.fromOriginalInput.renderProofText, totalDebug.humanText);
    writeText(productPath('semantic-total.debug.txt'), totalDebug.combined);
    writeJson(productPath('semantic-total.snapshot.json'), totalDebug.snapshot);
    writeJson(productPath('semantic-total.audit.json'), totalDebug.audit);
    writeJson(productPath('semantic-total.original-input.json'), totalDebug.snapshot.proverInput);
    writeJson(productPath('semantic-total.proof.json'), totalDownload.payload.proof);
    writeText(productPath('semantic-total.human-proof.txt'), totalDebug.humanText);
    assert.deepEqual(rulesErrors, []);
    await rulesContext.close();

    const sourceHashAfter = sha256File(path.join(ROOT, 'index.html'));
    assert.equal(sourceHashAfter, sourceHashBefore, 'served index.html was not modified during the test');
    assert.equal(served.get('index.html'), sourceHashBefore);
    assert.equal(served.get('prover.js'), sha256File(path.join(ROOT, 'prover.js')));
    browserRun.sourceHashAfter = sourceHashAfter;
    browserRun.servedFiles = Object.fromEntries([...served.entries()].sort(([a], [b]) => a.localeCompare(b)));
    writeJson(productPath('public-replay.json'), publicReplay);
    writeJson(productPath('browser-run.json'), browserRun);
    console.log('PASS: legacy proof debug snapshot (conn/triple/total rule summary), copy/download, method switch, preference regeneration, apply-hint review original proof, HTML/text writer fault recovery on main/review pages, and public replay verified.');
  } finally {
    await browser.close();
    server.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
