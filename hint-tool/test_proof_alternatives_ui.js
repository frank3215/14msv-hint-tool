'use strict';
// Real-browser acceptance for readable proof choices and debug board snapshots.
// Serves this checkout's actual index.html on an ephemeral loopback port,
// opens the real review UI, selects different proof methods, toggles the
// preferences, and verifies visible/copy/download debug data against the
// frozen prover input (no OCR, no synthetic cards, no window-API-only run).
const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');

let chromium;
try { ({ chromium } = require('playwright')); }
catch (_) { ({ chromium } = require('/home/cgf/node_modules/playwright')); }
const P = require('./prover.js');

const FROZEN = {
  reported: {
    level: '[W] reported-7be 偏好取舍',
    input: {
      N: 7,
      rows: ['...a...', '.g.?...', '..Fc...', '.c.....', 'Fca....', 'F..1...', '.......'],
      target: { cell: 15, value: 1 },
      evidence: [
        { kind: 'clue', cell: 8, value: 23 },
        { kind: 'clue', cell: 17, value: 13 },
        { kind: 'clue', cell: 22, value: 13 },
      ],
      wall: true,
    },
  },
  wallUnit: {
    level: '[W] wall-unit 偏好取舍',
    input: {
      N: 5,
      rows: ['....2', '...F.', 'F....', '.c.j.', '.a...'],
      target: { cell: 11, value: 1 },
      evidence: [
        { kind: 'clue', cell: 16, value: 13 },
        { kind: 'clue', cell: 21, value: 11 },
      ],
      wall: true,
    },
  },
  clean: {
    level: '[W] B0 干净候选',
    input: {
      N: 5,
      rows: ['.2...', '.....', '.i...', '.....', '.....'],
      target: { cell: 0, value: 0 },
      evidence: [
        { kind: 'clue', cell: 1, value: 2 },
        { kind: 'clue', cell: 11, value: 33 },
      ],
      wall: true,
    },
  },
  forcedMissing: {
    level: '[W] flag6 强制枚举暂缺',
    input: {
      N: 6,
      rows: ['......', '...b..', '...bFF', '...jk?', '.jkF5F', '?F?FFF'],
      target: { cell: 4, value: 0 },
      evidence: [
        { kind: 'clue', cell: 9, value: 12 },
        { kind: 'clue', cell: 15, value: 12 },
      ],
      wall: true,
    },
  },
};

function reviewRecord(entry, index) {
  const { input, level } = entry;
  return {
    source: 'proof', variant: 'W', wall: true, level,
    target: input.target.cell,
    clues: input.evidence.filter(item => item.kind === 'clue').map(item => item.cell),
    grid: input.rows.slice(),
    timestamp: new Date(Date.UTC(2026, 11, 26, 12, 0, index)).toISOString(),
  };
}

function serve(root) {
  const types = {
    '.html': 'text/html; charset=utf-8', '.js': 'application/javascript; charset=utf-8',
    '.css': 'text/css; charset=utf-8', '.json': 'application/json; charset=utf-8',
    '.png': 'image/png', '.svg': 'image/svg+xml',
  };
  const server = http.createServer((req, res) => {
    const pathname = decodeURIComponent(new URL(req.url, 'http://127.0.0.1').pathname);
    const name = pathname === '/' ? 'index.html' : pathname.replace(/^\/+/, '');
    const file = path.resolve(root, name);
    if (!file.startsWith(path.resolve(root) + path.sep) || !fs.existsSync(file) || !fs.statSync(file).isFile()) {
      res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
      res.end('not found');
      return;
    }
    res.writeHead(200, { 'Content-Type': types[path.extname(file)] || 'application/octet-stream' });
    fs.createReadStream(file).pipe(res);
  });
  return new Promise(resolve => server.listen(0, '127.0.0.1', () => resolve({ server, port: server.address().port })));
}

function chromePath() {
  for (const candidate of [process.env.CHROME_PATH, '/usr/bin/google-chrome', '/usr/bin/chromium',
    '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome']) {
    if (candidate && fs.existsSync(candidate)) return candidate;
  }
  return undefined;
}

(async () => {
  const root = __dirname;
  const { server, port } = await serve(root);
  const origin = `http://127.0.0.1:${port}`;
  const browser = await chromium.launch({ headless: true, executablePath: chromePath(),
    args: ['--no-sandbox', '--disable-dev-shm-usage', '--force-color-profile=srgb'], timeout: 60000 });
  try {
    const context = await browser.newContext({ viewport: { width: 1280, height: 1000 },
      deviceScaleFactor: 1, colorScheme: 'dark', locale: 'zh-CN', acceptDownloads: true });
    try { await context.grantPermissions(['clipboard-read', 'clipboard-write'], { origin }); } catch (_) {}
    await context.addInitScript(records => {
      if (!localStorage.getItem('14msv-review-problems-v1'))
        localStorage.setItem('14msv-review-problems-v1', JSON.stringify(records));
    }, [FROZEN.reported, FROZEN.wallUnit, FROZEN.clean, FROZEN.forcedMissing]
      .map((entry, index) => reviewRecord(entry, index)));
    const page = await context.newPage();
    const pageErrors = [];
    page.on('pageerror', error => pageErrors.push(String(error && error.stack || error)));
    // The optional 8765 legacy backend is not part of this acceptance; keep the
    // page on its local JS fallback instead of waiting on a refused connection.
    await page.route('http://127.0.0.1:8765/**', route => route.fulfill({ status: 404,
      headers: { 'Access-Control-Allow-Origin': origin }, body: '' }));
    await page.goto(origin + '/index.html#review', { waitUntil: 'load', timeout: 60000 });
    await page.locator('.rv-row').first().waitFor({ timeout: 20000 });
    const box = page.locator('#reviewProofBox');

    const openProof = async level => {
      await page.locator('.rv-row').filter({ hasText: level }).first().click();
      await page.locator('#reviewProofButton').click();
      await box.locator('.proof-status').filter({ hasText: '已通过形式化校验' }).waitFor({ timeout: 30000 });
    };
    const debugDetails = async () => {
      const details = box.locator('.proof-debug');
      await details.waitFor({ timeout: 15000 });
      if (!(await details.evaluate(el => el.open))) await details.locator('summary').click();
      const pre = details.locator('pre');
      await pre.waitFor();
      return { details, pre };
    };
    const readDebug = async () => {
      const { details, pre } = await debugDetails();
      const visible = await pre.textContent();
      const parsed = JSON.parse(visible);
      return { details, pre, visible, parsed };
    };
    const assertFrozenInput = (snap, frozen) => {
      const expected = frozen.input;
      assert.equal(snap.N, expected.N);
      assert.deepEqual(snap.board.rows, expected.rows);
      assert.equal(snap.target.cell, expected.target.cell);
      assert.equal(snap.target.value, expected.target.value);
      assert.deepEqual(snap.evidence, expected.evidence);
      assert.equal(snap.input.N, expected.N);
      assert.deepEqual(snap.input.rows, expected.rows);
      assert.deepEqual(snap.input.target, expected.target);
      assert.deepEqual(snap.input.evidence, expected.evidence);
      assert.equal(snap.input.wall, true);
    };
    const assertEnvelopeProof = (envelope, frozen) => {
      assert.equal(envelope.proof === null || !Object.prototype.hasOwnProperty.call(envelope.proof, 'debugSnapshot'), true);
      if (envelope.proof === null) return;
      const proof = JSON.parse(JSON.stringify(envelope.proof));
      const checked = P.verifyProof(proof);
      assert.equal(checked.ok, true, checked.errors.join('；'));
      assert.equal(proof.N, frozen.input.N);
      assert.deepEqual(proof.rows, frozen.input.rows);
      assert.deepEqual(proof.target, frozen.input.target);
      assert.deepEqual(proof.clues.map(({ cell, value }) => ({ cell, value })),
        frozen.input.evidence.map(({ cell, value }) => ({ cell, value })));
      assert(Array.isArray(proof.selection.unmet));
    };
    const copyAndDownloadMatch = async (visible, expectedMethodIndex) => {
      const status = box.locator('.proof-debug-status');
      await box.locator('.proof-debug-copy').click();
      await page.waitForFunction(() => {
        const el = document.querySelector('#reviewProofBox .proof-debug-status');
        return el && /已复制调试信息/.test(el.textContent);
      }, null, { timeout: 10000 });
      assert.match(await status.innerText(), /已复制调试信息/);
      const clipboard = await page.evaluate(() => navigator.clipboard.readText());
      assert.equal(clipboard, visible, 'clipboard copy matches visible debug encoding');
      const [download] = await Promise.all([
        page.waitForEvent('download', { timeout: 15000 }),
        box.locator('.proof-debug-download').click(),
      ]);
      const downloaded = fs.readFileSync(await download.path(), 'utf8');
      assert.equal(downloaded, visible, 'downloaded debug file matches visible debug encoding');
      assert.match(download.suggestedFilename(), /^proof-debug-N\d+-cell\d+\.json$/);
      const parsed = JSON.parse(visible);
      if (expectedMethodIndex !== undefined) assert.equal(parsed.debugSnapshot.methodIndex, expectedMethodIndex);
      return parsed;
    };
    const waitDebug = async predicate => {
      const expression = typeof predicate === 'string';
      const source = expression ? predicate : predicate.toString();
      await page.waitForFunction(({ src, expression }) => {
        const pre = document.querySelector('#reviewProofBox .proof-debug-pre');
        if (!pre) return false;
        try {
          const data = JSON.parse(pre.textContent);
          return Boolean(expression
            ? new Function('d', `return (${src});`)(data)
            : new Function('d', `return (${src})(d);`)(data));
        }
        catch (_) { return false; }
      }, { src: source, expression }, { timeout: 20000 });
    };
    const assertNoFailureText = async () => {
      assert.equal(await box.locator('.proof-err').count(), 0, 'no failure box for valid candidates');
      const text = await box.innerText();
      assert(!text.includes('证明生成失败'));
      assert(!text.includes('当前偏好下暂无满足要求的证明'));
    };
    const metaText = async () => {
      const choiceMeta = box.locator('.proof-choice-meta');
      if (await choiceMeta.count()) return choiceMeta.first().innerText();
      const method = box.locator('.proof-method').last();
      return await method.count() ? method.innerText() : '';
    };
    const cardCount = async () => box.locator('.proof-content .pstep:not(.poverview)').count();
    const verifyAndFrozen = (parsed, frozen) => {
      assertFrozenInput(parsed.debugSnapshot, frozen);
      assertEnvelopeProof(parsed, frozen);
    };

    // 1. Reported frozen card: before this change explicit avoidImplications
    //    terminated with proof-preference-unmet; now a real readable candidate
    //    is shown with honest unmet/preference metadata and original input.
    await openProof(FROZEN.reported.level);
    await assertNoFailureText();
    assert.match(await box.locator('.proof-preference-fallback').innerText(), /未满足的偏好.*蕴含关系|偏好链接/);
    const reportedMeta = await metaText();
    assert.match(reportedMeta, /(?:方法|证法)：雷段接力/);
    assert.match(reportedMeta, /张卡/);
    assert.match(reportedMeta, /非枚举/);
    assert.match(reportedMeta, /分类：.*蕴含/);
    assert.match(reportedMeta, /含蕴含/);
    assert.match(reportedMeta, /未满足：蕴含关系/);
    assert((await cardCount()) > 0);
    const reportedDebug = await readDebug();
    verifyAndFrozen(reportedDebug.parsed, FROZEN.reported);
    assert(reportedDebug.parsed.debugSnapshot.preferences.avoidImplications === true);
    assert(reportedDebug.parsed.proof.selection.unmet.includes('avoidImplications'));
    assert(reportedDebug.parsed.debugSnapshot.methodIndex === 0);
    const reportedCopied = await copyAndDownloadMatch(reportedDebug.visible, 0);
    assert.deepEqual(reportedCopied, reportedDebug.parsed);

    // Toggle avoidImplications off through the actual UI control. Same frozen
    // board/evidence is preserved; unmet disappears only because the requested
    // preference changed, not because selection.unmet was hidden.
    await box.locator('input[data-preference="avoidImplications"]').click();
    await waitDebug(d => d.debugSnapshot.preferences.avoidImplications === false);
    await assertNoFailureText();
    const reportedOff = await readDebug();
    verifyAndFrozen(reportedOff.parsed, FROZEN.reported);
    assert.deepEqual(reportedOff.parsed.proof.selection.unmet, []);
    assert.equal(reportedOff.parsed.debugSnapshot.unmet.length, 0);
    assert.equal(await box.locator('.proof-preference-fallback').isHidden(), true);
    assert.doesNotMatch(await metaText(), /未满足：/);
    await copyAndDownloadMatch(reportedOff.visible, 0);
    await box.locator('input[data-preference="avoidImplications"]').click();
    await waitDebug(d => d.debugSnapshot.preferences.avoidImplications === true);
    await assertNoFailureText();
    const reportedOnAgain = await readDebug();
    verifyAndFrozen(reportedOnAgain.parsed, FROZEN.reported);
    assert(reportedOnAgain.parsed.proof.selection.unmet.includes('avoidImplications'));
    assert.equal(await box.locator('.proof-preference-fallback').isVisible(), true);

    // 2. Two real methods: select another candidate and verify both render
    //    complete cards and keep their own method identity/debug snapshot.
    await openProof(FROZEN.wallUnit.level);
    await assertNoFailureText();
    const selector = box.locator('.proof-method select');
    await selector.waitFor();
    const optionLabels = await selector.locator('option').allTextContents();
    assert(optionLabels.length >= 2, 'wall-unit fixture exposes real alternatives');
    assert(optionLabels.some(label => /雷段排布/.test(label)));
    assert(optionLabels.some(label => /反证/.test(label)));
    const wallMeta0 = await metaText();
    assert.match(wallMeta0, /方法：反证/);
    assert.match(wallMeta0, /张卡/);
    assert.match(wallMeta0, /分类：/);
    assert.match(wallMeta0, /蕴含/);
    const wall0 = await readDebug();
    verifyAndFrozen(wall0.parsed, FROZEN.wallUnit);
    const wallIdentity0 = wall0.parsed.debugSnapshot.methodIdentity;
    const wallProof0 = JSON.stringify(wall0.parsed.proof.root.steps?.[0]?.rule?.type || wall0.parsed.proof.root);
    await copyAndDownloadMatch(wall0.visible, 0);
    assert((await cardCount()) > 0);
    await selector.selectOption({ index: 1 });
    await waitDebug(d => d.debugSnapshot.methodIndex === 1);
    await assertNoFailureText();
    assert((await cardCount()) > 0, 'selected alternative shows its complete cards');
    const wall1 = await readDebug();
    verifyAndFrozen(wall1.parsed, FROZEN.wallUnit);
    assert.notEqual(wall1.parsed.debugSnapshot.methodIdentity, wallIdentity0);
    assert.notEqual(JSON.stringify(wall1.parsed.proof.root.steps?.[0]?.rule?.type || wall1.parsed.proof.root), wallProof0);
    assert.deepEqual(wall1.parsed.debugSnapshot.board.rows, wall0.parsed.debugSnapshot.board.rows,
      'switching methods does not change the original board snapshot');
    assert.deepEqual(wall1.parsed.debugSnapshot.target, wall0.parsed.debugSnapshot.target);
    assert.deepEqual(wall1.parsed.debugSnapshot.evidence, wall0.parsed.debugSnapshot.evidence);
    assert.match(await metaText(), /方法：雷段排布/);
    assert.match(await metaText(), /含蕴含/);
    await copyAndDownloadMatch(wall1.visible, 1);
    await selector.selectOption({ index: 0 });
    await waitDebug(d => d.debugSnapshot.methodIndex === 0);
    const wall0Again = await readDebug();
    assert.equal(wall0Again.parsed.debugSnapshot.methodIdentity, wallIdentity0,
      'returning to the first method reuses the same stable identity/snapshot');
    assert.match(await metaText(), /方法：反证/);
    verifyAndFrozen(wall0Again.parsed, FROZEN.wallUnit);

    // Rapid preference change: two immediate real clicks must not leave an old
    // proof or old snapshot in the panel; final state matches the checked boxes.
    await page.evaluate(() => {
      const input = document.querySelector('#reviewProofBox input[data-preference="avoidImplications"]');
      input.click(); input.click();
    });
    await waitDebug(d => d.debugSnapshot.preferences.avoidImplications === true);
    await assertNoFailureText();
    const wallRapid = await readDebug();
    verifyAndFrozen(wallRapid.parsed, FROZEN.wallUnit);
    assert.equal(wallRapid.parsed.proof.selection.preferences.avoidImplications, true);
    assert.equal(wallRapid.parsed.debugSnapshot.preferences.avoidImplications, true);
    assert((await cardCount()) > 0);

    // 3. The clean default is now the complete W enumeration (truthful
    //    arithmetic wording on the old direct card is tracked); switching to
    //    the direct counting alternative keeps its own classification/marks.
    await openProof(FROZEN.clean.level);
    await assertNoFailureText();
    const cleanMeta = await metaText();
    assert.match(cleanMeta, /(?:方法|证法)：雷段排布/);
    assert.match(cleanMeta, /少量枚举/);
    assert.match(cleanMeta, /分类：少量枚举/);
    assert.match(cleanMeta, /不含蕴含/);
    assert.equal(await box.locator('.proof-preference-fallback').isHidden(), true);
    const cleanSelector = box.locator('.proof-method select');
    await cleanSelector.waitFor();
    const cleanLabels = await cleanSelector.locator('option').allTextContents();
    const enumIndex = cleanLabels.findIndex(label => /雷段排布/.test(label));
    const directIndex = cleanLabels.findIndex(label => /共有区计数/.test(label));
    assert(enumIndex >= 0, 'enumeration method is offered');
    assert(directIndex >= 0, 'direct counting alternative is offered');
    const cleanDebug = await readDebug();
    verifyAndFrozen(cleanDebug.parsed, FROZEN.clean);
    assert.deepEqual(cleanDebug.parsed.proof.selection.unmet, []);
    assert.equal(cleanDebug.parsed.debugSnapshot.unmet.length, 0);
    await cleanSelector.selectOption({ index: directIndex });
    await waitDebug(`d.debugSnapshot.methodIndex === ${directIndex}`);
    await assertNoFailureText();
    const directMeta = await metaText();
    assert.match(directMeta, /(?:方法|证法)：共有区计数/);
    assert.match(directMeta, /非枚举/);
    assert.match(directMeta, /分类：加减推导/);
    assert.match(directMeta, /不含蕴含/);
    assert.match(directMeta, /未满足：加减推导/);
    const directDebug = await readDebug();
    verifyAndFrozen(directDebug.parsed, FROZEN.clean);
    assert.deepEqual(directDebug.parsed.debugSnapshot.board.rows, FROZEN.clean.input.rows);
    await copyAndDownloadMatch(directDebug.visible, directIndex);
    await cleanSelector.selectOption({ index: enumIndex });
    await waitDebug(`d.debugSnapshot.methodIndex === ${enumIndex}`);
    await assertNoFailureText();
    assert((await cardCount()) > 0);
    const enumMeta = await metaText();
    assert.match(enumMeta, /方法：雷段排布/);
    assert.match(enumMeta, /少量枚举/);
    assert.match(enumMeta, /分类：少量枚举/);
    assert.doesNotMatch(enumMeta, /分类：直接证明/);
    const enumDebug = await readDebug();
    verifyAndFrozen(enumDebug.parsed, FROZEN.clean);
    assert.deepEqual(enumDebug.parsed.debugSnapshot.board.rows, FROZEN.clean.input.rows);
    await copyAndDownloadMatch(enumDebug.visible, enumIndex);

    // 4. Forced enumeration type unavailable: list other readable proofs for
    //    active choice, keep the persisted/checked preference honest, and mark
    //    forcedUnavailable on result/proof/UI rather than silently switching it.
    await openProof(FROZEN.forcedMissing.level);
    await assertNoFailureText();
    const forceCheckbox = box.locator('input[data-preference="forceEnumeration"]');
    assert.equal(await forceCheckbox.isChecked(), false);
    await forceCheckbox.click();
    await box.locator('.proof-choice-note').filter({ hasText: '强制类型暂缺' }).waitFor({ timeout: 30000 });
    await assertNoFailureText();
    assert.equal(await forceCheckbox.isChecked(), true, 'persistent preference stays checked');
    const savedPrefs = await page.evaluate(() => JSON.parse(localStorage.getItem('14msv-proof-preferences') || 'null'));
    assert.equal(savedPrefs.forceEnumeration, true);
    assert.equal(savedPrefs.forceRefutation, false);
    const forcedNote = await box.locator('.proof-choice-note').innerText();
    assert.match(forcedNote, /强制枚举证明（\[W\]）/);
    assert.match(forcedNote, /持久偏好没有改动/);
    const forcedMeta = await metaText();
    assert.match(forcedMeta, /强制枚举暂缺/);
    const forcedSelector = box.locator('.proof-method select');
    await forcedSelector.waitFor();
    assert((await forcedSelector.locator('option').count()) >= 1);
    assert((await cardCount()) > 0);
    const forcedDebug = await readDebug();
    verifyAndFrozen(forcedDebug.parsed, FROZEN.forcedMissing);
    assert.equal(forcedDebug.parsed.proof.selection.preferences.forceEnumeration, true);
    assert.deepEqual(forcedDebug.parsed.proof.selection.forcedUnavailable, ['forceEnumeration']);
    assert.deepEqual(forcedDebug.parsed.debugSnapshot.forcedUnavailable, ['forceEnumeration']);
    await copyAndDownloadMatch(forcedDebug.visible, 0);

    // 5. Genuine failure with an existing frozen input still offers the board
    //    encoding for feedback; no proof/card is fabricated.
    await page.evaluate(() => {
      window.__savedProveHint = HintProver.proveHint;
      HintProver.proveHint = () => ({ ok: false, error: '本次未能出证' });
    });
    await page.locator('.rv-row').filter({ hasText: FROZEN.reported.level }).first().click();
    await page.locator('#reviewProofButton').click();
    await box.locator('.proof-err').waitFor({ timeout: 20000 });
    const failureText = await box.locator('.proof-err').innerText();
    assert.match(failureText, /^当前最小提示下没有找到可完整校验并展示的证法/);
    assert.match(failureText, /本次未能出证/);
    assert.doesNotMatch(failureText, /证明生成失败/);
    assert.equal(await box.locator('.proof-content').count(), 0);
    const failureDebug = await readDebug();
    assert.equal(failureDebug.parsed.proof, null);
    verifyAndFrozen(failureDebug.parsed, FROZEN.reported);
    assert.match(failureDebug.parsed.debugSnapshot.error, /本次未能出证/);
    await copyAndDownloadMatch(failureDebug.visible, undefined);
    await page.evaluate(() => {
      HintProver.proveHint = window.__savedProveHint;
      delete window.__savedProveHint;
    });

    // 6. Friendly page keeps the same target functionality (no extra layout
    //    compatibility study): readable candidate, selector/debug metadata,
    //    and same visible/copy/download board snapshot source.
    const friendlyContext = await browser.newContext({ viewport: { width: 1280, height: 1000 },
      deviceScaleFactor: 1, colorScheme: 'dark', locale: 'zh-CN', acceptDownloads: true });
    try { await friendlyContext.grantPermissions(['clipboard-read', 'clipboard-write'], { origin }); } catch (_) {}
    await friendlyContext.addInitScript(records => {
      if (!localStorage.getItem('14msv-review-problems-v1'))
        localStorage.setItem('14msv-review-problems-v1', JSON.stringify(records));
    }, [reviewRecord(FROZEN.reported, 0)]);
    const friendlyPage = await friendlyContext.newPage();
    const friendlyErrors = [];
    friendlyPage.on('pageerror', error => friendlyErrors.push(String(error && error.stack || error)));
    await friendlyPage.route('http://127.0.0.1:8765/**', route => route.fulfill({ status: 404,
      headers: { 'Access-Control-Allow-Origin': origin }, body: '' }));
    await friendlyPage.goto(origin + '/index-friendly.html#review', { waitUntil: 'load', timeout: 60000 });
    await friendlyPage.locator('.rv-row').first().waitFor({ timeout: 20000 });
    await friendlyPage.locator('.rv-row').first().click();
    await friendlyPage.locator('#reviewProofButton').click();
    const friendlyBox = friendlyPage.locator('#reviewProofBox');
    await friendlyBox.locator('.proof-status').filter({ hasText: '已通过形式化校验' }).waitFor({ timeout: 30000 });
    assert.equal(await friendlyBox.locator('.proof-err').count(), 0);
    assert.match(await friendlyBox.locator('.proof-choice-meta, .proof-method').last().innerText(),
      /(?:方法|证法)：雷段接力/);
    assert.match(await friendlyBox.locator('.proof-preference-fallback').innerText(), /蕴含关系/);
    const friendlyDetails = friendlyBox.locator('.proof-debug');
    if (!(await friendlyDetails.evaluate(el => el.open))) await friendlyDetails.locator('summary').click();
    const friendlyVisible = await friendlyDetails.locator('pre').textContent();
    const friendlyParsed = JSON.parse(friendlyVisible);
    verifyAndFrozen(friendlyParsed, FROZEN.reported);
    await friendlyBox.locator('.proof-debug-copy').click();
    await friendlyPage.waitForFunction(() => {
      const el = document.querySelector('#reviewProofBox .proof-debug-status');
      return el && /已复制调试信息/.test(el.textContent);
    }, null, { timeout: 10000 });
    assert.equal(await friendlyPage.evaluate(() => navigator.clipboard.readText()), friendlyVisible);
    assert.deepEqual(friendlyErrors, []);
    await friendlyContext.close();

    assert.deepEqual(pageErrors, []);
    console.log('PASS: actual index UI keeps readable W candidates under unmet preferences, switches multiple real methods with complete cards, shows method/cards/enumeration/classification/implication marks, preserves original board/evidence through preference switches (incl. rapid toggle), keeps forced-type preferences honest, and matches visible/copied/downloaded debug board.rows to the frozen prover input');
  } finally {
    await browser.close();
    server.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
