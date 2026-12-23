'use strict';
const assert = require('node:assert/strict'), path = require('node:path');
const { chromium } = require('playwright');
const origin = 'http://127.0.0.1:8769';
(async () => {
  const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
  try {
    const page = await browser.newPage(), errors = [];
    page.on('pageerror', e => errors.push(e.message));
    await page.route(origin + '/**', route => route.fulfill({ path: path.join(__dirname, new URL(route.request().url()).pathname.slice(1) || 'index.html') }));
    await page.route('http://127.0.0.1:8765/**', route => route.fulfill({ status: 404, headers: { 'Access-Control-Allow-Origin': origin } }));
    await page.goto(origin);
    await page.locator('#parseMsg').filter({ hasText: '已载入示例截图' }).waitFor();
    await page.locator('#fileInput').setInputFiles(process.argv[2]);
    await page.locator('#parseMsg').filter({ hasText: '本局面可推出 7 个格子' }).waitFor({ timeout: 5000 }).catch(async e => {
      console.log(await page.locator('#parseMsg').textContent(), await page.locator('#rulesBox .rule-kind').evaluateAll(nodes => nodes.map(n => n.value)), await page.locator('#egrid .ecell').allTextContents(), errors);
      throw e;
    });
    assert.equal(await page.locator('#egrid .ecell').count(), 25);
    assert.deepEqual(await page.locator('#rulesBox .rule-kind').evaluateAll(nodes => nodes.map(n => n.value)), ['triple', 'total']);
    assert.deepEqual(await page.locator('#egrid .ecell.t-clue, #egrid .ecell.t-hl').allTextContents(), ['1', '4', '4']);
    await page.locator('#optRecordViewedProof').uncheck();
    await page.locator('.hint-item[data-hi]').filter({ hasText: '(5,2)' }).click();
    await page.getByRole('button', { name: '生成形式化证明', exact: true }).click();
    await page.locator('#proofBox .proof-status').filter({ hasText: '已通过形式化校验' }).waitFor();
    assert.match(await page.locator('#proofBox').innerText(), /无三连/);
    assert(await page.locator('#proofBox .pfig').count() > 0);
    await page.locator('#proofPanel').screenshot({ path: '/tmp/14msv-triple-proof.png' });
    assert.deepEqual(errors, []);
    console.log('PASS: 真实 [T] 截图识别、总数、三条线索与全部七个提示');
  } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode = 1; });
