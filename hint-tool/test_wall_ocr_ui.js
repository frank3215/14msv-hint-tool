'use strict';
// Import the real [W]5x5-10-11117 frame: a '?' has no wall glyph, while the
// neighboring '1 3' and '1 2' must each be decoded as a single wall clue.
const assert = require('node:assert/strict'), path = require('node:path');
const { chromium } = require('playwright');
const origin = 'http://127.0.0.1:8769';
(async () => {
  const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
  try {
    const page = await browser.newPage(), errors = [];
    page.on('pageerror', e => errors.push(e.message));
    await page.route(origin + '/**', route => {
      const f = new URL(route.request().url()).pathname.slice(1);
      return route.fulfill({ path: path.join(__dirname, f || 'index.html') });
    });
    await page.route('http://127.0.0.1:8765/**', route =>
      route.fulfill({ status: 404, headers: { 'Access-Control-Allow-Origin': origin } }));
    await page.goto(origin);
    const msg = page.locator('#parseMsg');
    await msg.filter({ hasText: '已载入示例截图' }).waitFor();
    const request = page.waitForRequest('http://127.0.0.1:8765/hint/wall', { timeout: 5000 });
    await page.locator('#fileInput').setInputFiles(process.argv[2] || path.join(__dirname, 'assets/wall-question.png'));
    assert.equal((await request).postData(),
      'N 5\nCONN 0\nQUAD 0\nTOTAL 10\nGRID\n.F.F.\n.2c..\n112F.\n.?b..\n.....\n');
    await msg.filter({ hasText: '本局面可推出 2 个格子' }).waitFor();
    assert.equal(await page.locator('#egrid .ecell').count(), 25);
    assert.equal(await page.locator('#egrid .ecell.t-question').textContent(), '?');
    assert.match(await msg.innerText(), /普通线索 6 格，旗 3 面，问号 1 格/);
    assert.deepEqual(errors, []);
    console.log('PASS: 真实 [W] 截图的问号、多段线索、旗子、总数及提示请求');
  } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode = 1; });
