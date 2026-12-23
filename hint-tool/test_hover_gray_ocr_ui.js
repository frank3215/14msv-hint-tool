'use strict';
// Regression: a mouse hover/press paints a constant neutral-grey veil (#333333 on this
// screenshot) over a block of cells. Digits and flags under it must still be read, and the
// empty veiled cells must stay unknown instead of turning into phantom glyphs.
const assert = require('node:assert/strict'), path = require('node:path'), { chromium } = require('playwright');
const origin = 'http://127.0.0.1:8769';
const ROWS = ['.?...2..', '...533..', '3....4F4', '......F2', '..2..3..', '....?23F', 'F2...10?', '3F...111'];

(async () => {
  const browser = await chromium.launch({ channel: 'chrome', headless: true });
  try {
    const page = await browser.newPage({ viewport: { width: 1500, height: 1000 } }), errors = [];
    page.on('pageerror', e => errors.push(e.message));
    await page.route(origin + '/**', r => r.fulfill({ path: path.join(__dirname, new URL(r.request().url()).pathname.slice(1) || 'index.html') }));
    await page.goto(origin);
    await page.locator('#parseMsg').filter({ hasText: '已载入示例截图' }).waitFor();
    await page.locator('#fileInput').setInputFiles(path.join(__dirname, 'assets/hover-gray.png'));
    await page.locator('#parseMsg').filter({ hasText: '识别到 8×8 棋盘' }).waitFor();
    await page.locator('#egrid .ecell').first().waitFor();
    const parsed = await page.locator('#egrid .ecell').evaluateAll(es =>
      es.map(e => e.classList.contains('t-flag') ? 'F' : (e.textContent || '.')).join(''));
    assert.equal(parsed, ROWS.join(''));
    // Veiled block r1-3, c4-6 (cell = r*8+c): grey 3/3/4, flags and empty grey cells.
    for (const [i, ch] of [[12, '3'], [13, '3'], [20, '.'], [21, '4'], [22, 'F'], [28, '.'], [29, '.'], [30, 'F']]) {
      assert.equal(parsed[i], ch, `veiled cell ${i}`);
    }
    assert.deepEqual(errors, []);
    console.log('PASS: 鼠标灰色高亮（恒定灰幕）下 8×8 盘面及灰底数字/旗/空格正确识别');
  } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode = 1; });
