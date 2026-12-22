'use strict';
// UI regression: alternatives box under the active hint + switching evidence.
const { chromium } = require('playwright');
const path = require('path');

(async () => {
  const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
  const page = await browser.newPage({ viewport: { width: 1500, height: 1000 } });
  const errors = [];
  page.on('pageerror', e => errors.push('pageerror: ' + e.message));
  page.on('console', m => { if (m.type() === 'error') errors.push('console: ' + m.text()); });
  await page.goto('file://' + path.resolve(__dirname, 'index.html'));
  await page.waitForFunction(() => document.querySelectorAll('#board .cell').length === 64, null, { timeout: 15000 });
  await page.waitForTimeout(500);
  await page.click('#btnAutoHint');
  await page.waitForFunction(() => document.querySelectorAll('.hint-item[data-hi]').length > 0, null, { timeout: 20000 });
  await page.waitForFunction(() => {
    const b = document.querySelector('.alt-box');
    return b && !b.textContent.includes('正在查找');
  }, null, { timeout: 20000 });

  const info = await page.evaluate(() => {
    const box = document.querySelector('.alt-box');
    const activeHint = document.querySelector('.hint-item.active');
    return {
      head: box.querySelector('.alt-title').textContent,
      alts: Array.from(box.querySelectorAll('.alt-item')).map(b => ({
        text: b.querySelector('.hev').textContent,
        active: b.classList.contains('active'),
        aact: b.querySelector('.aact').textContent,
      })),
      hintText: activeHint ? activeHint.querySelector('.hev').textContent + ' -> ' + activeHint.querySelector('.htg').textContent : null,
      hintBox: document.getElementById('hintBox').innerText,
      hlCells: Array.from(document.querySelectorAll('#board .cell')).filter(c => c.className.includes('base-hl') || c.className.includes('hl')).length,
    };
  });
  console.log('ALT HEAD:', info.head);
  console.log('ACTIVE HINT:', info.hintText);
  info.alts.forEach((a, i) => console.log(`  alt#${i + 1}${a.active ? ' [current]' : ''}: ${a.text} (${a.aact})`));
  console.log('HINTBOX:', info.hintBox.split('\n').slice(-2).join(' | '));

  // switch to a non-active alternative (if any) and verify evidence changes
  const idx = info.alts.findIndex(a => !a.active);
  if (idx >= 0) {
    const before = info.hintBox;
    await page.evaluate((i) => document.querySelectorAll('.alt-item')[i].click(), idx);
    await page.waitForFunction((i) => {
      const b = document.querySelectorAll('.alt-item')[i];
      return b && b.classList.contains('active');
    }, idx, { timeout: 5000 });
    await page.waitForTimeout(400);
    const after = await page.evaluate(() => ({
      hintBox: document.getElementById('hintBox').innerText,
      altActive: Array.from(document.querySelectorAll('.alt-item')).map(b => b.classList.contains('active')),
      head: document.querySelector('.alt-box .alt-title').textContent,
    }));
    console.log('SWITCHED -> alt#' + (idx + 1) + ' active flags:', after.altActive.join(','));
    console.log('SWITCH CHANGED HINTBOX:', before !== after.hintBox);
    console.log('HINTBOX AFTER:', after.hintBox.split('\n').slice(-2).join(' | '));
  } else {
    console.log('NO INACTIVE ALT TO SWITCH TO');
  }
  console.log('ERRORS:', errors.length ? errors.join('\n') : 'none');
  await browser.close();
  if (errors.length) process.exit(1);
})();
