'use strict';
// UI regression: "应用" button on mine hints -> marks cell as mine, recomputes hints.
const { chromium } = require('playwright');
const path = require('path');

(async () => {
  const browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
  const page = await browser.newPage({ viewport: { width: 1500, height: 1100 } });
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

  const before = await page.evaluate(() => {
    const rows = Array.from(document.querySelectorAll('.hint-row'));
    const mineRows = rows.filter(r => r.querySelector('.hint-apply'));
    const targetCell = document.querySelector('.cell.target-cell');
    return {
      nHints: rows.length,
      nMineApply: mineRows.length,
      head: document.querySelector('.hl-head').textContent,
      parseMsg: document.getElementById('parseMsg').textContent,
      targetIdx: targetCell ? targetCell.dataset.i : null,
      applyLabel: mineRows.length ? mineRows[0].querySelector('.hint-apply').textContent : null,
    };
  });
  console.log('BEFORE:', JSON.stringify(before));
  if (before.nMineApply === 0 || before.targetIdx == null) throw new Error('no mine apply button / target');

  await page.evaluate(() => document.querySelector('.hint-apply').click());
  // wait for the new /hint response (parseMsg changes, no longer '正在')
  await page.waitForFunction((oldMsg) => {
    const m = document.getElementById('parseMsg').textContent;
    return m !== oldMsg && m.includes('自动计算提示') && !m.includes('正在');
  }, before.parseMsg, { timeout: 25000 });
  await page.waitForFunction(() => {
    const ci = document.getElementById('calcInfo').textContent;
    return !document.getElementById('resultBox').textContent.includes('正在重新计算');
  }, null, { timeout: 15000 });
  await page.waitForTimeout(300);

  const after = await page.evaluate((appliedIdx) => {
    const cell = document.querySelector(`#board .cell[data-i="${appliedIdx}"]`);
    const rows = Array.from(document.querySelectorAll('.hint-row'));
    const targetIdxs = Array.from(document.querySelectorAll('#board .cell.target-cell')).map(c => c.dataset.i);
    return {
      nHints: rows.length,
      head: document.querySelector('.hl-head').textContent,
      parseMsg: document.getElementById('parseMsg').textContent.slice(-160),
      appliedCellClass: cell ? cell.className : null,
      appliedCellText: cell ? cell.textContent : null,
      appliedCellTitle: cell ? cell.title : null,
      newTargetIsApplied: targetIdxs.includes(String(appliedIdx)),
      resultErr: !!document.querySelector('#resultBox .err-box'),
      calcInfo: document.getElementById('calcInfo').textContent,
      nMineApply: rows.filter(r => r.querySelector('.hint-apply')).length,
    };
  }, before.targetIdx);
  console.log('AFTER:', JSON.stringify(after, null, 2));
  console.log('ERRORS:', errors.length ? errors.join('\n') : 'none');
  await browser.close();
  if (errors.length) process.exit(1);
})();
