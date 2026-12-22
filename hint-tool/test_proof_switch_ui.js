'use strict';
const assert = require('node:assert/strict');
const path = require('node:path');
const { chromium } = require('playwright');

const origin = 'http://127.0.0.1:8769';
const problems = [
  { source: 'proof', variant: 'L', level: '分区计数示例', target: 15, clues: [0, 14, 28],
    grid: ['3F43...', '....1..', '3.3....', '..5....', '12FF...', '1F8F...', '1FFF.?.'] },
  { source: 'proof', variant: 'L', level: '[L]7x7-20-12075', target: 37, clues: [32, 33, 31],
    grid: ['FFFF?0?', '?6F7F??', '12FF?1F', '25F?013', '..F214F', '2......', '.3.....'] },
  { source: 'proof', variant: 'L', level: '[L]8x8-26-11769', target: 42, clues: [51, 52, 53],
    grid: ['....3F1?', '4...34F1', '...3..F4', '...5.FF?', '...45F30', '.....F4?', '...643?F', '0.2...?.'] },
];

(async () => {
  const browser = await chromium.launch({
    executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true,
  });
  try {
    const page = await browser.newPage();
    const errors = [];
    page.on('pageerror', error => errors.push(error.message));
    await page.route(origin + '/**', route => {
      const file = new URL(route.request().url()).pathname;
      return route.fulfill({ path: path.join(__dirname, file === '/' ? 'index.html' : file) });
    });
    await page.route('http://127.0.0.1:8765/**', route => {
      const headers = { 'Access-Control-Allow-Origin': origin };
      return route.request().url().endsWith('/replay/review-problems')
        ? route.fulfill({ headers, json: problems }) : route.fulfill({ headers, status: 404 });
    });
    await page.goto(origin + '/#review');
    const proof = page.locator('#reviewProofBox'), status = proof.locator('.proof-status');
    const method = proof.getByRole('combobox', { name: '证法' });
    const body = proof.locator('.proof-content');
    const openProof = async name => {
      await page.getByRole('button', { name }).click();
      await page.locator('#reviewProofButton').click();
      await method.waitFor();
    };
    await openProof('分区计数示例');
    assert.equal(await method.inputValue(), '0');
    assert.match(await body.innerText(), /雷数为偶数/);
    await method.selectOption({ label: '分区计数' });
    assert.match(await status.innerText(), /展开 3 步 · 0 个分支/);
    assert.match(await body.innerText(), /1 \+ 1 = 2 颗雷/);
    assert.match(await body.innerText(), /目标格必为空/);
    await method.selectOption({ label: '奇偶推理（默认）' });
    assert.match(await status.innerText(), /展开 2 步 · 0 个分支/);
    assert.match(await body.innerText(), /雷数为偶数/);
    assert.doesNotMatch(await body.innerText(), /1 \+ 1 = 2 颗雷/);

    await openProof('[L]7x7-20-12075');
    assert.match(await status.innerText(), /已通过形式化校验.*0 个分支/);
    await method.selectOption({ label: '分类讨论' });
    assert.match(await status.innerText(), /已通过形式化校验.*展开 4 步 · 2 个分支/);
    assert.deepEqual(await body.locator('.pcase .pcase-title').allTextContents(), ['第 2 步 · 情况①：灰=1时，', '第 3 步 · 情况②：灰=2时，']);

    await openProof('[L]8x8-26-11769');
    assert.equal(await method.locator('option:checked').innerText(), '计数作差（默认）');
    assert.match(await status.innerText(), /展开 2 步 · 0 个分支/);
    assert.match(await body.innerText(), /这 4 格合计 4 颗雷，恰好填满，全部为雷/);
    await method.selectOption({ label: '分类讨论' });
    const branches = body.locator('.pcases > li > .pcase');
    assert.deepEqual(await branches.locator('.pcase-title').allTextContents(), ['第 2 步 · 情况①：灰=1时，', '第 3 步 · 情况②：灰=3时，']);
    assert.equal(await branches.first().locator('.pc.wr-shared.shared').count(), 3);
    assert.match(await branches.first().locator('.pstep-text > b').nth(1).innerText(), /合计至多 2 颗雷/);
    assert.match(await branches.last().locator('.pstep-text > b').nth(1).innerText(), /合计至多 3 颗雷/);
    assert.match(await status.innerText(), /展开 4 步 · 2 个分支/);
    assert.deepEqual(errors, []);
    console.log('PASS: 同一目标格切换证法，图文与分支数同步更新');
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
