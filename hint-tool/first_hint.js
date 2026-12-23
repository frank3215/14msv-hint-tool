'use strict';
const fs = require('node:fs/promises');
const path = require('node:path');

async function firstHint(imagePath) {
  const file = path.resolve(imagePath);
  if (!(await fs.stat(file)).isFile()) throw new Error('请输入截图文件路径：' + file);
  let chromium;
  try { ({chromium} = require('playwright')); }
  catch (err) { if (err.code !== 'MODULE_NOT_FOUND') throw err;
    throw new Error('缺少 Playwright；请先运行 npm install --prefix "$HOME" playwright'); }
  const browser = await chromium.launch({channel: 'chrome', headless: true});
  let timer;
  try {
    const origin = 'http://127.0.0.1:8769', page = await browser.newPage();
    // This temporary context reads the same local solver as the interactive page.
    await page.context().grantPermissions(['local-network-access'], {origin});
    // Serve this checkout's frontend in-process. Port 8769 need not be running;
    // /hint at 8765 and the bundled fallback are chosen by the page itself.
    await page.route(origin + '/**', route => {
      const name = new URL(route.request().url()).pathname.slice(1) || 'index.html';
      return /^[\w.-]+\.(html|js|css)$/.test(name)
        ? route.fulfill({path: path.join(__dirname, name)}) : route.fulfill({status: 404, body: ''});
    });
    await page.goto(origin + '/?first-hint', {waitUntil: 'domcontentloaded'});
    const input = page.locator('#fileInput');
    await input.setInputFiles(file);
    return await Promise.race([
      input.evaluate(el => window.firstHintFromFile(el.files[0])),
      new Promise((_, reject) => { timer = setTimeout(() => reject(new Error('截图查询超时（120 秒）；请在网页中复核盘面。')), 120000); })
    ]);
  } finally {
    clearTimeout(timer);
    await browser.close();
  }
}

if (require.main === module) {
  const args = process.argv.slice(2), help = args.length === 1 && ['-h', '--help'].includes(args[0]);
  if (help || args.length !== 1) {
    (help ? console.log : console.error)('用法：node hint-tool/first_hint.js "/绝对路径/截图.png"\n输出 JSON：原盘面、识别规则、网页提示 #1 的目标与证据。');
    process.exitCode = help ? 0 : 2;
  } else {
    firstHint(args[0]).then(result => {
      console.log(JSON.stringify(result, null, 2));
      if (result.status === 'error') process.exitCode = 1;
    }).catch(err => { console.error('查询失败：' + err.message); process.exitCode = 1; });
  }
}
module.exports = {firstHint};
