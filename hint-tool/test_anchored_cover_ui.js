'use strict';
// Pass the original [O] 10057 screenshot; serve the actual page and scripts from this checkout.
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
(async()=>{
  assert(process.argv[2],'需要原始 10057 截图路径');
  const browser=await chromium.launch({channel:'chrome',headless:true});
  try{
    const page=await browser.newPage(),errors=[];
    page.on('pageerror',e=>errors.push(e.message));
    await page.route('http://127.0.0.1:8769/**',r=>r.fulfill({path:path.join(__dirname,new URL(r.request().url()).pathname.slice(1)||'index.html')}));
    await page.goto('http://127.0.0.1:8769/');
    await page.locator('#parseMsg').filter({hasText:'已载入示例截图'}).waitFor();
    await page.locator('#optRecordViewedProof').uncheck();
    await page.locator('#fileInput').setInputFiles(process.argv[2]);
    const target=page.locator('#hintList .hint-item').filter({has:page.locator('.htg',{hasText:'(4,5) 必为雷'})});
    await target.click();
    await page.locator('#hintList .hint-proof').click();
    const box=page.locator('#proofBox');
    await box.locator('.proof-status').filter({hasText:'已通过形式化校验'}).waitFor();
    const body=await box.innerText();assert.match(body,/2 步 · 0 个分支/);
    assert.match(body,/\[O\] 对角转角/);assert.match(body,/定理：目标必为雷/);
    const cards=box.locator('[data-proof-title]');assert.equal(await cards.count(),2);
    assert.match(body,/恰有 2 颗雷.*中至少有 1 颗雷/s);assert.deepEqual(errors,[]);
    console.log('PASS: 原图导入 → 选中 3 左下方 → 默认展示两张已校验图卡，0 个分支');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
