'use strict';
// Pass the midgame screenshot with flags; optionally save the verified card.
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
(async()=>{
  assert(process.argv[2],'需要 10241 中盘截图');
  const origin='http://127.0.0.1:8769',browser=await chromium.launch({channel:'chrome',headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1250,height:900},deviceScaleFactor:1.5}),errors=[];
    page.on('pageerror',e=>errors.push(e.message));
    await page.route(origin+'/**',r=>r.fulfill({path:path.join(__dirname,new URL(r.request().url()).pathname.slice(1)||'index.html')}));
    await page.route('http://127.0.0.1:8765/**',r=>r.fulfill({status:404,body:''}));
    await page.goto(origin);await page.locator('#parseMsg').filter({hasText:'已载入示例截图'}).waitFor();
    await page.locator('#optRecordViewedProof').uncheck();await page.locator('#fileInput').setInputFiles(process.argv[2]);
    const first=page.locator('#hintList [data-hi="0"]');await first.waitFor();assert.match(await first.innerText(),/\(6,5\) 必为安全/);
    await page.locator('#hintList [data-proof-hi="0"]').click();
    const box=page.locator('#proofBox'),status=box.locator('.proof-status');
    await status.filter({hasText:'已通过形式化校验'}).waitFor();assert.match(await status.innerText(),/1 步 · 0 个分支/);
    const card=box.locator('[data-proof-title]');assert.equal(await card.count(),1);
    assert.equal(await card.locator('.pc.new').count(),2);
    const marks=await card.locator('.pedge-cut').evaluateAll(es=>es.map(e=>[e.dataset.from,e.dataset.to,e.textContent]));
    assert.deepEqual(marks,[['39','46','×'],['40','47','×']]);assert.deepEqual(errors,[]);
    if(process.argv[3])await box.locator('.proof-content .phtml').screenshot({path:process.argv[3],animations:'disabled'});
    console.log('PASS: 原始截图 → 首条提示 → 默认一张已校验图卡；两格判空，两个 × 标在实际封闭的边上');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
