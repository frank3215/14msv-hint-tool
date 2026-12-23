'use strict';
// Pass a screenshot for the edge cut (default), --gate or --gate-link; optionally save the cards.
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
(async()=>{
  const args=process.argv.slice(2),mode=args[0]?.startsWith('--')?args.shift():'--cut',
    gate=mode==='--gate',link=mode==='--gate-link';
  assert(['--cut','--gate','--gate-link'].includes(mode)&&args[0],'需要指定模式对应的原始截图');
  const origin='http://127.0.0.1:8769',browser=await chromium.launch({channel:'chrome',headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1250,height:900},deviceScaleFactor:1.5}),errors=[];
    page.on('pageerror',e=>errors.push(e.message));
    await page.route(origin+'/**',r=>r.fulfill({path:path.join(__dirname,new URL(r.request().url()).pathname.slice(1)||'index.html')}));
    await page.route('http://127.0.0.1:8765/**',r=>r.fulfill({status:404,body:''}));
    await page.goto(origin);await page.locator('#parseMsg').filter({hasText:'已载入示例截图'}).waitFor();
    await page.locator('#optRecordViewedProof').uncheck();await page.locator('#fileInput').setInputFiles(args[0]);
    const first=page.locator('#hintList [data-hi="0"]');await first.waitFor();assert.match(await first.innerText(),link?/\(5,5\) 必为雷/:gate?/\(1,4\) 必为雷/:/\(6,5\) 必为安全/);
    await page.locator('#hintList [data-proof-hi="0"]').click();
    const box=page.locator('#proofBox'),status=box.locator('.proof-status');
    await status.filter({hasText:'已通过形式化校验'}).waitFor();assert.match(await status.innerText(),link?/2 步 · 0 个分支/:/1 步 · 0 个分支/);
    const card=box.locator('[data-proof-title]');assert.equal(await card.count(),link?2:1);
    assert.equal(await card.locator('.pc.new').count(),gate||link?1:2);
    if(link){
      assert.equal(await card.first().locator('.pc.new').count(),0);
      assert.equal(await card.first().getAttribute('data-proof-title'),'B有雷时，A一定有雷');
      assert.match(await card.last().innerText(),/由结论 1，B有雷时，A一定有雷/);
      assert.match(await card.last().innerText(),/恰有 2 颗雷.*中至少有 1 颗雷/s);assert.doesNotMatch((await card.allInnerTexts()).join(''),/假设|反设|分类讨论/);
    }
    if(gate){assert.match(await card.innerText(),/雷路唯一出口/);assert.doesNotMatch(await card.innerText(),/反设|假设|分类讨论/);}
    const marks=await card.locator('.pedge-cut').evaluateAll(es=>es.map(e=>[e.dataset.from,e.dataset.to,e.textContent]));
    assert.deepEqual(marks,link?[]:gate?[['4','12','×']]:[['39','46','×'],['40','47','×']]);assert.deepEqual(errors,[]);
    if(args[1])await box.locator('.proof-content .phtml').screenshot({path:args[1],animations:'disabled'});
    console.log('PASS: 原始截图 → 首条提示 → 默认已校验图卡；'+(link?'两张卡正推，先证雷路条件，再定目标格':gate?'唯一出口判雷，× 标在被 1 封住的边上':'两格判空，两个 × 标在实际封闭的边上'));
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
