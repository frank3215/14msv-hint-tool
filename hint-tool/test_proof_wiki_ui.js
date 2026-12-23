'use strict';
// One real proof card → its wiki article, without re-running screenshot OCR.
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
(async()=>{
  const browser=await chromium.launch({channel:'chrome',headless:true});
  try{
    const ctx=await browser.newContext(),origin='http://127.0.0.1:8769';
    await ctx.route(origin+'/**',r=>r.fulfill({path:path.join(__dirname,new URL(r.request().url()).pathname.slice(1)||'index.html')}));
    const page=await ctx.newPage();await page.goto(origin+'/index.html?first-hint');
    const result=await page.evaluate(()=>{
      const input={N:7,rows:['?..FF??','.445420','...FF3?','.......','...4...','.......','...2...'],
        target:{cell:25,value:1},evidence:[{kind:'clue',cell:19,value:3},{kind:'outside'}]};
      const {proof,ok,error}=HintProver.proveHint(input);if(!ok)throw Error(error);
      document.querySelector('#proofPanel').style.display='block';
      document.querySelector('#proofBox').innerHTML=HintProver.renderProofHtml(proof);
      return {verified:proof.verified,text:HintProver.renderProofText(proof)};
    });
    assert(result.verified);assert.match(result.text,/2×2 不能雷空交错/);assert.doesNotMatch(result.text,/<a |proof-wiki\.html/);
    const card=page.locator('[data-proof-title]').first(),link=card.getByRole('link',{name:'2×2 不能雷空交错'});
    const [wiki]=await Promise.all([ctx.waitForEvent('page'),link.click()]);
    await wiki.waitForURL('**/proof-wiki.html#outside-checkerboard');
    assert.equal(await wiki.locator('article:target h2').textContent(),'2×2 不能雷空交错');
    await wiki.getByText('① 找空路',{exact:true}).click();assert(await wiki.locator('.cap.s1').isVisible());
    await wiki.getByText('② 补虚线',{exact:true}).click();assert(await wiki.locator('.cap.s2').isVisible());
    await wiki.getByText('③ 看圈内',{exact:true}).click();assert(await wiki.locator('.cap.s3').isVisible());
    await wiki.locator('nav a[href="#outside-mine-exit"]').click();assert.equal(await wiki.locator('article:target h2').textContent(),'雷路的唯一出口');
    await wiki.close();assert(await card.isVisible());
    console.log('PASS: 实际交错证明卡 → 新标签页定位 Wiki → 三步示意与目录切换；原证明保留，纯文本无链接标记');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
