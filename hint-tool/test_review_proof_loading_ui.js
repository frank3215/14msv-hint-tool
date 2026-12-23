'use strict';
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
const origin='http://127.0.0.1:8769', live=process.argv.includes('--live');
const record={source:'proof',variant:'L',target:9,clues:[2,3,5],total:26,useTotal:false,
  grid:['.231.311','.....?..','3...4...','...4....','0....0..','1.......','..?.....','020.....']};
(async()=>{
  const browser=await chromium.launch({headless:true,executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  try{
    const page=await browser.newPage();page.setDefaultTimeout(8000);
    const errors=[],retries=[];let failFile='',gate;
    page.on('pageerror',e=>errors.push(e.message));
    await page.route(origin+'/**',async route=>{
      const url=new URL(route.request().url()),file=url.pathname.slice(1);
      if(url.searchParams.has('retry')){
        retries.push(file);
        if(failFile===file){failFile='';return route.abort('failed');}
        if(gate?.file===file){const g=gate;gate=null;g.enter.resolve();await g.release.promise;}
      }
      if(live)return route.continue();
      return route.fulfill({path:path.join(__dirname,file||'index.html')});
    });
    if(!live)await page.route('http://127.0.0.1:8765/**',route=>route.fulfill({
      headers:{'Access-Control-Allow-Origin':origin},json:route.request().url().endsWith('/review-problems')?[record]:{}}));
    await page.goto(origin+'/#review');
    if(await page.locator('#reviewOnlyReduced').isHidden()){console.log('SKIP: 简化盘面当前已停用，仅保留原盘面与 × 掩码。');return;}
    if(live)await page.locator('#reviewSearch').fill('094');
    await page.locator('.rv-row').filter({hasText:'目标 (2,2)'}).first().click();
    await page.locator('#reviewMaskClues').check();
    const reduced=page.locator('#reviewOnlyReduced'),summary=page.locator('#reviewReductionSummary');
    const reduce=async()=>{await reduced.check();await summary.filter({hasText:'8×8 → 2×6'}).waitFor();};
    await reduce();
    const box=page.locator('#reviewProofBox'),button=page.locator('#reviewProofButton'),close=page.locator('#reviewCloseProof');
    async function success(){
      await box.locator('.proof-status').filter({hasText:'已通过形式化校验'}).waitFor();
      assert.match(await box.locator('.ptheorem').innerText(),/目标格必为雷/);
      assert.match(await box.locator('.proof-status').innerText(),/2 步 · 0 个显式证明分支/);
      assert.equal(await page.locator('#reviewProofTitle').innerText(),'简化盘面的形式化证明');
    }
    const reset=async()=>{await close.click();await reduced.uncheck();await reduce();};
    await button.click();await success();assert.deepEqual(retries,[]);
    // The current certificate and its choices keep the API that verified it;
    // the next request has to recover the now-missing public entry point.
    await page.evaluate(()=>{delete window.HintProver;});
    await box.getByRole('combobox',{name:'证法'}).selectOption({label:'分区计数'});
    assert.equal(await box.locator('option:checked').innerText(),'分区计数');
    await reset();await button.click();await success();assert.deepEqual(retries,['prover.js']);
    // Fail in the middle of a dependency rebuild. Stale consumer exports
    // still exist; reopening must retry the failed file before using them.
    await reset();await page.evaluate(()=>{delete window.HintLinearBounds;});failFile='proof_search.js';
    await button.click();await box.filter({hasText:'未能加载证明脚本 proof_search.js'}).waitFor();
    assert.doesNotMatch(await box.innerText(),/undefined|reading 'proveHint'/);
    const pos=retries.length;await close.click();await button.click();await success();
    assert.equal(retries[pos],'proof_search.js');assert.equal(retries.at(-1),'prover.js');
    // A search error is not a cached proof either.
    await reset();await page.evaluate(()=>{window.saveProver=HintProver.proveHint;HintProver.proveHint=()=>({ok:false,error:'本次未能出证'});});
    await button.click();await box.locator('.proof-err').waitFor();await close.click();
    await page.evaluate(()=>{HintProver.proveHint=window.saveProver;delete window.saveProver;});
    await button.click();await success();
    // A late result for the reduced view cannot overwrite the original view.
    await reset();await page.evaluate(()=>{delete window.HintProver;});
    const g=gate={file:'prover.js',enter:Promise.withResolvers(),release:Promise.withResolvers()};
    await button.click();await g.enter.promise;await reduced.uncheck();
    const done=page.waitForEvent('requestfinished',req=>new URL(req.url()).searchParams.has('retry'));
    g.release.resolve();await done;
    await page.evaluate(()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r))));
    assert.equal(await box.innerText(),'');assert.equal(await box.getAttribute('aria-busy'),'false');
    assert.deepEqual(errors,[]);console.log('PASS: 第094题 8×8→2×6；两步证雷、已出证切换、入口失效自恢复、脚本失败重试、失败不缓存、切换盘面后旧回调不覆盖。');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
