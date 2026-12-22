'use strict';
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright'),{fixtures}=require('./test_v_clue_combinations');
const origin='http://127.0.0.1:8769';
(async()=>{
  const browser=await chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1280,height:1000}}),errors=[],records=fixtures.map((f,i)=>({
      source:'proof',level:'[V] 多线索回归 '+i,variant:'V',target:[...f.mines,...f.empty][0],grid:f.rows,
      clues:[...f.rows.join('')].flatMap((v,cell)=>/\d/.test(v)?[cell]:[])}));
    page.setDefaultTimeout(8000);
    page.on('pageerror',e=>errors.push(e.message));
    await page.route(origin+'/**',route=>route.fulfill({path:path.join(__dirname,new URL(route.request().url()).pathname.slice(1)||'index.html')}));
    await page.route('http://127.0.0.1:8765/**',route=>route.fulfill({headers:{'Access-Control-Allow-Origin':origin},
      json:route.request().url().endsWith('/review-problems')?records:{}}));
    for(let i=0;i<records.length;i++){
      await page.goto(origin+'/#review');await page.locator('.rv-row').filter({hasText:records[i].level}).click();
      await page.locator('#reviewOpen').click();await page.locator('#optRecordViewedProof').uncheck();
      await page.locator('#btnProof').click();
      const box=page.locator('#proofBox');await box.locator('.proof-status').filter({hasText:'已通过形式化校验'}).waitFor({timeout:20000});
      const text=await box.innerText();assert.match(text,/1 步 · 0 个分支/);assert.match(text,/多线索组合/);assert.match(text,/共享格按出现次数抵消/);
      assert.doesNotMatch(text,/undefined|NaN|分支假设|结论 \d+：分类讨论/);assert.equal(await box.locator('[data-proof-title]').count(),1);
      assert.equal(await box.locator('.pfig').count(),1);assert.equal(await box.locator('.pbadge.c').count(),records[i].clues.length);
      // Letters stay outside cells; every forced cell is explained in this
      // card, with no borrowed facts or per-target projection.
      assert.equal(await box.locator('.pcell .pletter').count(),0);
      await page.locator('#proofPanel').screenshot({path:'/tmp/14msv-v-combination-'+i+'.png'});
      console.log(records[i].level+': 1 卡 0 分支，'+records[i].clues.length+' 条线索编号，形式化校验通过');
    }
    assert.deepEqual(errors,[]);console.log('PASS: 三题真实页面操作、默认短证、完整图卡与无页面错误');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
