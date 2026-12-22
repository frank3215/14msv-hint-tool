'use strict';
const assert=require('node:assert/strict'),{chromium}=require('playwright');
const origin='http://127.0.0.1:8769';
(async()=>{
  const browser=await chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1280,height:960}}),errors=[];
    page.on('pageerror',e=>errors.push(e.message));
    await page.goto(origin);
    await page.locator('#optRecordViewedProof').uncheck();
    await page.locator('#fileInput').setInputFiles(process.argv[2]);
    const first=page.locator('.hint-item[data-hi]').first();
    await first.waitFor({timeout:15000});assert.match(await first.innerText(),/\(8,3\)/);
    assert.deepEqual(await page.locator('#rulesBox .rule-kind').evaluateAll(nodes=>nodes.map(n=>n.value)),['triple','total']);
    assert.equal(await page.locator('#egrid .ecell').count(),64);
    await first.click();
    await page.getByRole('button',{name:'生成形式化证明',exact:true}).click();
    await page.locator('#proofBox .proof-status').filter({hasText:'已通过形式化校验'}).waitFor({timeout:15000});
    const text=await page.locator('#proofBox').innerText();assert.match(text,/下界 6 超过上界 5/);
    assert.doesNotMatch(text,/undefined|NaN|引理|结论 1：分类讨论/);assert.equal(await page.locator('#proofBox .pfig').count(),4);
    const modules=await page.locator('script[src]').evaluateAll(nodes=>nodes.map(n=>n.src));
    assert(modules.some(s=>s.endsWith('proof_operators.js?v=9')));assert(modules.some(s=>s.endsWith('proof_cost.js?v=8')));
    await page.locator('#proofPanel').screenshot({path:'/private/tmp/14msv-total-composition.png'});
    assert.deepEqual(errors,[]);console.log('PASS: 原截图真实上传、首提示(8,3)、新版模块、三次数学论证与4张图卡、无嵌套引理');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
