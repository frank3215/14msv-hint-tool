'use strict';
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
const origin='http://127.0.0.1:8769',rows=['.2FF3F','...3..','2.32?1','..F211','.FF32F','.F3?F2'];
(async()=>{
  const browser=await chromium.launch({channel:'chrome',headless:true});
  try{
    const page=await browser.newPage(),errors=[],calls=[];
    page.on('pageerror',e=>errors.push(e.message));
    await page.route(origin+'/**',r=>r.fulfill({path:path.join(__dirname,new URL(r.request().url()).pathname.slice(1)||'index.html')}));
    await page.route('http://127.0.0.1:8765/**',r=>{calls.push(new URL(r.request().url()).pathname);return r.fulfill({status:404,body:''});});
    await page.goto(origin);await page.locator('#parseMsg').filter({hasText:'已载入示例截图'}).waitFor();
    await page.locator('#optRecordViewedProof').uncheck();
    const input=page.locator('#fileInput'),marker=i=>page.locator(`#board [data-i="${i}"] .highlight-hint`);
    const indices=()=>page.locator('#board .highlight-hint').evaluateAll(bs=>bs.map(b=>Number(b.parentElement.dataset.i)));
    const hl=()=>page.locator('#egrid .t-hl').evaluateAll(es=>es.map(e=>Number(e.dataset.i)));
    async function openProof(i,word){
      await marker(i).click();const box=page.locator('#proofBox');
      await box.locator('.proof-status').filter({hasText:'已通过形式化校验'}).waitFor();
      assert.match(await box.locator('.ptheorem').innerText(),new RegExp('必为'+word));assert.equal(await marker(i).getAttribute('aria-pressed'),'true');
      assert.equal(await page.locator('#board .mark-mine,#board .mark-empty').count(),0);
    }
    const fixture=path.join(__dirname,'assets/mobile-highlight.jpg');
    for(const file of [...new Set([process.argv[2]||fixture,fixture])]){
      await input.setInputFiles(file);
      await page.locator('#parseMsg').filter({hasText:'旗 9 面'}).waitFor();
      // Each import resets the focused marker even when its board equals the previous one.
      await page.locator('#board .highlight-hint[aria-pressed="false"]').first().waitFor();
      const parsed=await page.locator('#egrid .ecell').evaluateAll(es=>es.map(e=>e.classList.contains('t-flag')?'F':e.textContent||'.').join(''));
      assert.equal(parsed,rows.join(''));assert.deepEqual(await hl(),[1,12,14]);assert.deepEqual(await indices(),[6]);
      await openProof(6,'空');assert.deepEqual(await hl(),[1,12,14]);
    }
    // The modified highlighted 2 is now 1. Seven cells follow from the
    // highlights; two additional right-hand cells need unhighlighted digits.
    await page.locator('#egrid [data-i="1"]').click();await page.locator('#editDigit').selectOption('1');
    const seven=[0,6,7,8,13,18,19];assert.deepEqual(await indices(),seven);
    for(const [i,word] of [[13,'雷'],[7,'空']]){
      await openProof(i,word);assert.deepEqual(await indices(),seven);assert.deepEqual(await hl(),[1,12,14]);
    }
    assert(!calls.some(p=>p.startsWith('/hint')||p.startsWith('/alts')),'未请求全盘取证');
    await page.locator('#clist input[data-id=c1]').uncheck();
    assert.equal(await page.locator('#proofPanel').isVisible(),false);
    await page.locator('#clist input[data-id=c12]').uncheck();await page.locator('#clist input[data-id=c14]').uncheck();
    assert.deepEqual(await indices(),[]);
    assert.deepEqual(errors,[]);console.log('PASS: 手机 JPEG、遮挡旗、二次压缩、仅高亮的单格与七格标记、切换雷/空证明和证据变更');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
