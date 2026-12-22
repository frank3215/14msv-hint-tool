'use strict';
const assert=require('node:assert/strict'),{chromium}=require('playwright');
(async()=>{
  const browser=await chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1280,height:1000}}),errors=[];
    page.on('pageerror',e=>errors.push(e.message));await page.goto('http://127.0.0.1:8769');
    await page.locator('#optRecordViewedProof').uncheck();
    if(process.argv[2]){
      await page.locator('#fileInput').setInputFiles(process.argv[2]);
      await page.locator('#parseMsg').filter({hasText:/自动解析失败|识别到/}).waitFor();
      console.log('原截图解析：'+await page.locator('#parseMsg').innerText());
    }
    assert.equal(await page.locator('#egrid .ecell').count(),64);
    const rows=['........','........','......F.','......5.','....5.3.','.....12?','...4....','........'];
    const parsed=await page.locator('#egrid .ecell').evaluateAll(nodes=>nodes.map(n=>({classes:n.className,text:n.textContent})));
    for(const [cell,v] of [...rows.join('')].entries()){
      const type=cell===15?'target':v==='F'?'flag':v==='?'?'question':/[0-9]/.test(v)?[36,45].includes(cell)?'hl':'clue':'unknown';
      if(parsed[cell].classes.split(/\s+/).includes('t-'+type)&&(!/[0-9]/.test(v)||parsed[cell].text===v))continue;
      await page.locator(`#egrid .ecell[data-i="${cell}"]`).click();
      await page.locator(`#editTypes [data-t="${type}"]`).click();
      if(/[0-9]/.test(v))await page.locator('#editDigit').selectOption(v);
    }
    while(await page.locator('#rulesBox .del').count())await page.locator('#rulesBox .del').first().click();
    await page.locator('#btnAddTriple').click();
    await page.locator('#btnProof').click();
    await page.locator('#proofBox .proof-status').filter({hasText:'已通过形式化校验'}).waitFor({timeout:20000});
    const text=await page.locator('#proofBox').innerText();console.log(text);
    assert.match(text,/不共享的蓝区至少有 4 颗雷/);assert.match(text,/这 5 格只有一种排法/);
    assert.doesNotMatch(text,/结论 \d+：分类讨论|分支假设|undefined|NaN/);
    assert.equal(await page.locator('#proofBox [data-proof-title]').count(),3);
    assert.deepEqual(errors,[]);
    await page.locator('#proofPanel').screenshot({path:'/private/tmp/14msv-unique-four-proof.png'});
    console.log('PASS: 原图上传、通过校对控件还原盘面、默认三张短证卡与形式化校验、无页面错误');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
