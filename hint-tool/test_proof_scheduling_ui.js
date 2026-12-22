'use strict';
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
const origin='http://127.0.0.1:8769',record={source:'proof',variant:'T',level:'饱和分区与分类回归',target:3,clues:[0,5,18],
  useTotal:false,useTriple:true,grid:['2....2..','........','..5.....',...Array(5).fill('........')]};
(async()=>{
  const browser=await chromium.launch({headless:true,executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  try{
    const page=await browser.newPage(),errors=[],loaded=[];page.setDefaultTimeout(15000);
    page.on('pageerror',e=>errors.push(e.message));page.on('request',r=>{if(/proof_(composition|cost|cases|operators)\.js/.test(r.url()))loaded.push(new URL(r.url()).pathname+new URL(r.url()).search);});
    await page.route(origin+'/**',r=>r.fulfill({path:path.join(__dirname,new URL(r.request().url()).pathname.slice(1)||'index.html')}));
    await page.route('http://127.0.0.1:8765/**',r=>r.fulfill({headers:{'Access-Control-Allow-Origin':origin},
      json:r.request().url().endsWith('/review-problems')?[record]:{}}));
    await page.goto(origin+'/#review');await page.getByRole('button',{name:'饱和分区与分类回归'}).click();
    await page.locator('#reviewProofButton').click();const box=page.locator('#reviewProofBox');
    try{await box.locator('.proof-status').filter({hasText:'已通过形式化校验'}).waitFor();}
    catch(e){console.error({proof:(await box.innerText()).slice(0,1200),errors,loaded});throw e;}
    assert.match(await box.locator('.ptheorem').innerText(),/目标.*为空/);
    const body=await box.locator('.proof-content').innerText();assert.match(body,/分区|分类/);assert.doesNotMatch(body,/undefined|NaN/);
    assert(loaded.includes('/proof_composition.js?v=1'));assert(loaded.includes('/proof_cost.js?v=5'));assert(loaded.includes('/proof_operators.js?v=6'));assert(loaded.includes('/proof_cases.js?v=5'));
    assert.deepEqual(errors,[]);console.log('PASS: 原图通过真实网页操作出证，目标为空，展示分区/分类，加载新模块且无浏览器异常');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
