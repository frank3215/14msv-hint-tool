'use strict';
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright'),
  {input,initial,solution}=require('./test_outside_rule'),I=require('./ihs'),Core=require('./proof_core');
const origin='http://127.0.0.1:8769';
function records(){
  const chars=[...initial.join('')],adj=Core.buildAdj(5),out=[];let round=0;
  while(chars.includes('.')){
    const rows=Array.from({length:5},(_,r)=>chars.slice(r*5,r*5+5).join('')),
      full=I.computeHintsJs(5,rows,{conn:false,outside:true,total:10,propagator:true}),plain=I.computeHintsJs(5,rows,{conn:false,total:10,propagator:true}),
      ordinary=new Set(plain.backbone.map(a=>a.cell));
    for(const a of full.backbone)if(!ordinary.has(a.cell))out.push({source:'proof',level:'[O]5x5-10-7637 第 '+round+' 轮 '+a.cell,
      variant:'O',total:10,useOutside:true,useTotal:true,target:a.cell,grid:rows,clues:input(rows).evidence.filter(e=>e.kind==='clue').map(e=>e.cell)});
    for(const a of full.backbone)chars[a.cell]=a.value?'F':String(adj[a.cell].reduce((n,c)=>n+solution[c],0));
    assert(++round<=25);
  }
  return out;
}
(async()=>{
  const browser=await chromium.launch({executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',headless:true});
  try{
    const page=await browser.newPage({viewport:{width:1280,height:1000}}),errors=[],data=records();assert.equal(data.length,5);
    page.setDefaultTimeout(8000);page.on('pageerror',e=>errors.push(e.message));
    await page.route(origin+'/**',route=>route.fulfill({path:path.join(__dirname,new URL(route.request().url()).pathname.slice(1)||'index.html')}));
    await page.route('http://127.0.0.1:8765/**',route=>route.fulfill({headers:{'Access-Control-Allow-Origin':origin},
      status:route.request().url().endsWith('/review-problems')?200:404,json:route.request().url().endsWith('/review-problems')?data:{}}));
    if(process.argv[2]){
      await page.goto(origin);await page.locator('#parseMsg').filter({hasText:'已载入示例截图'}).waitFor();
      await page.locator('#fileInput').setInputFiles(process.argv[2]);
      await page.locator('#parseMsg').filter({hasText:'识别'}).waitFor().catch(()=>{});
      console.log('OCR',await page.locator('#parseMsg').innerText(),await page.locator('#rulesBox .rule-kind').evaluateAll(nodes=>nodes.map(n=>n.value)));
      assert.deepEqual(await page.locator('#rulesBox .rule-kind').evaluateAll(nodes=>nodes.map(n=>n.value)),['outside','total']);
      assert.equal(await page.locator('#egrid .ecell').count(),25);
      assert.deepEqual(await page.locator('#egrid .ecell.t-clue, #egrid .ecell.t-hl').allTextContents(),['2','3']);
      await page.locator('#parseMsg').filter({hasText:'本局面可推出 3 个格子'}).waitFor();
      console.log('PASS: 原始截图识别 [O]、总雷数10、5×5棋盘、数字2和3');
    }
    for(const record of data){
      await page.goto(origin+'/#review');await page.locator('.rv-row').filter({hasText:record.level}).click();
      await page.locator('#reviewOpen').click();await page.locator('#optRecordViewedProof').uncheck();
      await page.locator('#btnProof').click();const box=page.locator('#proofBox');
      await box.locator('.proof-status').filter({hasText:'已通过形式化校验'}).waitFor({timeout:30000});
      const text=await box.innerText();assert.match(text,/\[O\]/);assert.doesNotMatch(text,/undefined|NaN|内部形式化校验失败/);
      assert(await box.locator('.pfig').count()>0);assert.equal(await box.locator('.pcell .pletter').count(),0);
      if(record.target===17){assert.match(text,/2 步 · 0 个分支/);assert.equal(await box.locator('[data-proof-title]').count(),2);}
      await page.locator('#proofPanel').screenshot({path:'/tmp/14msv-o-proof-'+record.target+'.png'});
      console.log(record.level+': 页面形式化校验与图卡通过');
    }
    assert.deepEqual(errors,[]);console.log('PASS: 5 个必须依赖 [O] 的步骤，真实页面操作、短证优先、图卡和无脚本错误');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
