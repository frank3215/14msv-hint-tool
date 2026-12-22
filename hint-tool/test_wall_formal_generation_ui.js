'use strict';
const assert=require('node:assert/strict'),path=require('node:path'),{chromium}=require('playwright');
const origin='http://127.0.0.1:8769',backend='http://127.0.0.1:8765';
const fixture={source:'proof',level:'[W]6x6-14-12008',variant:'W',target:4,clues:[9,15],
  grid:['......','...b..','...bFF','...jk?','.jkF5F','?F?FFF']};
(async()=>{
  const live=process.argv.includes('--live'),file=process.argv.find(t=>t.endsWith('.png'));
  const browser=await chromium.launch({headless:true,executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  try{
    const page=await browser.newPage({viewport:{width:1330,height:900},deviceScaleFactor:1.2});
    const errors=[];page.on('pageerror',e=>errors.push(e.message));page.setDefaultTimeout(6500);
    if(!live)await page.route(origin+'/**',route=>route.fulfill({path:path.join(__dirname,new URL(route.request().url()).pathname.slice(1)||'index.html')}));
    // This supplies only the visible saved board. Methods, certificates,
    // individual diagrams and status all come from the application's button.
    await page.route(backend+'/**',route=>{
      const u=new URL(route.request().url()),headers={'Access-Control-Allow-Origin':origin};
      if(u.pathname==='/replay/review-problems' && route.request().method()==='GET')return route.fulfill({headers,json:[fixture]});
      if(u.pathname==='/replay/health')return route.fulfill({headers,status:200,body:'ok'});
      return route.fulfill({headers,status:404,body:'offline test'});
    });
    await page.goto(origin+'/#review');
    await page.getByRole('button',{name:fixture.level}).click();
    await page.locator('#reviewOpen').click();
    const toggle=page.locator('#optRecordViewedProof');if(await toggle.isVisible())await toggle.uncheck();
    await page.getByRole('button',{name:'生成形式化证明',exact:true}).click();
    const box=page.locator('#proofBox'),status=box.locator('.proof-status');
    await status.filter({hasText:'已通过形式化校验'}).waitFor();
    const methods=box.getByRole('combobox',{name:'证法'});
    assert.match(await methods.locator('option:checked').innerText(),/雷段分类（默认）/);
    async function check(){
      assert.match(await status.innerText(),/6 步 · 2 个分支/);
      const cards=box.locator('.proof-content .pstep.pcase');
      assert.equal(await cards.count(),2);
      for(const [i,long] of [[0,true],[1,false]]){
        const card=cards.nth(i),fig=card.locator('.pfig');
        assert.ok(await fig.isVisible());assert.equal(await fig.locator('.pc').count(),36);
        assert.match(await card.locator('.pcase-title').innerText(),long?/C 属于长 2/:/C 属于长 1/);
        const b=fig.locator('.pc').nth(10),d=fig.locator('.pc').nth(14);
        assert.match(await b.getAttribute('class'),long?/mine.*assumed/:/safe.*assumed/);
        assert.match(await d.getAttribute('class'),long?/blank/:/mine.*assumed/);
        assert.equal(await fig.locator('.new').count(),0);
      }
      assert.equal(await box.locator('.proof-content .pstep .pfig .new.target').count(),1);
    }
    await check();
    await methods.selectOption({label:'雷段排布'});
    assert.equal(await box.locator('.pstep.pcase').count(),0);
    await methods.selectOption({label:'雷段分类（默认）'});await check();
    if(file)await page.locator('#proofPanel').screenshot({path:path.resolve(file)});
    assert.deepEqual(errors,[]);
    console.log('PASS: 主工具「生成形式化证明」实际生成 2 张独立分支图，备选来回切换后图文仍一致。');
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
