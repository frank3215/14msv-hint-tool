'use strict';
// Check the two diagrams as drawn, including which conditional cells really
// differ, rather than relying on two different strings or figure object IDs.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),
  {chromium}=require('playwright'),P=require('./prover');
const input={N:6,wall:true,rows:['......','...b..','...bFF','...jk?','.jkF5F','?F?FFF'],
  target:{cell:4,value:0},evidence:[{kind:'clue',cell:9,value:12},{kind:'clue',cell:15,value:12}]};
const css=fs.readFileSync(path.join(__dirname,'index.html'),'utf8').match(/<style>([\s\S]*?)<\/style>/)[1];
(async()=>{
  const result=P.proveHint(input);assert.ok(result.ok,result.error);
  const html=P.renderProofHtml(result.proof),browser=await chromium.launch({headless:true,
    executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
  try{
    for(const width of [390,1040]){
      const page=await browser.newPage({viewport:{width,height:1050},deviceScaleFactor:1.5});
      await page.setContent('<style>'+css+'</style>'+html);
      const branch=page.locator('.pstep.pcase');
      assert.equal(await branch.count(),2);
      for(let i=0;i<2;i++){
        const card=branch.nth(i),fig=card.locator('.pfig');
        assert.ok(await fig.isVisible());assert.equal(await fig.locator('.pc').count(),36);
        assert.match(await card.locator('.pcase-title').innerText(),i===0?/C 属于长 2/:/C 属于长 1/);
        const get=async cell=>fig.locator('.pc').nth(cell).evaluate(el=>({
          cls:[...el.classList],text:[...el.childNodes].filter(a=>a.nodeType===3).map(a=>a.textContent).join('').trim(),
          badge:el.querySelector('.pbadge:not(.c)')?.textContent,outline:getComputedStyle(el).outlineStyle,
          fill:getComputedStyle(el).backgroundColor}));
        const [a,b,c,d]=await Promise.all([4,10,16,14].map(get));
        assert.equal(a.text,'!');assert.equal(c.text,'⚑');assert.equal(c.badge,'C');
        assert.ok(c.cls.includes('wr'));assert.equal(await fig.locator('.new').count(),0);
        if(!i){assert.equal(b.badge,'B');assert.equal(b.text,'雷');assert.equal(b.outline,'dashed');
          assert.equal(d.text,'');}
        else {assert.equal(b.text,'空');assert.equal(b.outline,'dashed');
          assert.equal(d.badge,'D');assert.equal(d.text,'雷');assert.equal(d.outline,'dashed');
          assert.ok((await Promise.all([8,14,20].map(get))).every(g=>g.cls.includes('wr')));}
      }
      const final=page.locator('.pstep').filter({has:page.locator('.pstep-title',{hasText:'合并各情况'})});
      assert.equal(await final.locator('.new.target').count(),1);assert.equal(await final.locator('.assumed').count(),0);
      if(width===1040 && process.argv[2]){
        // A comparison image of the actual four rendered branch cards.
        await page.evaluate(()=>{
          const steps=[...document.querySelectorAll('.pstep')].filter(s=>s.querySelector('.pstep-title'));
          const panel=document.createElement('main');panel.className='proof-compare';
          const h=document.createElement('h1');h.textContent='同一面旗，两种段长';panel.append(h);
          const note=document.createElement('p');note.textContent='[W] 12008  ·  蓝色虚线只在该支成立，两支最后都推出 A 为空。';panel.append(note);
          for(const k of ['①','②']){
            const col=document.createElement('section');for(const s of steps.filter(s=>s.querySelector('.pstep-title').textContent.includes('情况'+k)))col.append(s);
            panel.append(col);
          }
          document.body.replaceChildren(panel);
          const style=document.createElement('style');style.textContent='body{display:block;margin:0;background:#151815;color:#eee}.proof-compare{padding:22px 24px;display:grid;grid-template-columns:1fr 1fr;gap:0 16px;font:14px/1.6 system-ui}.proof-compare h1,.proof-compare>p{grid-column:1/-1;margin:0 0 8px}.proof-compare h1{font-size:23px}.proof-compare>p{color:#c5d2c9}.proof-compare .pstep{align-items:center;gap:12px;line-height:1.65}.proof-compare .pstep-text{min-width:0;flex:1 1 140px}.proof-compare section{min-width:0}';document.head.append(style);
        });
        await page.locator('main').screenshot({path:path.resolve(process.argv[2])});
      }
      await page.close();
    }
  }finally{await browser.close();}
  console.log('PASS: 两支独立真图；长 2 标 B–旗 C，长 1 标余弧及中格 D，分支无正式落子，合并只确认 A。');
})().catch(e=>{console.error(e);process.exitCode=1;});
