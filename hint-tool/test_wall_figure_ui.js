'use strict';
// Render exactly the two kinds of W glyph that previously stretched the
// proof grid. No live game, archive, or backend calls are involved.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),{chromium}=require('playwright'),P=require('./prover');
const css=fs.readFileSync(path.join(__dirname,'index.html'),'utf8').match(/<style>([\s\S]*?)<\/style>/)[1];
const fixtures=[
  {rows:['.3.b.','.F...','.....','.....','.....'],cs:[[1,3],[3,12]],cell:0,val:0,double:false},
  {rows:['?1.bF','?b.bF','FFbj?','.....','.....'],cs:[[12,12],[13,111]],cell:7,val:1,double:true}
];
(async()=>{
 const browser=await chromium.launch({headless:true,executablePath:'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'});
 try {
  for(const width of [390,900]){
   const page=await browser.newPage({viewport:{width,height:860}});
   for(const x of fixtures){
    const r=P.proveHint({N:5,wall:true,rows:x.rows,target:{cell:x.cell,value:x.val},evidence:x.cs.map(([cell,value])=>({kind:'clue',cell,value}))},{alternatives:true});
    assert.ok(r.ok,r.error);
    for(const m of [r,...r.alternatives]){
     await page.setContent('<style>'+css+'</style>'+P.renderProofHtml(m.proof));
     const g=await page.evaluate(()=>{
      const cells=Array.from(document.querySelectorAll('.pfig .pc')), figures=Array.from(document.querySelectorAll('.pfig'));
      const sizes=cells.map(c=>c.getBoundingClientRect()), inks=[];
      for(const c of cells.filter(c=>c.classList.contains('wall-segments'))){
       const text=[...c.childNodes].find(n=>n.nodeType===3&&n.textContent.trim());if(!text)continue;
       const range=document.createRange();range.selectNodeContents(text);
       const lines=[...range.getClientRects()].filter(r=>r.width>0.1), badge=c.querySelector('.pbadge.c')?.getBoundingClientRect();
       inks.push({txt:text.textContent,lines:lines.length,blocked:!!badge&&lines.some(r=>r.right>badge.left&&r.left<badge.right&&r.top<badge.bottom-0.1&&r.bottom>badge.top+0.1)});
      }
      return {sizes:[...new Set(sizes.map(r=>r.width+'x'+r.height))],inks,figures:figures.length,
        final:cells.filter(c=>c.matches('.new.target')).map(c=>({outline:getComputedStyle(c).outlineColor,kind:getComputedStyle(c).outlineStyle}))};
     });
     assert.ok(g.figures>=2);assert.equal(g.sizes.length,1,'all diagrams must have the same cell scale');const [a,b]=g.sizes[0].split('x').map(Number);assert.equal(a,b);
     for(const i of g.inks){assert.equal(i.lines,i.txt.includes('\n')?2:1,i.txt);assert.equal(i.blocked,false,'number overlaps glyph: '+i.txt);}
     assert.ok(g.final.length);assert.ok(g.final.some(c=>c.outline==='rgb(0, 200, 83)'&&c.kind==='solid'));
    }
   }
   await page.close();
  }
  console.log('PASS: 截图中的 3 / 1 2 与双行 1 1 1；宽窄窗口所有棋盘保持方格、数字行数正确、徽标不挡笔画、目标外圈可辨');
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
