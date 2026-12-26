'use strict';
const assert=require('node:assert/strict'),View=require('./proof_view');
const N=5,clues=[{cell:0,value:2},{cell:4,value:1}],target={cell:12,value:1};
const writer=View.createProofWriter({N,clues,target}),before=Array(N*N).fill(-1);before[0]=before[4]=0;before[24]=1;
const first=writer.card({number:1,before,reserved:[{cells:[5,6],color:'gold'}],describe:r=>{
  r.cell(8);r.clue(4);r.group([10,11]);r.line([0,5,10]); // Unused refs must leave no mark.
  return {title:r.group([5,6])+'恰有一雷',text:['由'+r.clue(0)+'与'+r.line([5,6,7])+'，'+r.group([5,6,7,8])+'需两雷。',
    r.group([7,8])+'至少一雷。']};
}});
assert.deepEqual([...first.opts.clueBadges],[[0,'①']]);assert.deepEqual([...first.opts.letters],[]);
assert.deepEqual(first.opts.lineSets,[[5,6,7]]);assert.equal(first.opts.regionColors.get(5),'gold');assert.equal(first.opts.regionColors.get(7),'blue');
assert(!first.opts.regionColors.has(10));assert(first.text.includes('蓝区'));assert(!/线索\s*①\s*\(/.test(first.text));
const second=writer.card({number:2,before,conclusions:[{cell:target.cell,val:1}],describe:r=>({title:r.cell(target.cell)+'有雷',
  text:r.cell(8)+'与'+r.clue(4)+'排空另一格。'})});
assert.deepEqual([...second.opts.clueBadges],[[4,'②']]);assert.equal(second.opts.letters.size,2);assert(!second.opts.regionColors.has(8));
const letter=second.opts.letters.get(8);
const third=writer.card({number:3,before,describe:r=>({title:r.cell(8)+'为空',text:'当前结论。'})});
assert.equal(third.opts.letters.get(8),letter);assert.equal(third.opts.letters.size,1);assert.equal(third.opts.clueBadges.size,0);
const delayed=View.createProofWriter({N,clues,target});
const preparation=delayed.card({number:1,before,describe:r=>({title:r.letter(8)+'为空',text:'已得到的中间结论。'})});
const goal=delayed.card({number:2,before,describe:r=>({title:r.letter(target.cell)+'是雷',text:r.letter(8)+'的字母保持一致。'})});
assert.equal(preparation.opts.letters.get(8),'B');
assert(!preparation.opts.letters.has(target.cell));
assert.equal(goal.opts.letters.get(target.cell),'A');
assert.equal(goal.opts.letters.get(8),'B');
assert.equal(before[target.cell],-1);assert.equal(first.after[target.cell],-1);assert.equal(second.after[target.cell],1);assert.equal(first.after[24],1);
const proof={N,rows:['2...1','.....','.....','.....','.....'],facts:before,clues,target,displayFacts:new Map([[target.cell,1]])};
const html=writer.html(proof,[first,second,third]),text=writer.text([first,second,third]);
assert(!/[\u0001\u0002]|undefined|NaN/.test(html+text));assert(!/<[^>]*>/.test(text));
const initialFigure=writer.html(proof,[first]);assert(!/class="pc mine target"/.test(initialFigure));
assert.throws(()=>writer.card({number:1,before,describe:r=>({title:r.clue(3),text:''})}),/证据之外/);
assert.throws(()=>writer.card({number:1,before,describe:r=>({title:r.group([5,5]),text:''})}),/格组无效/);
assert.throws(()=>writer.card({number:1,before,conclusions:[{cell:24,val:0}],describe:()=>({title:'错误',text:''})}),/事实冲突/);
const empty=writer.card({number:4,before,reserved:[{cells:[5,6],color:'gold'}],describe:()=>({title:'合并',text:'结论'})});
assert.equal(empty.opts.regionColors.size,0);assert.equal(empty.opts.letters.size,0);
console.log('PASS: 公共图卡默认染色、仅标实际单格和线索、稳定编号、连线去重、无未来事实、HTML/文本同源、非法引用拒绝');
const compact=writer.card({number:5,before,describe:r=>({title:'局部计数',text:r.count({cells:[5,6,7],side:'max',value:2})})});
assert(!compact.text.includes('≤'));assert(compact.text.includes('至多有 2 颗雷'));assert.equal(compact.opts.letters.size,0);
const formula=writer.card({number:6,before,describe:r=>({title:'计数',text:[r.count({cells:[5,6,7,8,9,10],side:'exact',value:4}),r.count({cells:[5,6,7],side:'max',value:2})]})});
assert(formula.text.includes('恰有 4 颗雷'));assert(formula.text.includes('至多有 2 颗雷'));assert.equal(formula.opts.letters.size,0);
assert(formula.text.includes('蓝区')&&formula.text.includes('橙区'));
// The same three cells, described as mines or as safe cells, must allow the same layouts.
for(const [side,mines,safe] of [['exact','恰有 1 颗雷','恰有 2 个空格'],['min','至少有 1 颗雷','至多有 2 个空格'],['max','至多有 1 颗雷','至少有 2 个空格']]){
  const fact={cells:[5,6,7],side,value:1};
  const card=writer.card({number:6,before,describe:r=>({title:r.count(fact),text:r.citeCount({source:r.clue(0),fact,val:0})})});
  assert(card.title.includes(mines));assert(card.text.includes(safe));
}
console.log('PASS: 小格组保留文字，6格及以上计数自动用算式，字母与盘面同步');
const local=writer.card({number:7,before,reserved:[{cells:[5,6],color:'blue'}],describe:r=>({
  title:r.count({cells:[5,6],side:'min',value:1}),text:r.deductCount({source:r.clue(0),
    whole:{cells:[5,6,7,8,9,10],side:'min',value:4},parts:[{cells:[7],side:'max',value:1},{cells:[8,9,10],side:'max',value:2}],
    result:{cells:[5,6],side:'min',value:1},compact:true,reasons:[r.line([8,9,10]),'格数上界']})})});
assert(local.title.replace(/<[^>]*>/g,'').includes('蓝区至少有 1 颗雷'));assert(local.text.includes('1 + 2 = 3'));
assert.equal(local.opts.letters.size,0);assert.equal(local.after[target.cell],-1);
const terminal=writer.card({number:8,before,describe:r=>({title:'排空目标',text:r.countForces({source:r.clue(4),
  fact:{cells:[5,6,7,8,9,12],side:'exact',value:1},conditions:[{cell:5,val:1}],items:[{cell:12,val:0}],compact:true})})});
assert(terminal.text.includes('占满'));assert.equal(terminal.opts.letters.size,2);assert.equal(terminal.after[12],-1);
assert.throws(()=>writer.card({number:8,before,describe:r=>({title:'非法排空',text:r.countForces({source:r.clue(4),
  fact:{cells:[5,6],side:'exact',value:2},conditions:[{cell:5,val:1}],items:[{cell:6,val:0}],compact:true})})}),/条件不足/);
console.log('PASS: 简短局部扣数、不展开大邻域、雷数占满只引用所需目标、未知事实不提前写入、非法排空拒绝');
const fullLines=writer.card({number:9,before,describe:r=>{
  r.boardLine({kind:'row',index:4}); // An unused reference draws nothing.
  const row=r.boardLine({kind:'row',index:0}),col=r.boardLine({kind:'col',index:4});
  return {title:row+'与'+col+'雷数相同',text:row+'是完整横行。',
    figureCaption:'图下再指向'+col+'。'};
}});
assert.deepEqual(fullLines.references.boardLines,[{kind:'row',index:0},{kind:'col',index:4}]);
assert.equal(fullLines.opts.letters.size,0);
assert(fullLines.title.includes('绿框横行')&&fullLines.title.includes('紫框竖列'));
const fullHtml=writer.html(proof,[fullLines]),fullText=writer.text([fullLines]);
assert.equal((fullHtml.match(/class="pboard-line"/g)||[]).length,2);
assert(fullHtml.includes('data-kind="row" data-index="0" aria-label="绿框横行" style="grid-row:1/2;grid-column:1/6;'));
assert(fullHtml.includes('data-kind="col" data-index="4" aria-label="紫框竖列" style="grid-row:1/6;grid-column:5/6;'));
assert(fullHtml.includes('border:1.5px solid #63d890'));
assert(fullHtml.includes('border:1.5px solid #b69afa'));
assert(fullHtml.includes('图下再指向')&&fullText.includes('图下再指向紫框竖列。'));
assert(fullHtml.includes('<div class="pfig-caption">图下再指向'),
  '图注须有独立容器，以便放在棋盘下方而不拉宽图栏');
assert(!fullHtml.includes('ptriple-line'));
for(const invalid of [undefined,null,[],{},'row',
  {kind:'row'},{index:0},{kind:'diagonal',index:0},{kind:'ROW',index:0},
  {kind:'row',index:'0'},{kind:'row',index:.5},{kind:'row',index:-1},
  {kind:'row',index:N},{kind:'col',index:Infinity},{kind:'col',index:NaN},
  {kind:'col',index:0,extra:true},{kind:'row',index:0,[Symbol('extra')]:true},
  Object.assign(Object.create(null),{kind:'row',index:0})])
  assert.throws(()=>writer.card({number:9,before,describe:r=>({
    title:r.boardLine(invalid),text:''})}),/整行整列引用无效/);
const noBoardLines={...first.opts};delete noBoardLines.boardLines;
assert.equal(View.renderFigure(proof,first.after,first.opts),
  View.renderFigure(proof,first.after,noBoardLines),'未用 boardLine 时默认图逐字不变');
assert(!initialFigure.includes('pboard-line'));
assert.equal((initialFigure.match(/class="ptriple-line"/g)||[]).length,1);
assert(initialFigure.includes('data-from="5" data-to="7"'));
assert.equal(first.opts.lineSets[0].length,3);
assert.throws(()=>writer.card({number:9,before,describe:r=>({
  title:r.line([5,6,7,8,9]),text:''})}),/必须引用三格/);
console.log('PASS: boardLine 严格参数、整行/整列轮廓、引用去重、图下 HTML/文本同源；默认图与三格 line 不变');
// clueDebit：单格/多格/零旗已知雷前提，保留扣数、线索编号与图引用，文本与 HTML 同源。
const debitWriter=View.createProofWriter({N,clues:[{cell:0,value:2}],target});
const singleBefore=Array(25).fill(-1);singleBefore[0]=0;singleBefore[1]=1;
const singleDebit=debitWriter.card({number:1,before:singleBefore,describe:r=>({title:'扣除来源',
  text:r.clueDebit({clue:0,value:2,known:[1],unknown:[5,6]})})});
const singlePlain=singleDebit.text.replace(/<[^>]*>/g,'');
const singleLetter=singleDebit.opts.letters.get(1);
assert(singleLetter&&singleLetter!=='A');
assert(singlePlain.includes(singleLetter+'是盘面已知雷'));
assert(!singlePlain.includes('合计占'));
assert(singlePlain.includes('恰有 1 颗雷'));
assert.deepEqual([...singleDebit.opts.clueBadges],[[0,'①']]);
assert(singleDebit.references.singles.includes(1));
assert.equal(singleDebit.opts.regionColors.get(5),'blue');
assert.equal(singleDebit.opts.regionColors.get(6),'blue');
const singleProof={N,rows:['2F...','.....','.....','.....','.....'],facts:singleBefore,
  clues:[{cell:0,value:2}],target,displayFacts:new Map()};
const singleHtml=debitWriter.html(singleProof,[singleDebit]),singleText=debitWriter.text([singleDebit]);
assert(singleHtml.includes(`grid-row:1;grid-column:2"><span class="pbadge">${singleLetter}</span>⚑`),
  '单个已知雷必须把字母标在对应旗格上');
assert(singleHtml.replace(/<[^>]*>/g,'').includes(singleLetter+'是盘面已知雷'));
assert(singleText.includes(singleLetter+'是盘面已知雷'));
const multiWriter=View.createProofWriter({N,clues:[{cell:0,value:3}],target});
const multiBefore=Array(25).fill(-1);multiBefore[0]=0;multiBefore[1]=1;multiBefore[5]=1;
const multiDebit=multiWriter.card({number:1,before:multiBefore,describe:r=>({title:'扣除来源',
  text:r.clueDebit({clue:0,value:3,known:[1,5],unknown:[6]})})});
const multiPlain=multiDebit.text.replace(/<[^>]*>/g,'');
const multiLetter=multiDebit.opts.letters.get(6);
assert(multiPlain.includes('已知雷'));
assert(!multiPlain.includes('合计占'));
assert(multiLetter&&multiPlain.includes(multiLetter+'有雷'));
assert(multiDebit.references.groups.some(g=>g.length===2&&g.includes(1)&&g.includes(5)));
assert.equal(multiDebit.opts.regionColors.get(1),multiDebit.opts.regionColors.get(5));
assert.deepEqual([...multiDebit.opts.clueBadges],[[0,'①']]);
const multiProof={N,rows:['3F...','F....','.....','.....','.....'],facts:multiBefore,
  clues:[{cell:0,value:3}],target,displayFacts:new Map()};
const multiHtml=multiWriter.html(multiProof,[multiDebit]),multiText=multiWriter.text([multiDebit]);
assert(multiHtml.replace(/<[^>]*>/g,'').includes(multiPlain));
assert(multiText.includes(multiPlain));
const zeroBefore=Array(25).fill(-1);zeroBefore[0]=0;
const zeroDebit=debitWriter.card({number:2,before:zeroBefore,describe:r=>({title:'扣除来源',
  text:r.clueDebit({clue:0,value:2,known:[],derived:[],assumed:[],unknown:[1,5,6]})})});
const zeroPlain=zeroDebit.text.replace(/<[^>]*>/g,'');
assert(!zeroPlain.includes('已知雷'));
assert(!zeroPlain.includes('合计占'));
assert(zeroPlain.includes('恰有 2 颗雷'));
assert.deepEqual([...zeroDebit.opts.clueBadges],[[0,'①']]);
assert.deepEqual(zeroDebit.references.groups,[[1,5,6]]);
assert.equal(zeroDebit.opts.letters.size,0);
const zeroProof={N,rows:['2...','.....','.....','.....','.....'],facts:zeroBefore,
  clues:[{cell:0,value:2}],target,displayFacts:new Map()};
const zeroHtml=debitWriter.html(zeroProof,[zeroDebit]),zeroText=debitWriter.text([zeroDebit]);
assert(zeroHtml.replace(/<[^>]*>/g,'').includes(zeroPlain));
assert(zeroText.includes(zeroPlain));
assert(!/[\u0001\u0002]|undefined|NaN/.test(singleHtml+singleText+multiHtml+multiText+zeroHtml+zeroText));
console.log('PASS: clueDebit 单格/多格/零旗文字自然，扣数与线索编号保留，单格已知雷图引用正确，HTML/文本同源');

// Opt-in M weight badges: only cards requesting them change; flags, known
// safe/mine conclusions, letters and clue badges stay visible; legend uses the
// real board cell styles.
const badgeWriter=View.createProofWriter({N,clues,target});
const badgeBefore=Array(N*N).fill(-1);
badgeBefore[0]=0;badgeBefore[4]=0;badgeBefore[1]=1;badgeBefore[5]=0;badgeBefore[7]=1;
const badgeProof={N,rows:['1F..1','.....','.....','.....','.....'],facts:badgeBefore,
  clues,target,multi:true,displayFacts:new Map()};
const badgeCard=badgeWriter.card({number:1,before:badgeBefore,weightBadges:true,weightLegend:true,
  describe:r=>({title:'重格对照',text:['重格一颗雷计两次。',r.cell(1)+'与'+r.clue(0)+'。'],figureCaption:'图中右下角 ×2 标出重格。'})});
assert.equal(badgeCard.opts.weightBadges,true);
assert.equal(badgeCard.opts.weightLegend,true);
const plainCard=badgeWriter.card({number:2,before:badgeBefore,describe:r=>({title:'默认图',text:'默认不加角标。'})});
assert.equal(plainCard.opts.weightBadges,undefined);
assert.equal(plainCard.opts.weightLegend,undefined);
const badgeHtml=badgeWriter.html(badgeProof,[badgeCard]);
const plainHtml=badgeWriter.html(badgeProof,[plainCard]);
assert.equal((badgeHtml.match(/data-weight-badge="2"/g)||[]).length,12);
assert.equal((badgeHtml.match(/data-weight-legend="1"/g)||[]).length,1);
assert(badgeHtml.includes('重格：每颗雷计两次')&&badgeHtml.includes('普通格：每颗雷计一次'));
assert(badgeHtml.includes('class="pc blank weight-two"')&&badgeHtml.includes('class="pc blank"'));
assert(!plainHtml.includes('data-weight-badge')&&!plainHtml.includes('data-weight-legend'));
assert(plainHtml.includes(View.renderFigure(badgeProof,badgeBefore,plainCard.opts)),
  '未启用 opt-in 时默认图保持不变');
const cellChunk=(html,row,col)=>new RegExp(`<div class="([^"]*)" style="grid-row:${row+1};grid-column:${col+1}[^"]*"[^>]*>([\\s\\S]*?)<\\/div>`).exec(html);
const clueCell=cellChunk(badgeHtml,0,0),flagCell=cellChunk(badgeHtml,0,1),
  safeCell=cellChunk(badgeHtml,1,0),mineCell=cellChunk(badgeHtml,1,2);
assert(clueCell&&clueCell[2].includes('class="pbadge c"')&&!clueCell[2].includes('data-weight-badge'));
assert(flagCell&&flagCell[1].includes('flag')&&flagCell[2].includes('⚑')&&
  flagCell[2].includes('class="pbadge"')&&flagCell[2].includes('data-weight-badge'));
assert(safeCell&&safeCell[1].includes('safe')&&safeCell[2].includes('空')&&safeCell[2].includes('data-weight-badge'));
assert(mineCell&&mineCell[1].includes('mine')&&mineCell[2].includes('雷')&&mineCell[2].includes('data-weight-badge'));
assert(badgeHtml.includes('right:0;bottom:0;'),'×2 角标位于右下角，不占字母/线索圈号区域');
console.log('PASS: opt-in ×2 重格角标只标重格、保留旗/空/雷与字母线索角标，图例用真实格底色；默认 writer 不变');

// Shared writer support for the issue local-arrangement cards: cropped local
// boards, per-card local clue masking, and a fig-less local card wrapper.
// Existing/default full-board figures and clue rendering stay unchanged.
{
  const cropProof={N:5,rows:['2F..1','.....','.....','.....','...F.'],clues:[{cell:0,value:2},{cell:4,value:1}],target:{cell:12,value:1}};
  const cropState=Array(25).fill(-1);cropState[0]=0;cropState[1]=1;cropState[4]=0;cropState[23]=1;
  const cellDivs=html=>[...html.matchAll(/<div class="([^"]*)" style="grid-row:(\d+);grid-column:(\d+)[^"]*"[^>]*>([\s\S]*?)<\/div>/g)]
    .map(m=>({cls:m[1],r:+m[2],c:+m[3],text:m[4]}));
  const cropped=View.renderFigure(cropProof,cropState,{crop:{r0:0,c0:0,r1:1,c1:2},targetCell:12,
    useCells:new Set([0]),clueBadges:new Map([[0,'①']])});
  const cdivs=cellDivs(cropped);
  assert.equal(cdivs.length,6);
  assert(cdivs.every(d=>d.r>=1&&d.r<=2&&d.c>=1&&d.c<=3));
  assert(cdivs.some(d=>d.r===1&&d.c===1&&d.text.includes('2')&&d.text.includes('pbadge c')&&d.cls.includes('use')));
  assert(cdivs.some(d=>d.r===1&&d.c===2&&d.text.includes('⚑')&&d.cls.includes('flag')));
  assert(!cropped.includes('grid-row:5')&&!cropped.includes('grid-column:5'));
  assert(!/class="[^"]*\btarget\b/.test(cropped));
  const full=View.renderFigure(cropProof,cropState,{targetCell:12,useCells:new Set([0,4]),
    clueBadges:new Map([[0,'①'],[4,'②']])});
  assert.equal(cellDivs(full).length,25);
  const fdivs=cellDivs(full);
  const at=(r,c)=>fdivs.find(d=>d.r===r+1&&d.c===c+1);
  assert(at(0,0).text.includes('2')&&at(0,0).text.includes('①'));
  assert(at(0,4).text.includes('1')&&at(0,4).text.includes('②')&&!at(0,4).cls.includes(' q'));
  assert(at(4,3).text.includes('⚑'));
  assert(at(2,2).cls.includes('target')&&at(2,2).text.includes('!'));
  const masked=View.renderFigure(cropProof,cropState,{targetCell:12,useCells:new Set([0,4]),
    clueBadges:new Map([[0,'①'],[4,'②']]),localClues:[0]});
  const mdivs=cellDivs(masked),mat=(r,c)=>mdivs.find(d=>d.r===r+1&&d.c===c+1);
  assert(mat(0,0).text.includes('2')&&mat(0,0).text.includes('①'));
  assert(mat(0,4).text.trim()==='?'&&mat(0,4).cls.includes('q')&&!mat(0,4).text.includes('②'));
  assert.throws(()=>View.renderFigure(cropProof,cropState,{crop:{r0:-1,c0:0,r1:1,c1:1}}),/局部盘面裁切范围无效/);
  assert.throws(()=>View.renderFigure(cropProof,cropState,{crop:{r0:0,c0:0,r1:5,c1:1}}),/局部盘面裁切范围无效/);
  const localCard=View.localCardHtml(7,'局部主题','<b>局部图</b>正文','arr-card','white-space:pre-line');
  assert(localCard.startsWith('<div data-proof-number="7" class="pstep pwall-local-card arr-card">'));
  assert(!localCard.includes('pstep-fig'));
  assert(localCard.includes('pstep-text')&&localCard.includes('<b>局部图</b>正文')&&localCard.includes('white-space:pre-line'));
  assert(localCard.includes('局部主题')&&localCard.includes('结论 7'));
  console.log('PASS: 公共 writer 新增裁切局部盘面、只标局部线索、无全盘图局部卡；默认全盘图与全局线索不变');
}
