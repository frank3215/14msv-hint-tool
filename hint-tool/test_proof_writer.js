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
