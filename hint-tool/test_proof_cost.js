'use strict';
const assert=require('node:assert/strict'),Cost=require('./proof_cost'),Shortest=require('./proof_shortest');
const ctx={N:4,n:16,adj:Array.from({length:16},()=>[]),clues:[]},st=Array(16).fill(-1);
const fact=(id,cells,value,scope='root')=>({kind:'bound',id,scope,content:{cells,side:'exact',value}});
const base=Cost.create(ctx,{st,scope:'root',facts:[fact(1,[0,1],1),fact(2,[2,3],1)]});
// Signed forms use terms rather than cells. Filling one must not crash, and
// a later linear reference must retain the earlier substantive argument.
{
  const a={kind:'linear-bound',id:1,bound:{terms:[[0,1],[1,-1]],min:1},
    rule:{type:'linear-combination',from:[]},conclusions:[{cell:0,val:1},{cell:1,val:0}]},
    effect={facts:[{kind:'linear-bound',scope:'root',id:1,content:a.bound}]},
    ledger=Cost.advance(Cost.create(ctx,{st,scope:'root'}),a,effect);
  assert.equal(ledger.cells.get(0).arguments.size,2);
  const b={kind:'linear-bound',id:2,bound:{terms:[[2,1]],min:1},
    rule:{type:'linear-combination',from:[{kind:'linear',id:1}]},conclusions:[{cell:2,val:1}]};
  assert.equal(Cost.advance(ledger,b).cells.get(2).arguments.size,4);
}
const step={kind:'bound',id:3,bound:{cells:[0,1,2,3],side:'exact',value:2},rule:{type:'sum',from:[{kind:'bound',id:1},{kind:'bound',id:2}]}};
const a=Cost.advance(Cost.assume(base,[{kind:'cell',cell:15,val:0}]),step);
const b=Cost.advance(Cost.assume(base,[{kind:'cell',cell:15,val:1}]),step);
assert.equal(Cost.union(a.used,b.used).size,1,'未读到的分支假设不妨碍共享');
const renamed=Cost.create(ctx,{st,scope:'other',facts:[fact(7,[0,1],1,'other'),fact(8,[2,3],1,'other')]});
const c=Cost.advance(renamed,{...step,id:9,rule:{...step.rule,from:[{kind:'bound',scope:'other',id:7},{kind:'bound',scope:'other',id:8}]}});
assert.equal(Cost.union(a.used,c.used).size,1,'引用id和scope不是论证内容');
const reversed=Cost.advance(base,{...step,rule:{...step.rule,from:step.rule.from.slice().reverse()}});
assert.equal(Cost.union(a.used,reversed.used).size,1,'交换求和来源仍是同一个论证');
const whole=fact(3,[0,1,2,3],2),partitionBase=Cost.create(ctx,{st,scope:'root',facts:[fact(1,[0,1],1),fact(2,[2,3],1),whole]});
const partition={kind:'bound',id:4,bound:{cells:[0,1],side:'exact',value:1},
  rule:{type:'partition-tight',from:[3,1,2].map(id=>({kind:'bound',id}))}};
const p1=Cost.advance(partitionBase,partition),p2=Cost.advance(partitionBase,{...partition,id:5,bound:{cells:[2,3],side:'exact',value:1},
  rule:{...partition.rule,from:[3,2,1].map(id=>({kind:'bound',id}))}});
assert.equal(Cost.union(p1.used,p2.used).size,1,'交换饱和分区的caps并提取另一分区仍是同一论证');
const triple={kind:'derive',rule:{type:'triple-unit',cells:[0,1,2]},conclusions:[{cell:2,val:0}]};
const d=Cost.advance(Cost.assume(Cost.create(ctx,{st}),[{kind:'cell',cell:0,val:1},{kind:'cell',cell:1,val:1}]),triple);
const counted=Cost.assume(Cost.create(ctx,{st}),[{kind:'count',cells:[0,1],value:2}]);
const e=Cost.advance(Cost.advance(counted,{kind:'derive',rule:{type:'count-fill',from:{kind:'bound',id:1}},
  conclusions:[{cell:0,val:1},{cell:1,val:1}]}),triple);
assert.equal(Cost.union(d.used,e.used).size,3,'依赖不同必要假设的同名操作不得合并');
const source=Cost.advance(Cost.create({...ctx,adj:[[0,1]],clues:[{cell:0,value:1}]},{st}),
  {kind:'bound',id:1,bound:{cells:[0,1],side:'exact',value:1},rule:{type:'source',from:[{kind:'clue',cell:0}]}});
assert.equal(source.used.size,0,'来源抄录零费');
const group=(...keys)=>({arguments:new Set(keys)});
const choices=[...Cost.combinations([[group('a','b'),group('x','y','z')],[group('c','d'),group('x','y','z')]])].filter(Boolean);
assert.equal(Math.min(...choices.map(x=>x.arguments.size)),3,'完整并集优于逐分支贪心的4费');
assert.equal([...Cost.combinations([[group('needed')]],new Set(['unused']))].filter(Boolean)[0].arguments.size,1,
  '组合费用不能无条件并入不必要的前缀');
const variants=[...Cost.combinations([[{...group('a'),assumptions:new Set(['x']),stateKey:'same',status:'proved'},
  {...group('a'),assumptions:new Set(['y']),stateKey:'same',status:'proved'},
  {...group('a'),assumptions:new Set(['x']),stateKey:'other',status:'refuted'}]])].filter(Boolean);
assert.equal(variants.length,3,'必要假设、出口状态或终端类型不同，组合不能合并');
const additions=[...Cost.combinations([[group('a'),group('x')],[group('b'),group('y')]],[1,1])].filter(Boolean);
assert.equal(additions.length,3,'新候选触发增量组合，只遍历至少包含一个新候选的组合');
assert(!additions.some(c=>c.arguments.has('a')&&c.arguments.has('b')));
assert.equal([...Cost.combinations([[group('a')],[group('b')]],[1,1])].filter(Boolean).length,0);
const route={start:[['cheap',1,['a']],['shared',2,['x','y']]],cheap:[['join',1,['b']]],shared:[['join',1,['z']]],join:[['goal',3,['x','y','z']]]};
const result=Shortest.search({start:{name:'start',used:new Set()},key:x=>x.name+JSON.stringify([...x.used].sort()),goal:x=>x.name==='goal',
  expand:x=>(route[x.name]||[]).map(([name,unused,keys])=>{const used=Cost.union(x.used,keys);return {state:{name,used},cost:used.size-x.used.size};})});
assert.equal(result.cost,3,'同事实不同U不能用标量最小费用剪掉共享路径');
assert.notEqual(Cost.key({...base,used:new Set(['a'])}),Cost.key({...base,used:new Set(['b'])}));
const parent=Cost.advance(Cost.assume(Cost.create(ctx,{st}),[{kind:'count',cells:[0],value:0}]),
  {kind:'derive',rule:{type:'count-fill',from:{kind:'bound',id:1}},conclusions:[{cell:0,val:0}]});
const opposite=Cost.assume(parent,[{kind:'cell',cell:0,val:1}],'child');
assert.equal(opposite.st[0],0,'反设保留父事实，矛盾由终端显式处理');
assert.equal(Cost.terminal(opposite,{type:'assume-conflict',scope:'child',cell:0,val:1}).arguments.size,2,
  '反设冲突包含父赋值论证及真实冲突论证');
assert.equal(Cost.assume(parent,[{kind:'cell',cell:0,val:0}],'same').cells.get(0).arguments.size,1,'同值假设不抹去原依赖');
const layout={direct:true,steps:[{kind:'derive',conclusions:[{cell:7,val:0}],rule:{type:'clue-layout-cases',cells:[0,1,2,3,4],
  layouts:[],excluded:[{mines:[0,1,2,3],trace:[],conflict:{kind:'triple',cells:[0,1,2]}},
    {mines:[0,1,2,4],trace:[],conflict:{kind:'triple',cells:[0,1,2]}}]}}]};
assert.equal(Cost.fromNode({...ctx,target:{cell:7,value:0}},st,layout).effort,1,'不同布局共享同一三连矛盾');
layout.steps[0].rule.excluded.push({mines:[1,2,3,4],trace:[],conflict:{kind:'triple',cells:[1,2,3]}});
assert.equal(Cost.fromNode({...ctx,target:{cell:7,value:0}},st,layout).effort,2,'不同三连位置是不同论证');
const long={direct:true,steps:Array.from({length:17},(_,i)=>({kind:'derive',rule:{type:'triple-unit',cells:[0,1,i+2]},conclusions:[{cell:i+2,val:0}]}))};
const big={...ctx,n:25};const ss=Array(25).fill(-1);ss[0]=ss[1]=1;
assert.equal(Cost.fromNode(big,ss,long).effort,17,'长链不能按同一种规则折算成1费');
const reducedConflict={scope:'root',before:st,assumptions:[{kind:'count',cells:[0,3],value:2},
  {kind:'cell',cell:1,val:1},{kind:'cell',cell:2,val:1}],steps:[{step:{kind:'derive',rule:{type:'triple-unit',cells:[0,1,2]},conclusions:[{cell:0,val:0}]}}],
  finish:{type:'conflict',conflict:{type:'bound-conflict',from:{kind:'bound',id:1},cells:[3],remaining:2}}};
assert.equal(Cost.fromTrace(ctx,reducedConflict).effort,2,'矛盾必须保留扣除已知格所用的论证');
reducedConflict.finish.conflict={kind:'bound',id:1};
assert.equal(Cost.fromTrace(ctx,reducedConflict).effort,2,'旧枚举的bound引用矛盾也必须回溯依赖');
console.log('PASS: 内容与必要假设去重、零费来源、完整分支并集、不同U路径、旧布局排除证据和17步费用');
