'use strict';
const assert = require('node:assert/strict');
const P = require('./prover');
const rows = ['F.2.F31', '4...F..', 'F.3.4..', '.....4.', '.....3.', '.......', '.......'];
function fixture(turn, offset = 0, mirror = false) {
  const N = 7 + offset * 2, grid = Array.from({ length: N }, () => Array(N).fill('?'));
  const map = c => { let r = Math.floor(c / 7), k = c % 7; if (mirror) k = 6 - k; for (let i = 0; i < turn; i++) [r, k] = [k, 6 - r]; return (r + offset) * N + k + offset; };
  rows.forEach((row, r) => [...row].forEach((v, k) => { const c = map(r * 7 + k); grid[Math.floor(c / N)][c % N] = v; }));
  return { N, rows: grid.map(r => r.join('')), evidence: [{ kind: 'clue', cell: map(5), value: 3 }, { kind: 'clue', cell: map(26), value: 4 }, { kind: 'triple' }], target: { cell: map(32), value: 1 } };
}
for (const offset of [0, 1]) for (const mirror of [false, true]) for (let turn = 0; turn < 4; turn++) {
  const result = P.proveHint(fixture(turn, offset, mirror), { alternatives: true, preferences: { avoidRefutation: true, avoidCases: true } });
  assert(result.ok, result.error); const p = result.proof;
  assert.equal(p.mode, 'direct'); assert(P.verifyProof(p).ok); assert.deepEqual(P.proofComplexity(p), { steps: 4, branches: 0 });
  assert(P.renderProofHtml(p).includes('计入')); assert(P.renderProofText(p).includes('直接证明'));
  const c = result.alternatives.find(a => a.method === '格组全雷分类')?.proof;
  assert(c); assert(P.verifyProof(c).ok); assert.deepEqual(P.proofComplexity(c), { steps: 5, branches: 2 });
  const refutation = result.alternatives.find(a => a.method === '反证')?.proof;
  assert(refutation); assert(P.verifyProof(refutation).ok); assert(P.proofComplexity(refutation).steps <= 6); assert.equal(P.proofComplexity(refutation).branches, 0);
  assert(refutation.selection.unmet.includes('avoidRefutation'));
  assert(P.renderProofHtml(c).includes('未全为雷')); assert(P.renderProofText(c).includes('分类讨论'));
  const bad = structuredClone(p); bad.root.steps[0].bound.value = 0; assert(!P.verifyProof(bad).ok);
  const inverse = structuredClone(p), r = inverse.root.steps[0].rule.replacements[0]; [r.low, r.high] = [r.high, r.low]; assert(!P.verifyProof(inverse).ok);
  const forged = structuredClone(c); forged.root.steps.find(s => s.rule.type === 'group-switch').rule.routes[0].trace = []; assert(!P.verifyProof(forged).ok);
}
console.log('PASS: 16种旋转、镜像、平移；直接4步0分支、分类5步2分支；伪造与反向蕴含拒绝');
const screenshot = { N: 7, rows: ['......2', '.......', '...3...', '..F..5.', '..432FF', '?.F?2?4', '?.F21FF'],
  evidence: [{ kind: 'clue', cell: 6, value: 2 }, { kind: 'clue', cell: 26, value: 5 }, { kind: 'triple' }], target: { cell: 11, value: 0 } };
const result = P.proveHint(screenshot, { preferences: { forceRefutation: true } });
assert(result.ok, result.error); assert(P.verifyProof(result.proof).ok);
assert(!result.proof.root.steps.some(s => s.presentation?.hidden));
assert(!/除以 0|undefined/.test(P.renderProofText(result.proof)));
assert(!P.renderProofHtml(result.proof).includes('共 1 格，至多有 0'));
console.log('PASS: 截图盘面展开共有格上界的前置证明，不再冒充格数上界');
for (const offset of [0, 1]) for (const mirror of [false, true]) for (let turn = 0; turn < 4; turn++) {
  const N = 7 + 2 * offset, chars = Array(N * N).fill('?');
  const move = c => { let r = Math.floor(c/7), k=c%7; if (mirror) k=6-k; for(let i=0;i<turn;i++) [r,k]=[k,6-r]; return (r+offset)*N+k+offset; };
  [...screenshot.rows.join('')].forEach((ch,c)=>{ chars[move(c)] = ch; });
  const input = { N, rows:Array.from({length:N},(_,r)=>chars.slice(r*N,r*N+N).join('')), evidence:screenshot.evidence.map(e=>e.kind==='clue'?{...e,cell:move(e.cell)}:e),target:{cell:move(11),value:0} };
  const r=P.proveHint(input,{preferences:{avoidRefutation:true,avoidCases:true}}); assert(r.ok,r.error);
  assert.equal(r.proof.mode,'direct'); assert(P.verifyProof(r.proof).ok); assert.deepEqual(P.proofComplexity(r.proof),{steps:4,branches:0});
  assert(!r.proof.root.steps.some(s=>s.rule.type==='triple-local-relay'));
  const bad=structuredClone(r.proof); const replacement=bad.root.steps[0].rule.replacements[0];
  [replacement.comparison.lower,replacement.comparison.upper]=[replacement.comparison.upper,replacement.comparison.lower]; assert(!P.verifyProof(bad).ok);
  const fake=structuredClone(r.proof); fake.root.steps.find(s=>s.rule.type==='remainder').bound.value=0;assert(!P.verifyProof(fake).ok);
  assert(!P.renderProofText(r.proof).includes('假设'));
}
console.log('PASS: 区域换位六步正向证明，16种旋转镜像平移，无候选接力，伪造拒绝');
const C=require('./count_bounds'), Core=require('./proof_core');
const familyBase=['..3.....','........','..3.....','F.?.....','4...3...','F.5.....','...4....','.?......'];
let validVariants=0,pivotVariants=0;const pivotStructures=new Set(),signatures=new Set(), groupSizes=new Set(), budgets=new Set(), extraSizes=new Set();
for(const top of [3,4,5])for(const bottom of [3,4,5,6])for(const cell of [-1,25,33,41,34,35,43,49,50])for(const value of cell<0?['.']:['?','F']) {
  const chars=familyBase.join('').split('');chars[32]=String(top);chars[42]=String(bottom);if(cell>=0)chars[cell]=value;
  const rows=Array.from({length:8},(_,r)=>chars.slice(r*8,r*8+8).join(''));
  const ctx={N:8,clues:[{cell:32,value:top},{cell:42,value:bottom}],triple:true,adj:Core.buildAdj(8)};
  const plan=C.proveCountComparisonCover(ctx,Core.parseRows(8,rows),{cell:27,value:0});if(!plan)continue;
  const input={N:8,rows,evidence:[...ctx.clues.map(c=>({kind:'clue',...c})),{kind:'triple'}],target:{cell:27,value:0}};
  const r=P.proveHint(input,{preferences:{avoidRefutation:true,avoidCases:true}});if(!r.ok)continue;
  const certificate={...r.proof,mode:'direct',root:plan};assert(P.verifyProof(certificate).ok);assert(P.renderProofHtml(certificate));
  const pivot=C.provePivotCases(ctx,Core.parseRows(8,rows),input.target);
  if(pivot){const p={...r.proof,mode:'direct',root:pivot};assert(P.verifyProof(p).ok);assert.deepEqual(P.proofComplexity(p),{steps:4,branches:2});assert(P.renderProofHtml(p).includes('ppivot-case'));assert(P.renderProofText(p).includes('分类讨论'));
    if(top===4&&bottom===5&&cell===-1){const steps=pivot.steps[1].rule.cases[0].steps;
      assert.deepEqual(steps.map(s=>s.rule.type),['remainder','sum','remainder','remainder']);
      assert.deepEqual(steps.map(s=>s.bound.cells),[[35,43],[25,33,35,43],[25,33],[41]]);
      assert(!JSON.stringify(steps).includes('joint-cap'));}
    for(const mutate of [x=>x.root.steps[1].rule.cases.pop(),x=>x.root.steps[1].rule.cases[0].finish=[],x=>x.root.steps[0].bound.value=0]){const bad=structuredClone(p);mutate(bad);assert(!P.verifyProof(bad).ok);}
    pivotVariants++;pivotStructures.add(JSON.stringify(pivot.steps[1].rule.cases.map(c=>c.steps.map(s=>[s.bound.cells,s.bound.value]))));}
  const fake=structuredClone(certificate), comparison=fake.root.steps[1].rule.replacements[0].comparison;
  comparison.upper=[comparison.upper].flat().slice(1);assert(!P.verifyProof(fake).ok);
  validVariants++;signatures.add(JSON.stringify(plan.steps.map(s=>[s.bound.cells,s.bound.value,s.rule.replacements?.map(x=>[x.comparison.upper].flat().length)])));
  plan.steps.forEach(s=>{groupSizes.add(s.bound.cells.length);budgets.add(s.bound.value);for(const x of s.rule.replacements||[])for(const ref of [x.comparison.upper].flat())if(ref.kind==='capacity')extraSizes.add(ref.cells.length);});
}
assert.equal(validVariants,23);assert(signatures.size>=10);assert(groupSizes.has(1)&&groupSizes.has(2)&&groupSizes.has(3));assert(budgets.has(1)&&budgets.has(2));assert(extraSizes.has(1)&&extraSizes.has(2)&&extraSizes.has(3)&&extraSizes.has(4));
console.log(`PASS: ${validVariants}个改变线索、旗子/空格的实例，${signatures.size}种不同计数结构，格组大小1–3、补充区域1–4、逐项独立校验与伪造拒绝`);
assert(pivotVariants>=3);assert(pivotStructures.size>=2);console.log(`PASS: ${pivotVariants}个结构变化实例可用单格雷空分类，${pivotStructures.size}种局部计数结构，缺失分支/伪造结论拒绝`);
const sharedBase=['..3.....','........','..3..?..','F.?4....','4...3...','F.5.....','...4....','.?......'];
for(const [a,b,c,ch]of [[5,4,-1,'.'],[6,4,-1,'.'],[5,5,-1,'.'],[5,4,41,'F'],[5,4,49,'F'],[5,4,44,'?'],[5,4,58,'?'],[5,4,52,'?']]) {
  const chars=sharedBase.join('').split('');chars[42]=String(a);chars[51]=String(b);if(c>=0)chars[c]=ch;
  const rows=Array.from({length:8},(_,r)=>chars.slice(r*8,r*8+8).join('')),ctx={N:8,triple:true,clues:[{cell:42,value:a},{cell:51,value:b}],adj:Core.buildAdj(8)};
  const plan=C.proveSharedCapacity(ctx,Core.parseRows(8,rows),{cell:43,value:1});assert(plan);
  const result=P.proveHint({N:8,rows,evidence:[...ctx.clues.map(q=>({kind:'clue',...q})),{kind:'triple'}],target:{cell:43,value:1}});assert(result.ok,result.error);
  const proof={...result.proof,mode:'direct',root:plan};assert(P.verifyProof(proof).ok);assert.deepEqual(P.proofComplexity(proof),{steps:3,branches:0});assert(P.renderProofHtml(proof));
  const fake=structuredClone(proof);fake.root.steps[1].bound.value--;assert(!P.verifyProof(fake).ok);
}
for(const k of [2,3,4])for(const sharedSize of [1,2,3]) {
  const shared=Array.from({length:sharedSize},(_,i)=>i),prior=new Map();
  for(let i=0;i<k;i++)prior.set(i+1,{cells:[...shared,sharedSize+i],side:'min',value:1});
  prior.set(k+1,{cells:Array.from({length:k},(_,i)=>sharedSize+i),side:'max',value:k-1});
  const step={kind:'bound',id:k+2,bound:{cells:shared,side:'min',value:1},rule:{type:'intersection',via:'exclusive',from:Array.from({length:k+1},(_,i)=>({kind:'bound',id:i+1}))}};
  assert(C.verify(step,{triple:true},Array(k+sharedSize).fill(-1),prior));
  for(let mask=0;mask<1<<(k+sharedSize);mask++) {
    const sum=cells=>cells.reduce((n,c)=>n+(mask>>c&1),0);if([...prior.values()].every(p=>p.side==='min'?sum(p.cells)>=p.value:sum(p.cells)<=p.value))assert(sum(shared)>=1);
  }
  const bad=structuredClone(step);bad.bound.value=2;assert(!C.verify(bad,{triple:true},Array(k+sharedSize).fill(-1),prior));
}
console.log('PASS: 共有区域补雷，8个不同雷数/旗子/空格实例；2–4个区域、共有区1–3格的穷举验证与伪造拒绝');
const Properties=require('./property_search'),E=require('./engine');
const tiny={N:3,rows:['1..','...','...'],evidence:[{kind:'clue',cell:0,value:1},{kind:'triple'}],target:{cell:1,value:1}};
const found=Properties.search(tiny);assert(found.ok);assert(!found.scope.limited);assert.equal(found.properties.length,1);
const legal=[];for(let mask=0;mask<256;mask++){const board=Array(9).fill(false);for(let c=1;c<9;c++)board[c]=Boolean(mask>>c-1&1);if(tiny.evidence.every(e=>E.checkConstraint(e,board,3)))legal.push(board);}
for(const p of found.properties){assert(Properties.verify(tiny,p).ok);assert(legal.every(board=>p.cells.reduce((n,c)=>n+Number(board[c]),0)===p.value));assert(!Properties.verify(tiny,{...p,value:p.value+1}).ok);}
assert.deepEqual(Properties.query(tiny,[1]).min,0);assert.equal(Properties.query(tiny,[1]).max,1);
assert(!Properties.query(tiny,[1,1]).ok);assert(!Properties.query(tiny,[0]).ok);
assert(!Properties.search({N:3,rows:['1FF','FFF','FFF'],evidence:tiny.evidence}).ok);
assert(Properties.search(tiny,{maxCandidates:1}).scope.limited);
const sample={N:6,rows:['2F....','..F...','.4.3..','.2?F..','223...','.F2...'],evidence:[{kind:'clue',cell:13,value:4},{kind:'triple'}]};
const exact=Properties.search(sample);assert(exact.ok);assert(exact.properties.some(p=>p.cells.join(',')==='7,14'&&p.value===1));assert(exact.properties.some(p=>p.cells.join(',')==='6,12,18'&&p.value===2));
assert.deepEqual(Properties.query(sample,[7,14]).value,1);assert(exact.properties.every(p=>Properties.verify(sample,p).ok));
assert.equal(Properties.query({N:3,rows:['...','...','...'],evidence:[{kind:'total',value:1}]},[0,1,2,3,4,5,6,7,8]).value,1);
console.log('PASS: 性质搜索与全模型穷举一致、忽略目标假设、精确与区间查询、伪造/重复格/不一致拒绝、总雷数规则');
