'use strict';
const assert=require('node:assert/strict'), P=require('./prover');
const Core=require('./proof_core'), Cert=require('./proof_certificate');
const fs=require('node:fs'), vm=require('node:vm'), path=require('node:path');
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const rows=['?1.bF','?b.bF','..bj?','.....','.....'], clues=[{kind:'clue',cell:12,value:12},{kind:'clue',cell:13,value:111}];
// Build the old v1 certificate, independently of which alternative the
// current search prefers. It contains no presentation fields.
function oldUnit(N,rows,evidence,cell,value) {
  const proof={N,rows,wall:true,version:1,mode:'direct',clues:evidence,target:{cell,value},facts:[...Core.parseRows(N,rows,true)]};
  const step=unit(proof,proof.facts,evidence.map(c=>c.cell));
  proof.root={direct:true,assume:null,steps:[step]};
  assert.ok(P.verifyProof(proof).ok); return proof;
}
function unit(proof,st,cells) {
  const rule={type:'wall-unit',cells}, {layouts}=Core.inspectWall(proof,st,rule);
  return {kind:'derive',rule,conclusions:Core.wallConclusions(st,layouts)};
}
function pages(q) {
  const worker={HintProver:{renderProofHtml:P.renderProofHtml,proveHint:()=>({ok:true,proof:q,alternatives:[]})}};
  vm.runInNewContext(bridge,worker);
  return JSON.parse(worker.makeSidebarProof(JSON.stringify({cell:q.target.cell}))).methods[0].pages;
}
// Check the argument independently on the two rings, east first. In particular
// the user's suggested layout must survive clue ② alone, with both D,C empty.
const ring=id=>[1,6,5,4,-1,-6,-5,-4].map(d=>id+d);
function signature(sites,mines) {
  const bits=sites.map(c=>Number(mines.has(c))).join(''), k=bits.indexOf('0');
  if (k<0) return '8';
  return ((bits.slice(k)+bits.slice(0,k)).match(/1+/g)||[]).map(s=>s.length).sort().join('');
}
const possible=[7,11,16,17,18,19], matches=[0,0,0];
assert.equal(signature(ring(13),new Set([9,7,19])),'111');
for(let mask=0;mask<2**possible.length;mask++) {
  const mines=new Set([9,...possible.filter((_,i)=>mask>>i&1)]);
  const one=signature(ring(12),mines)==='12', two=signature(ring(13),mines)==='111';
  if(two) {
    assert.ok(!(mines.has(18)&&mines.has(17)));
    if(!mines.has(7)) assert.ok(mines.has(17)&&mines.has(19)); // old arrow
  }
  if(one&&!two&&mines.has(18)) matches[0]++;
  if(two&&!one&&mines.has(18)) matches[1]++;
  if(!one||!two) continue;
  matches[2]++;
  assert.equal([11,16,17].filter(c=>mines.has(c)).length,2);
  assert.equal([7,18].filter(c=>mines.has(c)).length,1);
  assert.equal([17,19].filter(c=>mines.has(c)).length,1);
  assert.ok(mines.has(16)&&mines.has(7)&&!mines.has(18));
}
assert.ok(matches.every(x=>x>0)); // deleting either clue permits a mine in C
for(let sym=0;sym<8;sym++) {
  const map=i=>{let r=Math.floor(i/5),c=i%5;if(sym&4)c=4-c;
    for(let j=0;j<(sym&3);j++) [r,c]=[c,4-r];return r*5+c;};
  const flat=[];[...rows.join('')].forEach((x,i)=>flat[map(i)]=x);
  for(const order of [clues,clues.slice().reverse()]) {
    const proof=oldUnit(5,flat.join('').match(/.{5}/g),order.map(x=>({...x,cell:map(x.cell)})),map(7),1);
    const s=P.renderProofText(proof);assert.match(s,/在它的环上相邻，不能同时有雷/);
    assert.match(s,/两侧都是空位/);assert.match(s,/中间格/);assert.match(s,/3 − 1 − 1 = 1/);
    assert.doesNotMatch(s,/→|分情况|至少成立一项|若|假设/);
    assert.deepEqual(P.proofComplexity(proof),{steps:8,branches:0});
    checkPlan(proof);
  }
}
console.log('PASS: 两环直接扣数、玩家摆法、逐条去证反例、八种方位与线索换序');

const flagged=[rows[0],rows[1],'FFbj?',rows[3],rows[4]], flags=new Set([9,10,11]);
for(let mask=0;mask<32;mask++) {
  const m=new Set([...flags,...[7,16,17,18,19].filter((_,i)=>mask>>i&1)]);
  const count=cs=>cs.filter(x=>m.has(x)).length;
  if(signature(ring(12),m)!=='12') continue; // small conclusions must follow from ① alone
  assert.equal(count([16,17]),1);assert.equal(count([7,18]),1);assert.ok(count([7,17])<=1);
  if(signature(ring(13),m)!=='111') continue;
  assert.deepEqual([7,16,17,18,19].map(c=>Number(m.has(c))),[1,1,0,0,1]);
}
const examples=[
  [flagged,clues,7,/结论 3：.*≤ 1.*两两不相邻/s],
  [['1.a..','..c..','.....','.....','.....'],[{kind:'clue',cell:2,value:11},{kind:'clue',cell:7,value:13}],12,/两侧分别只有 2 格和 2 格/],
  [['.....','.....','.ba..','a....','.a.a.'],[{kind:'clue',cell:11,value:12},{kind:'clue',cell:12,value:11}],5,/两侧分别只有 1 格和 1 格/],
];
for(const [board,ev,cell,reason] of examples) for(let t=0;t<8;t++) {
  const map=i=>{let r=i/5|0,c=i%5;if(t&4)c=4-c;for(let j=0;j<(t&3);j++)[r,c]=[c,4-r];return r*5+c;};
  const grid=[];[...board.join('')].forEach((v,k)=>grid[map(k)]=v);
  const proof=oldUnit(5,grid.join('').match(/.{5}/g),ev.map(e=>({...e,cell:map(e.cell)})),map(cell),1);
  assert.match(P.renderProofText(proof),reason); assert.match(P.renderProofHtml(proof),/pbadge c pinset/);
  checkPlan(proof);
}
function ringOf(n,id) {
  return [[-1,-1],[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1],[0,-1]].map(([dr,dc])=>{
    const i=(id/n|0)+dr,j=id%n+dc;return i<0||j<0||i>=n||j>=n?-1:i*n+j;
  });
}
function checkPlan(q) {
  const step=q.root.steps[0], plan=Cert.wallCardPlan(q,q.facts,step), ps=pages(q).slice(0,-1);
  const display=P.proofComplexity(q), html=P.renderProofHtml(q), debug=P.renderProofText(q);
  assert.equal(ps.length,plan.length);assert.equal(display.steps,ps.length);
  assert.equal((html.match(/class="pstep-title"/g)||[]).length,ps.length);
  const known=new Map(), labels=new Map(), sites=new Map(q.clues.map(c=>[c.cell,ringOf(q.N,c.cell)]));
  const unknown=[...new Set([...sites.values()].flat().filter(c=>q.facts[c]===-1))];
  assert(unknown.length<=16);
  const fixed=q.facts.flatMap((v,c)=>v===1?[c]:[]);
  function holds(f,mines) {
    const bits=f.cells.map(c=>Number(mines.has(c))), sum=bits.reduce((s,b)=>s+b,0);
    if(f.kind==='run')return bits.join('').includes('1'.repeat(f.length));
    if(f.kind==='same')return bits[0]===bits[1];
    if(f.kind==='exclude')return bits.reduce((s,b,i)=>s|(b<<i),0)!==f.mask;
    return sum>=f.lo && sum<=f.hi;
  }
  for(const [j,{fact,from,clues:used}] of plan.entries()) {
    assert(from.every(i=>i>=0&&i<j));
    // Do not silently use any other clue, previously colored square, or
    // unreferenced card when validating this individual claim.
    let witnesses=0;
    for(let m=0;m<2**unknown.length;m++){
      const mines=new Set([...fixed,...unknown.filter((_,i)=>m&(1<<i))]);
      if(!used.every(id=>signature(sites.get(id),mines)===String(q.clues.find(c=>c.cell===id).value)) ||
          !from.every(i=>holds(plan[i].fact,mines)))continue;
      assert(holds(fact,mines),'not implied by declared scope: '+JSON.stringify(plan[j]));witnesses++;
    }
    assert(witnesses);
    const page=ps[j], body=page.text.map(t=>t.text).join(''), cells=page.figure.cells;
    assert(body.startsWith('结论 '+(j+1)+'：'));assert(debug.includes((j+1)+'. 结论 '+(j+1)+'：'));
    assert.deepEqual([...body.split('\n').slice(1).join('\n').matchAll(/结论 (\d+)/g)].map(m=>+m[1]),from.map(k=>k+1));
    assert.deepEqual(cells.flatMap((c,i)=>c.marks.includes('use')?[i]:[]),used.slice().sort((a,b)=>a-b));
    const fresh=[];
    for(const c of fact.cells) if(fact.kind==='count'&&(fact.hi===0||fact.lo===fact.cells.length)&&
      q.facts[c]===-1&&!known.has(c)) {known.set(c,Number(fact.lo>0));fresh.push(c);}
    assert.deepEqual(cells.flatMap((t,c)=>t.marks.includes('new')?[c]:[]),fresh.sort((a,b)=>a-b));
    for(const [c,t] of cells.entries()){
      if(q.facts[c]===-1) assert.equal(t.text,known.has(c)?(known.get(c)?'雷':'空'):q.target.cell===c?'!':'');
      if(t.badge){if(labels.has(c))assert.equal(t.badge,labels.get(c));else labels.set(c,t.badge);}
    }
    for(const [letter] of body.matchAll(/[A-Z]\d*/g)) assert.equal(cells.filter(t=>t.badge===letter).length,1);
  }
  assert.deepEqual([...known].sort((a,b)=>a[0]-b[0]),step.conclusions.map(({cell,val})=>[cell,val]));
}
const shot=oldUnit(5,flagged,clues,7,1);
for(const [board,cs,t,v] of [
  [['.....','.....','1.2..','.....','.....'],[[10,1],[12,2]],11,0],
  ['F..F? ?aa?? ??.?? ????? ?????'.split(' '),[[6,11],[7,11]],12,1],
  [['a..','...','...'],[[0,11]],4,0],
]) checkPlan(oldUnit(board.length,board,cs.map(([cell,value])=>({kind:'clue',cell,value})),t,v));
const titles=pages(shot).slice(0,-1).map(p=>p.text.map(t=>t.text).join('').split('\n')[0].split('：')[1]);
assert.deepEqual(titles,['B+C = 1','A+D = 1','A+C ≤ 1','C+E = 1','D 必为空','A 必为雷','C 必为空','B 必为雷','E 必为雷']);
assert.deepEqual(Cert.wallCardPlan(shot,shot.facts,shot.root.steps[0]).map(c=>c.from),
  [[],[0],[],[1],[3],[1,4],[2,5],[0,6],[3,6]]);
for(const b of [rows,flagged])assert.equal(P.hasOneStepProof({N:5,rows:b,wall:true,evidence:clues,target:{cell:7,value:1}}),true);
const forged=structuredClone(shot);Object.assign(forged.root.steps[0].rule,{width:1,cards:[],displayPlan:[]});
assert(P.verifyProof(forged).ok);assert.deepEqual(P.proofComplexity(forged),P.proofComplexity(shot));
assert.equal(P.renderProofHtml(forged),P.renderProofHtml(shot));forged.root.steps[0].conclusions.pop();assert(!P.verifyProof(forged).ok);
console.log('PASS: 独立小结论的引用、单卡蕴含、数字/作用域、字母与着色、旧证书和伪造宽度');

// A prior real deduction turns cell 11 into a known mine, switching the
// plan from the eight-card version to the nine-card version *inside* a branch.
const staged={...shot,rows:[rows[0],'2b.bF','F.bj?',...rows.slice(3)],
  clues:[...clues,{kind:'clue',cell:5,value:2},{kind:'clue',cell:1,value:1}]};
staged.facts=[...Core.parseRows(5,staged.rows,true)];
const before=staged.facts.slice(), prefix=unit(staged,before,[5]);
assert.deepEqual(prefix.conclusions,[{cell:11,val:1}]); Cert.applyAssignments(before,prefix);
const pair=unit(staged,before,[12,13]);
assert.equal(Cert.cardCount(pair,staged,staged.facts),8);
assert.equal(Cert.cardCount(pair,staged,before),9); Cert.applyAssignments(before,pair);
const suffix=unit(staged,before,[1]); assert.deepEqual(suffix.conclusions,[{cell:2,val:0}]);
staged.root={direct:true,steps:[prefix,pair,suffix]}; assert(P.verifyProof(staged).ok);
const numbers=q=>pages(q).flatMap(p=>{
  const body=p.text.map(t=>t.text).join(''), h=body.match(/^结论 (\d+)：/);
  return h?[{n:+h[1],refs:[...body.matchAll(/结论 (\d+)（/g)].map(m=>+m[1]),page:p}]:[];
});
const ns=numbers(staged);
assert.deepEqual(ns.map(p=>p.n),Array.from({length:11},(_,i)=>i+1));
assert.deepEqual(ns[8].refs,[2,8]);assert.equal(P.proofComplexity(staged).steps,11);
assert.match(P.renderProofText(staged),/^11\. 结论 11：/m);
const nested=structuredClone(staged);
nested.root.steps=[{kind:'lemma',cell:2,val:0,subproof:{assume:{cell:2,val:1},steps:[prefix,pair],
  conflict:{type:'wall-conflict',cells:[1]}}},prefix,pair];
assert(P.verifyProof(nested).ok);
const nestedCards=numbers(nested);assert.deepEqual(nestedCards.map(p=>p.n),[...ns.slice(0,10),...ns.slice(0,10)].map(p=>p.n));
assert.deepEqual(P.proofComplexity(nested),{steps:21,branches:1}); // twenty conclusions + one actual conflict
assert.equal((P.renderProofText(nested).match(/10\. 结论 10：/g)||[]).length,2);
const across=new Map();
for (const {page} of nestedCards) for(const [id,c] of page.figure.cells.entries()) if(c.badge){
  if(across.has(id))assert.equal(across.get(id),c.badge);else across.set(id,c.badge);
}
console.log('PASS: 分支内已知格改变卡序、前后步骤偏移、嵌套引理引用不越界且字母一致');
// Optional integration: pass the real Swift ProofWorker next to its proof.js.
// Compare the production bridge, not a reimplementation of its page parser.
if(process.argv[2]) for(const [board,n] of [[rows,8],[flagged,9]]) {
  const input={N:5,rows:board,wall:true,evidence:clues,cell:7,target:{cell:7,value:1}};
  const result=P.proveHint(input,{alternatives:true});
  const straight=[result,...result.alternatives].find(m=>m.proof.root.steps[0].rule.type==='wall-unit');
  assert(straight);
  const raw=require('node:child_process').execFileSync(process.argv[2],[],{input:JSON.stringify(input),encoding:'utf8'});
  const answer=JSON.parse(raw);assert(!answer.error,answer.error);
  const actual=answer.methods.find(m=>m.name===straight.method).pages;
  assert.deepEqual(actual,pages(straight.proof));
  assert.equal(actual.length,n+1);assert.equal(P.proofComplexity(straight.proof).steps,n);
  console.log('PASS: Swift 侧栏 '+board[2]+'，'+n+' 张编号结论卡加一张结语');
}
