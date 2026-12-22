'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const P=require('./prover'), Cert=require('./proof_certificate'), {saturatedShapeWitness}=require('./wall_card_plan');
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const rows=['......','...b..','...bFF','...jk?','.jkF5F','?F?FFF'];
for (let sym=0;sym<8;sym++) {
  const map=c=>{let r=c/6|0,k=c%6;if(sym&4)k=5-k;for(let j=0;j<(sym&3);j++)[r,k]=[k,5-r];return 6*r+k;};
  const board=[]; [...rows.join('')].forEach((v,c)=>{board[map(c)]=v;});
  const x={N:6,rows:board.join('').match(/.{6}/g),wall:true,target:{cell:map(4),value:0},
    evidence:[9,15].map(c=>({kind:'clue',cell:map(c),value:12}))};
  const res=P.proveHint(x,{alternatives:true});
  const q=[res,...res.alternatives].find(m=>m.method==='雷段排布').proof;
  assert(P.verifyProof(q).ok);assert.deepEqual(P.proofComplexity(q),{steps:4,branches:0});
  const plan=Cert.wallCardPlan(q,q.facts,q.root.steps[0]);
  const index=id=>plan.findIndex(p=>p.fact.cells.length===2 && [map(4),map(id)].every(c=>p.fact.cells.includes(c)));
  const j=index(14);if(!sym)assert.equal(j,1);
  assert.deepEqual(plan[j].clues,[map(9)]);assert.deepEqual(plan[j].from,[]);
  assert.deepEqual(plan[j].reason.saturation.known,[map(16)]);
  const worker={HintProver:{renderProofHtml:P.renderProofHtml,proveHint:()=>({ok:true,proof:q,alternatives:[]})}};
  vm.runInNewContext(bridge,worker);
  const pages=JSON.parse(worker.makeSidebarProof(JSON.stringify({cell:x.target.cell}))).methods[0].pages;
  const body=p=>p.text.map(t=>t.text).join(''), text=body(pages[j]), tiles=pages[j].figure.cells;
  for(const c of [4,14,16])assert(tiles[map(c)].badge && text.includes(tiles[map(c)].badge));
  assert(text.includes('加上已知雷'+tiles[map(16)].badge));assert.match(text,/3 颗雷就已用满，其余环位必空.*沿环两两不相邻.*长 2 雷段/);
  assert.deepEqual(tiles.flatMap((t,i)=>t.marks.includes('use')?[i]:[]),[map(9)]);
  assert(!tiles.some(t=>t.marks.includes('new')));
  const shorter=body(pages[index(10)]);assert.match(shorter,/连成 3 雷/);assert.doesNotMatch(shorter,/用满/);
  assert.match(P.renderProofText(q),/其余环位必空.*两两不相邻/);
}

// Independent oracle: rotate a binary string to an empty slot and read its runs.
const ring=[2,3,4,10,16,15,14,8];
function signature(mines) {
  const bits=ring.map(c=>Number(mines.includes(c))).join(''), i=bits.indexOf('0');
  return i<0?8:Number(((bits.slice(i)+bits.slice(0,i)).match(/1+/g)||[]).map(g=>g.length).sort().join(''));
}
const cap=cells=>({kind:'count',cells,lo:0,hi:cells.length-1});
function witness(value,known,f) {
  const st=Array(36).fill(-1); for(const c of known) st[c]=1;
  return saturatedShapeWitness(st,{clue:{cell:9,value},ring},f);
}
// Moving the flag to 10 makes the two proposed mines compatible with 1+2.
assert.equal(signature([4,14,10]),12);assert.equal(witness(12,[10],cap([4,14])),null);
// Removing the flag leaves room for 10. Increasing the quota leaves room for 3.
assert.equal(witness(12,[],cap([4,14])),null);
assert.equal(signature([4,14,16,3]),112);assert.equal(witness(112,[16],cap([4,14])),null);
// Ruling out both mines doesn't prove an exact count or rule out either single.
assert.equal(signature([3,4,16]),12);
for (const [lo,hi] of [[0,0],[1,1]]) assert.equal(witness(12,[16],{...cap([4,14]),lo,hi}),null);
// A length-two run crossing the last/first slot plus two singles is not 2+2,
// despite satisfying both the total and the maximum-run length.
const wrap=witness(22,[8,4],cap([2,16]));
assert(wrap.runs.some(g=>g.join(',')==='8,2'));assert.equal(signature([8,4,2,16]),112);
const masks=Array.from({length:256},(_,m)=>ring.filter((_,k)=>(m>>k)&1));
const shapes=[...new Set(masks.map(signature))];
for (const mines of masks.slice(1)) for (const value of shapes) {
  const known=mines.filter((_,i)=>i%2===1), f=cap(mines.filter((_,i)=>i%2===0));
  const w=witness(value,known,f), total=[...String(value)].reduce((s,v)=>s+Number(v),0);
  assert.equal(Boolean(w),total===mines.length && value!==signature(mines));
  if (w) assert.equal(signature(w.runs.flat()),signature(mines));
}
console.log('PASS: 饱和雷数下的环形段长反证、八向截图卡与徽标、保留三连短证及非饱和/同形/更强结论反例');
