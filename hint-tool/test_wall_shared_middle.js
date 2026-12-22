'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const P = require('./prover');
const E = require('./engine');
const { WallChain } = require('./proof_core');

const N = 7, target = { cell: 28, value: 1 };
const evidence = [[22,13],[29,13],[38,1]].map(([cell,value])=>({kind:'clue',cell,value}));
const board = ['...a...','.f.....','...c...','.c.....','.c.....','F..1...','.......'].join('');
const shared = [21,23,28,30];
const make = (edits = [], clues = evidence, move = c=>c) => {
  const b = [...board], rotated = [];
  edits.forEach(([c,v])=>b[c]=v);
  b.forEach((v,c)=>rotated[move(c)]=v);
  return {N,wall:true,rows:rotated.join('').match(/.{7}/g),evidence:clues.map(e=>({...e,cell:move(e.cell)})),
    target:{...target,cell:move(target.cell)}};
};

// Enumerate independently from the proof verifier. It suffices to fix the
// selected clues, not the other printed numbers or the old flag.
function oracle(input) {
  const b = input.rows.join(''), around = cell => [[0,-1],[-1,-1],[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1]]
    .map(([dy,dx])=>(Math.floor(cell/N)+dy)*N+cell%N+dx);
  const rings = input.evidence.map(e=>around(e.cell));
  const free = [...new Set([...rings.flat(),input.target.cell])].filter(c=>b[c]==='.');
  const flags = [...b].flatMap((v,c)=>v==='F'?[c]:[]);
  const votes = Array.from({length:1+rings.length},()=>new Set()), sharedCounts = new Set();
  const code = (r,mines) => {
    const s = r.map(c=>mines.has(c)?'1':'0').join(''), cut = s.indexOf('0');
    return cut < 0 ? 8 : Number(((s.slice(cut)+s.slice(0,cut)).match(/1+/g)||[]).map(x=>x.length).sort().join(''));
  };
  for (let m=0;m<2**free.length;m++) {
    const mines = new Set([...flags,...free.filter((_,j)=>m&(1<<j))]);
    const good = rings.map((r,i)=>code(r,mines)===input.evidence[i].value);
    if (good[0] && good[1]) sharedCounts.add(shared.filter(c=>mines.has(c)).length);
    for (let j=-1;j<rings.length;j++) if (good.every((ok,i)=>ok||i===j)) votes[j+1].add(+mines.has(input.target.cell));
  }
  return {votes, minShared:Math.min(...sharedCounts)};
}
assert.deepEqual(oracle(make([[35,'.']])),{minShared:2,
  votes:[new Set([1]),new Set([0,1]),new Set([0,1]),new Set([0,1])]});

const bridge = fs.readFileSync(require.resolve('../better-hints/proof/pages.js'),'utf8');
const sidebar = {HintProver:P};
vm.runInNewContext(bridge,sidebar);
for (let sym=0;sym<8;sym++) {
  const move = c => {
    let y=Math.floor(c/N), x=c%N;
    if(sym&4)x=N-1-x;
    for(let j=0;j<(sym&3);j++) [y,x]=[x,N-1-y];
    return y*N+x;
  };
  const x=make(sym===0?[]:[[35,'.']],evidence,move);
  const result=P.proveHint(x,{alternatives:true});
  assert(result.ok,result.error);
  assert.equal(result.method,'相邻雷段');
  const q=result.proof;
  assert.deepEqual(P.proofComplexity(q),{steps:2,branches:0});
  assert(P.verifyProof(JSON.parse(JSON.stringify(q))).ok);
  const [middle,use]=q.root.steps[0].rule.ops;
  assert.equal(middle.kind,'shared-structure');
  assert.equal(q.stats.structureSatCalls,16);
  assert.deepEqual(middle.fact,{kind:'count',lo:2,hi:4,cells:shared.map(move).sort((a,b)=>a-b)});
  assert.deepEqual(use.clues,[move(29),move(38)]);
  assert.deepEqual(use.from,[0]);
  const plain=P.renderProofText(q);
  assert.match(plain,/用结论 1，.*至少占 1 格.*排除.*全环共 1 雷.*排除.*保留 .* 或 .*每个保留窗都经过/);
  assert.doesNotMatch(plain,/避开.*的 .*候选窗/);
  const st=P.parseRows(N,x.rows,true), checked=WallChain.inspect(q,st,q.root.steps[0].rule);
  const placement=checked.log[1].window;
  const keys=paths=>paths.map(w=>w.slice().sort((a,b)=>a-b).join(',')).sort();
  assert.deepEqual(keys(placement.kept),keys([[28,35,36],[21,28,35]].map(w=>w.map(move))));
  assert.deepEqual(placement.stages.map(s=>s.length),[1,sym===0?1:2]);
  assert.deepEqual(new Set(placement.mines),new Set((sym===0?[28]:[28,35]).map(move)));
  const pages=JSON.parse(sidebar.makeSidebarProof(JSON.stringify({...x,cell:x.target.cell}))).methods[0].pages;
  assert.equal(pages.length,3); // two deductions and final summary
  const marks = (i,mark) => pages[i].figure.cells.flatMap((t,j)=>t.marks.includes(mark)?[j]:[]);
  const text = i => pages[i].text.map(t=>t.text).join('');
  assert.match(text(0),/子结构.*至少有 2 颗雷[\s\S]*没有共同落点/);
  assert.match(text(1),/用结论 1，[\s\S]*至多有 1 雷[\s\S]*保留 .* 或 .*每个保留窗都经过/);
  assert.deepEqual(new Set(marks(0,'wr-shared')),new Set(shared.map(move)));
  assert.deepEqual(marks(0,'new'),[]);
  assert.deepEqual(new Set(marks(1,'wr-orange')),new Set([30,37].map(move)));
  assert.deepEqual(marks(1,'new'),[x.target.cell]);
  assert.deepEqual(new Set(marks(0,'use')),new Set([22,29].map(move)));
  assert.deepEqual(new Set(marks(1,'use')),new Set([29,38].map(move)));
  if (sym===0) {
    assert.deepEqual(P.proveHint(x).proof.root,q.root);
    for (const alter of [ops=>ops[0].fact.lo=3,ops=>ops[0].clues=[22],ops=>ops[1].from=[],ops=>ops[1].clues=[29]]) {
      const bad=structuredClone(q);alter(bad.root.steps[0].rule.ops);
      assert(!P.verifyProof(bad).ok);
    }
    const legacy=structuredClone(q), ops=legacy.root.steps[0].rule.ops;
    ops[0].kind='shared-middle';delete ops[1].kind;
    assert(P.verifyProof(legacy).ok);
    const solve=E.SatSolver.prototype.solveAssume;
    try {
      E.SatSolver.prototype.solveAssume=()=>{throw new Error('证书重放不应调用 SAT');};
      assert(P.verifyProof(q).ok);
    } finally { E.SatSolver.prototype.solveAssume=solve; }
  }
}
const withSharedFlag=P.proveHint(make([[35,'.'],[21,'F']]),{alternatives:true});
assert.equal(withSharedFlag.method,'相邻雷段');
assert.deepEqual(withSharedFlag.proof.root.steps[0].rule.ops[0].fact,{kind:'count',lo:1,hi:2,cells:[28,30]});
assert.match(P.renderProofText(withSharedFlag.proof),/加上共有区的旗/);
const noCap=P.proveHint(make([[35,'.'],[30,'?']],evidence.slice(0,2)),{alternatives:true});
assert.equal(noCap.method,'相邻雷段');
assert.match(P.renderProofText(noCap.proof),/每个保留窗都经过/);

const safe = {...make([[35,'.'],[21,'F']]),target:{cell:36,value:0}};
assert.deepEqual(oracle(safe).votes[0],new Set([0]));
const empty=P.proveHint(safe,{alternatives:true});
assert.equal(empty.method,'相邻雷段');
assert(P.verifyProof(empty.proof).ok);
assert.match(P.renderProofText(empty.proof),/保留 \(4,1\)–\(5,1\)–\(6,1\)。\(6,2\)在每个保留窗中都紧邻段端，必为空/);
const safePage=JSON.parse(sidebar.makeSidebarProof(JSON.stringify({...safe,cell:36}))).methods[0].pages[1];
assert(safePage.figure.cells[36].marks.includes('new') && safePage.figure.cells[36].marks.includes('safe'));

// Same screening primitive, another run length and two independent bounds.
const ring=[0,1,2,3,4,5,6,7], read=()=>-1, windows=WallChain.runWindows(ring,2,read,false);
const limits=[{cells:[7,0,1],lo:2,hi:2},{cells:[1],lo:0,hi:0}];
assert.deepEqual(WallChain.placeWindows(ring,windows,limits,read).kept,[[7,0]]);
assert.deepEqual(WallChain.placeWindows(ring,windows,limits,read).safe,[6,1]);
assert.deepEqual(WallChain.placeWindows(ring,windows,limits,read,true).safe,[1,2,3,4,5,6]);
assert.deepEqual(WallChain.placeWindows(ring,windows,[...limits,{cells:[0],lo:0,hi:0}],read).safe,[]);

// Two distinct positive clue families and a two-row overlap. Verify that the
// actual proof uses an upper bound, equivalence, and implication respectively.
const more = [
  [['.....','....F','b.hF.','..mF.','.....'],[[12,24],[10,12],[17,122]],6,0,
    {kind:'count',cells:[6,11],lo:0,hi:1},'相邻雷段',/长 4 段.*至多占 1 格/],
  [['?2...','...F.','..kd.','FF...','F..F.'],[[12,112],[13,14],[1,2]],9,1,
    {kind:'same',cells:[7,18]},'子结构接力',/同为雷或同为空[\s\S]*用结论 1/],
  [['.?.F.','?....','.1bF?','.....','..b..'],[[12,12],[22,12],[11,1]],17,0,
    {kind:'exclude',cells:[16,17],mask:2},'子结构接力',/有雷时.*也有雷[\s\S]*用结论 1/],
];
const offsets=[[1,1],[1,0],[1,-1],[0,-1],[-1,-1],[-1,0],[-1,1],[0,1]];
function independent(input,ids) {
  const {N,rows,evidence}=input, st=rows.join('');
  const slots=c=>offsets.map(([dy,dx])=>{
    const y=Math.floor(c/N)+dy,x=c%N+dx;
    return y<0||x<0||y>=N||x>=N?-1:y*N+x;
  });
  const rs=ids.map(slots), cells=rs[0].filter(c=>c>=0 && st[c]==='.' && rs[1].includes(c)).sort((a,b)=>a-b);
  const project = (r,m)=>cells.reduce((mask,c,i)=>mask|((m>>r.indexOf(c)&1)<<i),0);
  const domains=rs.map((r,j)=>{
    const possibilities=new Set(), value=evidence.find(c=>c.cell===ids[j]).value;
    for(let m=0;m<256;m++){
      const bits=r.map((c,i)=>m>>i&1);
      if(r.some((c,i)=>c>=0&&st[c]==='.'?false:bits[i]!==Number(st[c]==='F')))continue;
      const z=bits.indexOf(0), word=bits.slice(z+1).concat(bits.slice(0,z)).join('');
      const count=z<0?8:Number((word.match(/1+/g)||[]).map(w=>w.length).sort().join(''));
      if(count===value)possibilities.add(project(r,m));
    }
    return possibilities;
  });
  const joint=[...domains[0]].filter(m=>domains[1].has(m));
  return {cells,domains,joint};
}
function audit(input,ids) {
  const {N,rows,evidence}=input, st=P.parseRows(N,rows,true), ctx={N,wall:true,clues:evidence};
  const {cells,domains,joint}=independent(input,ids);
  let queries=0;
  const found=WallChain.discoverStructure(ctx,st,ids,()=>queries++);
  if(cells.length>=2)assert.equal(queries,2**cells.length);
  if(!joint.length)assert.deepEqual(found,[]);
  for(const f of found){
    const projection=m=>f.cells.reduce((p,c,i)=>p|((m>>cells.indexOf(c)&1)<<i),0);
    const allows=m=>{
      const p=projection(m), count=p.toString(2).replaceAll('0','').length;
      if(f.kind==='count')return f.lo<=count&&count<=f.hi;
      if(f.kind==='same')return p===0||p===3;
      return p!==f.mask;
    };
    assert(joint.length&&joint.every(allows));
    assert(domains.every(ds=>[...ds].some(m=>!allows(m))));
  }
  return found;
}
for (const [rows,clues,cell,value,expected,method,reading] of more) {
  const x={N:5,wall:true,rows,evidence:clues.map(([cell,value])=>({kind:'clue',cell,value})),target:{cell,value}};
  const result=P.proveHint(x,{alternatives:true});
  assert(result.ok,result.error);
  const proof=[result,...result.alternatives].find(o=>o.method===method).proof;
  const ops=proof.root.steps[0].rule.ops, ids=ops[0].clues, found=audit(x,ids);
  assert(found.some(f=>JSON.stringify(f)===JSON.stringify(expected)));
  assert.deepEqual(ops[0].fact,expected);
  assert.deepEqual(ops[1].from,[0]);
  assert.match(P.renderProofText(proof),reading);
  assert(P.verifyProof(proof).ok);
  const bad=structuredClone(proof);
  bad.root.steps[0].rule.ops[1].from=[];
  assert(!P.verifyProof(bad).ok);
}
const noModels={N:5,wall:true,rows:['.....','.....','..07.','.....','.....'],
  evidence:[{cell:12,value:0},{cell:13,value:7}]};
assert(independent(noModels,[12,13]).domains.every(ds=>ds.size));
assert.deepEqual(audit(noModels,[12,13]),[]);

let seed=710928, consistent=0, incompatible=0, facts=0;
const rand=n=>Math.floor((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32*n);
for(let j=0;j<160;j++){
  const ids=[12,[6,7,8,10,11,13,14,16,17,18][rand(10)]], b=Array.from({length:25},()=>{
    const x=rand(12);return x===0?'F':x<3?'?':'.';
  });
  const evidence=ids.map(cell=>({cell,value:E.WALL_VALUES[rand(E.WALL_VALUES.length)]}));
  for(const {cell,value} of evidence)b[cell]=E.clueCode(value,true);
  const x={N:5,wall:true,rows:b.join('').match(/.{5}/g),evidence};
  const truth=independent(x,ids), found=audit(x,ids);
  if(truth.joint.length)consistent++;else if(truth.domains.every(ds=>ds.size))incompatible++;
  facts+=found.length;
}
assert(consistent && incompatible && facts);
console.log('PASS: 局部 SAT 自动发现上下界、同值、蕴含；八向、160 组独立真值、证书重放与拒绝破坏引用。');
