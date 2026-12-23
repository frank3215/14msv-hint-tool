'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const P=require('./prover'), E=require('./engine');
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const rows=['......','a.....','.ab..F','.a3FgF','.a.Fla','...F?F'];
const evidence=[[6,11],[13,11],[14,12],[19,11],[20,3]].map(([cell,value])=>({kind:'clue',cell,value}));
const targets=[{cell:12,value:1},{cell:18,value:0}];
const sameSet=(a,b)=>a.length===b.length && a.every(c=>b.includes(c));
for(const t of targets) for(let sym=0;sym<8;sym++){
  const map=c=>{let r=c/6|0,k=c%6;if(sym&4)k=5-k;for(let j=0;j<(sym&3);j++)[r,k]=[k,5-r];return r*6+k;};
  const flat=[];[...rows.join('')].forEach((v,i)=>{flat[map(i)]=v;});
  const x={N:6,wall:true,rows:flat.join('').match(/.{6}/g),evidence:evidence.map(e=>({...e,cell:map(e.cell)})),
    target:{cell:map(t.cell),value:t.value}};
  const got=P.proveHint(x,{alternatives:true});assert(got.ok,got.error);
  const q=got.proof;assert.equal(got.method,'雷段接力');assert.deepEqual(P.proofComplexity(q),{steps:3,branches:0});
  assert(P.verifyProof(JSON.parse(JSON.stringify(q))).ok);
  const ops=q.root.steps[0].rule.ops;
  assert(sameSet(ops[1].clues,[map(13),map(14)]));assert.deepEqual(ops[1].from,[0]);
  const box={HintProver:{renderProofHtml:P.renderProofHtml,proveHint:()=>({ok:true,proof:q,alternatives:[]})}};
  vm.runInNewContext(bridge,box);
  const pages=JSON.parse(box.makeSidebarProof(JSON.stringify({cell:x.target.cell}))).methods[0].pages;
  const mid=pages[1], text=mid.text.map(r=>r.text).join(''), tiles=mid.figure.cells;
  const label=c=>map(c)===x.target.cell?'绿框':(assert(tiles[map(c)].badge),tiles[map(c)].badge);
  for(const [a,b] of [[7,8],[12,18]]) assert(text.includes(label(a)+'–'+label(b)) || text.includes(label(b)+'–'+label(a)));
  assert.match(text,/每对都沿环相邻.*每对至多一雷.*共需 2 雷.*各占一雷/);
  assert.match(text,/用结论 1，.*两组不重叠.*合计至少 2 雷.*至多占 1 雷.*至少有 2 − 1 = 1 雷/);
  assert.doesNotMatch(text,/结合结论|种排法/);assert(!tiles.some(c=>c.marks.includes('new')));
  assert.match(P.renderProofText(q),/两对只好各占一雷.*两组不重叠.*2 − 1 = 1 雷/);
  for(const alter of [o=>o.from=[],o=>o.clues=[map(13)],o=>o.clues=[map(14)],o=>o.fact.hi=1]){
    const bad=structuredClone(q);alter(bad.root.steps[0].rule.ops[1]);assert(!P.verifyProof(bad).ok);
  }
}

// Independent eight-slot run-length oracle (no wallDomain or certificate replay).
const directions=[[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1],[0,-1],[-1,-1]];
const ring=(n,id)=>directions.map(([dr,dc])=>{
  const y=(id/n|0)+dr,x=id%n+dc;return y<0||y>=n||x<0||x>=n?-1:n*y+x;
});
function code(rr,mines){
  const s=rr.map(c=>Number(mines.has(c))).join(''), k=s.indexOf('0');
  return k<0?8:Number(((s.slice(k)+s.slice(0,k)).match(/1+/g)||[]).map(g=>g.length).sort().join(''));
}
const rings=evidence.map(e=>ring(6,e.cell)), board=rows.join('');
const free=[...new Set(rings.flat().filter(c=>board[c]==='.'))], flags=[...board].flatMap((v,c)=>v==='F'?[c]:[]);
const possible=Array.from({length:1+evidence.length},()=>targets.map(()=>new Set()));
for(let m=0;m<2**free.length;m++){
  const mines=new Set([...flags,...free.filter((_,i)=>m&(1<<i))]), ok=rings.map((r,j)=>code(r,mines)===evidence[j].value);
  for(let j=-1;j<evidence.length;j++)if(ok.every((v,k)=>v||k===j))
    targets.forEach(({cell},k)=>possible[j+1][k].add(Number(mines.has(cell))));
}
assert.deepEqual(possible[0],targets.map(t=>new Set([t.value])));
for(let j=0;j<evidence.length;j++)for(const [k,{cell}] of targets.entries()){
  assert.deepEqual(possible[j+1][k],new Set([0,1]));
  for(const value of [0,1])assert.match(P.proveHint({N:6,wall:true,rows,evidence:evidence.filter((_,i)=>i!==j),
    target:{cell,value}}).error,/存在反例/);
}

function isolated(value,open,group,expected,lo,hi){
  const rr=ring(5,6), cells=group.map(i=>rr[i]).sort((a,b)=>a-b);
  const domain=new Set();
  for(let m=0;m<2**open.length;m++){
    const mines=new Set(open.filter((_,i)=>m&(1<<i)).map(i=>rr[i]));
    if(code(rr,mines)===value)domain.add(cells.filter(c=>mines.has(c)).length);
  }
  assert.deepEqual([...domain].sort(),expected);
  const b=Array(25).fill('?');b[6]=E.clueCode(value,true);open.forEach(i=>{b[rr[i]]='.';});b[24]='0';b[23]='.';
  const rows=b.join('').match(/.{5}/g), ops=[{clues:[6],from:[],fact:{kind:'count',cells,lo,hi}},
    {clues:[24],from:[],fact:{kind:'count',cells:[23],lo:0,hi:0}}];
  const q={N:5,wall:true,version:1,mode:'direct',rows,facts:[...P.parseRows(5,rows,true)],clues:[{cell:6,value},{cell:24,value:0}],
    target:{cell:23,value:0},root:{direct:true,steps:[{kind:'derive',rule:{type:'wall-chain',ops},conclusions:[{cell:23,val:0}]}]}};
  const valid=expected.every(n=>n>=lo&&n<=hi);assert.equal(P.verifyProof(q).ok,valid);
  return valid?P.renderProofText(q).split('\n')[2]:null;
}
assert.match(isolated(11,[7,0,3,4],[7,0],[1],1,1),/两对只好各占一雷/);
assert.match(isolated(111,[0,1,2,3,4,5],[0,1],[1],1,1),/至多 2 雷.*3 − 2 = 1 雷/);
assert.equal(isolated(11,[0,1,3,5],[0,1],[0,1],1,1),null); // complement not adjacent
assert.equal(isolated(11,[0,2,4,5],[0,2],[1,2],1,1),null); // group not adjacent
assert.doesNotMatch(isolated(11,[0,1,3,5],[0,1],[0,1],0,1),/各占一雷|恰有 1/);
assert.equal(isolated(2,[7,0,3,4],[7,0],[0,2],1,1),null); // same total, one long run
console.log('PASS: 7330r7 两目标、配对容量和接力算式；单环跨首尾/非相邻、逐删线索和篡改中间卡的反例');
