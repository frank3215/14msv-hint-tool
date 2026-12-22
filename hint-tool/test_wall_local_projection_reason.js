'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const P=require('./prover'), C=require('./proof_certificate'), E=require('./engine');
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const original=['........','....a?c.','.....1..','1???bcba','1?FjFFF3','1FkFiFFF','?bmFFlFF','?FFbbFcF'];
for (let sym=0;sym<8;sym++) for (const swapped of [false,true]) {
  const map=c=>{let r=c>>3,k=c%8;if(sym&4)k=7-k;for(let j=0;j<(sym&3);j++)[r,k]=[k,7-r];return 8*r+k;};
  const board=[]; [...original.join('')].forEach((ch,i)=>{board[map(i)]=ch;});
  const evidence=[[14,13],[30,12]].map(([c,value])=>({kind:'clue',cell:map(c),value}));
  const input={N:8,rows:board.join('').match(/.{8}/g),wall:true,target:{cell:map(7),value:1},evidence:swapped?evidence.reverse():evidence};
  const got=P.proveHint(input,{alternatives:true});assert(got.ok,got.error);
  assert.equal(got.method,'共有区计数');assert.equal(P.proofComplexity(got.proof).steps,2);
  const q=got.alternatives.find(a=>a.method==='雷段排布').proof;
  assert(P.verifyProof(JSON.parse(JSON.stringify(q))).ok);assert.deepEqual(P.proofComplexity(q),{steps:3,branches:0});
  const cards=C.wallCardPlan(q,q.facts,q.root.steps[0]);
  assert.deepEqual(cards[0].clues,[map(14)]);assert.deepEqual(cards[0].from,[]);
  assert.deepEqual(cards[0].fact,{kind:'count',cells:[7,22,23].map(map).sort((a,b)=>a-b),lo:2,hi:2});
  assert.deepEqual(cards[2].from,[0,1]);
  const worker={HintProver:{renderProofHtml:P.renderProofHtml,proveHint:()=>({ok:true,proof:q,alternatives:[]})}};
  vm.runInNewContext(bridge,worker);
  const ps=JSON.parse(worker.makeSidebarProof(JSON.stringify({cell:map(7)}))).methods[0].pages;
  const first=ps[0], text=first.text.map(t=>t.text).join(''), cells=first.figure.cells;
  assert.equal(ps.length,4);assert(!cells.some(c=>c.marks.includes('new')));
  assert.deepEqual(cells.flatMap((c,k)=>c.marks.includes('use')?[k]:[]),[map(14)]);
  const label=c=>{const l=cells[map(c)].badge;assert(l);return l;};
  const arc=[5,6,7,15,23,22].map(label);
  assert(text.includes(arc.join('–')) || text.includes(arc.slice().reverse().join('–')));
  for (const g of [[22,23,7],[5,6,15]]) assert(text.includes('〔'+g.map(label).join('、')+'〕'));
  assert.match(text,/前 2 格同雷.*长 3 段.*第 4 格必空.*每组至多 2 雷.*4 雷.*2 \+ 2/);
  assert.doesNotMatch(text,/种放法|种排法|情况[①-⑳]/);
  assert.match(P.renderProofText(q),/从两端各取前 2 格和第 4 格/);
}

// Independent truth table: read cyclic runs starting at an empty slot,
// without using wallDomain or the projection under test.
const ring=[0,1,2,7,12,11,10,5];
function counts(value,length,sites,flags) {
  const seen=new Set();
  for (let m=0;m<2**length;m++) {
    if (!flags.every(i=>(m>>i)&1)) continue;
    const s=m.toString(2).padStart(8,'0'), k=s.indexOf('0');
    const code=k===-1 ? 8 : Number(((s.slice(k)+s.slice(0,k)).match(/1+/g)||[]).map(g=>g.length).sort().join(''));
    if (code===value) seen.add(sites.reduce((v,i)=>v+((m>>i)&1),0));
  }
  return [...seen].sort((a,b)=>a-b);
}
function localCard(value,length,sites,flags,lo,hi,domain) {
  assert.deepEqual(counts(value,length,sites,flags),domain);
  const b=Array(25).fill('?');b[6]=E.clueCode(value,true);
  ring.slice(0,length).forEach(c=>{b[c]='.';});flags.forEach(i=>{b[ring[i]]='F';});
  // Finish with an independent zero clue: the first card can use only its own ring.
  b[24]='0';b[23]='.';const rows=b.join('').match(/.{5}/g);
  const c=(cells,lo,hi)=>({kind:'count',cells,lo,hi});
  const ops=[{clues:[6],from:[],fact:c(sites.map(i=>ring[i]).sort((a,b)=>a-b),lo,hi)},
    {clues:[24],from:[],fact:c([23],0,0)}];
  const q={version:1,mode:'direct',N:5,rows,wall:true,facts:[...P.parseRows(5,rows,true)],clues:[{cell:6,value},{cell:24,value:0}],
    target:{cell:23,value:0},root:{direct:true,steps:[{kind:'derive',rule:{type:'wall-chain',ops},conclusions:[{cell:23,val:0}]}]}};
  const valid=domain.every(n=>n>=lo && n<=hi);assert.equal(P.verifyProof(q).ok,valid);
  return valid ? P.renderProofText(q).split('\n')[2] : null;
}
const s=[2,4,5];
assert.match(localCard(13,6,s,[],2,2,[2]),/两组上限 2 \+ 2/);
assert.match(localCard(14,7,[0,1,4],[],2,2,[2]),/长 4 段.*第 5 格必空/);
assert.match(localCard(13,6,[4,5],[2],1,1,[1]),/两组还需 3 雷.*1 \+ 2/);
const upper=localCard(13,7,[0,1,3],[],0,2,[0,1,2]);
assert.match(upper,/至多有 2 雷/);assert.doesNotMatch(upper,/恰有|取满/);
const lower=localCard(13,7,[2,4,5,6],[],2,4,[2,3,4]);
assert.match(lower,/至少有 4 − 2 = 2 雷/);assert.doesNotMatch(lower,/恰有|取满/);
assert.equal(localCard(13,7,s,[],2,2,[1,2,3]),null);
assert.equal(localCard(13,8,s,[],2,2,[0,1,2,3]),null);
assert.equal(localCard(22,6,s,[],2,2,[1,2,3]),null);
console.log('PASS: 7714r23 备选首卡两端几何上界、3 卡验签与图号；八向/换序、不同段长、扣旗、单侧界及放宽后的反例');
