'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), vm=require('node:vm'), path=require('node:path');
const C=require('./proof_core'), P=require('./prover');
const bridge=fs.readFileSync(path.join(__dirname,'../better-hints/proof/pages.js'),'utf8');
const vals=[0,1,2,3,4,5,6,7,8,11,12,13,14,15,22,23,24,33,111,112,113,122,1111], codes='012345678abcdefghijklmn';
const offsets=[[-1,0],[-1,-1],[0,-1],[1,-1],[1,0],[1,1],[0,1],[-1,1]];
const ring=(n,c)=>offsets.map(([dy,dx])=>{
  const r=(c/n|0)+dy,k=c%n+dx;return r>=0&&r<n&&k>=0&&k<n?r*n+k:-1;
});
// North first, counterclockwise. Generate from binary words, not engine masks,
// and join by physical cell, never by the number of shared mines.
const words=Array.from({length:256},(_,i)=>{
  const bits=i.toString(2).padStart(8,'0'),j=bits.indexOf('0');
  const runs=j<0?[8]:((bits.slice(j)+bits.slice(0,j)).match(/1+/g)||[]).map(s=>s.length).sort();
  return {bits,value:Number(runs.join(''))};
});
const allowed=(r,board)=>words.filter(({bits})=>r.every((c,k)=>board[c]==='.'||(bits[k]==='1')===(board[c]==='F')));
function setup(rows,ids) {
  const N=rows.length, board=rows.join(''), facts=[...board].map(c=>c==='.'?-1:c==='F'?1:0);
  const clues=ids.map(cell=>({cell,value:vals[codes.indexOf(board[cell])]}));
  const domains=clues.map(({cell,value})=>{
    const r=ring(N,cell);
    return {cell,r,mines:allowed(r,board).filter(w=>w.value===value).map(({bits})=>new Set(r.filter((_,j)=>bits[j]==='1')))};
  });
  const shared=domains[0].r.filter(c=>facts[c]===-1&&domains[1].r.includes(c)).sort((a,b)=>a-b);
  const key=m=>shared.map(c=>Number(m.has(c))).join(''), a=new Set(domains[0].mines.map(key));
  return {N,rows,wall:true,clues,facts,domains,shared,joint:domains[1].mines.filter(m=>a.has(key(m)))};
}
const count=(m,cs)=>cs.filter(c=>m.has(c)).length;
function reason(b,layouts,shared,ring) {
  assert(layouts.length);
  for(const m of layouts){
    const fits=(x,v)=>b.lower?x>=v:x<=v;
    assert(fits(count(m,shared),b.bound));
    if(b.kind==='period') for(const [c,d] of b.pairs) assert.equal(m.has(c),m.has(d));
    if(b.kind==='stretches') for(const block of b.blocks) assert(block.some(c=>m.has(c)===b.lower));
    if(b.kind==='packed') for(const p of b.parts){
      const runs=p.arc.map(c=>m.has(c)?'1':'0').join('').matchAll(/1+/g);
      const spans=[...runs].map(s=>p.arc.slice(s.index,s.index+s[0].length));
      assert.equal(spans.length,p.k);spans.forEach((s,j)=>assert(s.length===b.n && fits(s.filter(c=>shared.includes(c)).length,p.hits[j])));
    }
    if(b.kind==='spans'||b.kind==='spill'){
      const j=ring.findIndex(c=>!m.has(c)), rr=j<0?ring:ring.slice(j).concat(ring.slice(0,j));
      const runs=[...rr.map(c=>m.has(c)?'1':'0').join('').matchAll(/1+/g)].map(s=>rr.slice(s.index,s.index+s[0].length));
      for(const p of b.pieces||b.spills){
        const hits=runs.filter(s=>s.length===p.n).map(s=>s.filter(c=>shared.includes(c)).length);
        assert.equal(hits.length,p.copies);
        if(b.kind==='spans')assert(hits.every(n=>fits(n,p.each)));
        else assert(hits.filter(n=>b.lower?n===0:n===p.n).length<=p.fit);
      }
    }
    if(b.kind==='apart') assert(b.apart.length-count(m,b.apart)>=b.empty);
    if(b.kind==='capacity') assert(count(m,b.arcs.flat())<=b.cap);
  }
}
function check(q,target,step) {
  const [a,b]=step.rule.ops, src=q.domains.find(l=>l.cell===a.clues[0]), dst=q.domains.find(l=>l.cell===b.clues[0]);
  assert.notEqual(src,dst);assert.deepEqual(a.from,[]);assert.deepEqual(a.fact.cells,q.shared);
  assert.deepEqual(a.clues,[src.cell]);assert.deepEqual(b,{clues:[dst.cell],from:[0],fact:{kind:'count',cells:[target.cell],lo:target.value,hi:target.value}});
  assert.deepEqual(step.conclusions,[{cell:target.cell,val:target.value}]);
  const w=C.inspectWallRunQuota(q,q.facts,step.rule);assert(w);
  const ok=m=>count(m,q.shared)>=a.fact.lo && count(m,q.shared)<=a.fact.hi, right=m=>Number(m.has(target.cell))===target.value;
  const wrong=dst.mines.filter(m=>!right(m));assert(wrong.length);
  assert(src.mines.length && src.mines.every(ok));assert(!src.r.includes(target.cell)||src.mines.some(m=>!right(m)));
  assert(dst.mines.some(ok) && dst.mines.filter(ok).every(right));
  reason(w.source,src.mines,q.shared,src.r);
  if(w.focus)reason(w.focus,wrong,q.shared,dst.r);
  else {
    const key=a=>[...a].sort((x,y)=>x-y).join(',');
    assert.deepEqual(new Set(w.windows.map(key)),new Set(wrong.map(key)));
    const hits=wrong.map(m=>count(m,q.shared));assert.equal(w.limit,w.below?Math.max(...hits):Math.min(...hits));
  }
  return w;
}
const repeated=['......','..Ff?.','......','..4F..','......','......'];
const periodic=['........','.......3','....F...','.....i..','....F...','........','........','........'];
const fixtures=[
  [['.3.b.','.F...','.....','.....','.....'],[3,1],0,0,'capacity'],
  [repeated,[9,20],25,0,'spill'],[repeated,[9,20],13,0,'stretches'],
  [periodic,[29,15],7,0,'period'],[['a..','...','.?1'],[0,8],5,1,'packed'],
  [['F..','4..','..2'],[3,8],5,0,'spans'],[['1..','2..','...'],[0,3],1,0,'fixed'],
  [['.F.','.d.','..a'],[8,4],3,0,'capacity','spans'],
  [['....','....','.b..','..j.'],[14,9],5,0,'capacity','apart'],
  [['...a.','..Ff.','.....','.....','.....'],[3,8],14,1,'fixed','capacity'],
  [['..?F..','..ka..','.?F...','......','......','......'],[9,8],1,1,'fixed','capacity'],
];
const input=(q,target,cs=q.clues)=>({N:q.N,rows:q.rows,wall:true,target,evidence:cs.map(c=>({...c,kind:'clue'}))});
for(const [rows,ids,cell,value,source,focus] of fixtures){
  const q=setup(rows,ids),t={cell,value}, r=P.proveHint(input(q,t),{alternatives:true});
  assert.equal(r.method,'共有区计数');assert.deepEqual(P.proofComplexity(r.proof),{steps:2,branches:0});
  // The older focused certificate must remain valid even when the transfer
  // can now publish MORE than one outside cell by the same subtraction.
  const chosen=r.proof.root.steps[0], step=C.wallRunQuotaStep(q,q.facts,t);
  if (chosen.rule.type==='wall-overlap-fill') {
    assert.ok(chosen.conclusions.length>1 && chosen.conclusions.some(g=>g.cell===cell&&g.val===value));
    assert.ok(P.verifyProof(r.proof).ok);
  } else assert.deepEqual(chosen,step);
  const legacy={...r.proof,root:{...r.proof.root,steps:[step]}};
  const w=check(q,t,step);assert.equal(w.source.kind,source);assert.equal(w.focus?.kind,focus);
  assert.ok(P.verifyProof(legacy).ok);
  assert(P.verifyProof(JSON.parse(JSON.stringify(r.proof))).ok);
  const worker={HintProver:{...P,proveHint:()=>({...r,proof:legacy})}};vm.runInNewContext(bridge,worker);
  const pages=JSON.parse(worker.makeSidebarProof(JSON.stringify({cell}))).methods[0].pages;
  assert.equal(pages.length,3);
  if(process.argv[2]){
    const raw=require('node:child_process').execFileSync(process.argv[2],[],{input:JSON.stringify({...input(q,t),cell}),encoding:'utf8'});
    const actual=JSON.parse(raw);assert(!actual.error,actual.error);
    const real={HintProver:P};vm.runInNewContext(bridge,real);
    const published=JSON.parse(real.makeSidebarProof(JSON.stringify({...input(q,t),cell}))).methods[0];
    assert.equal(actual.methods[0].name,r.method);assert.deepEqual(actual.methods[0].pages,published.pages);
  }
  for(const [i,id] of ids.entries()){
    const body=pages[i].text.map(x=>x.text).join(''),tiles=pages[i].figure.cells;
    assert(body.startsWith('结论 '+(i+1)+'：'));assert(body.includes(i?'线索②':'线索①'));
    assert.equal(tiles[id].clue,i?'②':'①');assert.deepEqual(tiles.flatMap((x,j)=>x.marks.includes('use')?[j]:[]),[id]);
    assert.equal(body.includes('结论 1 要求'),!!i);assert.doesNotMatch(body,/种排法|分情况|undefined|NaN/);
  }
  for(const cs of [[],[q.clues[0]],[q.clues[1]]])for(const value of [0,1])
    assert.match(P.proveHint(input(q,{cell,value},cs)).error,/存在反例/);
  for(const edit of [s=>s.rule.ops[1].from=[],s=>s.rule.ops[0].clues=[],s=>s.conclusions.push({cell:ids[0],val:0})]){
    const bad=structuredClone(legacy);edit(bad.root.steps[0]);assert(!P.verifyProof(bad).ok);
  }
}

// Same count with different ownership, a genuine two-sided exclusion, a
// true one-sided threshold without a short witness, and inconsistent rings.
for(const [rows,ids,cell,value,expected] of [
  [['..a','a..','...'],[2,3],0,0,'overlap'],
  [['.....','..F?.','.6.mF','.....','.....'],[13,11],16,0,'both-sides'],
  [['.F.','.d.','..a'],[8,4],6,0,'no-witness'],
  [['a.2','...','...'],[0,2],5,1,'conflict'],
  [[...periodic.slice(0,3),'.....h..',...periodic.slice(4)],[29,15],7,0,'ambiguous'],
]){
  const q=setup(rows,ids),t={cell,value},joint=new Set(q.joint.map(m=>Number(m.has(cell))));
  assert.deepEqual(joint,new Set(expected==='conflict'?[]:expected==='ambiguous'?[0,1]:[value]));
  assert.equal(C.wallRunQuotaStep(q,q.facts,t),null);
  const r=P.proveHint(input(q,t),{alternatives:true});
  if(expected==='conflict'||expected==='ambiguous')assert.match(r.error,/矛盾|存在反例/);
  else {
    assert(r.ok && r.method!=='共有区计数' && P.verifyProof(r.proof).ok);
    const a=q.domains[0].mines.map(m=>count(m,q.shared)), b=q.domains[1].mines.filter(m=>Number(m.has(cell))!==value).map(m=>count(m,q.shared));
    if(expected==='overlap')assert(b.some(n=>a.includes(n)));
    if(expected==='both-sides')assert(Math.min(...b)<Math.min(...a) && Math.max(...b)>Math.max(...a));
    if(expected==='no-witness')assert(Math.max(...b)<Math.min(...a));
  }
}
// Two shorter repeated runs have spare gap space: no period-four inference.
const slack=setup([...periodic.slice(0,3),'.....f..',...periodic.slice(4)],[29,15]);
assert(slack.joint.length && slack.joint.every(m=>m.has(7)));
assert.equal(C.wallRunQuotaStep(slack,slack.facts,{cell:7,value:0}),null);

// Deterministic development sample: draw the two displayed clues from
// independent feasible local domains; incompatible pairs are NOT filtered out.
let seed=12345678,checked=0,oneSided=0,covered=0,contradictions=0;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);};
for(let trial=0;trial<2500;trial++){
  const n=3+rand(6),u=rand(n*n),v=rand(n*n);
  if(u===v||Math.abs((u/n|0)-(v/n|0))>2||Math.abs(u%n-v%n)>2)continue;
  const board=Array(n*n).fill('.'),a=ring(n,u),b=ring(n,v);board[u]=board[v]='?';
  for(const c of new Set([...a,...b].filter(c=>board[c]==='.'))){const j=rand(12);if(j<4)board[c]=j<2?'F':'?';}
  if(!a.some(c=>board[c]==='.'&&b.includes(c)))continue;
  const pick=r=>{const vs=[...new Set(allowed(r,board).map(w=>w.value))].filter(v=>v>0);return vs[rand(vs.length)];};
  const s=pick(a),d=pick(b);if(!s||!d)continue;
  board[u]=codes[vals.indexOf(s)];board[v]=codes[vals.indexOf(d)];
  const rows=Array.from({length:n},(_,j)=>board.slice(j*n,j*n+n).join('')),q=setup(rows,[u,v]);
  q.clues.reverse(); // prefer v as focus even when the target is shared
  if(!q.joint.length)contradictions++;
  for(const cell of b.filter(c=>board[c]==='.'))for(const value of [0,1]){
    const t={cell,value},step=C.wallRunQuotaStep(q,q.facts,t),right=m=>Number(m.has(cell))===value;
    const wrong=q.domains[1].mines.filter(m=>!right(m));
    if(step){assert(q.joint.length && q.joint.every(right));check(q,t,step);checked++;}
    if(!q.joint.length||!q.joint.every(right)||!wrong.length||a.includes(cell)&&q.domains[0].mines.every(right))continue;
    const src=q.domains[0].mines.map(m=>count(m,q.shared)),dst=wrong.map(m=>count(m,q.shared));
    if(Math.max(...src)<Math.min(...dst)||Math.min(...src)>Math.max(...dst)){
      oneSided++;if(step?.rule.ops[0].clues[0]===u)covered++;
    }
  }
}
assert(contradictions>0 && covered>=332 && oneSided===383);
console.log('PASS: 独立环真值；有向单边计数 '+covered+'/'+oneSided+'，逐卡核对 '+checked+' 条短证，拒绝 '+contradictions+' 组不相容环；正反例、侧栏、删证与验签。');
