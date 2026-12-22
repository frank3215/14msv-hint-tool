'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), vm=require('node:vm');
const {execFileSync}=require('node:child_process');
const P=require('./prover'), E=require('./engine'), W=require('./wall_chain');

const base=['...a...','.g.....','...c...','.c.....','Fc.....','F..1...','.......'].join('');
const make=(cell=21,value=0,{sym=0,shift=0,flag=false,values=[11,23,13,13,13],count=5}={})=>{
  const N=7+2*shift, board=Array(N*N).fill('.');
  function move(c) {
    let y=Math.floor(c/7), x=c%7;
    if (sym&4) x=6-x;
    for (let i=0;i<(sym&3);i++) [y,x]=[x,6-y];
    return (y+shift)*N+x+shift;
  }
  for (let c=0;c<base.length;c++) board[move(c)]=base[c];
  if (shift) for (const c of [3,4,5]) board[c+shift]='?'; // preserve the top ring's known empty slots
  if (flag) board[move(16)]='F';
  const evidence=values.slice(0,count).map((value,i)=>{
    const cell=move([3,8,17,22,29][i]);
    board[cell]=E.clueCode(value,true);
    return {kind:'clue',cell,value};
  });
  const rows=Array.from({length:N},(_,i)=>board.slice(i*N,(i+1)*N).join(''));
  return {input:{N,wall:true,rows,evidence,target:{cell:move(cell),value}},move};
};

// Independent truth table: generate each ring from circular bit strings and
// then merge layouts on every shared cell. No solver or proof rules are used.
function observed(x, clueIndexes, cells, pins=[]) {
  const {N,rows,evidence}=x, board=rows.join('');
  const ds=clueIndexes.map(j=>{
    const {cell,value}=evidence[j], y=Math.floor(cell/N), x=cell%N;
    const ring=[[0,-1],[-1,-1],[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1]].map(([dy,dx])=>
      y+dy<0||y+dy>=N||x+dx<0||x+dx>=N ? -1 : (y+dy)*N+x+dx);
    const choices=[];
    for (let n=0;n<256;n++) {
      const bs=n.toString(2).padStart(8,'0'), cut=bs.indexOf('0');
      const lengths=(bs.slice(cut)+bs.slice(0,cut)).match(/1+/g)||[];
      if ((cut===-1?8:Number(lengths.map(s=>s.length).sort().join('')))!==value) continue;
      if (ring.some((c,i)=>board[c]!=='.' && +bs[i]!==+(board[c]==='F'))) continue;
      choices.push(ring.flatMap((c,i)=>c<0?[]:[[c,+bs[i]]]));
    }
    return choices;
  });
  let states=[new Map(pins)];
  for (const d of ds) states=states.flatMap(s=>d.filter(o=>o.every(([c,v])=>!s.has(c)||s.get(c)===v))
    .map(o=>new Map([...s,...o])));
  return new Set(states.map(s=>cells.map(c=>s.get(c)).join('')));
}

const b=make().input;
assert.deepEqual(observed(b,[0,1,2],[15,23],[[16,1]]),new Set(['01','10','11']));
assert(observed(b,[1,2],[15,23],[[16,1]]).has('00'),'the blocking ring must contribute');
assert.deepEqual(observed(b,[0,1,2,3],[21]),new Set(['0']));
assert.deepEqual(observed(b,[0,1,2,3,4],[36,37]),new Set(['10']));

const bridge={HintProver:P};
vm.runInNewContext(fs.readFileSync(require.resolve('../better-hints/proof/pages.js'),'utf8'),bridge);
const sidebar=(x,worker)=>{
  const arg=JSON.stringify({...x,cell:x.target.cell});
  const raw=worker ? execFileSync(worker,[],{input:arg,encoding:'utf8'}) : bridge.makeSidebarProof(arg);
  const r=JSON.parse(raw); assert(!r.error,r.error);
  assert.equal(r.methods[0].name,'雷段补位');
  return r.methods[0].pages;
};
for (let sym=0;sym<8;sym++) {
  for (const [cell,value,n] of [[21,0,4],[36,1,5],[37,0,5]]) {
    const {input,move}=make(cell,value,{sym,count:cell===21?4:5});
    const r=P.proveHint(input,{alternatives:true});
    assert(r.ok,r.error);
    assert.equal(r.method,'雷段补位');
    assert.deepEqual(P.proofComplexity(r.proof),{steps:n,branches:0});
    assert.deepEqual(P.proveHint(input).proof.root,r.proof.root);
    const ops=r.proof.root.steps[0].rule.ops, [bound,use]=ops.slice(2);
    assert.equal(bound.kind,'run-contact');
    assert.deepEqual(bound.clues,[8,17,3].map(move));
    assert.deepEqual(bound.fact,{kind:'count',lo:1,hi:2,cells:[15,23].map(move).sort((a,b)=>a-b)});
    assert.deepEqual(use.from,[1,2]);
    const st=P.parseRows(input.N,input.rows,true), check=W.inspect(r.proof,st,r.proof.root.steps[0].rule);
    assert.equal(check.log[3].run.removed.length,1);
    assert.deepEqual(new Set(check.log[3].run.removed[0].span),new Set([14,21,28].map(move)));
    assert(P.verifyProof(JSON.parse(JSON.stringify(r.proof))).ok);
    const pages=sidebar(input);
    const marks=(i,mark)=>pages[i].figure.cells.flatMap((f,c)=>f.marks.includes(mark)?[c]:[]);
    assert.deepEqual(new Set(marks(2,'wr-shared')),new Set([15,23].map(move)));
    assert.deepEqual(new Set(marks(2,'use')),new Set([3,8,17].map(move)));
    assert.deepEqual(marks(2,'new'),[]);
    assert.deepEqual(marks(3,'new'),[move(21)]);
    assert.deepEqual(marks(n-1,'new'),[move(cell)]);
    assert.equal(pages.length,n+1);
    if (sym===0) {
      if (process.argv[2]) assert.deepEqual(sidebar(input,process.argv[2]),pages);
      const text=P.renderProofText(r.proof);
      assert.match(text,/子结构 · \(3,2\)、\(4,3\) 中至少有 1 颗雷[\s\S]*没有恰长 2 的段/);
      assert.match(text,/排除唯一经过 \(4,1\) 的候选位置。 排除 \(3,1\)–\(4,1\)–\(5,1\)：\(3,2\)紧接段端，必为空；段外 1 颗雷已由 \(3,3\) 占满/);
      assert.match(P.renderProofHtml(r.proof),/子结构 · [\s\S]*段外 1 颗雷已由/);
      for (const change of [
        o=>o[2].from=[], o=>o[2].clues[2]=22, o=>o[2].anchor=15,
        o=>o[2].fact.lo=2, o=>o[3].from=[1], o=>o[3].length=1,
      ]) {
        const q=structuredClone(r.proof); change(q.root.steps[0].rule.ops);
        assert(!P.verifyProof(q).ok);
      }
      const solve=E.SatSolver.prototype.solveAssume;
      try {
        E.SatSolver.prototype.solveAssume=()=>{throw new Error('证书重放不应调用 SAT');};
        assert(P.verifyProof(r.proof).ok);
      } finally { E.SatSolver.prototype.solveAssume=solve; }
    }
  }
}

// Shift the mechanism off the board edge and change three clue lengths; the
// receiver now needs to rule out a length-2 run with a pre-existing flag.
const {input:other,move}=make(21,0,{shift:1,flag:true,values:[11,22,14,12],count:4});
assert.deepEqual(observed(other,[0,1,2,3],[move(21)]),new Set(['0']));
const r=P.proveHint(other,{alternatives:true});
const proof=[r,...r.alternatives].find(x=>x.method==='雷段补位').proof;
assert(P.verifyProof(proof).ok);
const [first,last]=proof.root.steps[0].rule.ops;
assert.equal(first.kind,'run-contact');
assert.deepEqual(first.from,[]);
assert.equal(last.length,2);
const withoutB=other.evidence.filter((_,i)=>i!==0);
assert.equal(W.proveContact({...proof,clues:withoutB},P.parseRows(other.N,other.rows,true),other.target),null);
console.log('PASS: 雷段补位八向、不同段长与棋盘尺寸、独立真值、SAT 无关重放、篡改及网页和侧栏卡片。');
