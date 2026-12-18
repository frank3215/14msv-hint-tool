const E = require('./engine.js');
function time(label, fn){ const t=Date.now(); const r=fn(); console.log(label, (Date.now()-t)+'ms'); return r; }

// 1) connectivity encoding: N=3 exhaustive equivalence
{
  const N=3, n=9; let bad=0;
  for (let mask=0; mask<(1<<n); mask++){
    const board=Uint8Array.from({length:n},(_,i)=>(mask>>i)&1);
    const facts=Int8Array.from(board,v=>v?1:0);
    const expect=E.checkConstraint({kind:'conn'}, board, N);
    const s=new E.SatSolver(); const {varCount,enc}=E.encodeConstraints(N,[{kind:'conn'}]);
    for(let i=0;i<varCount;i++) s.newVar();
    for(let i=0;i<n;i++) s.addClause([facts[i]?i+1:-(i+1)]);
    for(const cl of enc[0]) s.addClause(cl);
    const sat=s.ok && s.solve();
    if(sat!==expect){ bad++; if(bad<5) console.log('mismatch',mask.toString(2),expect,sat); }
  }
  console.log('conn N=3 exhaustive mismatches:', bad);
}

// 2) clue encoding: N=3 center clue = k equivalence for k=0..4
{
  const N=3,n=9; let bad=0;
  const {varCount,enc}=E.encodeConstraints(N,[{kind:'clue',cell:4,value:2}]);
  for (let mask=0; mask<(1<<n); mask++){
    const board=Uint8Array.from({length:n},(_,i)=>(mask>>i)&1);
    const expect=E.checkConstraint({kind:'clue',cell:4,value:2}, board, N);
    const s=new E.SatSolver();
    for(let i=0;i<varCount;i++) s.newVar();
    for(let i=0;i<n;i++) s.addClause([board[i]?i+1:-(i+1)]);
    for(const cl of enc[0]) s.addClause(cl);
    const sat=s.ok && s.solve();
    if(sat!==expect) bad++;
  }
  console.log('clue N=3 exhaustive mismatches:', bad, 'vars', varCount, 'clauses', enc[0].length);
}

// 3) sample board [C]8x8-26-11624
const N=8, n=64;
// parsed rings: 'U' unknown hidden, 'S' revealed safe blank/question, 'C' clue (white/faded), 'H' highlighted clue, 'F' flag, 'T' target unknown
const rows=[
  "UUUUUUUU",
  "HU CUFF".replace(/ /g,''),
  "UUC CUC C".replace(/ /g,''),
  "UUCUC F Q C".replace(/ /g,''),
  "UUUUUUQU",
  "UUUUUUFU",
  "UUUUUC FU".replace(/ /g,''),
  "UUUUUUUU",
];
// easier: explicit map rows
const parsed=[
  "UUUUUUUU",
  "HTCUHUFF",
  "UUC C UC C".replace(/ /g,''), // placeholder, fix below
];
// Build from known facts
const grid = Array.from({length:8},()=>Array(8).fill('U'));
const set=(r,c,v)=>{grid[r][c]=v;};
// highlighted clues
set(1,0,'H3'); set(1,4,'H3');
// target
set(1,1,'T');
// white/faded clues
for (const [r,c,v] of [[1,2,'3'],[2,2,'2'],[2,3,'1'],[2,4,'3'],[2,6,'4'],[2,7,'2'],[3,2,'3'],[3,4,'3'],[3,7,'0'],[4,7,'1'],[5,7,'2'],[6,5,'4']]) set(r,c,'C'+v);
// flags
for (const [r,c] of [[1,6],[1,7],[3,5],[5,6],[6,6]]) set(r,c,'F');
// questions
for (const [r,c] of [[3,6],[4,6],[6,7]]) set(r,c,'Q');

// build facts + constraints
const facts=new Int8Array(n).fill(-1);
const clues=[];
for (let r=0;r<8;r++) for(let c=0;c<8;c++){
  const v=grid[r][c], idx=r*8+c;
  if (v[0]==='H'){ facts[idx]=0; clues.push({constraint:{kind:'clue',cell:idx,value:+v[1]}}); }
  else if (v[0]==='C'){ facts[idx]=0; }
  else if (v==='F') facts[idx]=1;
  else if (v==='Q') facts[idx]=0;
  // T and U unknown
}
const constraints=[...clues.map(x=>x.constraint), {kind:'conn'}];
console.log('constraints', JSON.stringify(constraints));
let res=time('solveMax sample (no marks):', ()=>E.solveMax(8, facts, constraints));
console.log('max',res.max,'/',res.total,'results',res.results.length,'calls',res.calls);
for(const r of res.results){
  console.log(' mask',r.mask.toString(2),'satisfied',r.satisfied, 'cell(1,1)=', r.witness[9], 'mines', r.witness.reduce((a,b)=>a+b,0));
}
// 4) mark (1,1) empty
const facts2=Int8Array.from(facts); facts2[9]=0;
res=time('solveMax sample with (1,1)=empty:', ()=>E.solveMax(8, facts2, constraints));
console.log('max',res.max,'/',res.total,'results',res.results.length,'calls',res.calls);
for(const r of res.results) console.log(' mask',r.mask.toString(2),'satisfied',r.satisfied,'mines', r.witness.reduce((a,b)=>a+b,0), 'conn', E.checkConstraint({kind:'conn'},r.witness,8));
// 5) with total 26
const cons4=[...constraints, {kind:'total',value:26}];
res=time('solveMax sample +[R]26 (no marks):', ()=>E.solveMax(8, facts, cons4));
console.log('max',res.max,'/',res.total,'results',res.results.length,'calls',res.calls, 'satisfied', res.results.map(r=>r.satisfied));
res=time('solveMax sample +[R]26 ((1,1)=empty):', ()=>E.solveMax(8, facts2, cons4));
console.log('max',res.max,'/',res.total,'results',res.results.length,'calls',res.calls);
for(const r of res.results) console.log('  satisfied',r.satisfied,'mines', r.witness.reduce((a,b)=>a+b,0));
