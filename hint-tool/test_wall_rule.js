'use strict';
const assert = require('node:assert/strict');
const E = require('./engine.js');
const I = require('./ihs.js');
const P = require('./prover.js');
const R = require('./review_model.js');

const clue = (cell, value) => ({ kind: 'clue', cell, value });
const total = value => ({ kind: 'total', value });
const board = (n, mines) => Array.from({ length: n * n }, (_, cell) => Number(mines.includes(cell)));
const prove = (rows, target, evidence, value) => {
  const result = P.proveHint({ N: rows.length, rows, wall: true, target: { cell: target, value }, evidence }, { alternatives: true });
  assert.equal(result.ok, true, result.error);
  assert.equal(P.verifyProof(result.proof).ok, true);
  return result;
};

// The ring crosses the last/first direction; edge positions do not wrap on the board.
assert.equal(E.wallClue(board(3, [0, 3]), 3, 3, 4), 2);
assert.equal(E.wallClue(board(3, [1, 3]), 3, 3, 0), 11);
assert.equal(E.wallClue(board(3, [1, 3, 5, 7]), 3, 3, 4), 1111);
assert.equal(E.wallClue(board(3, [0, 1, 2, 3, 5, 6, 7, 8]), 3, 3, 4), 8);
assert.equal(E.clueValue(E.clueCode(1111, true), true), 1111);
assert.equal(E.clueValue('B'), 11);
assert.equal(E.clueValue('B', true), -1);

// Test CNF against an independent description of the corner: the three in-board
// neighbours lie on a path, and only its two separated ends can show “1 1”.
const cs = { ...clue(0, 11), wall: true };
const { enc } = E.encodeConstraints(3, [cs]);
for (let mask = 0; mask < 8; mask++) {
  const b = board(3, [1, 4, 3].filter((_, k) => mask & (1 << k)));
  const satisfies = enc[0].every(c => c.some(l => b[Math.abs(l) - 1] === Number(l > 0)));
  assert.equal(satisfies, mask === 5);
  assert.equal(E.checkConstraint(cs, b, 3), mask === 5);
}

const rows = ['.....', '.....', '1.2..', '.....', '.....']; // [W]5x5-10-11117
const evidence = [clue(10, 1), clue(12, 2)];
const hint = I.computeHintsJs(5, rows, { wall: true, conn: false, total: 10, propagator: true });
assert.deepEqual(hint.hints.map(({ cell, value, cost }) => [cell, value, cost]), [[11, 0, 2]]);
const methods = prove(rows, 11, evidence, 0);
const { proof, method } = [methods,...methods.alternatives].find(r=>r.method==='雷段排布');
assert.equal(method, '雷段排布');
assert.equal(proof.root.direct, true);
assert.equal(proof.root.steps.length, 1);
assert.match(P.renderProofText(proof), /至多有 1 颗雷[\s\S]*由结论 1[\s\S]*前后相邻/);
assert.equal((P.renderProofHtml(proof).match(/class="pstep-title"/g) || []).length, 2);
const bad = structuredClone(proof);
bad.root.steps[0].rule.cells = [10];
assert.equal(P.verifyProof(bad).ok, false);
assert.equal(P.verifyProof({ ...proof, wall: false }).ok, false);

const corner = ['a..', '...', '...']; // 1 1
assert.deepEqual(I.computeHintsJs(3, corner, { wall: true, conn: false }).backbone
  .map(({ cell, value }) => [cell, value]), [[1, 1], [3, 1], [4, 0]]);
assert.match(P.renderProofHtml(prove(corner, 4, [clue(0, 11)], 0).proof), />1 1</);
const withTotal = prove(corner, 8, [clue(0, 11), total(2)], 0).proof;
assert.equal(withTotal.root.steps[0].rule.type, 'total-partition');
assert.match(P.renderProofText(withTotal), /1 1的各段长度相加，邻域合计 2 颗雷/);
assert.deepEqual(R.simplify({ grid: corner, target: 4, wall: true, evidence: [clue(0, 11)] }).steps,
  [{ kind: 'crop', rows: [0, 1], cols: [0, 1] }]);

const four = ['...', '.n.', '...']; // 1 1 / 1 1
const fourKnown = [four[0].replace(/^./, 'F'), ...four.slice(1)];
assert.match(P.renderProofHtml(prove(fourKnown, 8, [clue(4, 1111)], 1).proof), />1 1\n1 1</);
assert.throws(() => I.computeHintsJs(3, four, { wall: true, liar: true }));
console.log('PASS: [W] 环绕、边界、多段编码、截图盘直接证法、伪造证书、[R] 证法及复习裁剪');

// Rotations/reflections change ring directions and shared cell IDs, but not the
// relation. The input contains only the displayed clues and the visible facts.
const Core = require('./proof_core.js'), W = Core.WallChain;
const sample = ['2.bF1', '.F.a1', '.c.?2', '...FF', '.....'];
const initial = [clue(0, 2), clue(2, 12), clue(8, 11), clue(11, 13)];
for (let sym = 0; sym < 8; sym++) {
  const map = i => { let r = Math.floor(i/5), c = i%5; if (sym & 4) c = 4-c;
    for (let j = 0; j < (sym&3); j++) [r,c] = [c,4-r]; return 5*r+c; };
  const flat = []; [...sample.join('')].forEach((c,i) => { flat[map(i)] = c; });
  const board = flat.join('').match(/.{5}/g), evidence = initial.map(e => clue(map(e.cell), e.value));
  const { proof } = prove(board, map(10), evidence, 0);
  assert.equal(proof.root.direct, true);
  const rule = proof.root.steps.at(-1).rule;
  assert.equal(rule.type, 'wall-chain');
  assert.equal(P.proofComplexity(proof).steps, rule.ops.length);
  assert.equal((P.renderProofHtml(proof).match(/class="pstep-title"/g) || []).length, rule.ops.length);
  const st = Core.parseRows(5, board, true);
  const bad = structuredClone(rule); bad.ops.at(-1).from = [bad.ops.length - 1];
  assert.equal(W.inspect(proof, st, bad), null);
  assert.equal(W.inspect(proof, st, { ops: [null] }), null);
  assert.equal(W.inspect({ ...proof, clues: [] }, st, rule), null);
  const falseClaim = structuredClone(rule);
  falseClaim.ops.at(-1).fact.lo = falseClaim.ops.at(-1).fact.hi = 1;
  assert.equal(W.inspect(proof, st, falseClaim), null);
}
// Redundant, connected evidence must not suppress a three-clue local proof.
const ids = [0,1,2,10,12,14,16,18,20,22,24];
const ground = Array.from({length:25}, (_,i) => Number(i === 6));
const st = ground.map((_,i) => ids.includes(i) || [3,8].includes(i) ? 0 : -1);
const ctx = { N:5, wall:true, clues:ids.map(i => clue(i,E.wallClue(ground,5,5,i))) };
const extra = W.prove(ctx,st,{ cell:6, value:1 });
assert.ok(W.inspect(ctx,st,extra.rule));
console.log('PASS: [W] 多线索传递在八种对称、冗余证据、篡改谓词和引用下的独立重放');

const quotaFixtures = [
  { rows:['..a..','.?Fb?','aFFb1','.b2bF','.10?F'], evidence:[clue(2,11),clue(16,12),total(10)], cell:5,value:1,steps:1 },
  { rows:['.101FF','.???gF','.b?FFa','..Fbb?','.Fcj3F','..FaFF'], evidence:[clue(1,1),clue(13,12),clue(26,13),total(14)], cell:18,value:0,steps:2 }
];
for (const {rows,evidence,cell,value,steps} of quotaFixtures) {
  const N = rows.length;
  for (let sym=0; sym<8; sym++) {
    const map = i => { let r=Math.floor(i/N), c=i%N; if (sym & 4) c=N-1-c;
      for (let j=0; j<(sym&3); j++) [r,c]=[c,N-1-r]; return N*r+c; };
    const flat = []; [...rows.join('')].forEach((v,i) => { flat[map(i)] = v; });
    const input = { N, rows:flat.join('').match(new RegExp('.{'+N+'}','g')), wall:true,
      target:{cell:map(cell),value}, evidence:evidence.map(e => e.kind==='clue' ? clue(map(e.cell),e.value) : e) };
    const {proof} = P.proveHint(input);
    assert.ok(P.verifyProof(proof).ok);
    assert.ok(proof.root.direct);
    assert.deepEqual(P.proofComplexity(proof), {steps,branches:0});
    assert.equal(P.hasOneStepProof(input),false); // a display card is not permission to autoplay
    const rule=proof.root.steps[0].rule, s=Core.parseRows(N,input.rows,true);
    assert.equal(rule.ops[0].kind,'remainder');
    const inspect = (p,r) => W.inspect(p,s,r);
    for (const ctx of [{...proof,total:null},{...proof,total:proof.total-value*2+1}])
      assert.equal(inspect(ctx,rule),null);
    for (const mutate of [
      r => r.ops[0].clues.pop(), r => r.ops[0].clues.push(r.ops[0].clues[0]),
      r => r.ops[0].fact.cells=[map(1)], r => r.ops[0].kind='invented',
      r => { r.ops.at(-1).fact.lo=r.ops.at(-1).fact.hi=1-value; },
      ...(steps===2 ? [r=>r.ops.at(-1).from=[], r=>r.ops[0].clues.push(map(13)),
        r=>r.ops[0].fact.hi=0, r=>r.ops[0].fact.lo=1] : [])
    ]) { const bad=structuredClone(rule); mutate(bad); assert.equal(inspect(proof,bad),null); }
    assert.match(P.renderProofText(proof),/未定邻格互不重叠/);
  }
  // Only in this test, enumerate the 7 or 8 visible unknowns: a concrete
  // countermodel must exist when ANY one piece of the native evidence is lost.
  const fixed=[...Core.parseRows(N,rows,true)], unknown=fixed.flatMap((v,i)=>v===-1?[i]:[]);
  for (let omit=-1; omit<evidence.length; omit++) {
    const possible=new Set();
    for (let bits=0; bits<2**unknown.length; bits++) {
      const b=fixed.slice(); unknown.forEach((c,i)=>{b[c]=(bits>>i)&1;});
      if (evidence.every((e,i)=>i===omit || (e.kind==='total' ? b.reduce((s,v)=>s+v,0) :
          E.wallClue(b,N,N,e.cell))===e.value)) possible.add(b[cell]);
    }
    assert.deepEqual(possible, omit<0 ? new Set([value]) : new Set([0,1]));
  }
}

// Shared flags are allowed; overlapping UNKNOWN debit regions are not.
const sharedCtx={N:5,wall:true,clues:[clue(6,11),clue(8,11)],total:6};
const sharedSt=Array(25).fill(0); sharedSt[7]=1;
for (const i of [0,4,20,21,22]) sharedSt[i]=-1;
const debit={kind:'remainder',clues:[6,8],from:[],fact:{kind:'count',cells:[22],lo:1,hi:1}};
const account=W.inspect(sharedCtx,sharedSt,{ops:[debit]}).log[0].account;
assert.deepEqual([account.flags,account.left,account.rest],[1,3,[20,21,22]]);
sharedSt[2]=-1;
assert.equal(W.inspect(sharedCtx,sharedSt,{ops:[debit]}),null);

const longRows=['....4..2','...FFFF.','..k.d...','...a....','....b.F.','.....b..','.....a11','1....10?'];
const longEvidence=[[18,112],[20,14],[27,11],[36,12],[45,12],[53,11],[61,1]].map(([c,v])=>clue(c,v));
const shorter = prove(longRows,29,longEvidence,1).proof;
assert.deepEqual(P.proofComplexity(shorter),{steps:4,branches:0});
assert.ok(shorter.root.direct && shorter.root.steps[0].rule.ops.every(o=>o.clues.length<=2));
assert.match(P.renderProofText(shorter),/2 − 1 = 1/);
assert.match(P.renderProofText(shorter),/有雷 → .*为空 → .*有雷/);
console.log('PASS: [W]+[R] 余区容量、接力、对称、逐证据反例、共享旗、拒绝越权自动操作，以及七线索四卡');

// A single known empty is enough for 2+3: from it in either direction,
// the second position is inside a run. For 1+1+2 it takes TWO empties
// flanking the target to spend a third empty there beyond the gap budget.
for (const [v,empties,t,words] of [[23,[8],2,/最迟第 2 格进入雷段/],[112,[2,8],5,/最多连续空 2 格/]]) {
  const input=(known)=>{
    const s=Array(9).fill('.'); s[4]=E.clueCode(v,true); for (const i of known) s[i]='?';
    return { N:3,rows:s.join('').match(/.../g),wall:true,evidence:[clue(4,v)],target:{cell:t,value:1} };
  };
  const p=P.proveHint(input(empties)).proof;
  assert.ok(P.verifyProof(p).ok && p.root.direct);
  assert.match(P.renderProofText(p),words); assert.match(P.renderProofHtml(p),words);
  for (const i of empties) assert.match(P.proveHint(input(empties.filter(c=>c!==i))).error,/存在反例/);
}

const wallInput = (rows, evidence, cell, value) => ({ N: rows.length, rows, evidence, wall: true, target: { cell, value } });
const count = (cells, lo, hi = lo) => ({ kind: 'count', cells, lo, hi });
const restCard = (clues, fact) => ({ kind: 'remainder', clues, from: [], fact });
function directWall(input, steps, permission = false) {
  const res = P.proveHint(input);
  assert.ok(res.ok, res.error);
  const proof = JSON.parse(JSON.stringify(res.proof));
  assert.ok(proof.root.direct && P.verifyProof(proof).ok);
  assert.deepEqual(P.proofComplexity(proof), { steps, branches: 0 });
  assert.equal(P.hasOneStepProof(input), permission);
  return proof;
}
function wallCertificate(x, ops) {
  const step = { kind: 'derive', rule: { type: 'wall-chain', ops }, conclusions: [{ cell: x.target.cell, val: x.target.value }] };
  return { version: 1, mode: 'direct', wall: true, N: x.N, rows: x.rows, target: x.target,
    total: x.evidence.find(e => e.kind === 'total')?.value ?? null, facts: [...Core.parseRows(x.N, x.rows, true)],
    clues: x.evidence.filter(e => e.kind === 'clue'), root: { assume: null, direct: true, steps: [step] } };
}
function bothPossible(input, evidence) {
  for (const value of [0,1])
    assert.match(P.proveHint({ ...input, evidence, target: { ...input.target, value } }).error, /存在反例/);
}

// A1: four distinct quotas from eleven named clues, independent of insertion order.
const aliases = [1,2,17,5,6,21,33,34,49,37,38], reps = [1,5,33,37];
for (const order of [aliases, [...reps,...aliases.filter(c => !reps.includes(c))], aliases.slice().reverse(), aliases.slice().sort((a,b) => a-b)]) {
  const x = wallInput('?11??11? ?..??..? ?1???1?? ???????? ?11??11? ?..??..? ?1?????? ???????.'.split(' '),
    [...order.map(c => clue(c,1)), total(5)], 63, 1);
  assert.deepEqual(directWall(x,1).root.steps[0].rule.ops, [restCard(reps, count([63],1))]);
}
const sameDebit = wallInput('F..F? ?aa?? ??.?? ????? ?????'.split(' '), [clue(6,11),clue(7,11),total(3)], 12, 1);
assert.equal(P.hasOneStepProof(sameDebit),true);
const aliasMethods=P.proveHint(sameDebit,{alternatives:true});
const aliasProof=[aliasMethods,...aliasMethods.alternatives].find(r=>r.proof.root.steps[0]?.rule?.type==='wall-unit').proof;
assert(P.verifyProof(aliasProof).ok);
assert.deepEqual(P.proofComplexity(aliasProof),{steps:4,branches:0});
for (const id of [6,7]) bothPossible(sameDebit, sameDebit.evidence.filter(e => e.cell !== id));

// A2: only full remainders get a terminal certificate above four debits.
const centers = (N,n) => Array.from({ length:n }, (_,i) => 3*N*Math.floor(i/3) + 3*(i%3));
function manyDebits(n, value, N = 8) {
  const ids = centers(N,n), b = Array(N*N).fill('?'), t = b.length-1;
  for (const i of ids) { b[i] = '1'; b[i+1] = b[i+N] = '.'; }
  b[t] = '.';
  return wallInput(b.join('').match(new RegExp('.{'+N+'}','g')), [...ids.map(i => clue(i,1)),total(n+value)], t, value);
}
for (const n of [5,8]) {
  const x = manyDebits(n,1), ids = centers(8,n);
  assert.deepEqual(directWall(x,1).root.steps[0].rule.ops, [restCard(ids,count([63],1))]);
  const mirror = directWall(manyDebits(n,0),1,true).root.steps[0];
  assert.equal(mirror.kind,'bound'); assert.equal(mirror.rule.type,'remainder');
  const no = (x, ids, cell) => assert.equal(P.verifyProof(wallCertificate(x,[restCard(ids,count([cell],1))])).ok,false);
  no(x,[...ids,ids[0]],63);
  no({ ...x, evidence: x.evidence.slice(0,-1) },ids,63);
  no({ ...x, target: { cell:1, value:1 } },ids,1);
  const terminal = restCard(ids,count([63],1));
  assert.equal(P.verifyProof(wallCertificate(x,[terminal,{ clues:[], from:[0], fact:terminal.fact }])).ok,false);
}
const five = manyDebits(5,1), nine = manyDebits(9,1,9);
assert.equal(P.verifyProof(wallCertificate(nine,[restCard(centers(9,9),count([80],1))])).ok,false);
const free = { ...five, rows: [...five.rows.slice(0,-1),'??????..'] };
bothPossible(free,free.evidence);
const mid = { ...free, rows: [...free.rows.slice(0,-1),'?????1..'], target:{cell:63,value:0},
  evidence: [...five.evidence.slice(0,-1),clue(61,1),total(6)] };
assert.equal(P.verifyProof(wallCertificate(mid,[restCard(centers(8,5),count([62,63],1)),
  { clues:[61], from:[0], fact:count([63],0) }])).ok,false);

// B: pass the entire three-cell count, then reuse one charged ring for its shape.
const pairRows = '.b.?? ..??? b.??? ..??. ???.1'.split(' ');
const pairEvidence = [clue(1,12),clue(10,12),clue(24,1),total(6)];
const pairInput = wallInput(pairRows,pairEvidence,16,1);
for (const a of pairEvidence.slice(0,3)) for (const b of pairEvidence.slice(0,3)) if (a !== b) {
  const input = { ...pairInput, evidence: [a,b,...pairEvidence.filter(e => e !== a && e !== b)] };
  const ops = directWall(input,2).root.steps[0].rule.ops;
  assert.deepEqual(ops[0],restCard([1,24],count([11,15,16],2)));
  assert.deepEqual(ops[1],{ clues:[1,10], from:[0], fact:count([16],1) });
}
for (const e of pairEvidence) bothPossible(pairInput,pairEvidence.filter(other => other !== e));
for (const [clues,from] of [[[1],[0]],[[10],[0]],[[1,10],[]],[[1,10],[1]],[[1,10],[2]]]) {
  const q = wallCertificate(pairInput,[restCard([1,24],count([11,15,16],2)),{ clues, from, fact:count([16],1) }]);
  assert.equal(P.verifyProof(q).ok,false);
}

// C: actual cards cover merged bounds, exact subtraction, and both one-sided signs.
for (const [rows,evidence,t,v,expected] of [
  [['.....','a..F.','...F3','b...b','F.a.F'],[[5,11],[15,12],[19,12],[22,11]],17,0,
    ['剩余恰有 2 − 1 = 1','剩余恰有 2 − 1 − 1 = 0']],
  [['.....','a..F.','...F3','b...b','..a.F'],[[5,11],[15,12],[22,11]],20,1,['剩余至少有 3 − 1 − 1 = 1']],
  [['.1..?','1.a.a','.b.cF','...F.','.....'],[[7,11],[9,11],[11,12],[13,13]],2,0,['剩余至多有 2 − 1 − 1 = 0']],
]) {
  const q = directWall(wallInput(rows,evidence.map(([i,v]) => clue(i,v)),t,v),2);
  for (const text of [P.renderProofText(q),P.renderProofHtml(q)])
    for (const expr of expected) assert.ok(text.includes(expr),expr);
}
// Three consecutive mines fit on either side of the two gaps. Both bounds on
// the complement matter; a non-count premise cannot be credited to subtraction.
const intervals = wallInput(['1.???','??..?','?.3.?','?..??','?????'],[clue(0,1),clue(12,3)],1,1);
const full = [7,8,11,13,16,17], part = [7,11,16], other = [8,13,17];
const own = fact => ({ clues:[12], from:[], fact });
function explainRange(premises) {
  const q = wallCertificate(intervals,[...premises,{ clues:[], from:premises.map((_,i) => i), fact:count(other,1,2) },
    { clues:[0], from:[], fact:count([1],1) }]);
  assert.ok(P.verifyProof(q).ok);
  return P.renderProofText(q);
}
assert.match(explainRange([own(count(full,3)),own(count(part,1,2))]), /至少有 3 − 2 = 1 颗雷，至多有 3 − 1 = 2 颗雷/);
assert.doesNotMatch(explainRange([own(count(full,3)),own(count(part,1,3)),own({kind:'exclude',cells:other,mask:0})]),
  /从大区扣去小区，剩余/);
console.log('PASS: [W] 扣款去重、五至八组终局、双环收尾、算式完整性与证书边界');
