'use strict';
const assert = require('node:assert/strict'), P = require('./prover'),Count=require('./count_bounds'),Core=require('./proof_core');
const input = { N: 6, rows: ['2.....','......','.4....','.2?F..','223...','.F2...'],
  evidence: [{ kind: 'clue', cell: 13, value: 4 }, { kind: 'triple' }], target: { cell: 2, value: 0 } };
function check(i) {
  const result = P.proveHint(i); assert(result.ok, result.error);
  assert(P.verifyProof(result.proof).ok);
  // Keep testing the old forward operator independently of default method ranking.
  const p = {...result.proof,version:1,mode:'direct',root:Count.proveTripleGeometry(
    {...result.proof,adj:Core.buildAdj(i.N)},Core.parseRows(i.N,i.rows),i.target)};assert(P.verifyProof(p).ok);
  assert.equal(p.mode, 'direct'); assert.equal(P.proofComplexity(p).branches, 0);
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-forward-exclusion');
  assert(p.root.steps.some(s => s.bound?.side === 'exact' && s.bound.value === 1));
  assert(p.root.steps.some(s => s.bound?.side === 'exact' && s.bound.value === 2));
  assert(p.root.steps.at(-1).rule.routes.some(r => r.trace.some(t => t.ref.kind === 'bound')));
  assert(!/未填满|假设|反证/.test(P.renderProofText(p)));
  assert(P.renderProofHtml(p).includes('ptriple-forward'));
  return p;
}
const proof = check(input);
for (const change of [
  p => p.root.steps.at(-1).rule.routes.pop(),
  p => p.root.steps.at(-1).rule.routes[0].trace.pop(),
  p => { p.root.steps.at(-1).rule.routes[0].trace[0].val = 1; },
  p => { p.root.steps.at(-1).rule.routes[0].start = 0; },
  p => { p.triple = false; },
  p => { p.root.steps.find(s => s.rule.type === 'partition-tight').bound.value++; },
  p => { p.root.steps.find(s => s.bound?.side === 'exact' && s.bound.value === 2).bound.value = 1; },
  p => { p.root.steps.at(-1).rule.routes[0].trace.find(t => t.ref.kind === 'bound').ref.id = 999; },
]) { const p = JSON.parse(JSON.stringify(proof)); change(p); assert(!P.verifyProof(p).ok); }
let rotated = input;
for (let k = 0; k < 4; k++) {
  check(rotated);
  const move = c => c % 6 * 6 + 5 - Math.floor(c / 6), chars = Array(36);
  rotated.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  rotated = { ...rotated, rows: Array.from({ length: 6 }, (_, r) => chars.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotated.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e),
    target: { cell: move(rotated.target.cell), value: 0 } };
}
for (const [N, dr, dc] of [[7, 0, 1], [8, 1, 2]]) {
  const move = c => (Math.floor(c / 6) + dr) * N + c % 6 + dc, chars = Array(N * N).fill('?');
  input.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  check({ N, rows: Array.from({ length: N }, (_, r) => chars.slice(r * N, r * N + N).join('')),
    evidence: [{ kind: 'clue', cell: move(13), value: 4 }, { kind: 'triple' }], target: { cell: move(2), value: 0 } });
}
console.log('forward implication: board, rotations, translations, forged certificates PASS');
function partitionProof(input,caps){
  const result=P.proveHint(input);assert(result.ok,result.error);assert(P.verifyProof(result.proof).ok);
  const ctx={...result.proof,adj:Core.buildAdj(input.N)},steps=Count.proveExactPartition(ctx,Core.parseRows(input.N,input.rows),
    {kind:'clue',cell:input.evidence[0].cell,side:'exact'},caps);
  assert(steps);steps.at(-1).conclusions=[{cell:input.target.cell,val:1}];
  const proof={...result.proof,version:1,mode:'direct',root:{assume:null,direct:true,steps}};
  assert(P.verifyProof(proof).ok);return proof;
}
// Three and four independently capped regions remain valid legacy operators.
for (const [count, rows, value] of [
  [3, ['.....', '.....', '..5..', '..?..', '.....'], 5],
  [4, ['.....', '.....', '..6..', '.....', '.....'], 6],
]) {
  let input = { N: 5, rows, evidence: [{ kind: 'clue', cell: 12, value }, { kind: 'triple' }], target: { cell: 7, value: 1 } };
  let caps=[{kind:'triple',cells:[6,11,16]},{kind:'triple',cells:[8,13,18]},
    ...(count===4?[{kind:'capacity',cells:[17]}]:[]),{kind:'capacity',cells:[7]}];
  for (let turn = 0; turn < 4; turn++) {
    const p = partitionProof(input,caps);
    assert.equal(p.root.steps.at(-1).presentation.regions.length, count);
    assert.deepEqual(P.proofComplexity(p), { steps: 1, branches: 0 });
    const html = P.renderProofHtml(p);
    assert.match(html, /c\./); if (count === 4) assert.match(html, /d\./);
    assert.equal((html.match(/class="pstep pexact-partition"/g) || []).length, 1);
    if (turn === 0) {
      const E = require('./engine'), Core = require('./proof_core'), facts = Core.parseRows(5, input.rows);
      const unknown = Core.buildAdj(5)[12].filter(c => facts[c] === -1);
      let witnesses = 0;
      for (let mask = 0; mask < 1 << unknown.length; mask++) {
        const board = new Uint8Array(25);
        unknown.forEach((c, i) => { board[c] = mask >> i & 1; });
        if (unknown.reduce((n, c) => n + board[c], 0) !== value || !E.checkConstraint({ kind: 'triple' }, board, 5)) continue;
        witnesses++;
        for (const s of p.root.steps.filter(s => s.bound?.side === 'exact'))
          assert.equal(s.bound.cells.reduce((n, c) => n + board[c], 0), s.bound.value);
      }
      assert(witnesses > 0);
    }
    for (const mutate of [
      p => { p.root.steps.at(-1).rule.from.pop(); },
      p => { p.root.steps.at(-1).rule.from[2] = p.root.steps.at(-1).rule.from[1]; },
      p => { p.root.steps.at(-1).bound.value = 0; },
    ]) { const forged = JSON.parse(JSON.stringify(p)); mutate(forged); assert(!P.verifyProof(forged).ok); }
    const move = c => c % 5 * 5 + 4 - Math.floor(c / 5), chars = Array(25);
    input.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
    input = { ...input, rows: Array.from({ length: 5 }, (_, r) => chars.slice(r * 5, r * 5 + 5).join('')),
      evidence: input.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(input.target.cell), value: 1 } };
    caps=caps.map(ref=>({...ref,cells:ref.cells.map(move).sort((a,b)=>a-b)}));
  }
  const N = 7, move = c => (Math.floor(c / 5) + 1) * N + c % 5 + 1, chars = Array(N * N).fill('?');
  input.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  const expanded = { N, rows: Array.from({ length: N }, (_, r) => chars.slice(r * N, r * N + N).join('')),
    evidence: input.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(input.target.cell), value: 1 } };
  const translated = partitionProof(expanded,caps.map(ref=>({...ref,cells:ref.cells.map(move).sort((a,b)=>a-b)})));
  assert.equal(translated.root.steps.at(-1).presentation.regions.length, count);
}
console.log('PASS: public generation plus 3/4-region legacy certificates, one card, rotations and invalid partitions rejected');
