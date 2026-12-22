'use strict';
const assert = require('node:assert/strict'), P = require('./prover'), E = require('./engine'), Core = require('./proof_core'), Certificate = require('./proof_certificate'), Count = require('./count_bounds'),View=require('./proof_view');
const input = { N: 6, rows: ['2F4F..', '3F...1', 'F4.4..', '......', '......', '2.....'],
  evidence: [{ kind: 'clue', cell: 11, value: 1 }, { kind: 'clue', cell: 15, value: 4 }, { kind: 'triple' }], target: { cell: 4, value: 0 } };
const copy = p => JSON.parse(JSON.stringify(p));
function check(i) {
  const r = P.proveHint(i); assert(r.ok, r.error);
  // Test the legacy certificate explicitly; public selection may now return v2 or refutation.
  const p = { ...r.proof, version:1, mode:'direct',
    root: Count.proveDeficitCover({ ...r.proof, adj: Core.buildAdj(i.N) }, Core.parseRows(i.N, i.rows), i.target) }; assert(P.verifyProof(p).ok);
  assert.equal(p.mode, 'direct'); assert.equal(p.root.assume, null);
  assert.deepEqual(P.proofComplexity(p), { steps: 2, branches: 0 });
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-deficit-cover');
  assert(!/反证|分类|假设|未满|未填满/.test(P.renderProofText(p)));
  const html = P.renderProofHtml(p); assert(html.includes('pdeficit-cap')); assert(html.includes('pdeficit-cover'));
  assert.match(html, /结论 1b/);
  assert(!/线索\s*[（(]\d/.test(html+P.renderProofText(p)));
  return p;
}
const proof = check(input);
const screenshot={N:8,rows:['........','........','........','.....F..','.....432','.....3F3','....4?FF','.....F4F'],evidence:[{kind:'clue',cell:45,value:3},{kind:'clue',cell:52,value:4},{kind:'triple'}],target:{cell:36,value:0}};
const screenshotProof=check(screenshot),originalWriter=View.createProofWriter,cards=[];
View.createProofWriter=ctx=>{const writer=originalWriter(ctx),card=writer.card;writer.card=spec=>{const c=card(spec);cards.push(c);return c;};return writer;};
try {P.renderProofHtml(screenshotProof);P.renderProofText(screenshotProof);}finally{View.createProofWriter=originalWriter;}
assert.equal(cards.filter(c=>c.css==='pdeficit-cap').length,2);assert.equal(cards.filter(c=>c.css==='pdeficit-cover').length,2);
for(const first of cards.filter(c=>c.css==='pdeficit-cap')){assert(first.opts.clueBadges.has(45));assert(!first.opts.clueBadges.has(52));assert.equal(first.after[36],-1);}
for(const last of cards.filter(c=>c.css==='pdeficit-cover')){assert(last.opts.clueBadges.has(52));assert.equal(last.after[36],0);}
// Simplified facts must keep a short direct proof, including the default
// selected when the UI requests alternative methods.
for (const fixture of [
  { ...input, rows: ['......', '.F...1', '...4..', '......', '......', '......'] },
  { N: 6, rows: ['......', '..F...', '.4....', '.2?...', '......', '......'],
    evidence: [{ kind: 'clue', cell: 13, value: 4 }, { kind: 'triple' }], target: { cell: 2, value: 0 } },
]) {
  const r = P.proveHint(fixture, { alternatives: true,preferences:{avoidRefutation:true,avoidCases:true,avoidAttention:true} }); assert(r.ok, r.error);
  assert.equal(r.proof.mode, 'direct'); assert(P.verifyProof(r.proof).ok);
  assert(P.proofComplexity(r.proof).steps <= 5); assert.equal(P.proofComplexity(r.proof).branches, 0);
  assert(!/反证|假设/.test(P.renderProofText(r.proof)));
}
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.steps.at(-1).rule.parts.pop(); },
  p => { p.root.steps.at(-1).rule.parts[1] = copy(p.root.steps.at(-1).rule.parts[0]); },
  p => { p.root.steps.at(-1).rule.saturation.pop(); },
  p => { p.root.steps.at(-1).rule.saturation[0].remaining++; },
  p => { p.root.steps.at(-1).rule.routes.pop(); },
  p => { p.root.steps.at(-1).rule.routes[0].start = 0; },
  p => { p.root.steps.at(-1).rule.routes[0].trace[0].val = 1; },
  p => { p.root.steps.at(-1).rule.lines[0] = [7, 8, 10]; },
  p => { p.root.steps.at(-1).conclusions[0].val = 1; },
]) { const p = copy(proof); mutate(p); assert(!P.verifyProof(p).ok); }
let rotated = input;
for (let k = 0; k < 4; k++) {
  check(rotated);
  const move = c => c % 6 * 6 + 5 - Math.floor(c / 6), chars = Array(36);
  rotated.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  rotated = { ...rotated, rows: Array.from({ length: 6 }, (_, r) => chars.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotated.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(rotated.target.cell), value: 0 } };
}
for (const [N, dr, dc] of [[7, 0, 1], [8, 1, 2]]) {
  const move = c => (Math.floor(c / 6) + dr) * N + c % 6 + dc, chars = Array(N * N).fill('?');
  input.rows.join('').split('').forEach((ch, c) => { chars[move(c)] = ch; });
  check({ N, rows: Array.from({ length: N }, (_, r) => chars.slice(r * N, r * N + N).join('')),
    evidence: input.evidence.map(e => e.kind === 'clue' ? { ...e, cell: move(e.cell) } : e), target: { cell: move(4), value: 0 } });
}
const branch = Certificate.createBranch(Core.parseRows(6, input.rows));
const prefix = { kind: 'bound', id: 1, bound: { cells: [24, 25, 26], side: 'max', value: 2 }, rule: { type: 'source', from: [{ kind: 'triple', cells: [24, 25, 26] }] } };
branch.apply(prefix);
const rebased = { ...proof, root: { ...proof.root, steps: [prefix, ...branch.rebase(proof.root.steps)] } };
assert(P.verifyProof(rebased).ok); assert(P.renderProofHtml(rebased).includes('结论 2b'));
const variables = [4, 5, 8, 9, 10, 14, 16, 17, 20, 21, 22];
const established = new Map(proof.root.steps.filter(s => s.kind === 'bound').map(s => [s.id, s.bound]));
const info = Count.inspectDeficitCover(proof.root.steps.at(-1).rule,
  { N: 6, triple: true, clues: [{ cell: 11, value: 1 }, { cell: 15, value: 4 }], adj: Core.buildAdj(6) }, Core.parseRows(6, input.rows), established);
let witnesses = 0;
for (let mask = 0; mask < 1 << variables.length; mask++) {
  const board = new Uint8Array(36); [1, 3, 7, 12].forEach(c => { board[c] = 1; });
  variables.forEach((c, i) => { board[c] = mask >> i & 1; });
  if ([4, 5, 10, 16, 17].reduce((n, c) => n + board[c], 0) !== 1 ||
      [8, 9, 10, 14, 16, 20, 21, 22].reduce((n, c) => n + board[c], 0) !== 4 || !E.checkConstraint({ kind: 'triple' }, board, 6)) continue;
  witnesses++; assert.equal(board[4], 0);
  const left = info.cells.reduce((n, c) => n + board[c], 0), right = info.outside.reduce((n, c) => n + board[c], 0);
  assert(left <= info.source.value); assert.equal(info.source.value - left, right);
  if (left === info.source.value) {
    for (const p of info.parts) assert.equal(p.cells.reduce((n, c) => n + board[c], 0), p.value);
    for (const t of info.saturation) for (const c of t.cells) assert.equal(board[c], t.val);
  }
  for (const r of info.routes) if (board[r.start]) for (const t of r.trace) for (const c of t.cells) assert.equal(board[c], t.val);
}
assert.equal(witnesses, 22);
console.log('PASS: deficit cover, rotations/translations, scoped rebase, 22 models, forged certificates rejected');
