'use strict';
const assert = require('node:assert/strict'), P = require('./prover'), C = require('./count_bounds'), Core = require('./proof_core'), E = require('./engine'), Certificate = require('./proof_certificate');
const input = { N: 6, rows: ['2F4F..', '3F...1', 'F4.4..', '......', '......', '2.....'],
  evidence: [{ kind: 'clue', cell: 11, value: 1 }, { kind: 'clue', cell: 15, value: 4 }, { kind: 'triple' }], target: { cell: 4, value: 0 } };
const copy = p => JSON.parse(JSON.stringify(p));
function check(i) {
  const result = P.proveHint(i, { alternatives: true }); assert(result.ok, result.error);
  const p = result.proof; assert(P.verifyProof(p).ok); assert.equal(p.mode, 'direct'); assert.equal(p.root.assume, null);
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-local-relay');
  assert.deepEqual(P.proofComplexity(p), { steps: 5, branches: 0 });
  const text = P.renderProofText(p), html = P.renderProofHtml(p);
  assert(!/反证|假设|分类|缺额|饱和|达到上界|[A-Z]\s*[+≤≥=]/.test(text));
  assert.equal((html.match(/class="pstep plocal-group"/g) || []).length, 2);
  assert.equal((html.match(/class="pstep plocal-unit"/g) || []).length, 1);
  assert.equal((html.match(/class="pstep plocal-cover"/g) || []).length, 2);
  return p;
}
const proof = check(input), rule = proof.root.steps.at(-1).rule;
assert.equal(P.hasOneStepProof(input), false);
for (const row of ['..F...', '....F.']) {
  const i = { ...input, rows: [...input.rows.slice(0, 3), row, ...input.rows.slice(4)] };
  const baseline = P.proveHint(i); assert(baseline.ok, baseline.error);
  const ctx = { ...baseline.proof, adj: Core.buildAdj(6) };
  const root = C.proveLocalRelay(ctx, Core.parseRows(6, i.rows), i.target); assert(root);
  const p = { ...baseline.proof, mode: 'direct', root }; assert(P.verifyProof(p).ok);
  const detail = C.inspectLocalRelay(root.steps[0].rule, ctx, Core.parseRows(6, i.rows));
  assert.equal(detail.source.need, 3);
  assert(!/反证|假设|饱和/.test(P.renderProofText(p)));
}
assert.deepEqual(rule.cover.group.bound.cells, [10, 14, 16]);
const child = rule.cover.routes.find(r => r.cover);
assert.equal(child.start, 14); assert.deepEqual(child.cover.group.bound.cells, [9, 10, 16]);
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.steps.at(-1).rule.cover.group.bound.value = 2; },
  p => { p.root.steps.at(-1).rule.cover.routes.pop(); },
  p => { p.root.steps.at(-1).rule.cover.routes.find(r => r.cover).units[0].val = 1; },
  p => { p.root.steps.at(-1).rule.cover.routes.find(r => r.cover).cover.group.bound.cells = [8, 10, 16]; },
  p => { p.root.steps.at(-1).rule.cover.routes.find(r => r.cover).cover.routes[0].trace = []; },
  p => { p.root.steps.at(-1).conclusions[0].val = 1; },
]) { const p = copy(proof); mutate(p); assert(!P.verifyProof(p).ok); }
let rotated = input;
for (let turn = 0; turn < 4; turn++) {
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
branch.apply(prefix); const appended = { ...proof, root: { ...proof.root, steps: [prefix, ...branch.rebase(proof.root.steps)] } };
assert(P.verifyProof(appended).ok); assert(P.renderProofText(appended).includes('结论 2'));
const vars = [4, 5, 8, 9, 10, 14, 16, 17, 20, 21, 22]; let models = 0;
function inspectModel(node, board) {
  assert(node.group.bound.cells.reduce((n, c) => n + board[c], 0) >= node.group.bound.value);
  for (const r of node.routes) if (board[r.start]) {
    for (const t of r.trace || r.units) for (const c of t.cells) assert.equal(board[c], t.val);
    if (r.cover) inspectModel(r.cover, board);
  }
}
for (let mask = 0; mask < 1 << vars.length; mask++) {
  const board = new Uint8Array(36); [1, 3, 7, 12].forEach(c => { board[c] = 1; }); vars.forEach((c, i) => { board[c] = mask >> i & 1; });
  if ([4, 5, 10, 16, 17].reduce((n, c) => n + board[c], 0) !== 1 || [8, 9, 10, 14, 16, 20, 21, 22].reduce((n, c) => n + board[c], 0) !== 4 || !E.checkConstraint({ kind: 'triple' }, board, 6)) continue;
  models++; inspectModel(rule.cover, board); assert.equal(board[4], 0);
}
assert.equal(models, 22);
console.log('PASS: local group relay, 5 cards/0 branches, rotations/translations, scoped certificates, all 22 models');
