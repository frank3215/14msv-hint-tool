'use strict';
const assert = require('node:assert/strict');
const P = require('./prover'), Count = require('./count_bounds'), Core = require('./proof_core'), E = require('./engine');
const input = { N: 6, rows: ['.2..F?', '.?23?3', '.F?1FF', '..22?4', '..33FF', '.3FF4F'],
  evidence: [{ kind: 'clue', cell: 31, value: 3 }, { kind: 'triple' }], target: { cell: 18, value: 0 } };
const copy = p => JSON.parse(JSON.stringify(p));
function check(input) {
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  const p = result.proof;
  assert(P.verifyProof(p).ok);
  assert.equal(p.mode, 'direct');
  assert.equal(p.root.assume, null);
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-pack-exclusion');
  assert.equal(P.proofComplexity(p).branches, 0);
  const text = P.renderProofText(p);
  assert.match(text, /至少一个候选组全为雷/);
  assert(!/假设|反证|分类|取整|除以/.test(text));
  assert.match(P.renderProofHtml(p), /ptriple-pack/);
  return p;
}
const proof = check(input);
assert(P.hasOneStepProof(input));
assert.deepEqual(P.proofComplexity(proof), { steps: 1, branches: 0 });
assert.deepEqual(proof.root.steps[0].rule.groups.map(g => g.group), [[24, 30], [25]]);
let rotated = input;
for (let turn = 0; turn < 4; turn++) {
  check(rotated);
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  rotated.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  rotated = { ...rotated, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotated.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...rotated.target, cell: rotate(rotated.target.cell) } };
}
for (const [N, dr, dc] of [[7, 0, 1], [8, 1, 2]]) {
  const cells = Array(N * N).fill('?'), move = i => (Math.floor(i / 6) + dr) * N + i % 6 + dc;
  input.rows.join('').split('').forEach((ch, i) => { cells[move(i)] = ch; });
  check({ N, rows: Array.from({ length: N }, (_, r) => cells.slice(r * N, r * N + N).join('')),
    evidence: [{ kind: 'clue', cell: move(31), value: 3 }, { kind: 'triple' }], target: { cell: move(18), value: 0 } });
}
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.steps[0].rule.groups.pop(); },
  p => { p.root.steps[0].rule.groups[1] = copy(p.root.steps[0].rule.groups[0]); },
  p => { p.root.steps[0].rule.groups[0].group = [24, 25]; },
  p => { p.root.steps[0].rule.groups[0].cells = [18, 24, 31]; },
  p => { p.rows[5] = '.3?F4F'; p.facts[32] = 0; },
  p => { p.root.steps[0].conclusions[0].cell = 19; },
]) {
  const forged = copy(proof); mutate(forged); assert(!P.verifyProof(forged).ok);
}
// Three disjoint two-cell groups; no fixed pair count or known anchor is required.
const groups = [{ group: [17, 22], cells: [12, 17, 22] }, { group: [18, 24], cells: [12, 18, 24] },
  { group: [16, 20], cells: [12, 16, 20] }];
const cells = groups.flatMap(g => g.group).sort((a, b) => a - b), st = new Int8Array(25).fill(-1);
const rule = { type: 'triple-pack-exclusion', target: 12, from: { kind: 'bound', id: 1 }, groups };
const facts = new Map([[1, { cells, side: 'min', value: 4 }]]);
const ctx = { N: 5, triple: true };
const info = Count.inspectTriplePack(rule, ctx, st, facts);
assert(info); assert.equal(info.capacity, 3);
assert(!Count.inspectTriplePack(rule, ctx, st, new Map([[1, { cells, side: 'min', value: 3 }]])));
for (let mask = 0; mask < 128; mask++) {
  const board = new Uint8Array(25);
  [...cells, 12].forEach((c, i) => { board[c] = (mask >> i) & 1; });
  if (cells.reduce((sum, c) => sum + board[c], 0) >= 4 && E.checkConstraint({ kind: 'triple' }, board, 5))
    assert.equal(board[12], 0);
}
// Ungrouped cells contribute their full capacity; they cannot be silently dropped.
const withOutside = new Map([[1, { cells: [0, ...cells], side: 'min', value: 4 }]]);
assert(!Count.inspectTriplePack(rule, ctx, st, withOutside));
// Symbolic references survive append/replay alongside earlier proof facts.
const Certificate = require('./proof_certificate'), branch = Certificate.createBranch(Core.parseRows(6, input.rows));
const prefix = { kind: 'bound', id: 1, bound: { cells: [2, 3], side: 'max', value: 1 },
  rule: { type: 'source', from: [{ kind: 'triple', cells: [2, 3, 4] }] } };
branch.apply(prefix);
const source = { kind: 'bound', id: 1, bound: { cells: [24, 25, 30], side: 'min', value: 2 },
  rule: { type: 'remainder', from: [{ kind: 'clue', cell: 31, side: 'min' }] } };
const geometric = copy(proof.root.steps[0]); geometric.rule.from = { kind: 'bound', id: 1 };
const replay = { ...proof, root: { ...proof.root, steps: [prefix, ...branch.rebase([source, geometric])] } };
assert.equal(replay.root.steps.at(-1).rule.from.id, 2);
assert(P.verifyProof(replay).ok);
console.log('PASS: 候选全雷组抽屉覆盖、旋转平移、三组泛化、容量边界、引用接力及伪造拒绝');
const cliqueInput = { N: 6, rows: ['...F4F', 'F..F..', '.4.4?1', '?2FF3?', '?35F?F', '?FF2?.'],
  evidence: [{ kind: 'clue', cell: 13, value: 4 }, { kind: 'triple' }], target: { cell: 0, value: 0 } };
function cliqueCheck(input) {
  const result = P.proveHint(input); assert(result.ok, result.error);
  const p = result.proof;
  assert.equal(p.mode, 'direct');
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-clique-exclusion');
  assert.deepEqual(P.proofComplexity(p), { steps: 1, branches: 0 });
  assert(P.verifyProof(p).ok);
  assert(!/反证|假设|分类|取整|三连关系：/.test(P.renderProofText(p)));
  assert.match(P.renderProofHtml(p), /ptriple-clique/);
  return p;
}
const cliqueProof = cliqueCheck(cliqueInput);
assert(P.hasOneStepProof(cliqueInput));
assert.deepEqual(cliqueProof.root.steps[0].rule.groups.map(g => g.group), [[12], [7, 14]]);
assert.deepEqual(cliqueProof.root.steps[0].rule.cliques, [[7, 8, 14]]);
let rotatedClique = cliqueInput;
for (let turn = 0; turn < 4; turn++) {
  cliqueCheck(rotatedClique);
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  rotatedClique.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  rotatedClique = { ...rotatedClique, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotatedClique.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...rotatedClique.target, cell: rotate(rotatedClique.target.cell) } };
}
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.steps[0].rule.edges.pop(); },
  p => { p.root.steps[0].rule.cliques[0].pop(); },
  p => { p.root.steps[0].rule.cliques.push([7]); },
  p => { p.root.steps[0].rule.groups.pop(); },
  p => { p.root.steps[0].rule.edges[0].cells = [7, 8, 10]; },
]) {
  const forged = copy(cliqueProof); mutate(forged); assert(!P.verifyProof(forged).ok);
}
// Exhaustively check all assignments of the four variable cells in the local
// certificate, holding its native anchors fixed and its source budget at two.
for (let mask = 0; mask < 32; mask++) {
  const board = new Uint8Array(36); [6, 9, 20].forEach(c => { board[c] = 1; });
  [0, 7, 8, 12, 14].forEach((c, i) => { board[c] = (mask >> i) & 1; });
  if ([7, 8, 12, 14].reduce((sum, c) => sum + board[c], 0) >= 2 && E.checkConstraint({ kind: 'triple' }, board, 6)) assert.equal(board[0], 0);
}
console.log('PASS: 雷位互斥组合覆盖、旋转、一步判定、穷举核对及伪造拒绝');
const coverInput = { N: 6, rows: ['.?????', '..11.F', '..3.5F', '.F3FF?', '...5..', '......'],
  evidence: [{ kind: 'clue', cell: 27, value: 5 }, { kind: 'triple' }], target: { cell: 31, value: 0 } };
const cover = P.proveHint(coverInput); assert(cover.ok, cover.error);
assert.deepEqual(P.proofComplexity(cover.proof), { steps: 1, branches: 0 });
assert.equal(cover.proof.root.steps[0].rule.type, 'triple-clique-exclusion');
assert.deepEqual(cover.proof.root.steps[0].rule.groups.map(g => g.group), [[26], [32, 33]]);
assert(P.verifyProof(cover.proof).ok);
assert(!/反证|分类|取整|三连关系：/.test(P.renderProofText(cover.proof)));
assert(P.renderProofHtml(cover.proof).length);
let rotatedCover = coverInput;
for (let turn = 0; turn < 4; turn++) {
  const p = P.proveHint(rotatedCover); assert(p.ok, p.error);
  assert.deepEqual(P.proofComplexity(p.proof), { steps: 1, branches: 0 });
  assert(P.verifyProof(p.proof).ok);
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  rotatedCover.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  rotatedCover = { ...rotatedCover, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotatedCover.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...rotatedCover.target, cell: rotate(rotatedCover.target.cell) } };
}
console.log('PASS: 11564 双组几何覆盖优先于中间雷格接力，四向旋转均一步');
const absorbInput = { N: 6, rows: ['2.....', '......', '.4....', '.2?F..', '223...', '.F2...'],
  evidence: [{ kind: 'clue', cell: 13, value: 4 }, { kind: 'triple' }], target: { cell: 2, value: 0 } };
function absorbCheck(input) {
  const result = P.proveHint(input); assert(result.ok, result.error);
  const p = result.proof; assert.equal(p.mode, 'direct');
  assert.equal(P.proofComplexity(p).branches, 0);
  assert(p.root.steps.every(s => s.kind === 'bound' || s.kind === 'derive'));
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-forward-exclusion');
  assert(p.root.steps.at(-1).rule.routes.every(r => r.trace.length));
  assert(P.verifyProof(p).ok);
  assert(!/反证|假设|分类|取整|三连关系：/.test(P.renderProofText(p)));
  assert.match(P.renderProofHtml(p), /ptriple-forward/);
  assert(!/临时计算条件|未填满/.test(P.renderProofHtml(p)));
  return p;
}
const absorbed = absorbCheck(absorbInput);
assert.deepEqual(P.proofComplexity(absorbed), { steps: 3, branches: 0 });
assert.deepEqual(absorbed.root.steps.at(-1).rule.routes.map(r => r.start), [6, 7, 14]);
for (const mutate of [
  p => { p.root.steps.at(-1).rule.routes[0].trace[0].val = 1; },
  p => { p.root.steps.at(-1).rule.routes[0].start = 14; },
  p => { p.root.steps.at(-1).rule.routes.pop(); },
  p => { p.root.steps.at(-1).rule.routes[0].trace = []; },
  p => { p.root.steps.at(-1).rule.routes[0].trace[0].ref.cells = [6, 7, 18]; },
]) {
  const forged = copy(absorbed); mutate(forged); assert(!P.verifyProof(forged).ok);
}
let rotatedAbsorb = absorbInput;
for (let turn = 0; turn < 4; turn++) {
  absorbCheck(rotatedAbsorb);
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  rotatedAbsorb.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  rotatedAbsorb = { ...rotatedAbsorb, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotatedAbsorb.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...rotatedAbsorb.target, cell: rotate(rotatedAbsorb.target.cell) } };
}
console.log('PASS: 8681 容量吸收接力、独立校验、旋转与伪造拒绝');
