'use strict';
const assert = require('node:assert/strict');
const E = require('./engine'), Count = require('./count_bounds'), P = require('./prover');
const copy = obj => JSON.parse(JSON.stringify(obj));
const evidence = [{ kind: 'clue', cell: 12, value: 4 }, { kind: 'triple' }];
const rows = ['..2..', '..2.?', '.344.', '.....', '.....'];
const input = { N: 5, rows, evidence, target: { cell: 6, value: 1 } };
function direct(input) {
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.root.assume, null);
  assert(P.verifyProof(result.proof).ok);
  assert.equal(P.proofComplexity(result.proof).branches, 0);
  assert(result.proof.root.steps.every(s => s.kind === 'bound' || s.kind === 'derive'));
  assert(!/反证|分类|假设/.test(P.renderProofText(result.proof)));
  assert(P.renderProofHtml(result.proof).length > 0);
  return result.proof;
}
const proof = direct(input);
assert.deepEqual(P.proofComplexity(proof), { steps: 1, branches: 0 });
assert(proof.root.steps.some(s => JSON.stringify(s.bound) === JSON.stringify({ cells: [16, 17, 18], side: 'max', value: 2 })));
assert(proof.root.steps.at(-1).conclusions.some(c => c.cell === 6 && c.val === 1));
assert.match(P.renderProofText(proof), /上界之和/);
// Rotation changes which row/column supplies the cap; no fixed offsets or clue values.
let current = input;
for (let turn = 0; turn < 4; turn++) {
  direct(current);
  const rotate = i => (i % 5) * 5 + 4 - Math.floor(i / 5);
  const cells = Array(25);
  current.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  current = { ...current, rows: Array.from({ length: 5 }, (_, r) => cells.slice(r * 5, r * 5 + 5).join('')),
    evidence: current.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...current.target, cell: rotate(current.target.cell) } };
}
// Two disjoint triple caps can be added; a flag is deducted from its cap.
for (const rows of [['...', '.6.', '...'], ['F..', '.6.', '...']]) {
  const p = direct({ N: 3, rows, evidence: [{ kind: 'clue', cell: 4, value: 6 }, { kind: 'triple' }],
    target: { cell: 3, value: 1 } });
  assert(p.root.steps.some(s => s.rule.type === 'sum'));
  if (rows[0][0] === 'F') assert.match(P.renderProofText(p), /扣去 1 颗已知雷/);
}
// Bound sources are mechanically reconstructed, including both diagonal directions.
for (const cells of E.tripleBlocks(3)) for (let mask = 0; mask < 27; mask++) {
  const st = new Int8Array(9).fill(-1);
  let m = mask;
  for (const c of cells) { st[c] = [-1, 0, 1][m % 3]; m = Math.floor(m / 3); }
  const bound = Count.read({ kind: 'triple', cells }, { N: 3, triple: true }, st, new Map());
  if (!bound) continue;
  for (let board = 0; board < 512; board++) {
    const bits = Array.from({ length: 9 }, (_, i) => (board >> i) & 1);
    if (st.some((v, i) => v !== -1 && v !== bits[i]) || !E.checkConstraint({ kind: 'triple' }, bits, 3)) continue;
    assert(bound.cells.reduce((sum, c) => sum + bits[c], 0) <= bound.value);
  }
}
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.steps[0].rule.from[0].cells = [15, 17, 18]; },
  p => { p.root.steps[0].bound.value = 1; },
  p => { p.root.steps[1].rule.from[1].id = 2; },
  p => { p.root.steps[1].bound.cells.push(9); },
]) {
  const forged = copy(proof); mutate(forged); assert(!P.verifyProof(forged).ok);
}
const weak = P.proveHint({ ...input, rows: ['..2..', '..2.?', '.334.', '.....', '.....'],
  evidence: [{ kind: 'clue', cell: 12, value: 3 }, { kind: 'triple' }] });
assert(!weak.ok, 'capacity must be saturated before individual mines are claimed');
// 9035: the shared cell is counted twice by two triple caps. The clue
// supplies a lower bound on their exclusive cells; integer division forces 0.
const overlapInput = { N: 6, rows: ['......', '.....3', '......', '......', '......', '....4.'],
  evidence: [{ kind: 'clue', cell: 34, value: 4 }, { kind: 'triple' }], target: { cell: 21, value: 0 } };
const overlap = direct(overlapInput);
assert.deepEqual(P.proofComplexity(overlap), { steps: 3, branches: 0 });
assert.equal(overlap.root.steps.at(-1).rule.type, 'triple-forward-exclusion');
assert(overlap.root.steps.some(s => s.bound?.side === 'exact'));
assert.match(P.renderProofText(overlap), /每个候选有雷/);
assert(!/取整|除以|反证|假设/.test(P.renderProofText(overlap)));
// The previous arithmetic argument remains independently supported as well.
const ctx = { N: 6, clues: [{ cell: 34, value: 4 }], triple: true,
  adj: require('./proof_core').buildAdj(6) };
const arithmetic = { ...overlap, root: Count.prove(ctx, P.parseRows(6, overlapInput.rows), overlapInput.target) };
assert.equal(arithmetic.root.steps.at(-1).rule.type, 'intersection');
assert(P.verifyProof(arithmetic).ok);
assert.match(P.renderProofText(arithmetic), /2 \+ 2 − 3 = 1/);
let rotated = overlapInput;
for (let turn = 0; turn < 4; turn++) {
  direct(rotated);
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  rotated.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  rotated = { ...rotated, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotated.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...rotated.target, cell: rotate(rotated.target.cell) } };
}
// Translate onto a larger board while keeping the original boundary safe.
for (const [N, dr, dc] of [[7, 0, 1], [8, 1, 2]]) {
  const cells = Array(N * N).fill('?'), move = i => (Math.floor(i / 6) + dr) * N + i % 6 + dc;
  overlapInput.rows.join('').split('').forEach((ch, i) => { cells[move(i)] = ch; });
  direct({ N, rows: Array.from({ length: N }, (_, r) => cells.slice(r * N, r * N + N).join('')),
    evidence: [{ kind: 'clue', cell: move(34), value: 4 }, { kind: 'triple' }], target: { cell: move(21), value: 0 } });
}
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.steps.at(-1).rule.from[1] = copy(p.root.steps.at(-1).rule.from[0]); },
  p => { p.root.steps[2].bound.value = 4; },
  p => { p.root.steps.at(-1).bound.cells = [20]; p.root.steps.at(-1).conclusions = [{ cell: 20, val: 0 }]; },
  p => { p.root.steps[0].rule.from[0].cells = [21, 27, 35]; },
]) {
  const forged = copy(arithmetic); mutate(forged); assert(!P.verifyProof(forged).ok);
}
for (const mutate of [
  p => { p.triple = false; },
  p => { p.root.steps.at(-1).rule.routes.pop(); },
  p => { p.root.steps.at(-1).rule.routes[1] = copy(p.root.steps.at(-1).rule.routes[0]); },
  p => { p.root.steps.at(-1).rule.routes[0].start = 32; },
  p => { p.root.steps.at(-1).rule.routes[0].trace = []; },
  p => { p.root.steps.at(-1).rule.from.id = 1; },
  p => { p.root.steps[2].bound.value = 0; },
]) {
  const forged = copy(overlap); mutate(forged); assert(!P.verifyProof(forged).ok);
}
// Appending this geometric plan preserves its group references and scope.
const Certificate = require('./proof_certificate');
const branch = Certificate.createBranch(P.parseRows(6, overlapInput.rows));
const prefix = { kind: 'bound', id: 1, bound: { cells: [0, 1, 2], side: 'max', value: 2 },
  rule: { type: 'source', from: [{ kind: 'triple', cells: [0, 1, 2] }] } };
branch.apply(prefix);
const rebased = { ...overlap, root: { ...overlap.root, steps: [prefix, ...branch.rebase(overlap.root.steps)] } };
assert.equal(rebased.root.steps.at(-1).rule.from.id, overlap.root.steps.at(-1).rule.from.id + 1);
assert(P.verifyProof(rebased).ok);
// When anchors are already present, the same geometry needs only two steps.
const anchored = direct({ ...overlapInput, rows: [...overlapInput.rows.slice(0, 5), '...F4F'] });
assert.deepEqual(P.proofComplexity(anchored), { steps: 2, branches: 0 });
assert.equal(anchored.root.steps.at(-1).rule.type, 'triple-group-exclusion');
// Coverage is existential over any size of group, not hard-coded to a pair.
const groupState = new Int8Array(25).fill(-1);
[0, 2, 4].forEach(c => { groupState[c] = 1; });
const groupFacts = new Map([[1, { cells: [6, 7, 8], side: 'min', value: 1 }]]);
const groupRule = { type: 'triple-group-exclusion', target: 12, from: { kind: 'bound', id: 1 },
  links: [{ cell: 6, anchor: 0, cells: [0, 6, 12] }, { cell: 7, anchor: 2, cells: [2, 7, 12] },
    { cell: 8, anchor: 4, cells: [4, 8, 12] }] };
assert(Count.inspectTripleCover(groupRule, { N: 5, triple: true }, groupState, groupFacts));
assert(!Count.inspectTripleCover({ ...groupRule, links: groupRule.links.slice(0, 2) },
  { N: 5, triple: true }, groupState, groupFacts));
for (let assignment = 0; assignment < 16; assignment++) {
  const board = new Uint8Array(25); [0, 2, 4].forEach(c => { board[c] = 1; });
  [6, 7, 8, 12].forEach((c, i) => { board[c] = (assignment >> i) & 1; });
  if ([6, 7, 8].some(c => board[c]) && E.checkConstraint({ kind: 'triple' }, board, 5)) assert.equal(board[12], 0);
}
assert(!P.proveHint({ ...overlapInput, rows: ['......', '.....3', '......', '......', '......', '....3.'],
  evidence: [{ kind: 'clue', cell: 34, value: 3 }, { kind: 'triple' }] }).ok);
console.log('PASS: [T] 三连覆盖、引用接力、直接计数、共有区重计、旋转平移、已知旗、多组相加及伪造拒绝');
// 7998: a triple cap on the complementary pair establishes the mine group
// before geometric coverage; neither candidate itself needs to be forced.
const capacityInput = { N: 6, rows: ['...F4F', '...F..', '.4.4?1', '...F3?', '......', '......'],
  evidence: [{ kind: 'clue', cell: 15, value: 4 }, { kind: 'triple' }], target: { cell: 19, value: 0 } };
const capacityProof = direct(capacityInput);
assert.deepEqual(P.proofComplexity(capacityProof), { steps: 3, branches: 0 });
assert.equal(capacityProof.root.steps.at(-1).rule.type, 'triple-group-exclusion');
assert.deepEqual(capacityProof.root.steps[0].bound, { cells: [8, 10], side: 'max', value: 1 });
assert.deepEqual(capacityProof.root.steps[1].bound, { cells: [14, 20], side: 'min', value: 1 });
assert(!/取整|除以/.test(P.renderProofText(capacityProof)));
let shiftedCapacity = capacityInput;
for (let turn = 0; turn < 4; turn++) {
  const p = direct(shiftedCapacity);
  assert.equal(p.root.steps.at(-1).rule.type, 'triple-group-exclusion');
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  shiftedCapacity.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  shiftedCapacity = { ...shiftedCapacity, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: shiftedCapacity.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...shiftedCapacity.target, cell: rotate(shiftedCapacity.target.cell) } };
}
for (const mutate of [
  p => { p.root.steps[0].bound.value = 0; },
  p => { p.root.steps[1].rule.from[1].id = 2; },
  p => { p.root.steps[2].rule.links.pop(); },
]) {
  const forged = copy(capacityProof); mutate(forged); assert(!P.verifyProof(forged).ok);
}
console.log('PASS: 7998 区域上界衔接必含雷格组与几何覆盖、旋转和伪造拒绝');
const mineInput = { N: 6, rows: ['2..F4F', 'F..F..', '.4.4?1', '?2FF3?', '?35F?F', '?FF2?.'],
  evidence: [{ kind: 'clue', cell: 13, value: 4 }, { kind: 'triple' }], target: { cell: 12, value: 1 } };
const mineProof = direct(mineInput);
assert.deepEqual(P.proofComplexity(mineProof), { steps: 2, branches: 0 });
assert.equal(mineProof.root.steps[0].rule.type, 'clique');
assert.deepEqual(mineProof.root.steps[0].bound, { cells: [7, 8, 14], side: 'max', value: 1 });
assert.match(P.renderProofHtml(mineProof), /pclique-count/);
for (const mutate of [
  p => { p.root.steps[0].rule.from.pop(); },
  p => { p.root.steps[0].bound.value = 0; },
  p => { p.root.steps[0].rule.from[1].cells = [7, 14, 22]; },
  p => { p.triple = false; },
]) {
  const forged = copy(mineProof); mutate(forged); assert(!P.verifyProof(forged).ok);
}
let rotatedMine = mineInput;
for (let turn = 0; turn < 4; turn++) {
  const p = direct(rotatedMine); assert.equal(p.root.steps[0].rule.type, 'clique');
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  rotatedMine.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  rotatedMine = { ...rotatedMine, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: rotatedMine.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...rotatedMine.target, cell: rotate(rotatedMine.target.cell) } };
}
console.log('PASS: 三格互斥至多一雷、两步扣数、固定字母算式、旋转和伪造拒绝');
// Exercise the general count entry directly, bypassing the specialised
// tripleGeometry tactic. Rotate and translate onto several larger boards.
let genericCases = 0;
let base = mineInput;
for (let turn = 0; turn < 4; turn++) {
  for (const [N, dr, dc] of [[6, 0, 0], [7, 0, 1], [7, 1, 0], [8, 1, 2], [9, 2, 1]]) {
    const cells = Array(N * N).fill('?'), move = i => (Math.floor(i / 6) + dr) * N + i % 6 + dc;
    base.rows.join('').split('').forEach((ch, i) => { cells[move(i)] = ch; });
    const rows = Array.from({ length: N }, (_, r) => cells.slice(r * N, r * N + N).join(''));
    const target = { cell: move(base.target.cell), value: 1 }, clues = base.evidence.filter(e => e.kind === 'clue').map(e => ({ cell: move(e.cell), value: e.value }));
    const ctx = { N, clues, triple: true, adj: require('./proof_core').buildAdj(N) };
    const result = P.proveHint({ N, rows, evidence: [...clues.map(c => ({ kind: 'clue', ...c })), { kind: 'triple' }], target });
    assert(result.ok, result.error);
    const root = Count.prove(ctx, P.parseRows(N, rows), target);
    assert(root?.direct, 'generic count entry must discover the bound without its target-specific shortcut');
    assert(root.steps.some(s => s.rule.type === 'clique'));
    const proof = { ...result.proof, root };
    assert(P.verifyProof(proof).ok);
    assert(P.renderProofHtml(proof).length);
    genericCases++;
  }
  const rotate = i => (i % 6) * 6 + 5 - Math.floor(i / 6), cells = Array(36);
  base.rows.join('').split('').forEach((ch, i) => { cells[rotate(i)] = ch; });
  base = { ...base, rows: Array.from({ length: 6 }, (_, r) => cells.slice(r * 6, r * 6 + 6).join('')),
    evidence: base.evidence.map(e => e.kind === 'clue' ? { ...e, cell: rotate(e.cell) } : e),
    target: { ...base.target, cell: rotate(base.target.cell) } };
}
// Multiple clue sources enter the same generic propagation pool.
for (const extras of [[0], [4], [0, 4, 15]]) {
  const clues = [13, ...extras].map(cell => ({ cell, value: E.clueValue(mineInput.rows[Math.floor(cell / 6)][cell % 6]) }));
  const result = P.proveHint({ ...mineInput, evidence: [...clues.map(c => ({ kind: 'clue', ...c })), { kind: 'triple' }] });
  assert(result.ok, result.error);
  const root = Count.prove({ N: 6, clues, triple: true, adj: require('./proof_core').buildAdj(6) }, P.parseRows(6, mineInput.rows), mineInput.target);
  assert(root?.direct);
  assert(P.verifyProof({ ...result.proof, root }).ok);
  assert(P.renderProofHtml({ ...result.proof, root }).length);
  genericCases++;
}
console.log('PASS: 公共计数入口发现互斥上界，' + genericCases + ' 个旋转/尺寸/平移/多线索组合均已校验');
