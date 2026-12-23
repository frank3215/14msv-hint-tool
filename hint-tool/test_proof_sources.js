'use strict';
const assert = require('node:assert/strict');
const P = require('./prover.js');
const E = require('./engine.js');
const I = require('./ihs.js');
const Core = require('./proof_core.js');
const clue = (cell, value) => ({ kind: 'clue', cell, value });
const total = value => ({ kind: 'total', value });
const input = (rows, cell, value, evidence, mode) => ({ N: rows.length, rows, target: { cell, value }, evidence, ...mode });
function prove(x) {
  const r = P.proveHint(x);
  assert.ok(r.ok, r.error);
  assert.deepEqual(P.verifyProof(r.proof), { ok: true, errors: [] });
  return r.proof;
}
function reject(p) { assert.equal(P.verifyProof(p).ok, false); }
const one = input(['.?','??'], 0, 0, [total(0), total(0)]);
assert.equal(prove(one).total, 0);
for (const pair of [[1, 0], [0, 1]]) assert.match(P.proveHint({ ...one, evidence: pair.map(total) }).error, /总雷数冲突/);
for (const value of [undefined, null, '', '0', NaN, -1, 5, 0.5]) {
  assert.match(P.proveHint({ ...one, evidence: [total(value)] }).error, /总雷数/);
}
assert.equal(P.proveHint({ ...one, evidence: [] }).ok, false);

function render(p) { return [P.renderProofHtml(p), P.renderProofText(p)]; }
for (const local of [true, false]) for (const value of [0, 1]) {
  const evidence = local ? [clue(0, value)] : [total(value)];
  const unit = prove(input([(local ? value : '?') + '.', '??'], 1, value, evidence));
  const type = local ? 'clue' : 'total';
  assert.equal(unit.root.steps[0].rule.type, type + '-unit');
  const conflict = { ...unit, mode: 'refutation', root: {
    assume: { cell: 1, val: 1 - value }, steps: [], conflict: {
      type: type + '-conflict', ...(local ? { clue: unit.clues[0] } : { total: value }),
      kind: value ? 'too-few' : 'too-many', m: 1 - value, u: 0,
    },
  } };
  for (const p of [unit, conflict]) {
    assert.ok(P.verifyProof(p).ok);
    const expected = render(p);
    assert.doesNotMatch(expected.join(''), /undefined|NaN|还需 -/);
    for (const change of [r => r.m = 7, r => r.u = 8, r => { delete r.m; delete r.u; }]) {
      const q = structuredClone(p);
      change(q.root.conflict || q.root.steps[0].rule);
      assert.ok(P.verifyProof(q).ok);
      assert.deepEqual(render(q), expected);
    }
    reject({ ...p, ...(local ? { clues: [] } : { total: null }) });
    const bad = structuredClone(p);
    if (bad.root.conflict) bad.root.conflict.kind = value ? 'too-many' : 'too-few';
    else bad.root.steps[0].conclusions[0].val = 1 - value;
    reject(bad);
  }
}

// A preceding local deduction changes the total. The refutation also counts its assumption.
const chained = prove(input(['1.?','???','??.'], 8, 0, [clue(0, 1), total(1)]));
const first = { kind: 'derive', rule: { type: 'clue-unit', mode: 'all-mine', clue: chained.clues[0] },
  conclusions: [{ cell: 1, val: 1 }] };
const last = { kind: 'derive', rule: { type: 'total-unit', mode: 'all-safe', total: 1 },
  conclusions: [{ cell: 8, val: 0 }] };
const direct = { ...chained, mode: 'direct', root: { direct: true, steps: [first, last] } };
assert.ok(P.verifyProof(direct).ok);
assert.match(P.renderProofHtml(direct), /扣掉 1 颗已知雷，还剩 0/);
assert.match(P.renderProofText(direct), /盘面已有 1 颗雷/);
const indirect = { ...chained, mode: 'refutation', root: { assume: { cell: 8, val: 1 }, steps: [first],
  conflict: { type: 'total-conflict', kind: 'too-many', total: 1 } } };
assert.ok(P.verifyProof(indirect).ok);
for (const s of render(indirect)) assert.match(s, /盘面已确定有 2 颗雷，超过总雷数/);

// Independently enumerate the two edge rings. Off-board positions are gaps.
const wall = { wall: true };
const rows = ['.a..','....','....','..a.'];
const sources = [clue(1, 11), clue(14, 11), total(4)];
const forced = input(rows, 3, 0, sources, wall);
const assignments = [0, 0, 0, 0, 0];
for (let mask = 0; mask < (1 << 16); mask++) {
  const mine = c => c !== null && Boolean(mask & (1 << c));
  if (mine(1) || mine(14)) continue;
  const validRing = ring => ring.filter(mine).length === 2 &&
    !ring.some((c, i) => mine(c) && mine(ring[(i + 1) % 8]));
  const ok = [validRing([null,null,null,2,6,5,4,0]), validRing([9,10,11,15,null,null,null,13]),
    mask.toString(2).replace(/0/g, '').length === 4];
  if (ok.every(Boolean)) { assignments[0]++; if (mine(3)) assignments[1]++; }
  for (let i = 0; i < 3; i++) if (mine(3) && ok.every((v, j) => i === j || v)) assignments[i+2]++;
}
assert.deepEqual(assignments, [36, 0, 48, 48, 288]);
const cert = prove(forced);
for (const flagged of [false, true]) {
  const board = [flagged ? 'Fa..' : '.a..', ...rows.slice(1)];
  const p = flagged ? prove({ ...forced, rows: board }) : cert, s = p.root.steps[0];
  assert.deepEqual(p.clues, sources.slice(0, 2).map(({ cell, value }) => ({ cell, value })));
  assert.deepEqual(p.rows, board);
  assert.equal(p.root.direct, true);
  assert.deepEqual(P.proofComplexity(p), { steps: 1, branches: 0 });
  assert.equal(s.rule.type, 'remainder');
  assert.deepEqual(s.conclusions, [3, 7, 8, 12].map(cell => ({ cell, val: 0 })));
  for (const text of render(p)) {
    assert.match(text, /段长和为 1 \+ 1 = 2/);
    assert.match(text, /互不重叠/);
    assert.ok(text.includes(flagged ? '3 − 1 − 2 = 0' : '4 − 2 − 2 = 0'));
  }
}
assert.equal(I.computeHintsJs(4, rows, { wall: true, conn: false, total: 4 }).hints.find(h => h.cell === 3).cost, 3);
for (const s of sources) {
  assert.equal(P.proveHint({ ...forced, evidence: sources.filter(e => e !== s) }).ok, false);
  reject(s.kind === 'total' ? { ...cert, total: null } : { ...cert, clues: cert.clues.filter(c => c.cell !== s.cell) });
}
function transplant(p, rows, cell, clues, total, mode) {
  return { ...p, rows, facts: Array.from(Core.parseRows(rows.length, rows, mode.wall)), target: { cell, value: 0 },
    clues, total, ...mode };
}
const overlap = transplant(structuredClone(cert), ['11??','...?','????','???.'], 15,
  [{cell: 0, value: 1}, {cell: 1, value: 1}], 2, wall);
const fake = overlap.root.steps[0];
fake.rule.from = [{ kind: 'total' }, ...[0, 1].map(cell => ({ kind: 'clue', cell, side: 'min' }))];
fake.bound.cells = [15]; fake.conclusions = [{ cell: 15, val: 0 }];
const mines = cells => Array.from({ length: 16 }, (_, i) => +cells.includes(i));
for (const c of overlap.clues) assert.equal(E.wallClue(mines([4, 15]), 4, 4, c.cell), c.value);
reject(overlap);
for (const mode of [{ liar: true }, { multi: true }, { multi: true, liar: true }]) {
  const board = rows.map(r => r.replace('a', '2')), clues = [clue(1, 2), clue(14, 2)];
  if (!(mode.liar && mode.multi)) for (const c of clues)
    assert.ok(E.checkConstraint({ ...c, ...mode }, mines([3,4,7,11]), 4));
  reject(transplant(cert, board, 3, clues, 4, { wall: false, ...mode }));
}
for (const mutate of [
  s => s.rule.type = 'sum', s => s.rule.from[0] = { kind: 'capacity', cells: s.bound.cells },
  s => s.rule.from[1].side = 'max', s => s.rule.from[1] = { kind: 'quad', top: 0 },
  s => s.rule.from[1] = s.rule.from[2], s => s.bound.value = 1,
]) {
  const p = structuredClone(cert); mutate(p.root.steps[0]); reject(p);
}

const qr = input(['.?.','?.?','.?.'], 4, 1, [{ kind: 'quad' }, total(2)]);
const layouts = [];
for (const a of [0, 2, 4, 6, 8]) for (const b of [0, 2, 4, 6, 8]) {
  if (a < b && E.quadBlocks(3).every(block => block.includes(a) || block.includes(b))) layouts.push([a, b]);
}
assert.deepEqual(layouts, [[0,4], [2,4], [4,6], [4,8]]);
const common = prove(qr);
for (const mode of [{}, { multi: true }, { liar: true }, { multi: true, liar: true }, wall]) {
  const x = { ...qr, ...mode };
  assert.ok(P.hasOneStepProof(x));
  const p = prove(x), s = p.root.steps[0];
  assert.ok(p.root.direct);
  assert.deepEqual(P.proofComplexity(p), { steps: 1, branches: 0 });
  assert.equal(s.kind, 'mine-fact'); assert.equal(s.rule.type, 'cover');
  assert.equal(s.rule.cap.kind, 'total');
  assert.equal(new Set(s.rule.groups.map(g => g.top)).size, 3);
  assert.ok(s.rule.groups.every(g => g.kind === 'quad'));
  assert.ok(P.verifyProof({ ...common, ...mode }).ok);
  for (const e of qr.evidence) assert.equal(P.proveHint({ ...x, evidence: [e] }).ok, false);
  reject({ ...p, quad: false }); reject({ ...p, total: null });
  for (const ref of [s.rule.groups[1], { kind: 'quad', top: 8 }, { kind: 'fact', id: 1 }]) {
    const q = structuredClone(p); q.root.steps[0].rule.groups[0] = ref; reject(q);
  }
}
const numeric = prove(input(['1.', '??'], 1, 1, [clue(0, 1)]));
numeric.root.steps = [{ kind: 'mine-fact', id: 1, rule: { type: 'group-source', from: { kind: 'clue', cell: 0 } },
  fact: { type: 'group', cells: [1] }, conclusions: [{ cell: 1, val: 1 }] }];
assert.ok(P.verifyProof(numeric).ok);
for (const modes of [{ multi: true }, { liar: true }, { multi: true, liar: true }, wall]) reject({ ...numeric, ...modes });
// These are valid ordinary count cards, not the one permitted W remainder shape.
for (const step of [
  { kind: 'bound', id: 1, bound: { cells: [1], side: 'min', value: 1 },
    rule: { type: 'sum', from: [{ kind: 'clue', cell: 0, side: 'min' }] } },
  { kind: 'derive', rule: { type: 'count-fill', from: { kind: 'clue', cell: 0, side: 'min' } } },
]) {
  const p = { ...numeric, root: { direct: true, steps: [{ ...step, conclusions: [{ cell: 1, val: 1 }] }] } };
  assert.ok(P.verifyProof(p).ok); reject({ ...p, wall: true });
}
assert.equal(P.proveHint(input(['1.','??'], 1, 1, [clue(0, 1)], { liar: true })).ok, false);
console.log('PASS: 唯一总数、四类基础卡、W 物理余量、五模式 Q/R cover 及伪证书拒绝');
