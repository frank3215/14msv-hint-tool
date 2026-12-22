'use strict';
const assert = require('node:assert/strict');
const E = require('./engine');
const I = require('./ihs');
const P = require('./prover');

assert.equal(E.tripleBlocks(2).length, 0);
assert.equal(E.tripleBlocks(3).length, 8);
assert.equal(E.tripleBlocks(5).length, 48);
// Exhaustive comparison against an independent coordinate implementation.
for (let mask = 0; mask < 512; mask++) {
  const board = Array.from({ length: 9 }, (_, i) => (mask >> i) & 1);
  let legal = true;
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    for (const [dr, dc] of [[0, 1], [1, 0], [1, 1], [1, -1]]) {
      if (r + 2 * dr >= 3 || c + 2 * dc < 0 || c + 2 * dc >= 3) continue;
      if ([0, 1, 2].every(k => board[(r + k * dr) * 3 + c + k * dc])) legal = false;
    }
  }
  assert.equal(E.checkConstraint({ kind: 'triple' }, board, 3), legal);
  const clauses = E.encodeConstraints(3, [{ kind: 'triple' }]).enc[0];
  assert.equal(clauses.every(cl => cl.some(l => !board[-l - 1])), legal);
}
// Each direction and each position of the missing mine.
for (const block of E.tripleBlocks(3)) for (const target of block) {
  const cells = Array(9).fill('?');
  block.forEach(i => { cells[i] = i === target ? '.' : 'F'; });
  const rows = [0, 3, 6].map(i => cells.slice(i, i + 3).join(''));
  const out = I.computeHintsJs(3, rows, { conn: false, triple: true });
  assert.deepEqual(out.backbone, [{ cell: target, value: 0 }]);
  const result = P.proveHint({ N: 3, rows, evidence: [{ kind: 'triple' }], target: { cell: target, value: 0 } });
  assert(result.ok, result.error);
  assert(P.verifyProof(result.proof).ok);
  assert(!P.verifyProof({ ...result.proof, triple: false }).ok);
  assert.match(P.renderProofText(result.proof), /无三连/);
  assert.match(P.renderProofHtml(result.proof), /无三连/);
  const forged = JSON.parse(JSON.stringify(result.proof));
  forged.root.steps[0].rule.cells = [0, 1, 8];
  assert(!P.verifyProof(forged).ok);
}
assert.equal(I.computeHintsJs(3, ['FFF', '???', '???'], { conn: false, triple: true }).err, 'inconsistent');
const rows = ['..1..', '....4', '..4..', '....?', '.....'];
const opts = { conn: false, triple: true, total: 10, propagator: true };
const out = I.computeHintsJs(5, rows, opts);
assert.equal(out.backbone.length, 7);
assert(out.lines.includes('H 4 21 0 clue:2:1 clue:9:4 clue:12:4 triple'));
const ctx = I.buildCtx(5, rows, opts);
for (const hint of out.hints) {
  const result = P.proveHint({ N: 5, rows, evidence: hint.evidence.map(i => ctx.cands[i]),
    target: { cell: hint.cell, value: hint.value } });
  assert(result.ok, result.error);
  assert(P.verifyProof(result.proof).ok);
  assert(P.renderProofHtml(result.proof).length > 0);
  if (hint.cell === 21) assert(!P.verifyProof({ ...result.proof, triple: false }).ok);
}
console.log('[T] geometry, SAT, IHS, proof verification, rendering and screenshot regression passed');
