// Node test for prover.js: user example proof + verifier soundness + all-samples check.
'use strict';
const P = require('./prover.js');
const assert = require('assert');
const N = 8;

// (1) The example from the user: (4,3)=3 + (4,5)=3 + [C] => (1,5) is a mine.
const rows = ['........', '3F3.3.FF', 'F?213.42', 'F43.3F?0', '......?1', '......F2', '.....4F?', '........'];
const ev = [
  { kind: 'clue', cell: 3 * N + 2, value: 3 },
  { kind: 'clue', cell: 3 * N + 4, value: 3 },
  { kind: 'conn' },
];
const r = P.proveHint({ N, rows, evidence: ev, target: { cell: 4, value: 1 } });
assert(r.ok && r.proof.verified, 'example proof should be generated and verified');
const html = P.renderProofHtml(r.proof);
assert(!/\(\d+\s*,\s*\d+\)/.test(html), 'visual proof must not show coordinates');
assert((html.match(/class="pfig"/g) || []).length >= 4, 'proof should contain board figures');
assert(html.includes('必为雷'));
assert(html.includes('A</b> 必为雷'));
console.log('user example proof (visual HTML) OK, figures:', (html.match(/class="pfig"/g) || []).length);

// (2) Verifier rejects tampered proofs.
const p1 = JSON.parse(JSON.stringify(r.proof));
p1.root.steps[1].conclusions[0].val = 1 - p1.root.steps[1].conclusions[0].val;
assert(!P.verifyProof(p1).ok, 'tampered conclusion must be rejected');
const p2 = JSON.parse(JSON.stringify(r.proof));
p2.root.conflict = { type: 'clue-conflict', clue: { cell: 0, value: 1 }, kind: 'too-many' };
assert(!P.verifyProof(p2).ok, 'tampered conflict must be rejected');
console.log('verifier tamper checks OK');

// (2b) Default example: the (1,2)-must-be-mine argument is a direct clue-cut step, not a lemma.
const rowsB = ['........','3.3.3.FF','..213.42','..3.3F?0','......?1','......F2','.....4F?','........'];
const evB = [
  { kind: 'clue', cell: 1 * N + 0, value: 3 },
  { kind: 'clue', cell: 1 * N + 4, value: 3 },
  { kind: 'conn' },
];
const rb = P.proveHint({ N, rows: rowsB, evidence: evB, target: { cell: 1 * N + 1, value: 1 } });
assert(rb.ok && rb.proof.verified, 'default example should be provable');
assert(rb.proof.stats.lemmas === 0, 'default example should have no lemma');
const cutStep = rb.proof.root.steps.find(s => s.rule && s.rule.type === 'clue-cut');
assert(cutStep && cutStep.rule.cell === 1 && cutStep.conclusions[0].val === 1, 'should derive (1,2) as mine directly');
assert(P.renderProofText(rb.proof).includes('中至少有一格是雷'), 'debug text should mention pigeonhole group');
const badCut = JSON.parse(JSON.stringify(rb.proof));
for (const s of badCut.root.steps) if (s.rule && s.rule.type === 'clue-cut') { s.rule.cell = 2 * N + 0; s.rule.S = [2 * N + 0, 0]; s.conclusions = [{ cell: 2 * N + 0, val: 1 }]; }
assert(!P.verifyProof(badCut).ok, 'tampered clue-cut step must be rejected');
console.log('direct clue-cut proof OK, lemmas:', rb.proof.stats.lemmas);

// (2c) Path case split (direct proof, no refutation): (2,5)=3 + (4,5)=3 + [C] => (3,4) is safe.
const rowsC = ['........','3...3.FF','....3.42','....3.?0','......?1','......F2','.....4F?','........'];
const evC = [
  { kind: 'clue', cell: 1 * N + 4, value: 3 },
  { kind: 'clue', cell: 3 * N + 4, value: 3 },
  { kind: 'conn' },
];
const rc = P.proveHint({ N, rows: rowsC, evidence: evC, target: { cell: 2 * N + 3, value: 0 } });
assert(rc.ok && rc.proof.verified && rc.proof.mode === 'direct', 'path-split should give a verified direct proof');
assert(rc.proof.root.steps.length === 1 && rc.proof.root.steps[0].rule.type === 'path-split', 'should be one path-split step');
const rcText = P.renderProofText(rc.proof);
assert(rcText.includes('分类讨论') && !rcText.includes('证明（反证）'), 'debug text should be a case-analysis proof');
assert(!/反证/.test(P.renderProofHtml(rc.proof)), 'visual proof should not mention refutation');
const badPath = JSON.parse(JSON.stringify(rc.proof));
badPath.root.steps[0].rule.pair = [2 * N + 6, 2 * N + 0]; // second endpoint is not a mine
assert(!P.verifyProof(badPath).ok, 'tampered path-split pair must be rejected');
const badPath2 = JSON.parse(JSON.stringify(rc.proof));
badPath2.root.steps[0].rule.clues = [badPath2.root.steps[0].rule.clues[0]]; // single clue does not cover paths
assert(!P.verifyProof(badPath2).ok, 'incomplete path-split case cover must be rejected');
console.log('direct path-split proof OK');

// (3) Invalid hint (evidence cannot force the target) is refused by the SAT pre-check.
const bad = P.proveHint({ N, rows, evidence: [ev[0]], target: { cell: 0, value: 1 } });
assert(!bad.ok, 'invalid hint must not produce a proof');
console.log('invalid hint rejection OK:', bad.error);
console.log('ALL PROVER TESTS PASSED');
