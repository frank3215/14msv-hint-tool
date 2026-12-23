// Node test for prover.js: user example proof + verifier soundness + all-samples check.
'use strict';
const P = require('./prover.js');
const E = require('./engine.js');
const Core = require('./proof_core.js');
const Rules = require('./proof_rules.js');
const assert = require('assert');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const N = 8;
const at = (r, c) => (r - 1) * N + c - 1;
const plain = html => html.replace(/<[^>]+>/g, '');
const displayOnly = html => html.replace(/<details class="wr-details">[\s\S]*?<\/details>/g, '');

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
assert.match(displayOnly(html), /<b class="pstep-title">结论 1：.*?wr-token.*?为(?:雷|空)<\/b><br>/);
console.log('user example proof (visual HTML) OK, figures:', (html.match(/class="pfig"/g) || []).length);

// (2) Verifier rejects tampered proofs.
const p1 = JSON.parse(JSON.stringify(r.proof));
p1.root.steps[1].conclusions[0].val = 1 - p1.root.steps[1].conclusions[0].val;
assert(!P.verifyProof(p1).ok, 'tampered conclusion must be rejected');
const p2 = JSON.parse(JSON.stringify(r.proof));
p2.root.conflict = { type: 'clue-conflict', clue: { cell: 0, value: 1 }, kind: 'too-many' };
assert(!P.verifyProof(p2).ok, 'tampered conflict must be rejected');
p2.root.conflict = { type: 'assume-conflict', ...p2.root.assume, actual: r.proof.target.value };
p2.root.steps = [];
assert(!P.verifyProof(p2).ok, 'a previously unknown assumption cannot be declared immediately contradictory');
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
assert.deepStrictEqual(P.proofComplexity(rc.proof), { steps: 4, branches: 2 });
assert(P.hasOneStepProof({ N, rows: rowsC, evidence: evC, target: { cell: at(3, 4), value: 0 } }));
const rcText = P.renderProofText(rc.proof);
assert(rcText.includes('分类讨论') && !rcText.includes('证明（反证）'), 'debug text should be a case-analysis proof');
const rcHtml = P.renderProofHtml(rc.proof);
assert(!/反证/.test(rcHtml), 'visual proof should not mention refutation');
const rcMain = displayOnly(rcHtml);
assert.strictEqual((rcMain.match(/\bpreached\b/g) || []).length, 9, 'show the 9 cells reachable without triggering either case');
assert.strictEqual((rcMain.match(/\bpfrontier\b/g) || []).length, 4, 'mark the possible exits from those cells');
assert.doesNotMatch(rcMain, /class="pbadge">[A-Z]/);
assert.match(rcHtml, /<details class="wr-details"><summary>逐格核对路径<\/summary>[\s\S]+class="pbadge">[A-Z]/);
assert(rcText.includes('(1,4)、(2,4)、(5,5)、(5,6)'), 'the text identifies the four exit cells');
const badPath = JSON.parse(JSON.stringify(rc.proof));
badPath.root.steps[0].rule.pair = [2 * N + 6, 2 * N + 0]; // second endpoint is not a mine
assert(!P.verifyProof(badPath).ok, 'tampered path-split pair must be rejected');
const badPath2 = JSON.parse(JSON.stringify(rc.proof));
badPath2.root.steps[0].rule.clues = [badPath2.root.steps[0].rule.clues[0]]; // single clue does not cover paths
assert(!P.verifyProof(badPath2).ok, 'incomplete path-split case cover must be rejected');
for (const mutate of [
  rule => { rule.clues[0].need++; },
  rule => { rule.clues[0].m++; },
  rule => { rule.clues[0].outside = []; },
  rule => { rule.reachable.push(rule.pair[1]); },
]) {
  const tampered = JSON.parse(JSON.stringify(rc.proof));
  mutate(tampered.root.steps[0].rule);
  assert(!P.verifyProof(tampered).ok, 'untrue displayed coverage evidence must be rejected');
}
const wrongBoard = JSON.parse(JSON.stringify(rc.proof));
wrongBoard.rows[0] = 'F.......';
assert(!P.verifyProof(wrongBoard).ok, 'the shown board must match the checked board');
const opened = rowsC.slice();
opened[2] = '......42'; // opening (3,5) allows a path via the target that uses at most two cells per case
const openHint = P.proveHint({ N, rows: opened, evidence: evC, target: { cell: at(3, 4), value: 0 } });
assert(!openHint.ok && /反例盘面/.test(openHint.error));
const openCert = JSON.parse(JSON.stringify(rc.proof));
openCert.rows = opened;
openCert.facts = Array.from(P.parseRows(N, opened));
for (const c of openCert.root.steps[0].rule.clues) {
  c.outside.push(at(3, 5));
  c.outside.sort((a, b) => a - b);
}
assert(P.verifyProof(openCert).errors.some(e => e.includes('未覆盖所有路径')), 'the verifier must keep the still-unknown target passable');

// A path split can be an intermediate deduction. Prefer the short refutation
// that establishes the mine without discussing both mine-path cases.
const chainRows = rowsC.slice();
chainRows[3] = '..7.3.?0';
const chain = P.proveHint({
  N, rows: chainRows, evidence: [...evC, { kind: 'clue', cell: at(4, 3), value: 7 }],
  target: { cell: at(3, 2), value: 1 },
});
assert(chain.ok && chain.proof.verified);
assert.deepStrictEqual(P.proofComplexity(chain.proof), { steps: 3, branches: 0 });
assert.strictEqual(chain.proof.root.conflict.type, 'path-clue-conflict');
console.log('direct path-split proof OK');

// (2d) Screenshot: carry a two-cell mine group through connectivity and clue saturation.
const rowsD = ['........', '3F3.3.FF', 'F?213.42', 'F43.3.?0', '......?1', '......F2', '.....4F?', '........'];
const rd = P.proveHint({
  N, rows: rowsD,
  evidence: [{ kind: 'clue', cell: at(2, 3), value: 3 }, { kind: 'clue', cell: at(2, 5), value: 3 }, { kind: 'conn' }],
  target: { cell: at(1, 3), value: 1 },
});
assert(rd.ok && rd.proof.verified, 'screenshot proof should be generated and verified');
const { steps: groupSteps, conflict } = rd.proof.root;
assert.deepStrictEqual(groupSteps.map(s => s.rule?.type), ['conn-cut', 'clue-cut', 'clue-overlap-unit'], 'four steps including the conflict, without a nested lemma or a detour through (4,6)');
const group = [at(1, 4), at(2, 4)];
assert.deepStrictEqual(groupSteps[1].rule.S, group);
assert.deepStrictEqual(groupSteps[1].conclusions, [{ cell: at(1, 5), val: 1 }]);
assert.strictEqual(groupSteps[1].rule.anchor, at(3, 6));
assert.deepStrictEqual(groupSteps[2].conclusions, [at(1, 6), at(2, 6)].map(cell => ({ cell, val: 0 })));
assert.strictEqual(conflict.type, 'conn-conflict');
assert.deepStrictEqual(P.proofComplexity(rd.proof), { steps: 4, branches: 0 });
assert.deepStrictEqual(conflict.pair, [at(1, 5), at(3, 6)]);
assert(P.renderProofText(rd.proof).includes('(1,4)、(2,4) 中至少有一格是雷'));
assert(P.renderProofHtml(rd.proof).includes('class="pcutset" style="grid-row:1/3;grid-column:4/5"'), 'the two-cell group is marked on the board');

const bypass = JSON.parse(JSON.stringify(rd.proof));
const badGate = at(1, 6);
bypass.root.steps[1].rule.cell = badGate; // (2,6) still provides a path to the anchor
bypass.root.steps[1].conclusions[0].cell = badGate;
assert(P.verifyProof(bypass).errors.some(e => e.includes('可绕过结论格')), 'a gate that can be bypassed must be rejected');
const badSaturation = JSON.parse(JSON.stringify(rd.proof));
badSaturation.root.steps[2].conclusions[0].cell = at(1, 4);
assert(P.verifyProof(badSaturation).errors.some(e => e.includes('共有格以外')), 'saturation cannot clear a member of the forced group');
console.log('four-step group refutation OK');

// (2e) [C]8x8-26-8601: one exact group rules out the upper route; either lower exit uses the last mine.
const quotaRows = ['.F33FF?0','.F..F6?1','..4.FFF?','13F.5...','03F.....','13FFF...','?F?6F...','..F?F...'];
const quotaEv = [
  { kind: 'clue', cell: at(1, 3), value: 3 },
  { kind: 'clue', cell: at(3, 3), value: 4 },
  { kind: 'conn' },
];
const quotaInput = { N, rows: quotaRows, evidence: quotaEv, target: { cell: at(4, 4), value: 0 } };
const quotaPreferred = P.proveHint(quotaInput);
assert(quotaPreferred.ok && quotaPreferred.proof.verified);
assert.deepStrictEqual(P.proofComplexity(quotaPreferred.proof), { steps: 2, branches: 0 });
const quotaFacts = Int8Array.from(quotaPreferred.proof.facts);
const quotaRule = Rules.createLocalRules({ ...quotaPreferred.proof, n: N * N, adj: Core.buildAdj(N), facts: quotaFacts })
  .findPathQuota(quotaFacts, quotaInput.target.cell, Core.knownMinesArr(quotaFacts), { left: Core.PATH_SPLIT_BUDGET });
const quota = { proof: { ...quotaPreferred.proof, mode: 'direct', root: { assume: null, direct: true,
  steps: [{ kind: 'derive', rule: quotaRule, conclusions: [{ cell: quotaInput.target.cell, val: 0 }] }] } } };
assert(P.verifyProof(quota.proof).ok);
assert.deepStrictEqual(P.proofComplexity(quota.proof), { steps: 4, branches: 2 });
assert.strictEqual(quotaRule.type, 'path-quota');
assert.deepStrictEqual(quotaRule.group, [at(2, 3), at(2, 4)]);
assert.deepStrictEqual(quotaRule.rest, [at(3, 2), at(3, 4)]);
assert(P.hasOneStepProof(quotaInput));
const quotaHtml = P.renderProofHtml(quota.proof);
assert(!quotaHtml.includes('反证'));
const quotaMain = displayOnly(quotaHtml);
assert.strictEqual((quotaMain.match(/class="proute"[^>]*#4ea3ff/g) || []).length, 4);
assert.strictEqual((quotaMain.match(/class="proute"[^>]*#ff9f43/g) || []).length, 4);

// A case block establishes its conclusion on the merge page only, both in the
// browser card and after the mod's sidebar separates the sections.
const pagesScript = fs.readFileSync(path.join(__dirname, '../better-hints/proof/pages.js'), 'utf8');
for (const [certificate, main] of [[rc.proof, rcMain], [quota.proof, quotaMain]]) {
  assert.doesNotMatch(main,/data-proof-part=/);
  assert.match(main, /class="pstep-title">结论 4：.*?必为空/);
  const worker = { HintProver: { renderProofHtml: P.renderProofHtml,
    proveHint: () => ({ ok: true, method: '分类讨论', proof: certificate, alternatives: [] }) } };
  vm.runInNewContext(pagesScript, worker);
  const { methods } = JSON.parse(worker.makeSidebarProof(JSON.stringify({ cell: certificate.target.cell })));
  const sections = methods[0].pages.slice(0, -1);
  assert.deepStrictEqual(sections.map(page => page.title),
    ['第 1 步 · 分类讨论', '第 2 步 · 情况①', '第 3 步 · 情况②', '推导']);
  const copy = sections.map(page => page.text.map(run => run.text).join(''));
  assert(copy.slice(0, 3).every(part => !/结论 \d+：|必为空/.test(part)));
  assert.match(copy[3], /^结论 4：.*必为空/);
  assert.equal(new Set(sections.map(p=>JSON.stringify(p.figure))).size,4);
  const t=certificate.target.cell;
  for (const p of sections.slice(0,3)) {
    assert(!p.figure.cells.some(c=>c.marks.includes('new')));
    assert.equal(p.figure.cells[t].text,'!');
  }
  assert(sections[3].figure.cells[t].marks.includes('new'));
  const rule=certificate.root.steps[0].rule;
  sections.slice(1,3).forEach(({figure},i)=>{
    const cs=rule.type==='path-split'?rule.clues[i].outside:rule.rest;
    assert.deepEqual(figure.cells.flatMap((c,k)=>c.marks.includes('pbound')?[k]:[]),cs.slice().sort((a,b)=>a-b));
    assert.equal(figure.cells.find(c=>c.text.startsWith('路')).text,rule.type==='path-split'?'路≥'+rule.clues[i].need:
      (i?'路≥':'路<')+rule.remaining);
  });
  assert.equal(P.proofComplexity(certificate).steps,sections.length);
  assert.match(P.renderProofText(certificate),/^4\. 结论 4：/m);
}

const badQuota = JSON.parse(JSON.stringify(quota.proof));
badQuota.root.steps[0].rule.rest = [at(3, 4)];
assert(!P.verifyProof(badQuota).ok, 'the left lower exit may not be omitted');
assert(!P.verifyProof({ ...quota.proof, clues: quota.proof.clues.slice(1) }).ok, 'the exact quota must come from stated evidence');
const quotaBypass = quotaRows.slice();
quotaBypass[3] = '.3F.5...';
quotaBypass[4] = '0.F.....'; // a new route via (3,1), (4,1), (5,2) to the right mine group
const bypassQuotaCert = { ...quota.proof, rows: quotaBypass, facts: Array.from(P.parseRows(N, quotaBypass)) };
assert(P.verifyProof(bypassQuotaCert).errors.some(e => e.includes('未覆盖所有路径')));
assert(/反例盘面/.test(P.proveHint({ ...quotaInput, rows: quotaBypass }).error));
console.log('direct path-quota proof and bypass rejection OK');

// (2f) [C]8x8-26-11476: once (7,2) is safe, leaving (7,1) costs two of the clue's one remaining mine.
const pathRows = ['F4F.....','F5FF.5..','2F5F....','?3...F?F','1.F4.2?F','.5F411?F','..F?.1?1','.?.F.100'];
const pathEvidence = [
  { kind: 'clue', cell: at(5, 1), value: 1 },
  { kind: 'clue', cell: at(6, 2), value: 5 },
  { kind: 'conn' },
];
const pathInput = { N, rows: pathRows, evidence: pathEvidence, target: { cell: at(7, 1), value: 0 } };
const pathProof = P.proveHint(pathInput);
assert(pathProof.ok && pathProof.proof.verified);
assert.deepStrictEqual(P.proofComplexity(pathProof.proof), { steps: 2, branches: 0 });
const { steps: pathSteps, conflict: pathConflict } = pathProof.proof.root;
assert.strictEqual(pathSteps[0].rule.type, 'clue-overlap-unit');
assert.deepStrictEqual(pathSteps[0].conclusions, [{ cell: at(7, 2), val: 0 }]);
assert.strictEqual(pathConflict.type, 'path-clue-conflict');
assert.deepStrictEqual(pathConflict.group, [at(5, 2), at(6, 1)]);
assert.strictEqual(pathConflict.min, 2);
const pathHtml = P.renderProofHtml(pathProof.proof);
assert(pathHtml.includes('pfrontier" style="grid-row:5;grid-column:2"'));
assert(pathHtml.includes('最省的雷路也至少要经过 2 格'));
assert(!P.hasOneStepProof(pathInput));
const pathAfter = pathRows.slice();
pathAfter[6] = '.?F?.1?1';
assert(P.hasOneStepProof({ ...pathInput, rows: pathAfter }), 'with (7,2) safe the path conflict is immediate');

const badMinimum = JSON.parse(JSON.stringify(pathProof.proof));
badMinimum.root.conflict.min++;
assert(P.verifyProof(badMinimum).errors.some(e => e.includes('最短路的计数与盘面不符')));
const longBypass = pathRows.slice();
longBypass[7] = '...F.100'; // Going via (8,2) takes more moves, but no unknown neighbours of (5,1).
const pathBypassCert = { ...pathProof.proof, rows: longBypass, facts: Array.from(P.parseRows(N, longBypass)) };
assert(P.verifyProof(pathBypassCert).errors.some(e => e.includes('不超过线索雷数上限的路径')));
assert(/反例盘面/.test(P.proveHint({ ...pathInput, rows: longBypass }).error));
console.log('two-step shortest path refutation and longer bypass rejection OK');

// (2g) [C]8x8-26-10386: the conflict is between the two newly derived mine groups.
// Paths from either group to some known mines can still fit the quota.
const splitMinesRows = ['...11121','...22F3F','4.4..?..','........','F44.5...','F3?FFF..','F32F6?..','F??2FF..'];
const splitMinesInput = {
  N, rows: splitMinesRows, target: { cell: at(3, 2), value: 1 },
  evidence: [{ kind: 'clue', cell: at(3, 1), value: 4 }, { kind: 'clue', cell: at(3, 3), value: 4 }, { kind: 'conn' }],
};
const splitMines = P.proveHint(splitMinesInput);
assert(splitMines.ok && splitMines.proof.verified);
assert.equal(P.hasOneStepProof(splitMinesInput), false);
assert.deepStrictEqual(P.proofComplexity(splitMines.proof), { steps: 2, branches: 0 });
const { steps: splitMinesSteps, conflict: splitMinesConflict } = splitMines.proof.root;
assert.deepStrictEqual(splitMinesSteps[0].conclusions, [at(2, 1), at(2, 2), at(4, 1), at(4, 2)].map(cell => ({ cell, val: 1 })));
assert.strictEqual(splitMinesConflict.type, 'path-clue-conflict');
assert.deepStrictEqual(splitMinesConflict.pair, [at(2, 1), at(4, 1)]);
assert.strictEqual(splitMinesConflict.min, 3);
assert.strictEqual(splitMinesConflict.clue.value - splitMinesConflict.m, 2);

// [Q]8x8-26-10998: two disjoint clues account for all four remaining mines;
// [Q] is the board variant, but it is not evidence for this hint.
const totalInput = {
  N, rows: ['??F2?F2?', 'F3?F3?F2', '4F43F4F3', 'FF5F?4F?', '...F6F4?', '3.4FFF4F', '...4?4F3', '...F?F3F'],
  evidence: [
    { kind: 'clue', cell: at(6, 1), value: 3 },
    { kind: 'clue', cell: at(7, 4), value: 4 },
    { kind: 'total', value: 26 },
  ],
  target: { cell: at(5, 3), value: 0 },
};
const totalProof = P.proveHint(totalInput).proof;
assert(totalProof?.verified && totalProof.root.direct);
assert.deepStrictEqual(P.proofComplexity(totalProof), { steps: 1, branches: 0 });
assert.deepStrictEqual(totalProof.root.steps[0].conclusions, [at(5, 3), at(8, 1), at(8, 2)].map(cell => ({ cell, val: 0 })));
assert(P.hasOneStepProof(totalInput));
assert(!P.verifyProof({ ...totalProof, total: null }).ok);
assert(!P.verifyProof({ ...totalProof, total: 27 }).ok);
assert(/反例盘面/.test(P.proveHint({ ...totalInput, evidence: totalInput.evidence.slice(0, 2) }).error));
for (const rendered of [P.renderProofText(totalProof), P.renderProofHtml(totalProof)]) {
  assert(rendered.includes('已确定 22 颗，还剩 4 颗') && rendered.includes('互不重叠') && !rendered.includes('反证'));
}

// Two overlapping groups can share the same mine, leaving one for the target.
const overlapRows = ['11??', '...?', '????', '???.'];
const overlapEvidence = [{ kind: 'clue', cell: 0, value: 1 }, { kind: 'clue', cell: 1, value: 1 }];
const overlapTarget = { cell: 15, value: 0 };
const overlapCert = {
  ...totalProof, N: 4, rows: overlapRows, facts: Array.from(P.parseRows(4, overlapRows)),
  clues: overlapEvidence, total: 2, target: overlapTarget,
  root: { direct: true, steps: [{
    kind: 'bound', id: 1, bound: { cells: [15], side: 'max', value: 0 },
    rule: { type: 'remainder', from: [{ kind: 'total' }, ...overlapEvidence.map(clue => ({ ...clue, side: 'min' }))] },
    conclusions: [{ cell: 15, val: 0 }],
  }] },
};
assert(!P.verifyProof(overlapCert).ok);
assert(/反例盘面/.test(P.proveHint({
  N: 4, rows: overlapRows, evidence: [...overlapEvidence, { kind: 'total', value: 2 }], target: overlapTarget,
}).error));
console.log('one-step total-mine proof and overlapping-group rejection OK');

// A case split and nested lemma bodies are counted even below the main line.
const nested = { steps: [...rc.proof.root.steps, { kind: 'lemma', subproof: rd.proof.root }], conflict };
assert.deepStrictEqual(P.proofComplexity({ root: { steps: [{ kind: 'lemma', subproof: nested }], conflict } }),
  { steps: 7, branches: 4 });

// Clue saturation, visible total, and an isolated mine assumption are one step.
for (const [rows, evidence, cell, value] of [
  [['1.', '??'], [{ kind: 'clue', cell: 0, value: 1 }], 1, 1],
  [['.?', '?F'], [{ kind: 'total', value: 1 }], 0, 0],
  [['??', '?.'], [{ kind: 'quad' }], 3, 1],
  [['F.?.', '????', '????', '????'], [{ kind: 'conn' }], 3, 0],
]) {
  assert(P.hasOneStepProof({ N: rows.length, rows, evidence, target: { cell, value } }));
}
// The target is outside a numeric clue's budget. Without it, the other two
// clues need 2 and 1 mines in separate groups, although there are only 2 slots.
const twoDemands = {
  N: 4, rows: ['...2', '12..', '..3F', '1.?.'],
  evidence: [{ kind: 'clue', cell: 3, value: 2 }, { kind: 'clue', cell: 4, value: 1 }, { kind: 'clue', cell: 5, value: 2 }],
  target: { cell: 7, value: 1 },
};
const demandProof = P.proveHint(twoDemands).proof;
assert(demandProof?.verified && demandProof.mode === 'direct' && P.hasOneStepProof(twoDemands));
assert.deepStrictEqual(P.proofComplexity(demandProof), { steps: 1, branches: 0 });
assert.deepStrictEqual(demandProof.root.steps[0].rule, {
  type: 'cover', cap: { kind: 'clue', cell: 5 }, groups: [{ kind: 'clue', cell: 3 }, { kind: 'clue', cell: 4 }],
});
assert.match(P.renderProofText(demandProof), /至少需要 2 颗雷，.*至少需要 1 颗雷。.*需要 3 颗不同的雷。.*只剩 2 个雷名额/);
for (const removed of twoDemands.evidence) {
  assert.match(P.proveHint({ ...twoDemands, evidence: twoDemands.evidence.filter(c => c !== removed) }).error, /反例盘面/);
}

// [Q]: the verifier checks the actual square and requires [Q] as evidence.
const quadInput = { N: 2, rows: ['??', '?.'], evidence: [{ kind: 'quad' }], target: { cell: 3, value: 1 } };
const quadProof = P.proveHint(quadInput).proof;
assert(quadProof?.verified && quadProof.root.direct);
assert.deepStrictEqual(P.proofComplexity(quadProof), { steps: 1, branches: 0 });
assert(!P.verifyProof({ ...quadProof, quad: false }).ok);
const badQuad = structuredClone(quadProof);
badQuad.root.steps[0].rule.top = 1; // would wrap at the right edge
assert(!P.verifyProof(badQuad).ok);
assert(!P.proveHint({ ...quadInput, evidence: [] }).ok);

// A weakened version of archive #026: the group needs a three-square cover.
const coverRows = ['....2...', '..34....', '...F....', ...Array(5).fill('........')];
const coverEvidence = [{ kind: 'clue', cell: 10, value: 3 }, { kind: 'clue', cell: 11, value: 4 }, { kind: 'quad' }];
const coverInput = { N, rows: coverRows, evidence: coverEvidence, target: { cell: 12, value: 1 } };
const covered = P.proveHint(coverInput).proof;
assert(covered?.verified && covered.mode === 'direct' && !covered.root.assume);
assert.deepStrictEqual(P.proofComplexity(covered), { steps: 3, branches: 0 });
assert.deepStrictEqual(covered.root.steps.map(s => s.fact), [
  { type: 'implication', cells: [at(2, 2)], target: at(2, 5) },
  { type: 'group', cells: [at(2, 2), at(2, 5)] },
  { type: 'group', cells: [at(2, 5)] },
]);
assert.deepStrictEqual(covered.root.steps[2].rule, { type: 'resolve', group: 2, via: [1] });
assert(!P.hasOneStepProof(coverInput));
const coverHtml = P.renderProofHtml(covered);
const [comparisonCard, coverageCard, resolveCard] = coverHtml.split(/<div class="pstep pmine-(?:clue-comparison|cover|resolve)">/).slice(1);
assert(comparisonCard && coverageCard && resolveCard, 'each checked fact has a separate proof card');
assert.doesNotMatch(coverHtml, /下面用反证法|下界相加|算式|蓝色虚线框|class="pc [^"]*\bfocus\b/);
assert.match(plain(comparisonCard), /结论 1.*橙区比蓝区多 1 颗雷。.*必须填满它的 2 格，其中包括绿框。.*A 格有雷，绿框就一定有雷/);
assert.match(comparisonCard, /class="pc flag wr wr-shared"/);
for (const [card, cls] of [[comparisonCard, ' wr wr-blue'], [coverageCard, ''], [resolveCard, '']]) {
  assert(card.includes(`class="pc blank${cls}" style="grid-row:2;grid-column:2"><span class="pbadge">A</span>`));
}
assert.match(plain(coverageCard), /如果A 格和绿框都没有雷，按 \[Q\]，方块 \[1\]、\[2\]、\[3\]仍各需要一颗雷/);
assert.match(plain(coverageCard), /结论 2.*候选格都在金区，且互不重叠，.*需要 3 颗不同的雷。.*只剩 2 个雷名额，矛盾。.*A 格和绿框中至少有一颗雷/);
assert.match(coverageCard, /class="pc blank target" style="grid-row:2;grid-column:5">!/);
assert.match(plain(resolveCard), /结论 3：绿框必为雷由结论 2，.*即使雷在A 格，由结论 1，绿框也有雷。.*绿框必为雷/);
assert.match(resolveCard, /class="pc mine target" style="grid-row:2;grid-column:5">雷/);
assert.match(P.renderProofText(covered), /结论 1：\(2,2\) 有雷，则 \(2,5\) 有雷/);
assert.match(P.renderProofText(covered), /如果\(2,2\)、\(2,5\)都没有雷，.*需要 3 颗不同的雷。.*只剩 2 个雷名额，矛盾/);
assert.strictEqual((coverHtml.match(/class="pquadbox"/g) || []).length, 3);
for (const remap of [i => (i % N) * N + (N - 1 - (i >> 3)), i => (i >> 3) * N + (N - 1 - i % N)]) {
  const transformed = [];
  [...coverRows.join('')].forEach((ch, i) => { transformed[remap(i)] = ch; });
  const r = P.proveHint({
    ...coverInput, rows: transformed.join('').match(/.{8}/g), target: { cell: remap(12), value: 1 },
    evidence: coverEvidence.map(e => e.kind === 'clue' ? { ...e, cell: remap(e.cell) } : e).reverse(),
  });
  assert(r.ok && r.proof.verified && r.proof.mode === 'direct');
  assert.strictEqual(r.proof.root.steps[0].rule.type, 'clue-comparison');
  assert.strictEqual(r.proof.root.steps[2].rule.type, 'resolve');
  assert.match(plain(P.renderProofHtml(r.proof)), /结论 2：A 格和绿框中至少有一颗雷如果A 格和绿框都没有雷，/);
}
const fewerCandidates = P.proveHint({ ...coverInput, rows: ['.?..2...', ...coverRows.slice(1)] }).proof;
assert(fewerCandidates?.verified && fewerCandidates.root.steps[0].rule.type === 'clue-comparison');

// On the actual archive board the extra known cells leave just two
// candidates in one square. Prefer the short visual argument to count bounds.
const archive026 = P.proveHint({
  ...coverInput,
  rows: ['.3..2...', '..34....', '..3F....', '.F43....', '........', '........', '..45....', '2.?F.2..'],
}).proof;
assert(archive026?.verified && archive026.mode === 'direct');
assert.deepStrictEqual(archive026.root.steps.map(s => s.rule.type), ['clue-comparison', 'group-source', 'resolve']);
assert.deepStrictEqual(archive026.root.steps[1].fact.cells, [at(2, 2), at(3, 2)]);
assert.match(plain(P.renderProofHtml(archive026)), /结论 2.*只有A 格和B 格还可能有雷。.*A 格和B 格中至少有一颗雷。.*结论 3.*无论这颗雷在A 格还是B 格，由结论 1 都能推出绿框必为雷/);
assert.strictEqual((P.renderProofHtml(archive026).match(/class="pquadbox"/g) || []).length, 1);

// The two renderers use the current step and its references, even with an
// extra independent step and different conclusion numbers.
const prefixedCover = structuredClone(covered);
prefixedCover.rows[7] = '.......1';
prefixedCover.facts[63] = 0;
prefixedCover.clues.push({ cell: 63, value: 1 });
prefixedCover.root.steps.unshift({
  kind: 'linear-bound', id: 1, bound: { terms: [[54, 1], [55, 1], [62, 1]], min: 1 },
  rule: { type: 'linear-combination', from: [{ kind: 'clue', cell: 63, side: 'min' }] },
});
assert(P.verifyProof(prefixedCover).ok);
assert.match(plain(P.renderProofHtml(prefixedCover)), /结论 2.*A 格有雷.*结论 4：绿框必为雷由结论 3，.*由结论 2，绿框也有雷。.*绿框必为雷/);
assert.match(P.renderProofText(prefixedCover), /由结论 3，无论哪格有雷：\(2,2\) 经结论 2/);

// A total budget with two overlapping squares pins their shared cell
// without an earlier implication or a comparison of numeric clues.
const totalCoverInput = {
  N: 3, rows: ['...', '?2?', '?F?'], evidence: [{ kind: 'quad' }, { kind: 'total', value: 2 }],
  target: { cell: 1, value: 1 },
};
const totalCover = P.proveHint(totalCoverInput).proof;
assert(totalCover?.verified && totalCover.mode === 'direct');
assert(P.hasOneStepProof(totalCoverInput));
assert.deepStrictEqual(totalCover.root.steps, [{
  kind: 'mine-fact', id: 1, fact: { type: 'group', cells: [1] },
  rule: { type: 'cover', cap: { kind: 'total' }, groups: [{ kind: 'quad', top: 0 }, { kind: 'quad', top: 1 }] },
  conclusions: [{ cell: 1, val: 1 }],
}]);
assert.match(plain(P.renderProofHtml(totalCover)), /结论 1：绿框必为雷如果绿框没有雷，.*方块 \[1\]、\[2\]仍各需要一颗雷。.*需要 2 颗不同的雷。.*按 \[R\] 总雷数，.*只剩 1 个雷名额，矛盾。.*绿框必为雷/);
const flaggedGroup = structuredClone(totalCover);
flaggedGroup.root.steps[0].rule.groups[0].top = 3;
assert(!P.verifyProof(flaggedGroup).ok, 'a square already served by a known mine needs no quota');
const absentTotal = structuredClone(totalCover);
absentTotal.total = null;
assert(!P.verifyProof(absentTotal).ok);
// [R] still counts cells, including when numbered clues use [M] weights.
const weightedTotalCover = P.proveHint({ ...totalCoverInput, multi: true }).proof;
assert(weightedTotalCover?.verified && weightedTotalCover.root.steps[0].kind === 'mine-fact');

// Older signed certificates remain readable and verifiable.
const oldTotal = structuredClone(totalCover);
oldTotal.root.steps = [{
  kind: 'linear-bound', id: 1, bound: { terms: [[1, 1]], min: 1 },
  rule: { type: 'linear-combination', from: [{ kind: 'total', side: 'max' }, { kind: 'quad', top: 0 }, { kind: 'quad', top: 1 }] },
  conclusions: [{ cell: 1, val: 1 }],
}];
assert(P.verifyProof(oldTotal).ok);
assert.match(plain(P.renderProofHtml(oldTotal)), /结论 1：绿框必为雷如果绿框没有雷，.*方块 \[1\]、\[2\]仍各需要一颗雷。.*需要 2 颗不同的雷。.*只剩 1 个雷名额，矛盾。.*绿框必为雷/);
const emptySquare = { ...oldTotal, rows: ['?.?', '??.', '?F?'] };
emptySquare.facts = Array.from(P.parseRows(emptySquare.N, emptySquare.rows));
assert(P.verifyProof(emptySquare).ok);
assert.match(plain(P.renderProofHtml(emptySquare)), /如果绿框没有雷，按 \[Q\]，方块 \[1\]最多只能放 0 颗雷，但至少需要 1 颗雷，矛盾/);
for (const weakening of [{ evidence: coverEvidence.slice(0, 2) }, { rows: ['........', ...coverRows.slice(1)] }]) {
  assert.match(P.proveHint({ ...coverInput, ...weakening }).error, /反例盘面/);
}
for (const tamper of [
  p => { p.quad = false; },
  p => { p.multi = true; }, // weighted clues cannot justify a plain comparison
  (_, a) => { a.rule.small.cell = at(1, 5); }, // board number is not evidence
  (_, a) => { a.fact.target = at(1, 3); }, // not in the larger exclusive region
  (_, a) => { a.fact.cells.unshift(at(1, 3)); }, // shared cell is not a valid trigger
  (_, a) => { a.fact.target = at(3, 5); }, // valid implication, but leaves a candidate unresolved
  (_, a, b) => { b.rule.groups[2] = { ...b.rule.groups[1], cell: 61 }; }, // repeated square with an alias field
  (_, a, b) => { b.rule.groups[2].top = at(1, 6); },
  (_, a, b) => { b.fact.cells.shift(); }, // omitted candidate
  (_, a, b) => { b.rule.groups.pop(); }, // no longer exceeds quota
  (_, a, b, c) => { c.rule.group = a.id; }, // wrong type
  (_, a, b, c) => { c.rule.via = [c.id]; }, // self reference
  (_, a, b, c) => { c.rule.via = [1, 4]; }, // future reference
  (_, a, b, c) => { c.conclusions[0].val = 0; },
]) {
  const p = structuredClone(covered);
  tamper(p, ...p.root.steps);
  assert(!P.verifyProof(p).ok);
}

// The same combination works for a safe target with an independent cap
// from a third clue. It needs one square, not the old geometric template.
const linearSafe = P.proveHint({
  N: 5, rows: ['??...', '..F..', '25..2', '....F', '.F2..'],
  evidence: [{ kind: 'quad' }, ...[[10, 2], [11, 5], [14, 2], [22, 2]].map(([cell, value]) => ({ kind: 'clue', cell, value }))],
  target: { cell: 23, value: 0 },
}).proof;
assert(linearSafe?.verified && linearSafe.mode === 'direct');
assert.deepStrictEqual(P.proofComplexity(linearSafe), { steps: 2, branches: 0 });
assert.deepStrictEqual(linearSafe.root.steps.map(s => s.bound), [
  { terms: [[5, 1], [6, 1], [23, -1]], min: 1 },
  { terms: [[23, -1]], min: 0 },
]);
assert.match(P.renderProofHtml(linearSafe), /<summary>逐格算式<\/summary>[\s\S]*?<b>A<\/b> 必为空/);
const linearSafeMain = displayOnly(P.renderProofHtml(linearSafe));
assert.strictEqual((linearSafeMain.match(/class="pquadbox"/g) || []).length, 1);
assert.match(plain(linearSafeMain), /结论 2：绿框 必为空/);
assert.match(plain(linearSafeMain), /方块合计：.* ≥ 1。.*减去线索.*得 .* ≥ 1 − 2 = -1/);
assert.match(P.renderProofText(linearSafe), /用方块 \[1\] 的下界.*代入线索 \(3,1\)=2的等式/);

// A verifier can reuse the same algebra for a weighted clue and physical
// total, even though the local square search doesn't generate this proof.
const mixedInput = { N: 3, rows: ['2.?', '?.?', '???'], multi: true,
  evidence: [{ kind: 'clue', cell: 0, value: 2 }, { kind: 'total', value: 1 }], target: { cell: 1, value: 1 } };
const mixedProof = P.proveHint(mixedInput).proof;
mixedProof.root.steps = [{
  kind: 'linear-bound', id: 1, bound: { terms: [[1, 1]], min: 1 },
  rule: { type: 'linear-combination', from: [{ kind: 'clue', cell: 0, side: 'min' }, { kind: 'total', side: 'max' }] },
  conclusions: [{ cell: 1, val: 1 }],
}];
assert(P.verifyProof(mixedProof).ok);
assert.match(P.renderProofHtml(mixedProof), /\[R\] 扣除已知雷/);
assert(!P.verifyProof({ ...mixedProof, multi: false }).ok);

// Previously saved certificates still verify and present outcome headings.
const legacyCovered = structuredClone(covered);
legacyCovered.root.steps = [{ kind: 'derive', conclusions: [{ cell: at(2, 5), val: 1 }], rule: {
  type: 'quad-diff-cover', c1: { cell: 10, value: 3 }, c2: { cell: 11, value: 4 }, tops: [1, 3, 9],
} }];
assert(P.verifyProof(legacyCovered).ok);
const legacyHtml = P.renderProofHtml(legacyCovered);
assert.match(plain(displayOnly(legacyHtml)), /结论 2：绿框 必为雷/);
assert(!/还加上|扣除 2 颗/.test(legacyHtml));
const legacyPlain = legacyHtml.replace(/<[^>]+>/g, ' ');
assert.match(legacyPlain, /将方块 \[1\]、\[2\]、\[3\] 的下界相加：3 ≤/);
assert.match(legacyPlain, /代入线索①的等式.* = 2，得 3 ≤ 2 \+ \(\s*B\s+\+\s+D\s*\)/);
assert.match(legacyPlain, /两边减去 2，得\s+B\s+\+\s+D\s+≥ 3 − 2 = 1/);

const shortQuadInput = {
  N: 5, rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
  evidence: [{ kind: 'quad' }, ...[[21, 2], [9, 4], [5, 3], [11, 6]].map(([cell, value]) => ({ kind: 'clue', cell, value }))],
  target: { cell: 1, value: 0 },
};
const shortQuad = P.proveHint(shortQuadInput).proof;
assert(shortQuad?.verified && shortQuad.root.assume?.val === 1);
assert.deepStrictEqual(P.proofComplexity(shortQuad), { steps: 2, branches: 0 });
assert.strictEqual(shortQuad.root.steps[0].rule.type, 'clue-diff');
assert.strictEqual(shortQuad.root.conflict.type, 'clue-conflict');
assert.match(P.renderProofHtml(shortQuad), /矛盾：/);
console.log('linear proof reuse, [Q] direct covers, and short refutation fallback OK');

// The eight hints from [Q]8x8-26-9056 should use positive deductions only.
const quadRows = ['..2..?..', '.....3.?', '..43...?', '.....4..', '3.......', '...3...2', '........', '..2.32..'];
const quadCases = [
  [at(1, 7), 0, [13, 19]],
  [at(2, 7), 1, [13, 19]],
  [at(3, 7), 0, [13, 19]],
  [at(7, 5), 1, [58, 60]],
  [at(7, 6), 1, [58, 60]],
  [at(5, 3), 0, [43, 58, 60]],
  [at(7, 7), 0, [58, 60, 61]],
  [at(8, 7), 0, [58, 60, 61]],
];
const quadProofs = quadCases.map(([cell, value, clues], i) => {
  const evidence = [...clues.map(cell => ({ kind: 'clue', cell, value: Number(quadRows[cell >> 3][cell % N]) })), { kind: 'quad' }];
  const result = P.proveHint({ N, rows: quadRows, evidence, target: { cell, value } });
  assert(result.ok && result.proof.verified && result.proof.mode === 'direct', result.error);
  const kind = i >= 5 ? 'linear-bound' : i >= 3 ? 'mine-fact' : 'bound';
  assert(result.proof.root.steps.every(s => s.kind === kind));
  if (i >= 5) assert.strictEqual(result.proof.root.steps.length, 2);
  assert.deepStrictEqual(P.proofComplexity(result.proof), { steps: result.proof.root.steps.length, branches: 0 });
  assert(!/假设|反证|\(\d+,\d+\)/.test(P.renderProofHtml(result.proof)));
  return result.proof;
});
const joint = quadProofs[1];
const transfer = joint.root.steps.find(s => s.rule.type === 'intersection' && s.rule.via === 'exclusive');
assert.deepStrictEqual(transfer?.bound, { cells: [at(3, 5), at(3, 6)], side: 'min', value: 1 });
const consumer = joint.root.steps.find(s => s.rule.from.some(ref => ref.kind === 'bound' && ref.id === transfer.id));
assert.deepStrictEqual(consumer?.bound, { cells: [at(1, 7), at(2, 7), at(3, 7)], side: 'max', value: 1 });
assert.match(P.renderProofText(joint), /格组 \(3,5\)、\(3,6\) 至少有 1 颗雷/);
assert.match(P.renderProofHtml(joint), /<b class="pstep-title">结论 2：.*?<\/b><br>[\s\S]+由结论 2/);
assert.match(P.renderProofHtml(joint), /共有格算两次。[\s\S]+2 × \(<b>A<\/b> \+ <b>B<\/b>\) ≥ 2 − 1 = 1/);
const jointMain = displayOnly(P.renderProofHtml(joint));
assert.match(plain(jointMain), /2 × 条纹区 ≥ 2 − 1 = 1。.*向上取整，得 条纹区 ≥ 1/);
for (const p of quadProofs.slice(3, 5)) {
  const [implication, group, resolve] = p.root.steps;
  assert.deepStrictEqual(group.fact.cells, [at(7, 2), at(7, 3), at(8, 2)]);
  assert.deepStrictEqual(implication.fact.cells, group.fact.cells);
  assert.deepStrictEqual(resolve.fact.cells, [p.target.cell]);
  assert.match(P.renderProofHtml(p), /蓝色虚线框标出的格子中至少有一颗雷。.*无论这颗雷在哪个标出的格子里/);
}
for (const mutate of [
  p => { p.quad = false; },
  (p, s) => { s[0].rule.from[2] = s[0].rule.from[1]; }, // double-count the same lower bound
  (p, s) => { s[0].bound.value = 0; }, // overstate the strength of the upper bound
  (p, s) => { s[1].rule.from[2].id = s[1].id; }, // refer to the fact being proved
  (p, s) => { s[1].rule.via = 'union'; }, // the antecedent bounds only the exclusive cells
  (p, s) => { s[1].bound.cells[0] = at(2, 7); }, // false shared group
  (p, s) => { s[1].conclusions = [{ cell: at(3, 5), val: 1 }]; }, // an existential bound doesn't determine a cell
  (p, s) => { s.at(-1).conclusions[0].val = 0; }, // misapply an otherwise correct bound
]) {
  const tampered = structuredClone(joint);
  mutate(tampered, tampered.root.steps);
  assert(!P.verifyProof(tampered).ok, 'tampered intermediate bound certificate must be rejected');
}
const satisfiedSquare = structuredClone(joint);
satisfiedSquare.rows[2] = '..43F..?';
satisfiedSquare.facts = [...P.parseRows(N, satisfiedSquare.rows)];
assert(!P.verifyProof(satisfiedSquare).ok, 'a square with a known mine no longer requires a candidate mine');

// [Q]8x8-26-11789: two upper bounds and an exclusive lower bound force the common cell to be safe.
const twoCaps = P.proveHint({
  N,
  rows: ['......FF', '.....343', '....5...', '.......2', '........', '........', '..?F5...', '..?1?...'],
  evidence: [{ kind: 'clue', cell: at(2, 6), value: 3 }, { kind: 'clue', cell: at(2, 7), value: 4 }, { kind: 'quad' }],
  target: { cell: at(1, 6), value: 0 },
}).proof;
assert(twoCaps?.verified && twoCaps.mode === 'direct');
assert.deepStrictEqual(P.proofComplexity(twoCaps), { steps: 3, branches: 0 });
assert.deepStrictEqual(twoCaps.root.steps.map(s => s.bound), [
  { cells: [at(1, 6), at(2, 5)], side: 'max', value: 1 },
  { cells: [at(1, 6), at(3, 6)], side: 'max', value: 1 },
  { cells: [at(1, 6)], side: 'max', value: 0 },
]);
assert.match(P.renderProofHtml(twoCaps), /2 × <b>A<\/b> \+ \(<b>B<\/b> \+ <b>C<\/b>\) =[\s\S]+2 × <b>A<\/b> ≤ 1 \+ 1 − 1 = 1/);
assert.match(P.renderProofHtml(twoCaps), /向下取整，得 <b>A<\/b> ≤ 0/);
const twoCapsMain = displayOnly(P.renderProofHtml(twoCaps));
assert.match(plain(twoCapsMain), /2 × 绿框 \+ \(蓝区 \+ 橙区\) =.*2 × 绿框 ≤ 1 \+ 1 − 1 = 1.*向下取整，得 绿框 ≤ 0/);
for (const top of [at(1, 5), at(2, 6)]) {
  const tampered = structuredClone(twoCaps);
  // The first square includes the shared cell; the second includes a cell in neither group.
  tampered.root.steps[2].rule.from[2].top = top;
  assert(!P.verifyProof(tampered).ok, 'the lower bound must concern only exclusive cells');
}

// Plain clues give unequal caps (one and two). Neither exclusive pair alone
// suffices, but disjoint pairs guarantee two mines outside the overlap.
const packedCaps = P.proveHint({
  N: 5, rows: ['??1??', '?.?.?', '?1.2.', '?.?.?', '??1??'],
  evidence: [{ kind: 'clue', cell: 2, value: 1 }, { kind: 'clue', cell: 11, value: 1 },
    { kind: 'clue', cell: 13, value: 2 }, { kind: 'clue', cell: 22, value: 1 }],
  target: { cell: 12, value: 0 },
}).proof;
assert(packedCaps?.verified && packedCaps.mode === 'direct');
assert.deepStrictEqual(P.proofComplexity(packedCaps), { steps: 2, branches: 0 });
assert.deepStrictEqual(packedCaps.root.steps.map(s => [s.rule.type, s.bound]), [
  ['sum', { cells: [6, 8, 16, 18], side: 'min', value: 2 }],
  ['intersection', { cells: [12], side: 'max', value: 0 }],
]);
const doubleCounted = structuredClone(packedCaps);
doubleCounted.root.steps[0].rule.from[1] = doubleCounted.root.steps[0].rule.from[0];
assert(!P.verifyProof(doubleCounted).ok, 'overlapping lower-bound groups cannot be summed');

// Three caps share (3,3). The witness includes (3,4), which is in two
// of those caps, but is outside the intersection of all three.
const tripleCaps = P.proveHint({
  N: 5, rows: ['.....', '.1.1.', '....1', '?.1.?', '?...?'],
  evidence: [6, 8, 17, 14].map(cell => ({ kind: 'clue', cell, value: 1 })),
  target: { cell: 12, value: 0 },
}).proof;
assert(tripleCaps?.verified && tripleCaps.mode === 'direct');
assert.deepStrictEqual(P.proofComplexity(tripleCaps), { steps: 1, branches: 0 });
const [triple] = tripleCaps.root.steps;
assert.deepStrictEqual(triple.bound, { cells: [12], side: 'max', value: 0 });
assert.strictEqual(triple.rule.type, 'intersection');
assert.deepStrictEqual(triple.rule.from.map(r => [r.cell, r.side]), [[6, 'max'], [8, 'max'], [17, 'max'], [14, 'min']]);
assert.match(P.renderProofText(tripleCaps), /3 × \(3,3\) \+ \(\(2,5\) \+ \(3,4\) \+ \(4,4\)\) ≤ .*得 3 × \(3,3\) ≤ 1 \+ 1 \+ 1 − 1 = 2/);
for (const tamper of [
  s => { s.rule.from[1] = s.rule.from[0]; }, // repeating a cap is not a new group
  s => { s.rule.from[3] = { kind: 'clue', cell: 8, side: 'min' }; }, // witness now includes the common cell
  s => { s.bound.cells.push(13); }, // (3,4) belongs to only two groups
]) {
  const invalid = structuredClone(tripleCaps);
  tamper(invalid.root.steps[0]);
  assert(!P.verifyProof(invalid).ok, 'the three-group certificate must match its actual sets');
}

// Without a source/target clue pair, the union bound still pins the shared cell.
const singleQuad = P.proveHint({
  N: 3, rows: ['...', '?2?', '?F?'],
  evidence: [{ kind: 'clue', cell: 4, value: 2 }, { kind: 'quad' }],
  target: { cell: 1, value: 1 },
}).proof;
assert(singleQuad?.verified && singleQuad.mode === 'direct');
assert.deepStrictEqual(singleQuad.root.steps.map(s => s.rule.type), ['intersection']);
assert.deepStrictEqual(singleQuad.root.steps[0].bound, { cells: [1], side: 'min', value: 1 });
assert.match(P.renderProofHtml(singleQuad), /并集 .* ≤ 1，相减得 <b>A<\/b> ≥ 2 − 1 = 1/);

// One clue counts only the shared area, even when the clues are not adjacent.
const numericDiff = P.proveHint({
  N: 5, rows: ['??...', '?1.3?', '?????', '?????', '?????'],
  evidence: [{ kind: 'clue', cell: 6, value: 1 }, { kind: 'clue', cell: 8, value: 3 }],
  target: { cell: 4, value: 1 },
}).proof;
assert(numericDiff?.verified && numericDiff.root.steps[0].rule.type === 'clue-diff');
const numericDiffMain = plain(displayOnly(P.renderProofHtml(numericDiff)));
assert.match(numericDiffMain, /结论 1：橙区 全为雷将线索②和线索①相减，得 橙区 = 3 − 1 = 2。所以 橙区 必全为雷/);


// Plain clues, no variant rules: one upper bound and one lower bound pass
// between three different clues. Neither intermediate group determines a cell.
const numericChain = P.proveHint({
  N: 5, rows: ['?????', '..?..', '?121?', '?.?.?', '?????'],
  evidence: [{ kind: 'clue', cell: 11, value: 1 }, { kind: 'clue', cell: 12, value: 2 }, { kind: 'clue', cell: 13, value: 1 }],
  target: { cell: 9, value: 0 },
}).proof;
assert(numericChain?.verified && numericChain.mode === 'direct');
assert.deepStrictEqual(numericChain.root.steps.map(s => s.bound), [
  { cells: [6, 16], side: 'max', value: 1 },
  { cells: [8, 18], side: 'min', value: 1 },
  { cells: [9], side: 'max', value: 0 },
]);
assert(numericChain.root.steps.slice(0, -1).every(s => !s.conclusions));
assert.deepStrictEqual(numericChain.root.steps[1].rule.from[1], { kind: 'bound', id: 1 });
assert.deepStrictEqual(numericChain.root.steps[2].rule.from[1], { kind: 'bound', id: 2 });
console.log('reusable bounds on real [Q], a single clue, and three chained plain clues OK');

// Neither rule family can prove the target alone. In the joint proof, a new
// mine from one family is read by the other, then passed back to the clues.
const mixedCases = [
  {
    rows: ['..5.', '?4..', '.?.?', '?.?.'], multi: true, extra: 'quad', target: { cell: 3, value: 1 },
    chain: ['weighted-clue-unit', 'quad-unit', 'weighted-count'],
  },
  {
    rows: ['...2', '2..?', '?.6?', '.?..'], multi: true, extra: 'conn', target: { cell: 0, value: 0 },
    chain: ['weighted-clue-unit', 'weighted-clue-unit', 'weighted-count', 'weighted-count', 'conn-cut', 'weighted-clue-unit'],
  },
  {
    rows: ['0..1', '23.?', '....', '....'], liar: true, extra: 'conn', target: { cell: 2, value: 1 },
    chain: ['liar-clue-unit', 'weighted-parity', 'weighted-parity', 'conn-cut', 'liar-clue-unit'],
  },
];
for (const { rows, multi, liar, extra, target, chain } of mixedCases) {
  const N = rows.length;
  const clues = [...rows.join('')].flatMap((ch, cell) => /^\d$/.test(ch) ? [{ kind: 'clue', cell, value: Number(ch) }] : []);
  const evidence = [...clues, { kind: extra }];
  const facts = P.parseRows(N, rows), unknown = [...facts.keys()].filter(cell => facts[cell] < 0);
  const possible = [new Set(), new Set(), new Set()];
  const board = facts.slice();
  for (let mask = 0; mask < (1 << unknown.length); mask++) {
    unknown.forEach((cell, i) => { board[cell] = (mask >> i) & 1; });
    const numeric = clues.every(c => E.checkConstraint({ ...c, multi, liar }, board, N));
    const spatial = E.checkConstraint({ kind: extra }, board, N);
    if (numeric) possible[0].add(board[target.cell]);
    if (spatial) possible[1].add(board[target.cell]);
    if (numeric && spatial) possible[2].add(board[target.cell]);
  }
  assert.deepStrictEqual(possible, [new Set([0, 1]), new Set([0, 1]), new Set([target.value])]);
  const input = { N, rows, multi, liar, evidence, target };
  const result = P.proveHint(input);
  assert(result.ok && result.proof.verified && result.proof.root.direct, result.error);
  assert(!P.hasOneStepProof(input));
  const proof = result.proof;
  const steps = proof.root.steps;
  assert.deepStrictEqual(steps.map(s => s.kind === 'derive' ? s.rule.type : s.kind), chain);
  const numbered = [...P.renderProofHtml(proof).matchAll(/<b class="pstep-title">结论 (\d+)：.+?<\/b><br>/g)]
    .map(([, n]) => Number(n));
  assert.deepStrictEqual(numbered, steps.map((_, i) => i + 1));
  const coordinateText = P.renderProofText(proof);
  assert.deepStrictEqual([...coordinateText.matchAll(/^\d+\. 结论 (\d+)：/gm)].map(([, n]) => Number(n)), numbered);
  assert.strictEqual(P.proofComplexity(proof).steps, steps.length);
  assert(!P.verifyProof({ ...proof, [extra]: false }).ok, 'removing the spatial rule must invalidate the handoff');
  const changed = structuredClone(proof);
  const cut = changed.root.steps.find(s => s.rule.type === 'conn-cut' || s.rule.type === 'quad-unit');
  const by = changed.root.steps.indexOf(cut);
  changed.root.steps.splice(by, 1);
  assert(!P.verifyProof(changed).ok, 'the tail must depend on the spatial deduction');
  if (multi && extra === 'conn') {
    assert.deepStrictEqual(steps.filter(s => s.kind === 'weighted-count').map(s => s.id), [1, 2]);
    const wrongId = structuredClone(proof);
    wrongId.root.steps.find(s => s.kind === 'weighted-count' && s.id === 2).id = 1;
    assert(!P.verifyProof(wrongId).ok, 'each appended segment needs a fresh fact ID');
  }
  if (liar) {
    assert.match(coordinateText, /结论 2：.*的雷数为偶数。.*\n3\. 结论 3：.*由结论 2，.*的雷数为偶数/);
    const forward = structuredClone(proof);
    forward.root.steps.find(s => s.rule.type === 'parity-transfer').rule.from = 2;
    assert(!P.verifyProof(forward).ok, 'facts can only reference an earlier step in the same family');
  }
}
console.log('mixed [M]+[Q], [M]+[C] and [L]+[C]: direct handoff, numbering and tamper checks OK');

// (3) Invalid hint (evidence cannot force the target) is refused by the SAT pre-check.
const bad = P.proveHint({ N, rows, evidence: [ev[0]], target: { cell: 0, value: 1 } });
assert(!bad.ok, 'invalid hint must not produce a proof');
const inconsistent = P.proveHint({ N: 3, rows: ['F?.', '???', '??F'], evidence: [{ kind: 'conn' }], target: { cell: 2, value: 0 } });
assert(!inconsistent.ok && /互相矛盾/.test(inconsistent.error), 'inconsistent facts cannot justify either target value');
console.log('invalid hint rejection OK:', bad.error);
console.log('ALL PROVER TESTS PASSED');
