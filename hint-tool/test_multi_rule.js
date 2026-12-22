'use strict';
const assert = require('node:assert/strict');
const E = require('./engine');
const I = require('./ihs');
const P = require('./prover');
const { simplify } = require('./review_model');

const clue = (cell, value) => ({ kind: 'clue', cell, value });
const total = value => ({ kind: 'total', value });

// A coloured neighbour contributes 2 to the clue but only 1 to the total.
const rows = ['2.?', '???', '???'];
assert.deepEqual(I.computeHintsJs(3, rows, { multi: true, conn: false, total: 1 }).backbone, [{ cell: 1, value: 1 }]);
assert.equal(I.computeHintsJs(3, rows, { conn: false, total: 1 }).err, 'inconsistent');
const facts = Int8Array.of(0, -1, 0, 0, 0, 0, 0, 0, 0);
assert.equal(E.solveMax(3, facts, [{ ...clue(0, 2), multi: true }, total(1)]).max, 2);
assert.equal(E.solveMax(3, facts, [clue(0, 2), total(1)]).max, 1);

// Ten through twelve keep one grid character per cell, but render as decimal values.
for (const [grid, target, value, mine] of [
  [['FFF', 'FA.', 'FFF'], 5, 10, 0],
  [['.FF', 'FBF', 'FFF'], 0, 11, 0],
  [['FFF', 'FC.', 'FFF'], 5, 12, 1],
]) {
  const evidence = [clue(4, value), total(7 + mine)];
  const opts = { conn: false, multi: true, total: 7 + mine, propagator: true };
  assert.deepEqual(I.computeHintsJs(3, grid, opts).backbone, [{ cell: target, value: mine }]);
  const result = P.proveHint({ N: 3, rows: grid, multi: true, evidence, target: { cell: target, value: mine } });
  assert(result.ok, result.error);
  assert.match(P.renderProofHtml(result.proof), new RegExp('>' + value + '</div>'));
  assert.equal(P.verifyProof({ ...result.proof, multi: false }).ok, false);
}

// The target's displayed coordinate changes parity after cutting the first row.
const reduction = simplify({
  grid: ['....', '....', '.1..', '....'], target: 4, multi: true,
  evidence: [clue(9, 1), { kind: 'conn' }],
});
assert.deepEqual(reduction.steps, [{ kind: 'row', line: 0 }, { kind: 'col', line: 3 }]);

// In the screenshot, [R] is available but the two weighted clues suffice.
const realRows = ['........', '........', '4.......', '......53', '........', '........', '........', '........'];
const actual = I.computeHintsJs(8, realRows, { multi: true, conn: false, total: 26, propagator: true });
assert.deepEqual(actual.backbone, [{ cell: 29, value: 0 }]);
assert(actual.lines.includes('H 2 29 0 clue:30:5 clue:31:3'));
const pairInput = {
  N: 8, rows: realRows, multi: true, evidence: [clue(30, 5), clue(31, 3)], target: { cell: 29, value: 0 },
};
const realProof = P.proveHint(pairInput);
assert(realProof.ok, realProof.error);
assert.equal(realProof.proof.mode, 'direct');
assert.deepEqual(P.proofComplexity(realProof.proof), { steps: 1, branches: 0 });
assert(P.hasOneStepProof(pairInput));
assert.match(P.renderProofText(realProof.proof), /5 − 3 = 2。 由奇偶性，未染色格 \(4,6\) 必为空/);
const oddDifference = P.proveHint({
  ...pairInput, rows: [...realRows.slice(0, 3), '......63', ...realRows.slice(4)],
  evidence: [clue(31, 3), clue(30, 6)], target: { cell: 29, value: 1 },
}).proof;
assert(oddDifference?.verified && oddDifference.mode === 'direct');
assert.match(P.renderProofText(oddDifference), /6 − 3 = 3。 由奇偶性，未染色格 \(4,6\) 必为雷/);

// #038 / [M][@c]8x8-26-8817. Establish a grey group's exact sum once,
// then substitute it into the difference of the other two clues.
const archivedRows = [...realRows.slice(0, 3), '.....453', ...realRows.slice(4)];
const archived = { ...pairInput, rows: archivedRows, evidence: [clue(29, 4), clue(30, 5), clue(31, 3)],
  target: { cell: 28, value: 0 } };
const short = P.proveHint(archived).proof;
assert(short?.verified && short.mode === 'direct' && !short.root.assume);
assert.deepEqual(P.proofComplexity(short), { steps: 2, branches: 0 });
assert(!P.hasOneStepProof(archived));
assert.deepEqual(short.root.steps.map(({ kind, count, rule }) => [kind, count, rule]), [
  ['weighted-count', { cells: [23, 39], value: 2 }, { type: 'weighted-balance', clue: 31, subtract: [] }],
  ['weighted-count', { cells: [28], value: 0 }, { type: 'weighted-balance', clue: 30, minus: 29, subtract: [1] }],
]);
const shortHtml = P.renderProofHtml(short);
assert(!/反证|假设/.test(shortHtml));
const regionViews = [...shortHtml.matchAll(/class="pstep pweighted">([\s\S]*?)<details class="wr-details">/g)]
  .map(([, view]) => view);
assert.equal(regionViews.length, 2, 'each weighted step starts with a region view and closed details');
const [parityView, compareView] = regionViews;
assert(!regionViews.some(view => /class="pbadge"/.test(view)), 'default figures have no per-cell labels');
const regionCells = (view, color, N = 8) => [...view.matchAll(/class="pc [^"]*wr-([a-z]+)[^"]*" style="grid-row:(\d+);grid-column:(\d+)"/g)]
  .filter(([, name]) => name === color)
  .map(([, , row, col]) => (+row - 1) * N + (+col - 1));
assert.deepEqual(regionCells(parityView, 'violet'), [23, 39]);
assert.deepEqual(regionCells(compareView, 'violet'), regionCells(parityView, 'violet'));
assert.deepEqual(regionCells(compareView, 'shared'), [21, 22, 37, 38]);
assert.deepEqual(regionCells(compareView, 'orange'), [20, 28, 36]);
const stripTags = view => view.replace(/<[^>]+>/g, '');
assert.match(stripTags(parityView), /合计 3，由奇偶性，紫区恰有 1 颗雷（计 2）/);
assert.match(stripTags(compareView), /将线索②（5）和线索①（4）相减，得 紫区 − 橙区 = 5 − 4 = 1。结论 1 已知紫区计 2，所以橙区计 2 − 1 = 1。绿框是灰格，有雷就计 2，所以绿框格必为空/);
assert.match(shortHtml, /线索③（3）的未知邻格加权雷数为 3，由奇偶性，灰格 <b>E<\/b>、<b>I<\/b> 恰有 1 颗雷。<\/div>/);
assert.doesNotMatch(shortHtml, /灰格贡献是偶数|它最多是 2/);
assert.match(shortHtml, /5 − 4 = 1。<br>代入结论 1.*<b>B<\/b> \+ <b>F<\/b> \+ 2 × <b>A<\/b> = 1/);
assert.match(shortHtml, /2 × <b>A<\/b> 至多为 1；灰格有雷就贡献 2/);
for (const removed of archived.evidence) {
  const weaker = P.proveHint({ ...archived, evidence: archived.evidence.filter(c => c !== removed) });
  assert.match(weaker.error, /反例盘面/);
}
for (const remap of [i => (i % 8) * 8 + (i >> 3), i => 63 - i]) {
  const grid = [];
  [...archivedRows.join('')].forEach((ch, i) => { grid[remap(i)] = ch; });
  const p = P.proveHint({ ...archived, rows: grid.join('').match(/.{8}/g),
    evidence: archived.evidence.map(c => clue(remap(c.cell), c.value)).reverse(),
    target: { cell: remap(28), value: 0 } }).proof;
  assert(p?.verified && p.mode === 'direct');
  assert.deepEqual(P.proofComplexity(p), { steps: 2, branches: 0 });
  const mirrored = [...P.renderProofHtml(p).matchAll(/class="pstep pweighted">([\s\S]*?)<details class="wr-details">/g)]
    .map(([, view]) => view);
  const sameGroup = [23, 39].map(remap).sort((a, b) => a - b);
  assert.deepEqual(regionCells(mirrored[0], 'violet'), sameGroup);
  assert.deepEqual(regionCells(mirrored[1], 'violet'), sameGroup);
}
for (const tamper of [
  p => { p.multi = false; },
  (_, a) => { a.count.value = 1; }, // physical count is not weighted count
  (_, a) => { a.count.cells = [22, 23]; }, // choosing either particular cell isn't licensed by parity
  (_, a) => { a.count.cells = [23, 23, 39]; }, // repeated cell
  (_, a) => { a.conclusions = [{ cell: 23, val: 1 }]; }, // exactly one is not a specific mine
  (_, a) => { a.rule.minus = 24; }, // board number not used as evidence
  (_, a) => { a.rule.subtract = [1]; }, // self reference
  (_, a, b) => { b.rule.subtract = []; }, // neglect a needed group
  (_, a, b) => { b.rule.subtract = [1, 1]; }, // double subtraction
  (_, a, b) => { b.conclusions[0].val = 1; },
]) {
  const p = structuredClone(short);
  tamper(p, ...p.root.steps);
  assert(!P.verifyProof(p).ok, 'the checker must rebuild the weighted equation and its dependencies');
}

// #041 / [M][@c]8x8-26-10098. A third clue caps the exclusive region
// of 6; then 4 can spare at most one point for its two weight-2 cells.
const quotaInput = {
  N: 8, multi: true, rows: ['........', '........', '..643...', '2.......', '........', '........', '.......4', '........'],
  evidence: [clue(18, 6), clue(19, 4), clue(24, 2)], target: { cell: 12, value: 0 },
};
const quotaProof = P.proveHint(quotaInput).proof;
assert(quotaProof?.verified && quotaProof.mode === 'direct' && !quotaProof.root.assume);
assert.deepEqual(P.proofComplexity(quotaProof), { steps: 2, branches: 0 });
assert.deepEqual(quotaProof.root.steps.map(s => s.bound), [
  { terms: [[10, 2], [11, 1], [26, 2], [27, 1]], min: 3 },
  { terms: [[12, -2], [28, -2]], min: -1 },
]);
assert.deepEqual(quotaProof.root.steps[1].conclusions, [{ cell: 12, val: 0 }, { cell: 28, val: 0 }]);
const weightedQuotaViews = proof => [...P.renderProofHtml(proof).matchAll(/class="pstep pformula pweighted-quota">([\s\S]*?)<details class="wr-details">/g)]
  .map(([, view]) => view);
const quotaViews = weightedQuotaViews(quotaProof);
assert.equal(quotaViews.length, 2);
assert.deepEqual(regionCells(quotaViews[0], 'shared'), [10, 11, 26, 27]);
assert.deepEqual(regionCells(quotaViews[1], 'shared'), regionCells(quotaViews[0], 'shared'));
assert.deepEqual(regionCells(quotaViews[1], 'orange'), [12, 28]);
assert.match(quotaViews[0], /<b class="pstep-title">结论 1：.*?条纹区<\/span> 至少计 3 点<\/b><br>/);
assert.match(stripTags(quotaViews[0]), /金区.*最多计 2 点；蓝区最多计 1 点/);
assert.match(stripTags(quotaViews[1]), /橙区最多计 4 − 3 = 1 点。.*有雷就至少计 2 点/);
for (const removed of quotaInput.evidence) {
  assert.match(P.proveHint({ ...quotaInput, evidence: quotaInput.evidence.filter(c => c !== removed) }).error, /反例盘面/);
}
const tooStrong = structuredClone(quotaProof);
tooStrong.root.steps[0].bound.min++;
assert(!P.verifyProof(tooStrong).ok);
const transpose = i => (i % 8) * 8 + (i >> 3);
const transposed = [];
[...quotaInput.rows.join('')].forEach((ch, i) => { transposed[transpose(i)] = ch; });
const transposedProof = P.proveHint({ ...quotaInput, rows: transposed.join('').match(/.{8}/g),
  evidence: quotaInput.evidence.map(c => clue(transpose(c.cell), c.value)).reverse(), target: { cell: transpose(12), value: 0 },
}).proof;
assert(transposedProof?.verified && transposedProof.mode === 'direct');
assert.deepEqual(P.proofComplexity(transposedProof), { steps: 2, branches: 0 });

// The third clue also touches cell 2 in the consumer's overlap with the
// producer. It cancels in the difference, so only cells 1 and 11 transfer.
// Complementing the non-clue cells reverses lower and upper bounds.
for (const [rows, values, value] of [
  [['.....', '.466F', '?.F..', '.....', '....F'], [4, 6, 6], 0],
  [['.....', '.644?', 'F.?..', '.....', '....?'], [6, 4, 4], 1],
]) {
  const evidence = [clue(6, values[0]), clue(8, values[2]), clue(7, values[1])];
  const input = { N: 5, rows, multi: true, evidence, target: { cell: 5, value } };
  const proof = P.proveHint(input).proof;
  assert(proof?.verified && proof.mode === 'direct');
  assert.deepEqual(P.proofComplexity(proof), { steps: 2, branches: 0 });
  const [source, result] = proof.root.steps;
  const sign = value ? -1 : 1;
  assert.deepEqual(source.bound, { terms: [[1, 2 * sign], [11, 2 * sign]], min: 2 * sign });
  assert.deepEqual(result.conclusions, [{ cell: 5, val: value }], 'the orange ordinary cells remain unknown');
  const [first, second] = weightedQuotaViews(proof);
  assert.deepEqual(regionCells(first, 'shared', 5), [1, 11]);
  assert.deepEqual(regionCells(second, 'shared', 5), [1, 11]);
  assert.deepEqual(regionCells(second, 'orange', 5), [0, 2, 5]);
  assert.match(stripTags(second), value ? /橙区的染色格 必为雷.*橙区至少计 5 − 2 = 3 点/
    : /橙区的染色格 必为空.*橙区最多计 3 − 2 = 1 点/);
  const tampered = structuredClone(proof);
  tampered.root.steps[1].conclusions.unshift({ cell: 0, val: value });
  assert(!P.verifyProof(tampered).ok);
  for (const removed of evidence) {
    assert.match(P.proveHint({ ...input, evidence: evidence.filter(c => c !== removed) }).error, /反例盘面/);
  }
}

// A different layout transfers a group of weight-1 cells and constrains a
// mixed remainder. The group need not contain any coloured cells.
const ordinaryGroup = P.proveHint({ N: 5, multi: true, rows: ['..F..', '2.?..', '.4F..', '.....', '?2...'],
  evidence: [clue(21, 2), clue(5, 2), clue(11, 4)], target: { cell: 1, value: 0 } }).proof;
assert(ordinaryGroup?.verified && ordinaryGroup.mode === 'direct');
assert.deepEqual(P.proofComplexity(ordinaryGroup), { steps: 2, branches: 0 });
assert.deepEqual(ordinaryGroup.root.steps[0].bound, { terms: [[6, 1], [10, 1]], min: 1 });
assert.deepEqual(ordinaryGroup.root.steps[1].conclusions, [{ cell: 1, val: 0 }]);

const flagged = P.proveHint({ ...pairInput, rows: ['........', '........', '4......F', ...realRows.slice(3)] }).proof;
assert(flagged?.verified && flagged.mode === 'direct');
assert.match(P.renderProofText(flagged), /5 − 2 = 3.*3 − 2 = 1.*3 − 1 = 2/);

// [M][@c]8x8-26-10098: pass a lower bound to the other clue, then tighten
// its grey region's budget by parity. The previous subtraction took two cards.
const adjacentInput = {
  N: 8, rows: ['...?.2..', '....2...', '..643?..', '2...2...', '...6.5..', '........', '.......4', '........'],
  multi: true, evidence: [clue(19, 4), clue(20, 3)], target: { cell: 11, value: 1 },
};
const adjacent = P.proveHint(adjacentInput).proof;
assert(adjacent?.verified && adjacent.mode === 'direct');
assert.deepEqual(adjacent.root.steps, [{
  kind: 'weighted-overlap',
  rule: { type: 'weighted-overlap', source: 20, clue: 19, method: 'bound-transfer', region: 'shared' },
  conclusions: [{ cell: 11, val: 1 }, { cell: 27, val: 1 }],
}]);
const adjacentView = P.renderProofHtml(adjacent).match(/class="pstep pweighted">([\s\S]*?)<details class="wr-details">/)[1];
assert.deepEqual(regionCells(adjacentView, 'shared'), [11, 27]);
assert.deepEqual(regionCells(adjacentView, 'orange'), [13, 29]);
assert.deepEqual(regionCells(adjacentView, 'violet'), [10, 26]);
assert.doesNotMatch(adjacentView, /class="pbadge"/);
assert.match(stripTags(adjacentView), /线索②（3）中，橙区最多计 2 点，所以条纹区至少计 3 − 2 = 1 点。.*线索①（4）最多给紫区留下 4 − 1 = 3 点；紫区都是灰格，只能计偶数，所以最多计 2 点。.*条纹区至少计 4 − 2 = 2 点.*条纹区必全为雷/);
for (const output of [P.renderProofText(adjacent), P.renderProofHtml(adjacent)]) {
  assert.doesNotMatch(output, /相减抵消共有格|0 − |-2～0|介于 -2/);
}
assert.match(P.renderProofText(adjacent), /\(2,4\)、\(4,4\) 必全为雷/);

// Both clues allow zero in the shared region, so neither can send a
// positive lower bound. Only the intersection rules out every other sum.
const domainInput = {
  N: 5, rows: ['?????', '..?.?', '?21??', '..?.?', '?????'],
  multi: true, evidence: [clue(11, 2), clue(12, 1)], target: { cell: 6, value: 0 },
};
const domain = P.proveHint(domainInput).proof;
assert(domain?.verified && domain.mode === 'direct');
assert.equal(domain.root.steps[0].rule.method, 'domain-intersection');
assert.deepEqual(domain.root.steps[0].conclusions, [{ cell: 6, val: 0 }, { cell: 16, val: 0 }]);
assert.match(P.renderProofText(domain), /共有格计 0 或 1 点.*共有格计 0 或 2 点.*只有 0 点，共有格必全为空/);
assert.match(P.renderProofHtml(domain), /逐格算式/);
const domainWithFlag = P.proveHint({ ...domainInput,
  rows: ['?????', '..F.?', '?43??', '..?.?', '?????'], evidence: [clue(11, 4), clue(12, 3)],
}).proof;
assert(domainWithFlag?.verified);
assert.equal(domainWithFlag.root.steps[0].rule.method, 'domain-intersection');
assert.match(P.renderProofText(domainWithFlag), /3 − 2 = 1.*4 − 2 = 2.*共有格必全为空/);

for (const [input, proof] of [[adjacentInput, adjacent], [domainInput, domain]]) {
  assert.deepEqual(P.proofComplexity(proof), { steps: 1, branches: 0 });
  assert(P.hasOneStepProof(input));
  for (const dropped of input.evidence) {
    assert.match(P.proveHint({ ...input, evidence: input.evidence.filter(c => c !== dropped) }).error, /反例盘面/);
  }
  for (const tamper of [
    s => { s.rule.source = s.rule.clue; },
    s => { s.rule.region = 'rest'; },
    s => { s.conclusions[0].val ^= 1; },
  ]) {
    const invalid = structuredClone(proof);
    tamper(invalid.root.steps[0]);
    assert(!P.verifyProof(invalid).ok);
  }
}
const wrongMethod = structuredClone(domain);
wrongMethod.root.steps[0].rule.method = 'bound-transfer';
assert(!P.verifyProof(wrongMethod).ok);

// [M][@c]8x8-26-11346: keep two cards, but take the top clue's exact
// 1 point directly and subtract the two adjacent clues on the second card.
const localInput = {
  N: 8, multi: true, rows: ['.....F5F', '......7.', '......4.', '......5.', '........', '........', '.....5..', '....2...'],
  evidence: [clue(6, 5), clue(22, 4), clue(30, 5)], target: { cell: 38, value: 0 },
};
for (const evidence of [localInput.evidence, localInput.evidence.slice().reverse()]) {
  const p = P.proveHint({ ...localInput, evidence }).proof;
  assert(p?.verified && p.mode === 'direct');
  assert.deepEqual(P.proofComplexity(p), { steps: 2, branches: 0 });
  assert.deepEqual(p.root.steps.map(({ count, rule }) => [count, rule]), [
    [{ cells: [13, 15], value: 1 }, { type: 'weighted-balance', clue: 6, subtract: [] }],
    [{ cells: [38], value: 0 }, { type: 'weighted-balance', clue: 30, minus: 22, subtract: [1] }],
  ]);
  const [first, second] = [...P.renderProofHtml(p).matchAll(/class="pstep pweighted">([\s\S]*?)<details class="wr-details">/g)]
    .map(([, view]) => view);
  assert.deepEqual(regionCells(first, 'violet'), [13, 15]);
  assert.deepEqual(regionCells(second, 'violet'), [13, 15]);
  assert.deepEqual(regionCells(second, 'blue'), [37, 38, 39]);
  assert.match(stripTags(first), /线索①（5）扣除已知雷后，剩余 2 格（紫区）恰好计 5 − 4 = 1 点/);
  assert.match(stripTags(second), /将线索③（5）和线索②（4）相减，得 蓝区 = 1 \+ 紫区.*蓝区计 1 \+ 1 = 2。由奇偶性，绿框格必为空/);
}

// [M][@c]8x8-26-9851: adding and subtracting three clues leaves at most
// three points for the target, which would cost four.
const comboInput = {
  N: 8, multi: true, rows: ['........', '2.2.3...', '.2.2...?', '4.4.?FFF', '.F44F753', '..3.FF?0', '.6.7.F51', '.....F4F'],
  evidence: [clue(8, 2), clue(10, 2), clue(17, 2)], target: { cell: 1, value: 0 },
};
const comboMine = { ...comboInput, rows: [comboInput.rows[0], '3.6.3...', ...comboInput.rows.slice(2)],
  evidence: [clue(8, 3), clue(10, 6), clue(17, 2)], target: { cell: 1, value: 1 } };
const comboFour = {
  N: 5, multi: true, rows: ['..?.?', '4.55.', '?F...', '....2', '..?..'],
  evidence: [clue(19, 2), clue(7, 5), clue(5, 4), clue(8, 5)], target: { cell: 13, value: 0 },
};
for (const [input, bound, wording] of [
  [comboInput, { terms: [[1, -4]], min: -3 }, /蓝区 \+ 2 × 绿框 = 2 \+ 紫区.*右边最多计 2 \+ 1 = 3 点.*绿框格有雷会计 4 点，所以必为空/],
  [comboMine, { terms: [[1, 4]], min: 1 }, /右边至少计 7 点.*绿框格至少要计 1 点，必为雷/],
  [comboFour, { terms: [[13, -2]], min: -1 }, /扣掉左边固定的 2 点，绿框格最多分到 1 点/],
]) {
  const proof = P.proveHint(input).proof;
  assert(proof?.verified && proof.mode === 'direct');
  assert.deepEqual(P.proofComplexity(proof), { steps: 1, branches: 0 });
  assert(P.hasOneStepProof(input));
  assert.deepEqual(proof.root.steps[0].bound, bound);
  assert.equal(proof.root.steps[0].rule.from.length, input.evidence.length);
  const view = P.renderProofHtml(proof).match(/class="pstep pformula pweighted-combination">([\s\S]*?)<details class="wr-details">/)[1];
  assert.match(stripTags(view), wording);
  if (input === comboInput) {
    assert.deepEqual(regionCells(view, 'blue'), [0, 2, 3, 9, 11]);
    assert.deepEqual(regionCells(view, 'violet'), [25]);
  }
  for (const removed of input.evidence) {
    assert.match(P.proveHint({ ...input, evidence: input.evidence.filter(c => c !== removed) }).error, /反例盘面/);
  }
  const forged = structuredClone(proof);
  forged.root.steps[0].bound.min++;
  assert(!P.verifyProof(forged).ok);
}

// [M][@c]8x8-26-7810: the three shared cells need at least one whole
// mine. The two upper clues count each of those mines at least twice.
const wholeInput = {
  N: 8, multi: true, rows: ['........', '........', '........', '..4..3.2', '........', '......8.', '........', '........'],
  evidence: [clue(29, 3), clue(31, 2), clue(46, 8)], target: { cell: 30, value: 0 },
};
for (const map of [c => c, transpose]) {
  const input = {
    ...wholeInput,
    rows: wholeInput.rows.map((_, r) => Array.from({ length: 8 }, (_, c) => {
      const i = map(r * 8 + c);
      return wholeInput.rows[Math.floor(i / 8)][i % 8];
    }).join('')),
    evidence: wholeInput.evidence.map(c => clue(map(c.cell), c.value)),
    target: { cell: map(30), value: 0 },
  };
  const proof = P.proveHint(input).proof;
  assert(proof?.verified && proof.mode === 'direct');
  assert.deepEqual(P.proofComplexity(proof), { steps: 2, branches: 0 });
  assert(!P.hasOneStepProof(input));
  const [first, second] = proof.root.steps;
  const group = [37, 38, 39].map(map);
  assert.equal(first.rule.divisor, 2);
  assert.deepEqual(first.bound, { terms: group.map(c => [c, 1]), min: 1 });
  assert.deepEqual(second.bound, { terms: [[map(30), -4]], min: -3 });
  assert.deepEqual(second.rule.from.at(-1), { kind: 'linear', id: 1, factor: 2 });
  const html = P.renderProofHtml(proof);
  const views = [...html.matchAll(/class="pstep pformula pweighted-whole-mines">([\s\S]*?)<details class="wr-details">/g)]
    .map(([, view]) => view);
  assert.equal(views.length, 2);
  for (const view of views) assert.deepEqual(regionCells(view, 'violet'), group);
  assert.match(html, /系数向上取整/);
  const explanation = P.renderProofText(proof);
  assert.match(explanation, /最多提供 7 点.*至少要提供 1 点，所以至少有 1 颗雷/);
  assert.match(explanation, /每颗至少占 2 点.*最多分到 5 − 2 = 3 点，而有雷要占 4 点/);
  const forged = structuredClone(proof);
  forged.root.steps[0].rule.divisor = 1;
  assert(!P.verifyProof(forged).ok);
  forged.root.steps[0].rule.divisor = 2;
  forged.root.steps[0].bound.min++;
  assert(!P.verifyProof(forged).ok);
}
const weakerWhole = { ...wholeInput, rows: wholeInput.rows.map((line, i) => i === 5 ? '......7.' : line),
  evidence: [...wholeInput.evidence.slice(0, 2), clue(46, 7)] };
assert.match(P.proveHint(weakerWhole).error, /反例盘面/);

// The next hint in the same game establishes an exact grey group from a
// difference with an ordinary remainder. Render both the detailed card and
// the text proof: each uses the unweighted sum of the grey mine indicators.
const greyGroupProof = P.proveHint({
  ...wholeInput, rows: wholeInput.rows.map((line, i) => i === 3 ? '..4.5342' : line),
  evidence: [clue(29, 3), clue(30, 4), clue(31, 2)], target: { cell: 22, value: 0 },
}).proof;
assert(greyGroupProof?.verified && greyGroupProof.mode === 'direct');
assert.deepEqual(P.proofComplexity(greyGroupProof), { steps: 2, branches: 0 });
assert.match(P.renderProofText(greyGroupProof), /\(3,8\) \+ \(5,8\) = 1：这组灰格恰有 1 颗雷[\s\S]*\(3,7\)、\(5,7\) 必全为空/);
const greyGroupHtml = P.renderProofHtml(greyGroupProof);
assert.equal([...greyGroupHtml.matchAll(/<details class="wr-details">/g)].length, 2);
assert.match(greyGroupHtml, /这组灰格恰有 1 颗雷/);

// [M][@c]8x8-26-8380: two clues relate the endpoints through a third
// ordinary cell. The final clue's odd remainder fixes the target.
const parityInput = {
  N: 8, multi: true,
  rows: ['........', '........', '.F......', '3.5.F.F.', '11256AF.', '2.5.F.F5', '...F..4.', '.4......'],
  evidence: [clue(40, 2), clue(42, 5), clue(57, 4)], target: { cell: 43, value: 1 },
};
const parityOpposite = {
  ...parityInput, rows: [...parityInput.rows.slice(0, 7), '.3......'],
  evidence: [clue(40, 2), clue(42, 5), clue(57, 3)], target: { cell: 43, value: 0 },
};
const parityFlagged = {
  ...parityInput, rows: [...parityInput.rows.slice(0, 4), 'F1256AF.', '3.5.F.F5', ...parityInput.rows.slice(6)],
  evidence: [clue(40, 3), clue(42, 5), clue(57, 4)],
};
for (const input of [parityInput, parityOpposite, parityFlagged]) {
  const { ok, error, proof } = P.proveHint(input);
  assert(ok, error);
  assert(proof.verified && proof.mode === 'direct' && !proof.root.assume);
  assert.deepEqual(P.proofComplexity(proof), { steps: 2, branches: 0 });
  assert(!P.hasOneStepProof(input));
  const value = input.target.value;
  const [chain, transfer] = proof.root.steps;
  assert.deepEqual(chain, { kind: 'weighted-parity', id: 1, parity: { cells: [41, 50], value: 1 - value },
    rule: { type: 'parity-chain', clues: [40, 57] } });
  assert.deepEqual(transfer.conclusions, [{ cell: 43, val: value }]);
  const html = P.renderProofHtml(proof);
  const [first, second] = html.split('class="pstep pweighted pweighted-parity">').slice(1);
  assert.deepEqual(regionCells(first, 'violet'), [41, 50]);
  assert.deepEqual(regionCells(first, 'shared'), [48]);
  assert.deepEqual(regionCells(second, 'violet'), [41, 50]);
  assert.match(stripTags(second), value ? /合计 0 或 2 颗雷.*绿框格 必为雷/ : /恰有 1 颗雷.*绿框格 必为空/);
  const text = P.renderProofText(proof);
  assert.match(text, /\(6,2\)、\(7,3\) (同雷同空|一雷一空)/);
  if (input === parityFlagged) assert.match(text, /线索 \(6,1\)=3 扣除已知雷后剩 2 点，是偶数/);
}
const parityProof = P.proveHint(parityInput).proof;
for (const corrupt of [
  p => { p.root.steps[0].parity.value = 1; },
  p => { p.root.steps[0].rule.clues[1] = 42; },
  p => { p.root.steps[1].rule.from = 2; },
  p => { p.root.steps[1].conclusions[0].val = 0; },
  p => { p.multi = false; },
]) {
  const forged = structuredClone(parityProof);
  corrupt(forged);
  assert(!P.verifyProof(forged).ok);
}
for (const excluded of parityInput.evidence) {
  assert.match(P.proveHint({ ...parityInput, evidence: parityInput.evidence.filter(c => c !== excluded) }).error, /反例盘面/);
}

// Three 3-cell relations cancel two cells and retain one occurring three times.
// Their combined parity isolates the target from a 4-cell clue.
const combinedParity = P.proveHint({
  N: 6, multi: true,
  rows: ['.?.??.', '..2.?.', '?2.2??', '?.3...', '.??...', '...F?.'],
  evidence: [clue(8, 2), clue(13, 2), clue(15, 2), clue(20, 3)],
  target: { cell: 2, value: 1 },
}).proof;
assert(combinedParity?.verified && combinedParity.mode === 'direct');
const [combination, transfer] = combinedParity.root.steps;
assert.deepEqual(combination.parity, { cells: [7, 9, 14], value: 1 });
assert.deepEqual(combination.rule, { type: 'parity-combination', clues: [13, 15, 20] });
assert.deepEqual(transfer.rule, { type: 'parity-transfer', clue: 8, from: 1 });
assert.deepEqual(transfer.conclusions, [{ cell: 2, val: 1 }]);
const combinedHtml = P.renderProofHtml(combinedParity);
const [combinationCard, transferCard] = combinedHtml.split('class="pstep pweighted pweighted-parity">').slice(1);
const [combinationOverview] = combinationCard.split('<details');
assert.deepEqual(regionCells(combinationOverview, 'shared', 6), [19, 21]);
assert.deepEqual(regionCells(combinationOverview, 'violet', 6), [7, 9, 14]);
assert.match(combinationCard, /<summary>逐条核对线索<\/summary>/);
assert.match(stripTags(transferCard), /紫区 的雷数为奇数.*绿框格 必为雷/);
assert.match(P.renderProofText(combinedParity), /\(4,2\)、\(4,4\)各出现偶数次.*\(2,2\)、\(2,4\)、\(3,3\) 各出现一次/);
for (const corrupt of [
  p => { p.root.steps[0].parity.value ^= 1; },
  p => { p.root.steps[0].parity.cells = [7, 9, 19]; },
  p => { p.root.steps[0].rule.clues = [8, 13, 20]; },
  p => { p.root.steps[0].conclusions = [{ cell: 7, val: 1 }]; },
  p => { delete p.root.steps[1].conclusions; },
]) {
  const forged = structuredClone(combinedParity);
  corrupt(forged);
  assert(!P.verifyProof(forged).ok);
}

// With four ordinary neighbors, their parity alone does not determine
// their count. Keep the capacity argument that forces the grey cell.
const needsCapacity = P.proveHint({
  N: 3, rows: ['...', '?5?', '.?.'], multi: true, evidence: [clue(4, 5)], target: { cell: 1, value: 1 },
}).proof;
assert(needsCapacity?.verified);
assert.match(P.renderProofText(needsCapacity), /其余格可计 0 至 4 点.*灰格贡献只能是偶数/);

// The only applicable candidates on a nearly completed large board are above bit 64.
const many = I.computeHintsJs(10, [...Array(9).fill('0000000000'), '000000000.'], { multi: true, conn: false, propagator: true });
assert.deepEqual(many.backbone, [{ cell: 99, value: 0 }]);
assert.equal(many.hints[0].cost, 1);
assert(many.hints[0].evidence[0] >= 88);
console.log('PASS: [M] 加权与物理雷数、10–12、可校验证明、裁剪染色、任意宽度证据掩码');
