'use strict';
const assert = require('node:assert/strict');
const E = require('./engine');
const I = require('./ihs');
const P = require('./prover');
const { simplify } = require('./review_model');

const opts = { liar: true, conn: false, propagator: true };
const clue = (cell, value) => ({ kind: 'clue', cell, value });
const total = value => ({ kind: 'total', value });
const forced = (grid, extra) => I.computeHintsJs(grid.length, grid, { ...opts, ...extra }).backbone;
const regionViews = html => [...html.matchAll(/class="pstep pformula pcount-chain">([\s\S]*?)<details class="wr-details">/g)]
  .map(([, view]) => view);

// Equal to the number is illegal, and the errors can have opposite signs.
assert.deepEqual(forced(['1.', '??']), [{ cell: 1, value: 0 }]);
assert.deepEqual(forced(['0.', '?2'], { total: 1 }), [{ cell: 1, value: 1 }]);
assert.deepEqual(forced(['2.', '..']), []);
assert.deepEqual(forced(['2.', '..'], { total: 3 }), [1, 2, 3].map(cell => ({ cell, value: 1 })));
const facts = Int8Array.of(0, 1, 0, 0);
assert.equal(E.solveMax(2, facts, [{ ...clue(0, 1), liar: true }, total(1)]).max, 1);
facts[1] = 0;
assert.equal(E.solveMax(2, facts, [{ ...clue(0, 1), liar: true }, total(0)]).max, 2);

for (const [rows, value, multi] of [[['FFF', 'F9.', 'FFF'], 9, false], [['FFF', 'FD.', 'FFF'], 13, true]]) {
  const target = { cell: 5, value: 1 };
  assert.deepEqual(forced(rows, { multi, total: 8 }), [target]);
  const result = P.proveHint({ N: 3, rows, liar: true, multi, evidence: [clue(4, value)], target });
  assert(result.ok, result.error);
  assert.match(P.renderProofHtml(result.proof), new RegExp('>' + value + '</div>'));
}

// [L]5x5-10-9366. Independently enumerate the candidate mine placements.
const rows = ['2...3', '..5..', '.2?.3', '....4', '...3.'];
const raw = rows.join('');
const unknown = [...raw].flatMap((ch, i) => ch === '.' ? [i] : []);
const clues = [...raw].flatMap((ch, i) => /\d/.test(ch) ? [clue(i, Number(ch))] : []);
const neighbors = clues.map(c => unknown.map((cell, k) =>
  Math.abs(Math.floor(cell / 5) - Math.floor(c.cell / 5)) <= 1 &&
  Math.abs(cell % 5 - c.cell % 5) <= 1 ? k : -1).filter(k => k >= 0));
const models = [];
for (let mask = 0; mask < 1 << unknown.length; mask++) {
  const bit = i => (mask >> i) & 1;
  if (unknown.reduce((sum, _, i) => sum + bit(i), 0) === 10 &&
      clues.every((c, i) => Math.abs(c.value - neighbors[i].reduce((sum, k) => sum + bit(k), 0)) === 1)) {
    models.push(mask);
  }
}
assert.equal(models.length, 22);
const oracle = unknown.flatMap((cell, k) => {
  const value = (models[0] >> k) & 1;
  return models.every(m => ((m >> k) & 1) === value) ? [{ cell, value }] : [];
});
assert.deepEqual(oracle, [{ cell: 3, value: 0 }, ...[8, 9, 13, 18, 24].map(cell => ({ cell, value: 1 }))]);
assert.deepEqual(forced(rows, { total: 10 }), oracle);

const selected = ids => clues.filter(c => ids.includes(c.cell));
for (const target of oracle) {
  const steps = target.cell >= 13 ? 1 : 2;
  const evidence = selected(steps === 1 ? [19] : [4, 14, 19]);
  const input = { N: 5, rows, evidence, target, liar: true };
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  const { proof } = result;
  assert.deepEqual(P.proofComplexity(proof), { steps, branches: 0 });
  assert.match(P.renderProofHtml(proof), /\[L\] 误差/);
  assert.equal(P.verifyProof({ ...proof, liar: false }).ok, false);
  if (steps === 2) assert.match(P.renderProofText(proof), /可为 1 或 2 颗雷。.*可为 0 或 2 颗雷。取交集/);
  assert.equal(P.proveHint({ ...input, target: { ...target, value: 1 - target.value } }).ok, false);
}
assert.deepEqual(simplify({ grid: rows, target: 3, evidence: selected([4, 14, 19]), liar: true }).steps,
  [{ kind: 'crop', rows: [0, 1, 2, 3, 4], cols: [3, 4] }]);

// [L]6x6-14-7934: of the shared and exclusive flags, only (4,3) contributes to the difference.
const differenceInput = {
  N: 6, rows: ['....0.', '..5...', '25....', '.FFF..', '3F5?.1', '.??0.2'], liar: true,
  evidence: [clue(12, 2), clue(13, 5)], target: { cell: 14, value: 0 },
};
const difference = P.proveHint(differenceInput).proof;
assert(difference?.verified && difference.root.direct);
assert.deepEqual(P.proofComplexity(difference), { steps: 1, branches: 0 });
const differenceText = P.renderProofText(difference);
assert.match(differenceText, /（4 或 6）和线索 \(3,1\)（1 或 3）作差，扣去多出的 1 颗已知雷，得\(3,3\)的雷数为 0 或 2 或 4。这一区只有 1 格，所以 \(3,3\) 必为空。/);
assert.doesNotMatch(differenceText, /公共邻格抵消|取交集/);
assert.match(P.renderProofHtml(difference), /wr-orange">橙区<\/span>的雷数为 0 或 2 或 4。这一区只有 1 格，所以 <b>A<\/b> 必为空。/);

// The next move on the same board: either shared count uses the zero clue's
// only mine slot before considering any of the three safe neighbors.
const quotaInput = {
  ...differenceInput, rows: ['....0.', '..5...', '255...', '.FFF..', '3F5?.1', '.??0.2'],
  evidence: [clue(4, 0), clue(8, 5), clue(14, 5)],
};
const safeNeighbors = [5, 10, 11];
let commonSteps;
for (const cell of safeNeighbors) {
  const input = { ...quotaInput, target: { cell, value: 0 } };
  const { proof } = P.proveHint(input);
  assert(proof?.verified && proof.root.direct);
  assert.deepEqual(P.proofComplexity(proof), { steps: 2, branches: 2 });
  assert(!P.hasOneStepProof(input));
  assert.deepEqual(proof.root.steps[0].conclusions, safeNeighbors.map(cell => ({ cell, val: 0 })));
  if (commonSteps) assert.deepEqual(proof.root.steps, commonSteps);
  commonSteps = proof.root.steps;
  assert.match(P.renderProofText(proof), /\(1,4\)、\(2,4\) 中至少有 1 颗雷，已用完.*余量，所以 \(1,6\)、\(2,5\)、\(2,6\) 全为空。/);
  assert.match(P.renderProofHtml(proof), /<b>A<\/b>、<b>B<\/b> 中至少有 1 颗雷，.*<b>C<\/b>、<b>D<\/b>、<b>E<\/b> 全为空。/);
  const omitted = structuredClone(proof);
  omitted.root.steps[0].rule.cases.pop();
  assert.equal(P.verifyProof(omitted).ok, false);
}
const withoutFlag = { ...quotaInput, rows: quotaInput.rows.map((r, i) => i === 3 ? '.FF...' : r) };
assert.equal(P.proveHint({ ...withoutFlag, target: { cell: 5, value: 0 } }).ok, false);

// The pair makes (2,2) and (2,4) match, so they consume 0 or 2 mines.
// Either choice leaves quota in some cases; the third clue's allowed counts
// still determine (1,2), and changing its displayed value reverses the result.
for (const value of [0, 1]) {
  const input = { N: 4, liar: true, rows: [`?.${value + 1}?`, '?.?.', '?2.2', '??.?'],
    evidence: [clue(2, value + 1), clue(9, 2), clue(11, 2)], target: { cell: 1, value } };
  const { proof } = P.proveHint(input);
  assert(proof?.verified && proof.root.direct);
  assert.equal(proof.root.steps[0].rule.type, 'liar-pair-quota');
  const text = P.renderProofText(proof);
  assert.match(text, /公共区有 0 颗雷时，.*甲区需 1 或 3 颗雷，但该区只有 1 格，所以 \(2,2\) 必为雷.*相加得 2 颗雷/);
  assert.match(text, /公共区有 1 颗雷时，.*甲区需 0 或 2 颗雷；该区 1 格可取 0 或 1 颗雷，只剩 0 颗雷，所以 \(2,2\) 必为空.*相加得 0 颗雷/);
  assert.match(text, /\(2,2\)、\(2,4\) 合计只能是 0 或 2 颗雷/);
  assert.equal(text.match(/实际为 1 或 3 颗雷/g).length, 2 + value);
  const differences = value ? '-1 或 1 或 3' : '-2 或 0 或 2';
  assert(text.includes(`得 ${differences}，(1,2) 这 1 格可取 0 或 1 颗雷，只剩 ${value} 颗雷`));
  assert.match(P.renderProofHtml(proof), new RegExp(`只剩 ${value} 颗雷，[^<]*所以 <b>[A-Z]<\\/b> 必为`));
  assert.equal(P.proveHint({ ...input, evidence: input.evidence.slice(0, 2) }).ok, false);
}

// A partial weighted domain forces the 1-point cell and leaves the 2-point
// cell open. The explanation must rule out the opposite value of the 1-point cell.
const weightedProjection = {
  N: 4, liar: true, multi: true, rows: ['.???', '.20.', '.?.?', 'F3??'],
  evidence: [clue(5, 2), clue(6, 0), clue(13, 3)], target: { cell: 0, value: 1 },
};
const projected = P.proveHint(weightedProjection).proof;
assert(projected?.verified && projected.root.direct);
assert.equal(projected.root.steps[0].rule.type, 'liar-pair-quota');
assert.deepEqual(projected.root.steps[0].conclusions, [{ cell: 0, val: 1 }]);
for (const output of [P.renderProofText(projected), P.renderProofHtml(projected)]) {
  assert.equal(output.match(/扣去已知雷的 2 点，未知邻格需 0 或 2 点/g).length, 1);
  assert.match(output, /去掉负数只剩 1 或 3/);
  assert.match(output, /为空（0 点），其余 1 个 2 点格可取 0 或 2 点，总计 0 或 2 点，凑不出 1 或 3 点/);
}
for (const value of [0, 1]) {
  assert.equal(P.proveHint({ ...weightedProjection, target: { cell: 4, value } }).ok, false);
}

// Different narrowed subtotals can share the same free contribution. The
// 2-point cell adds {0, 2} after taking the union {3, 5} of the branches.
const sharedFree = P.proveHint({
  N: 5, liar: true, multi: true, rows: ['.4..?', '.5...', '..3..', '???..', '?F?..'],
  evidence: [clue(1, 4), clue(6, 5), clue(12, 3)], target: { cell: 10, value: 1 },
}).proof;
assert(sharedFree?.verified && sharedFree.root.direct);
assert.equal(sharedFree.root.steps[0].rule.type, 'liar-pair-quota');
for (const output of [P.renderProofText(sharedFree), P.renderProofHtml(sharedFree)]) {
  assert.match(output, /公共区有 0 点时，.*?受限部分相加得 3 点。/);
  assert.match(output, /公共区有 2 点时，.*?受限部分相加得 3 或 5 点。/);
  assert.match(output, /合并各情况，受限格共 3 或 5 点，其余 1 个 2 点格可取 0 或 2 点，.*?合计 3 或 5 或 7 点。/);
  assert.equal(output.match(/其余 1 个 2 点格可取 0 或 2 点/g).length, 1);
}

// Both sides can have exclusive cells. A weight-2 cell does not affect the
// difference parity, so only the weight-1 cell is determined.
const weightedDifference = P.proveHint({
  N: 4, rows: ['....', '?33?', '?..?', '????'], liar: true, multi: true,
  evidence: [clue(5, 3), clue(6, 3)], target: { cell: 0, value: 0 },
}).proof;
assert(weightedDifference?.verified && weightedDifference.root.direct);
assert.deepEqual(weightedDifference.root.steps[0].conclusions, [{ cell: 0, val: 0 }]);
assert.match(P.renderProofText(weightedDifference), /\(1,1\)的点数减\(1,4\)的点数为 -2 或 0 或 2。按两区各格的权重，所以 \(1,1\) 必为空。/);

// [L]5x5-10-12760: one mine in the three unknown neighbors leaves two
// mines for the two unknown cells outside the clue's neighborhood.
const complementInput = {
  N: 5, rows: ['.F2FF', '.F413', '.2?30', '.5FF?', '.F430'], liar: true,
  evidence: [clue(11, 2), total(10)], target: { cell: 0, value: 1 },
};
const complement = P.proveHint(complementInput).proof;
assert(complement?.verified && complement.root.direct);
assert.deepEqual(P.proofComplexity(complement), { steps: 1, branches: 0 });
assert(P.hasOneStepProof(complementInput));
assert.deepEqual(complement.root.steps[0].conclusions, [{ cell: 0, val: 1 }, { cell: 20, val: 1 }]);
assert.match(P.renderProofText(complement), /未知邻格恰有 1 颗雷。.*10 − 7 = 3 颗雷.*其余未知格的 2 格合计 2 颗雷/);
assert.match(P.renderProofHtml(complement), /橙区<\/span>的 2 格合计 2 颗雷/);
assert.equal(P.verifyProof({ ...complement, total: 9 }).ok, false);
assert.equal(P.verifyProof({ ...complement, total: null }).ok, false);

// The same partition works with exact, weighted, and weighted error clues.
for (const mode of [{ digit: 2 }, { digit: 4, multi: true }, { digit: 5, multi: true, liar: true }]) {
  for (const value of [0, 1]) {
    const result = P.proveHint({
      N: 3, rows: [mode.digit + 'F?', '..?', '??.'], ...mode,
      evidence: [clue(0, mode.digit), total(2 + value)], target: { cell: 8, value },
    });
    assert(result.ok, result.error);
    assert.equal(result.proof.root.steps[0].rule.type, 'total-partition');
    assert(P.verifyProof(result.proof).ok);
  }
}

// [R] also constrains the inside. The remaining mine need not fix either outside cell.
const inward = {
  N: 3, rows: ['1.?', '..?', '?..'], liar: true,
  evidence: [clue(0, 1), total(1)], target: { cell: 3, value: 0 },
};
const inner = P.proveHint(inward).proof;
assert(inner?.verified && P.hasOneStepProof(inward));
assert.deepEqual(P.proofComplexity(inner), { steps: 1, branches: 0 });
assert.deepEqual(inner.root.steps[0].conclusions, [1, 3, 4].map(cell => ({ cell, val: 0 })));
assert.equal(P.proveHint({ ...inward, target: { cell: 8, value: 1 } }).ok, false);

// Eliminating two occurrences of a shared unknown must use the flipped parity.
const parityRows = ['10..', '211?', '..0?', '21.2'];
const parity = P.proveHint({
  N: 4, rows: parityRows, liar: true, target: { cell: 3, value: 1 },
  evidence: [1, 4, 5, 6, 10, 12, 13, 15].map(i => clue(i, Number(parityRows.join('')[i]))),
}).proof;
assert(parity?.verified && parity.root.steps.some(s => s.kind === 'weighted-parity'));
assert.match(P.renderProofText(parity), /实际值与显示值奇偶相反.*偶数次，全部划掉/);
assert.match(P.renderProofHtml(parity), /实际值与显示值奇偶相反/);
const forged = structuredClone(parity);
forged.root.steps[0].parity.value ^= 1;
assert.equal(P.verifyProof(forged).ok, false);

// [L]6x6-14-9962: shared capacity tightens the middle clue. Its difference
// with the third clue and a second use of the source force the target.
const overlapInput = {
  N: 6, rows: ['...1..', '.....4', '...32.', '?..F12', '2.44..', '......'], liar: true,
  evidence: [clue(3, 1), clue(11, 4), clue(16, 2)], target: { cell: 17, value: 1 },
};
const overlap = P.proveHint(overlapInput).proof;
assert(overlap?.verified && overlap.root.direct);
assert.equal(overlap.root.steps[0].rule.type, 'liar-count-chain');
assert.deepEqual(P.proofComplexity(overlap), { steps: 3, branches: 0 });
assert.match(P.renderProofText(overlap), /至少有 3 − 2 = 1 颗雷[\s\S]*结论 1：排除 0[\s\S]*2 − \(0 或 2\)，差值只可能是 0 或 2 颗雷[\s\S]*2 × \(3,6\) ≥ 1/);
const regionHtml = P.renderProofHtml(overlap);
const regionCards = regionViews(regionHtml);
assert.equal(regionCards.length, 3);
assert.equal((regionHtml.match(/<details class="wr-details"><summary>逐格算式<\/summary>/g) || []).length, 3);
regionCards.forEach((card, i) => assert(card.includes(`class="pstep-text"><b>结论 ${i + 1}</b><br>`)));
assert.match(regionCards[0], /用公共区收紧线索②[\s\S]*3 − 2 = 1[\s\S]*排除 0/);
assert.match(regionCards[0], /title="条纹区 · 目标格 \(3,6\)"/);
assert.match(regionCards[1], /作差法[\s\S]*线索②（结论 1） 为 2，线索③ 为 0 或 2[\s\S]*条纹区<\/span>抵消[\s\S]*2 − \(0 或 2\)，差值只可能是 0 或 2 颗雷/);
assert.match(regionCards[1], /差值不小于 0，所以 [\s\S]*目标格<\/span> ≥ [\s\S]*蓝区<\/span> \+ [\s\S]*橙区<\/span> ≥ [\s\S]*橙区<\/span>/);
for (const card of regionCards.slice(1)) assert.match(card, /title="橙区 \(1,5\)"/);
assert.match(regionCards[2], /合并中间结论[\s\S]*结论 2：[\s\S]*2 × <span class="wr-token wr-mint wr-target">目标格<\/span> ≥ 1/);
assert.doesNotMatch(regionCards.join(''), /<span class="pbadge">[A-Z]|<b>A、B、C/);
assert.match(regionHtml, /<details class="wr-details">[\s\S]*<span class="pbadge">A<\/span>/);
assert.doesNotMatch(P.renderProofText(overlap), /反证|反设|分类讨论/);
for (const removed of overlapInput.evidence) {
  assert.equal(P.proveHint({ ...overlapInput, evidence: overlapInput.evidence.filter(c => c !== removed) }).ok, false);
}
for (const change of [
  p => { p.root.steps[0].rule.ops[0].from[0].clue = 1; },
  p => { p.root.steps[0].rule.ops[1].from[0].sign = -1; },
  p => { p.root.steps[0].rule.ops[1].from[0].step = 2; },
  p => { p.root.steps[0].rule.ops[2].from[0].sign = -1; },
  p => { p.root.steps[0].rule.ops.pop(); },
  p => { p.target.value = p.root.steps[0].conclusions[0].val = 0; },
]) {
  const altered = structuredClone(overlap);
  change(altered);
  assert.equal(P.verifyProof(altered).ok, false);
}

// Archived proofs still validate and can be shown as the same region cards.
const archivedShape = structuredClone(overlap);
archivedShape.root.steps[0].rule = {
  type: 'liar-overlap-bound', source: { cell: 11, value: 4 }, pivot: { cell: 16, value: 2 },
  compare: { cell: 3, value: 1 }, sign: 1, cell: 17, close: { cell: 11, value: 4 }, closeSign: 1,
};
assert(P.verifyProof(archivedShape).ok);
assert.equal(P.renderProofHtml(archivedShape), regionHtml);

// Complement the local unknowns and mirror the board. Tightening the
// upper endpoint and reversing the inequality now proves an empty cell.
const mirror = cell => cell + 5 - 2 * (cell % 6);
const upper = P.proveHint({
  ...overlapInput, rows: ['...4..', '.....0', '...33.', '?..F12', '2.44..', '......'].map(row => [...row].reverse().join('')),
  evidence: [clue(mirror(3), 4), clue(mirror(11), 0), clue(mirror(16), 3)], target: { cell: mirror(17), value: 0 },
}).proof;
assert(upper?.verified && upper.root.direct);
assert.equal(upper.root.steps[0].rule.type, 'liar-count-chain');
assert.match(P.renderProofText(upper), /合计最多 2 颗雷[\s\S]*2 × \(3,1\) ≤ 1[\s\S]*\(3,1\) 必为空/);
assert.match(P.renderProofHtml(upper), /作差法[\s\S]*\(3 或 5\) − 1，差值只可能是 2 或 4 颗雷[\s\S]*蓝区<\/span> 最多计 2，所以 [\s\S]*橙区<\/span> ≥ [\s\S]*目标格<\/span>/);

// The weighted region itself fixes the 2-point mine after narrowing.
const weightedBound = P.proveHint({
  N: 5, rows: ['F.?FF', '.?F9F', '?..?.', '...72', '??...'], liar: true, multi: true,
  evidence: [clue(18, 7), clue(19, 2)], target: { cell: 23, value: 1 },
}).proof;
assert(weightedBound?.verified && weightedBound.root.direct);
assert.equal(weightedBound.root.steps[0].rule.type, 'liar-count-chain');
assert.deepEqual(P.proofComplexity(weightedBound), { steps: 1, branches: 0 });
assert.match(P.renderProofText(weightedBound), /6 − 4 = 2 点[\s\S]*\(5,4\)以外最多贡献 2 点，达不到总数 3/);
const weightedRegionHtml = P.renderProofHtml(weightedBound);
assert.match(weightedRegionHtml, /整片区域的总点数[\s\S]*目标格<\/span>以外最多贡献 2 点/);
assert.equal(regionViews(weightedRegionHtml).length, 1);

// These shapes could only be refuted by the old template. In one, an
// updated domain propagates back to its source, then onward to a third clue.
const examples = [
  {
    input: { rows: ['..F?..', '......', '?....?', '121.0.', '3..4?.', 'F..F2.'],
      evidence: [clue(19, 2), clue(20, 1), clue(18, 1)], target: { cell: 13, value: 0 } },
    kinds: ['restrict-count', 'restrict-count', 'restrict-count'],
  },
  {
    input: { rows: ['.....?', '32....', '.4.F..', '1.F.F.', 'F....?', '...F..'],
      evidence: [clue(13, 4), clue(18, 1), clue(7, 2), clue(6, 3)], target: { cell: 25, value: 0 } },
    kinds: ['combine-bounds', 'combine-bounds', 'combine-bounds'],
  },
  {
    input: { rows: ['?01F.F', '..F35.', '...1.3', 'F?.2..', '....?.', '.....F'],
      evidence: [clue(9, 3), clue(10, 5), clue(15, 1), clue(2, 1), clue(1, 0), clue(17, 3), clue(21, 2)],
      target: { cell: 23, value: 1 } },
    kinds: ['restrict-count', 'combine-bounds', 'combine-bounds', 'combine-bounds'],
  },
];
for (const { input, kinds } of examples) {
  const { proof } = P.proveHint({ N: 6, liar: true, ...input });
  assert(proof?.verified && proof.root.direct);
  const ruleStep = proof.root.steps.at(-1);
  assert.equal(ruleStep.rule.type, 'liar-count-chain');
  assert.deepEqual(ruleStep.rule.ops.map(op => op.kind), kinds);
  const referenced = new Set(ruleStep.rule.ops.flatMap(op => op.from.map(ref => ref.step)));
  for (let i = 1; i < kinds.length; i++) assert(referenced.has(i));
  const html = P.renderProofHtml(proof);
  const cards = regionViews(html);
  assert.equal(cards.length, kinds.length);
  assert.doesNotMatch(cards.join(''), /undefined|<span class="pbadge">[A-Z]/);
}

// A subtotal on two unknown cells is reused by a third clue. Keeping
// {0, 2} as a set matters: replacing it with the interval [0, 2] would
// admit 1 point, so the target's two points would no longer be forced.
const regional = {
  N: 5, liar: true, multi: true, rows: ['..3?.', '.8F.?', '..F..', '33...', '.2...'],
  evidence: [clue(15, 3), clue(16, 3), clue(21, 2)], target: { cell: 11, value: 1 },
};
const regionalProof = P.proveHint(regional).proof;
assert(regionalProof?.verified && regionalProof.root.direct);
assert.deepEqual(P.proofComplexity(regionalProof), { steps: 2, branches: 0 });
const regionalOps = regionalProof.root.steps[0].rule.ops;
assert.deepEqual(regionalOps, [
  { kind: 'project-count', from: [{ clue: 21 }, { clue: 16 }], cells: [10, 11] },
  { kind: 'project-count', from: [{ step: 1 }, { clue: 15 }], cells: [11] },
]);
const regionalHtml = P.renderProofHtml(regionalProof);
const regionalCards = regionViews(regionalHtml);
assert.equal(regionalCards.length, 2);
assert.match(regionalCards[0], /结论 1<\/b><br>[\s\S]*紫区<\/span> 合计只能是 0 或 2 点/);
assert.match(regionalCards[1], /结论 1：[\s\S]*目标格<\/span>[\s\S]*紫区<\/span> 合计 0 或 2 点[\s\S]*取交集得 2 点/);
assert.doesNotMatch(regionalCards.join(''), /undefined|<span class="pbadge">[A-Z]/);
for (const c of regional.evidence) {
  assert.equal(P.proveHint({ ...regional, evidence: regional.evidence.filter(e => e !== c) }).ok, false);
}
const reflected = c => c + 4 - 2 * (c % 5);
const reflectedProof = P.proveHint({ ...regional,
  rows: regional.rows.map(row => [...row].reverse().join('')),
  evidence: regional.evidence.map(e => clue(reflected(e.cell), e.value)),
  target: { cell: reflected(regional.target.cell), value: 1 },
}).proof;
assert(reflectedProof?.verified && reflectedProof.root.direct);
assert.deepEqual(P.proofComplexity(reflectedProof), { steps: 2, branches: 0 });

// The checker also accepts a separate projection onto just the target
// after the two overlapping premises have fixed the larger region.
const unary = structuredClone(regionalProof);
const unaryOps = unary.root.steps[0].rule.ops;
unaryOps[1].cells = [10, 11];
unaryOps.push({ kind: 'project-count', from: [{ step: 2 }], cells: [11] });
assert(P.verifyProof(unary).ok);
assert.match(P.renderProofHtml(unary), /扣出子区域的计数/);
for (const change of [
  ops => { ops[0].cells = [11]; }, // this subtotal alone is unconstrained
  ops => { ops[0].cells = [10, 12]; }, // known mine, outside both premises
  ops => { ops[0].cells = [10, 10]; },
  ops => { ops[1].from[0].step = 2; },
  ops => { ops[1].from[0].sign = -1; },
  ops => { ops.pop(); },
]) {
  const altered = structuredClone(regionalProof);
  change(altered.root.steps[0].rule.ops);
  assert.equal(P.verifyProof(altered).ok, false);
}

// Ordinary [L]: two separate regional counts feed an inequality. They
// can share an original clue and can cover cells outside any one clue.
const regionalBound = P.proveHint({
  N: 5, liar: true, rows: ['1?1..', '.13.2', '...0.', '...2.', '..?F.'],
  evidence: [clue(2, 1), clue(7, 3), clue(9, 2), clue(13, 0)], target: { cell: 4, value: 1 },
}).proof;
assert(regionalBound?.verified && regionalBound.root.direct);
assert.deepEqual(P.proofComplexity(regionalBound), { steps: 4, branches: 0 });
const regionalBoundOps = regionalBound.root.steps[0].rule.ops;
assert.deepEqual(regionalBoundOps.map(op => op.kind), ['project-count', 'project-count', 'project-count', 'combine-bounds']);
assert.deepEqual(regionalBoundOps.at(-1).from, [{ step: 1, sign: 1 }, { step: 3, sign: -1 }]);
assert.match(regionViews(P.renderProofHtml(regionalBound)).join(''), /结论 1<\/b><br>[\s\S]*合计只能是 1 颗雷[\s\S]*作差法[\s\S]*结论 1 为 1，结论 3 为 0[\s\S]*1 − 0，差值只可能是 1 颗雷/);

console.log('PASS: [L] 恰差 1、两种符号、总数边界、22 个合法盘面、6 个提示及证明、作差、奇偶消元、区域计数复用和复习裁剪');
