'use strict';
const assert = require('node:assert/strict');
const E = require('./engine');
const I = require('./ihs');
const P = require('./prover');
const Core = require('./proof_core');
const Liar = require('./liar_counts');
const { simplify } = require('./review_model');

const opts = { liar: true, conn: false, propagator: true };
const clue = (cell, value) => ({ kind: 'clue', cell, value });
const total = value => ({ kind: 'total', value });
const forced = (grid, extra) => I.computeHintsJs(grid.length, grid, { ...opts, ...extra }).backbone;
const regionViews = html => [...html.matchAll(/class="pstep pformula pcount-chain">([\s\S]*?)<details class="wr-details">/g)]
  .map(([, view]) => view);

function directCertificate(proof, rule, conclusions = [{ cell: proof.target.cell, val: proof.target.value }]) {
  const cert = { ...proof, mode: 'direct', root: { assume: null, direct: true,
    steps: [{ kind: 'derive', rule, conclusions }] } };
  assert(P.verifyProof(cert).ok);
  return cert;
}
function quotaCertificate(proof, a, b, cap) {
  const read = cell => proof.clues.find(c => c.cell === cell);
  const rule = { type: 'liar-pair-quota', c1: read(a), c2: read(b), cap: read(cap) };
  const info = Liar.inspectQuota({ ...proof, adj: Core.buildAdj(proof.N) }, Int8Array.from(proof.facts), rule);
  return directCertificate(proof, { ...rule, cases: info.pair.common }, info.conclusions);
}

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
  if (steps === 2) assert.match(P.renderProofText(proof),
    /扣去 \(1,4\) 可贡献的 0 或 1 颗雷，.*可为 1 或 2 颗雷。.*合计须是 0 或 2 颗雷，这就是 公共区 .* 的计数。取交集/);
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

// [L]7x7-20-12075: the easy quota split also proves the safe target,
// but either target follows from restricting (5,5) and subtracting (5,4).
for (const [cell, value] of [[37, 0], [40, 1]]) {
  const { proof, alternatives, method } = P.proveHint({
    N: 7, liar: true, rows: ['FFFF?0?', '?6F7F??', '12FF?1F', '25F?013', '..F214F', '2......', '.3.....'],
    evidence: [clue(32, 1), clue(33, 4), clue(31, 2)], target: { cell, value },
  }, { alternatives: true });
  assert(proof?.verified && proof.root.direct);
  assert.equal(method, '计数作差');
  assert.deepEqual(P.proofComplexity(proof), { steps: 2, branches: 0 });
  assert.deepEqual(proof.root.steps[0].rule.ops.map(op => op.kind), ['restrict-count', 'combine-bounds']);
  assert.match(P.renderProofText(proof), /\(6,6\) − \(6,3\) = 2 − 1/);
  const cards = regionViews(P.renderProofHtml(proof));
  assert.equal(cards.length, 2);
  assert.match(cards[0], / = 2 颗雷（线索②为 2 颗雷）<\/b><br>/);
  if (!value) {
    const cases = alternatives.find(p => p.method === '分类讨论').proof;
    assert(P.verifyProof(cases).ok);
    assert.deepEqual(P.proofComplexity(cases), { steps: 4, branches: 2 });
  }
}

// [L]8x8-26-11769: a nested pair gives the orange count by direct
// subtraction. This is shorter than both the case split and a bound chain.
const nestedDifferenceInput = {
  N: 8, liar: true, rows: ['....3F1?', '4...34F1', '...3..F4', '...5.FF?', '...45F30', '.....F4?', '...643?F', '0.2...?.'],
  evidence: [clue(51, 6), clue(52, 4), clue(53, 3)], target: { cell: 42, value: 1 },
};
const nestedResult = P.proveHint(nestedDifferenceInput, { alternatives: true });
assert(nestedResult.ok, nestedResult.error);
assert.equal(nestedResult.method, '计数作差');
assert.deepEqual(P.proofComplexity(nestedResult.proof), { steps: 2, branches: 0 });
const nestedRule = nestedResult.proof.root.steps[0].rule;
assert.deepEqual(nestedRule.ops[0].cells, [43, 59]);
assert.deepEqual(nestedRule.ops[1], { kind: 'subtract-counts', from: [{ clue: 51 }, { step: 1 }] });
const nestedText = P.renderProofText(nestedResult.proof);
assert.match(nestedText, /抵消：\(2 或 4\) − \(1 或 3\) 得 -1 或 1 或 3 颗雷/);
assert.match(nestedText, /这 4 格合计 4 颗雷，恰好填满，全部为雷/);
const nestedCases = nestedResult.alternatives.find(p => p.method === '分类讨论').proof;
assert.deepEqual(P.proofComplexity(nestedCases), { steps: 4, branches: 2 });
assert.deepEqual(nestedCases.root.steps[0].conclusions, [{ cell: 42, val: 1 }, { cell: 50, val: 1 }]);
const nestedHtml = P.renderProofHtml(nestedCases);
assert.match(nestedHtml, /结论 4：.*<br>合并各情况，.*合计至多 3 颗雷/);

// The same three clues can eliminate an even subtotal, or prove each of
// its two parts is exactly one mine before applying the middle clue.
const exactPartitionInput = {
  N: 7, liar: true, rows: ['3F43...', '....1..', '3.3....', '..5....', '12FF...', '1F8F...', '1FFF.?.'],
  evidence: [clue(0, 3), clue(14, 3), clue(28, 1)], target: { cell: 15, value: 0 },
};
const exactPartition = P.proveHint(exactPartitionInput, { alternatives: true });
assert(exactPartition.ok, exactPartition.error);
assert.equal(exactPartition.method, '奇偶推理');
const exactAlternative = exactPartition.alternatives.find(p => p.method === '分区计数').proof;
for (const p of [exactPartition.proof, exactAlternative]) {
  assert(P.verifyProof(p).ok);
  assert.deepEqual(p.target, exactPartitionInput.target);
}
assert.deepEqual(P.proofComplexity(exactPartition.proof), { steps: 2, branches: 0 });
assert.deepEqual(P.proofComplexity(exactAlternative), { steps: 3, branches: 0 });
const exactChain = Liar.inspectChain({ ...exactAlternative, adj: Core.buildAdj(7) },
  Int8Array.from(exactAlternative.facts), exactAlternative.root.steps[0].rule);
assert.deepEqual(exactChain.log.map(({ count }) => [count.cells, count.need]), [
  [[7, 8], [1]], [[21, 22], [1]], [[15], [0]],
]);
assert.deepEqual(exactChain.log[2].from.map(x => x.id ?? x.clue.cell), [14, 1, 2]);
const overlapping = structuredClone(exactAlternative);
overlapping.root.steps[0].rule.ops[2].from[2] = { step: 1 };
assert.equal(P.verifyProof(overlapping).ok, false);
const exactCards = regionViews(P.renderProofHtml(exactAlternative));
assert.equal(exactCards.length, 3);
assert.match(exactCards[0], /结论 1：.*蓝区<\/span> 合计 1 颗雷<\/b>/);
assert.match(exactCards[1], /结论 2：.*紫区<\/span> 合计 1 颗雷<\/b>/);
assert.match(exactCards[2], /由 结论 1、结论 2，.*蓝区<\/span> \+ .*紫区<\/span> = 1 \+ 1 = 2 颗雷.*候选值为 0 或 2 颗雷/);
assert.deepEqual(P.proveHint(exactPartitionInput).proof.root, exactPartition.proof.root);
assert.equal(P.proveHint({ ...exactPartitionInput, target: { cell: 15, value: 1 } }, { alternatives: true }).ok, false);

// The target's clue contains neither of the other two clue regions. The
// first deduction leaves a new subtotal that the target clue can subtract.
const serialInput = {
  ...exactPartitionInput, rows: ['3.43...', ...exactPartitionInput.rows.slice(1)],
  evidence: [clue(2, 4), clue(16, 3), clue(23, 5)], target: { cell: 1, value: 1 },
};
function partitionProof(input) {
  const result = P.proveHint(input, { alternatives: true });
  assert(result.ok, result.error);
  const candidate = [result, ...result.alternatives].find(p => p.method === '分区计数');
  assert(candidate?.proof.verified);
  return candidate.proof;
}
const serialProof = partitionProof(serialInput);
const serialRule = serialProof.root.steps[0].rule;
assert.deepEqual(serialRule.ops, [
  { kind: 'clue-count', from: [{ clue: 23 }] },
  { kind: 'subtract-counts', from: [{ clue: 16 }, { step: 1 }] },
  { kind: 'subtract-counts', from: [{ clue: 2 }, { step: 2 }] },
]);
const serialChain = Liar.inspectChain({ ...serialProof, adj: Core.buildAdj(7) },
  Int8Array.from(serialProof.facts), serialRule);
assert.deepEqual(serialChain.log.slice(1).map(({ count }) => [count.cells, count.need]), [[[8, 9, 10], [0, 2]], [[1], [1]]]);
assert.deepEqual(P.proofComplexity(serialProof), { steps: 3, branches: 0 });
assert.match(regionViews(P.renderProofHtml(serialProof))[2], /结论 2：.*紫区<\/span>至多有 2 颗雷[\s\S]*至少有 3 − 2 = 1 颗雷/);
const wrongSubtotal = structuredClone(serialProof);
wrongSubtotal.root.steps[0].rule.ops[2].from[1] = { step: 1 };
assert.equal(P.verifyProof(wrongSubtotal).ok, false);

for (const [rows, evidence, target, multi, kinds, lastFrom] of [
  [['..1.0.', '......', '...25.', '....?.', '.6....', '.....3'], [clue(4, 0), clue(16, 5)],
    { cell: 3, value: 0 }, false, ['project-count', 'subtract-counts'], [{ clue: 4 }, { step: 1 }]],
  [['.02.2', '1..13', '.....', 'F.4?F', '??..F'], [clue(1, 0), clue(2, 2), clue(4, 2)],
    { cell: 6, value: 0 }, false, ['restrict-count', 'clue-count', 'subtract-counts'], [{ step: 1 }, { step: 2 }]],
  [['F??.F', '?1..?', '3.F.4', 'F??3.', '?...3'], [clue(6, 1), clue(10, 3)],
    { cell: 7, value: 0 }, true, ['restrict-count', 'subtract-counts'], [{ clue: 6 }, { step: 1 }]],
]) {
  const proof = partitionProof({ N: rows.length, liar: true, rows, evidence, target, multi });
  const { ops } = proof.root.steps[0].rule;
  assert.deepEqual(ops.map(p => p.kind), kinds);
  assert.deepEqual(ops.at(-1).from, lastFrom);
  assert.deepEqual(P.proofComplexity(proof), { steps: kinds.length, branches: 0 });
}

// Reuse also works in reverse: a projection can read a previous subtraction.
const reverseInput = {
  N: 7, liar: true, rows: ['FFFF?0?', '?6F7F??', '12FF?1F', '25F?013', '..F214F', '2.6..F.', '.3.....'],
  evidence: [clue(21, 2), clue(35, 2), clue(43, 3)], target: { cell: 36, value: 1 },
};
const reverseBase = partitionProof(reverseInput);
const reverseStep = Liar.proveChain({ ...reverseBase, adj: Core.buildAdj(7) }, Int8Array.from(reverseBase.facts),
  reverseBase.clues, reverseInput.target, { requireSubtraction: true, caseFree: true, maxSteps: 3 });
assert.deepEqual(reverseStep.rule.ops, [
  { kind: 'clue-count', from: [{ clue: 21 }] },
  { kind: 'subtract-counts', from: [{ clue: 35 }, { step: 1 }] },
  { kind: 'project-count', from: [{ step: 2 }, { clue: 43 }], cells: [36] },
]);
directCertificate(reverseBase, reverseStep.rule);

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
  const { proof: preferred } = P.proveHint(input);
  assert(preferred?.verified);
  assert.deepEqual(P.proofComplexity(preferred), { steps: 2, branches: 0 });
  const proof = quotaCertificate(preferred, 8, 14, 4);
  assert.deepEqual(P.proofComplexity(proof), { steps: 4, branches: 2 });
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

// [L]8x8-26-7107: the grey count is intermediate. The first card
// establishes the purple count, which the next clue then consumes.
const singleQuota = P.proveHint({
  N: 8, liar: true, rows: ['....2.3.', '?...1...', 'F5F.0.?.', 'F8F.....', 'FFF...3.', '....?3..', '.3.2...3', '........'],
  evidence: [clue(4, 2), clue(12, 1), clue(20, 0)], target: { cell: 11, value: 0 },
}).proof;
assert(singleQuota?.verified);
assert.deepEqual(P.proofComplexity(singleQuota), { steps: 2, branches: 0 });
const singleQuotaHtml = P.renderProofHtml(singleQuota);
assert.match(singleQuotaHtml, /结论 1：<span class="wr-token wr-violet">紫区<\/span> 恰有 1 颗雷<\/b>/);
assert.doesNotMatch(singleQuotaHtml, /结论 1：[^<]*<span class="wr-token wr-shared">灰框<\/span>/);
assert.match(P.renderProofText(singleQuota), /^1\. 结论 1：乙区（\(3,4\)、\(3,6\)） 恰有 1 颗雷。/m);

// The pair makes (2,2) and (2,4) match, so they consume 0 or 2 mines.
// Either choice leaves quota in some cases; the third clue's allowed counts
// still determine (1,2), and changing its displayed value reverses the result.
for (const value of [0, 1]) {
  const input = { N: 4, liar: true, rows: [`?.${value + 1}?`, '?.?.', '?2.2', '??.?'],
    evidence: [clue(2, value + 1), clue(9, 2), clue(11, 2)], target: { cell: 1, value } };
  const { proof: preferred } = P.proveHint(input);
  assert(preferred?.verified && preferred.root.direct);
  assert.deepEqual(P.proofComplexity(preferred), { steps: 2, branches: 0 });
  const proof = quotaCertificate(preferred, 9, 11, 2);
  const text = P.renderProofText(proof);
  assert.match(text, /公共区=0时，.*甲区（\(2,2\)）需 1 或 3 颗雷，但该区只有 1 格，所以 \(2,2\) 必为雷.*相加得 2 颗雷/);
  assert.match(text, /公共区=1时，.*甲区（\(2,2\)）需 0 或 2 颗雷；该区 1 格可取 0 或 1 颗雷，只剩 0 颗雷，所以 \(2,2\) 必为空.*相加得 0 颗雷/);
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
const weightedProof = P.proveHint(weightedProjection).proof;
assert(weightedProof?.verified && weightedProof.root.direct);
assert.deepEqual(P.proofComplexity(weightedProof), { steps: 1, branches: 0 });
const projected = quotaCertificate(weightedProof, 6, 13, 5);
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
const sharedFreePreferred = P.proveHint({
  N: 5, liar: true, multi: true, rows: ['.4..?', '.5...', '..3..', '???..', '?F?..'],
  evidence: [clue(1, 4), clue(6, 5), clue(12, 3)], target: { cell: 10, value: 1 },
}).proof;
assert(sharedFreePreferred?.verified && sharedFreePreferred.root.direct);
assert.deepEqual(P.proofComplexity(sharedFreePreferred), { steps: 1, branches: 0 });
const sharedFree = quotaCertificate(sharedFreePreferred, 1, 12, 6);
const sharedFreeText = P.renderProofText(sharedFree), sharedFreeHtml = P.renderProofHtml(sharedFree);
assert.match(sharedFreeText, /公共区=0时，.*?受限部分相加得 3 点。/);
assert.match(sharedFreeText, /公共区=2时，.*?受限部分相加得 3 或 5 点。/);
assert.match(sharedFreeHtml, /灰=0时，<\/b><br>.*?受限部分相加得 3 点。/);
assert.match(sharedFreeHtml, /灰=2时，<\/b><br>.*?受限部分相加得 3 或 5 点。/);
for (const output of [sharedFreeText, sharedFreeHtml]) {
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
assert.match(P.renderProofText(overlap), /结论 1：.*= 2 颗雷.*[\s\S]*至少有 3 − 2 = 1 颗雷[\s\S]*排除 0[\s\S]*下界为 2 − 2 = 0 颗雷[\s\S]*2 × \(3,6\) ≥ 1/);
const shiftedOverlap = structuredClone(overlap);
shiftedOverlap.rows[4] = '2?44..';
shiftedOverlap.rows[5] = '0.....';
shiftedOverlap.facts = Array.from(P.parseRows(6, shiftedOverlap.rows));
shiftedOverlap.clues.push({ cell: 30, value: 0 });
shiftedOverlap.root.steps.unshift({ kind: 'derive', rule: { type: 'liar-clue-unit', clue: { cell: 30, value: 0 } },
  conclusions: [{ cell: 31, val: 1 }] });
assert(P.verifyProof(shiftedOverlap).ok);
const shiftedText = P.renderProofText(shiftedOverlap);
assert.match(shiftedText, /^2\. 结论 2：.*= 2 颗雷/m);
assert.match(shiftedText, /^3\. 结论 3：.*\n.*结论 2/m);
assert.match(shiftedText, /^4\. 结论 4：\(3,6\) 必为雷。\n.*结论 3/m);
const regionHtml = P.renderProofHtml(overlap);
const regionCards = regionViews(regionHtml);
assert.equal(regionCards.length, 3);
assert.equal((regionHtml.match(/<details class="wr-details"><summary>逐格算式<\/summary>/g) || []).length, 3);
// Clue ② also neighbors a known mine, outside the two colored regions.
assert.deepEqual(regionCards.map(card => card.match(/<b class="pstep-title">(.*?)<\/b><br>/)[1].replace(/<[^>]+>/g, '')),
  ['结论 1：条纹区 + 紫区 = 2 颗雷（线索②为 3 颗雷）', '结论 2：目标格 ≥ 橙区', '结论 3：目标格必为雷']);
assert.doesNotMatch(regionHtml, /用公共区收紧|作差法|合并中间结论/);
assert.match(regionCards[0], /3 − 2 = 1[\s\S]*排除 0/);
assert.match(regionCards[0], /title="条纹区 · 目标格 \(3,6\)"/);
assert.match(regionCards[1], /线索②（结论 1）：未知邻格恰有 2 颗雷；线索③：未知邻格至多有 2 颗雷[\s\S]*条纹区<\/span>抵消[\s\S]*下界为 2 − 2 = 0 颗雷/);
assert.match(regionCards[1], /差值不小于 0，所以 [\s\S]*目标格<\/span> ≥ [\s\S]*蓝区<\/span> \+ [\s\S]*橙区<\/span> ≥ [\s\S]*橙区<\/span>/);
for (const card of regionCards.slice(1)) assert.match(card, /title="橙区 \(1,5\)"/);
assert.match(regionCards[2], /结论 2：[\s\S]*2 × <span class="wr-token wr-mint wr-target">目标格<\/span> ≥ 1/);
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
assert.match(P.renderProofText(upper), /合计至多有 2 颗雷[\s\S]*2 × \(3,1\) ≤ 1[\s\S]*\(3,1\) 必为空/);
assert.match(P.renderProofHtml(upper), /下界为 3 − 1 = 2 颗雷[\s\S]*蓝区<\/span> 至多计 2，所以 [\s\S]*橙区<\/span> ≥ [\s\S]*目标格<\/span>/);

// The flag fixes the first clue's count. Only an upper bound transfers to
// the shared cells; the middle clue still has a gap.
const boundsWording = P.proveHint({
  N: 8, liar: true, rows: ['2211....', 'F?43....', '.FFF1..4', '.6..4...', '4...5...', '....?...', '.......2', '..1....0'],
  evidence: [clue(20, 1), clue(28, 4), clue(36, 5)], target: { cell: 21, value: 0 },
}).proof;
assert(boundsWording?.verified);
assert.deepEqual(P.proofComplexity(boundsWording), { steps: 2, branches: 0 });
const wordingText = P.renderProofText(boundsWording);
const [wordingFirst, wordingSecond] = regionViews(P.renderProofHtml(boundsWording));
assert.match(wordingFirst, /线索①周围已有 1 颗雷，排除 0 颗雷，实际恰有 2 颗雷；扣去 1 颗已知雷，.*条纹区<\/span>恰有 1 颗雷/);
assert.match(wordingFirst, /条纹区<\/span>在其中，至多有 1 颗雷；.*紫区<\/span>至多有 2 颗雷，所以两区合计至多有 3 颗雷/);
assert.match(wordingFirst, /只可能有 2 或 4 颗雷[\s\S]*排除 4/);
assert.match(wordingSecond, /未知邻格至少有 4 颗雷[\s\S]*下界为 4 − 2 = 2 颗雷/);
assert.match(wordingText, /线索 \(3,5\)周围已有 1 颗雷，排除 0 颗雷，实际恰有 2 颗雷[\s\S]*线索 \(5,5\)：未知邻格至少有 4 颗雷/);
assert.doesNotMatch(wordingText, /-1 或 1|4 或 6/);

// The weighted region itself fixes the 2-point mine after narrowing.
const weightedBound = P.proveHint({
  N: 5, rows: ['F.?FF', '.?F9F', '?..?.', '...72', '??...'], liar: true, multi: true,
  evidence: [clue(18, 7), clue(19, 2)], target: { cell: 23, value: 1 },
}).proof;
assert(weightedBound?.verified && weightedBound.root.direct);
assert.equal(weightedBound.root.steps[0].rule.type, 'liar-count-chain');
assert.deepEqual(P.proofComplexity(weightedBound), { steps: 1, branches: 0 });
assert.match(P.renderProofText(weightedBound), /6 − 4 = 2 点[\s\S]*\(5,4\)以外至多贡献 2 点，而这片区域至少有 3 点/);
const weightedRegionHtml = P.renderProofHtml(weightedBound);
assert.match(weightedRegionHtml, /目标格<\/span>以外至多贡献 2 点，而这片区域至少有 3 点/);
assert.equal(regionViews(weightedRegionHtml).length, 1);

// These shapes could only be refuted by the old template. Now earlier
// region counts and bounds can both be carried to later clues.
const examples = [
  {
    input: { rows: ['..F?..', '......', '?....?', '121.0.', '3..4?.', 'F..F2.'],
      evidence: [clue(19, 2), clue(20, 1), clue(18, 1)], target: { cell: 13, value: 0 } },
    kinds: ['project-count', 'project-count'],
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
const regionalPreferred = P.proveHint(regional).proof;
assert(regionalPreferred?.verified && regionalPreferred.root.direct);
// With nested regions the previous case split becomes a single difference.
assert.deepEqual(P.proofComplexity(regionalPreferred), { steps: 2, branches: 0 });
const regionalOps = [
  { kind: 'project-count', from: [{ clue: 21 }, { clue: 16 }], cells: [10, 11] },
  { kind: 'project-count', from: [{ step: 1 }, { clue: 15 }], cells: [11] },
];
const regionalProof = directCertificate(regionalPreferred, { type: 'liar-count-chain', cell: 11, ops: regionalOps });
assert.deepEqual(P.proofComplexity(regionalProof), { steps: 2, branches: 0 });
const regionalHtml = P.renderProofHtml(regionalProof);
const regionalCards = regionViews(regionalHtml);
assert.equal(regionalCards.length, 2);
assert.match(regionalCards[0], /结论 1：.*?紫区<\/span> 合计只能是 0 或 2 点<\/b><br>/);
assert.match(regionalCards[0], /抵消：\(1 或 3\) − \(1 或 3\) 得 -2 或 0 或 2 点/);
assert.match(regionalCards[1], /结论 1：[\s\S]*目标格<\/span>[\s\S]*紫区<\/span> 合计 0 或 2 点[\s\S]*再根据线索③，.*恰有 2 点/);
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

// [L]8x8-26-7632: after projecting the earlier count, state only what
// remains under the extra clue. The preceding 3-or-4 need not be repeated.
const sharedWording = P.proveHint({
  N: 8, liar: true, rows: ['.FF2F...', 'FF45FFF.', '6FF135F.', 'FF43?313', '.5..F00.', '.6..2?4.', '.....FF3', '0.......'],
  evidence: [clue(56, 0), clue(41, 6), clue(33, 5)], target: { cell: 32, value: 1 },
}, { alternatives: true });
const sharedWordingProof = [sharedWording, ...sharedWording.alternatives].find(p => p.method === '分区计数').proof;
const sharedCard = regionViews(P.renderProofHtml(sharedWordingProof)).at(-1);
assert.match(sharedCard, /留下 3 或 4 颗雷。<br>再根据线索③，.*目标格<\/span> \+ .*蓝区<\/span>恰有 4 颗雷。/);
assert.equal(sharedCard.match(/3 或 4/g).length, 1);
assert.match(P.renderProofText(sharedWordingProof), /留下 3 或 4 颗雷。\n +再根据线索 \(5,2\)，.*恰有 4 颗雷。/);

// The checker also accepts a separate projection onto just the target
// after the two overlapping premises have fixed the larger region.
const unary = structuredClone(regionalProof);
const unaryOps = unary.root.steps[0].rule.ops;
unaryOps[1].cells = [10, 11];
unaryOps.push({ kind: 'project-count', from: [{ step: 2 }], cells: [11] });
assert(P.verifyProof(unary).ok);
assert.match(P.renderProofHtml(unary), /结论 3：.*?目标格<\/span>必为雷<\/b><br>[\s\S]*?至少有 2 − 1 = 1 点[\s\S]*?一颗雷计 2 点/);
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
const regionalBoundPreferred = P.proveHint({
  N: 5, liar: true, rows: ['1?1..', '.13.2', '...0.', '...2.', '..?F.'],
  evidence: [clue(2, 1), clue(7, 3), clue(9, 2), clue(13, 0)], target: { cell: 4, value: 1 },
}).proof;
assert(regionalBoundPreferred?.verified);
assert.deepEqual(P.proofComplexity(regionalBoundPreferred), { steps: 3, branches: 0 });
const regionalBound = directCertificate(regionalBoundPreferred, { type: 'liar-count-chain', cell: 4, ops: [
  { kind: 'project-count', from: [{ clue: 2 }, { clue: 9 }], cells: [4, 14] },
  { kind: 'project-count', from: [{ clue: 7 }, { clue: 2 }], cells: [8, 12] },
  { kind: 'project-count', from: [{ step: 2 }, { clue: 13 }], cells: [14, 17, 19] },
  { kind: 'combine-bounds', from: [{ step: 1, sign: 1 }, { step: 3, sign: -1 }], keep: [4] },
] });
assert.deepEqual(P.proofComplexity(regionalBound), { steps: 7, branches: 2 });
assert.match(regionViews(P.renderProofHtml(regionalBound)).join(''), /结论 1：.*?合计只能是 1 颗雷<\/b><br>[\s\S]*结论 1 为 1，结论 6 为 0[\s\S]*1 − 0，差值只可能是 1 颗雷/);
assert.match(P.renderProofText(regionalBound),/第 3 步 · 情况①[\s\S]*第 4 步 · 情况②[\s\S]*5\. 结论 5[\s\S]*6\. 结论 6[\s\S]*结论 5：[\s\S]*7\. 结论 7/);

// [L]8x8-26-8384: the middle count is 0 or 2, so its lower bound
// increases by 2 per target mine. Add the outer bounds and cancel the flanks.
const roundedInput = {
  N: 8, liar: true, rows: ['.?....?.', '...4....', '........', '...010..', '...101..', '....2...', '0..F6F..', '...F?F..'],
  evidence: [clue(27, 0), clue(28, 1), clue(29, 0)], target: { cell: 20, value: 0 },
};
const rounded = P.proveHint(roundedInput, { alternatives: true });
assert.equal(rounded.method, '计数取整');
assert(rounded.proof?.verified && rounded.proof.root.direct && rounded.proof.root.assume === null);
assert.deepEqual(P.proofComplexity(rounded.proof), { steps: 2, branches: 0 });
const roundedText = P.renderProofText(rounded.proof);
assert.match(roundedText, /结论 1：\(3,4\) \+ \(3,5\) \+ \(3,6\) ≥ 2 × \(3,5\)/);
assert.match(roundedText, /仍有 3 × \(3,5\) ≤ 2/);
const roundedCards = regionViews(P.renderProofHtml(rounded.proof));
assert.equal(roundedCards.length, 2);
assert.match(roundedCards[0], /结论 1：.*≥ 2 × .*目标格/);
assert.match(roundedCards[1], /结论 2：.*目标格<\/span>必为空/);
for (const removed of roundedInput.evidence) {
  assert.equal(P.proveHint({ ...roundedInput, evidence: roundedInput.evidence.filter(c => c !== removed) }).ok, false);
}
for (const change of [
  op => { op.cell = 18; },              // Outside the source count.
  op => { op.sign = -1; },              // Flipping the inequality loses the proof.
  op => { op.from = [{ step: 2 }]; },   // A forward reference is not a premise.
]) {
  const altered = structuredClone(rounded.proof);
  change(altered.root.steps[0].rule.ops[0]);
  assert.equal(P.verifyProof(altered).ok, false);
}

// The upper-bound dual proves a mine, also with weighted contributions.
const upperRoundedInput = {
  ...roundedInput, rows: roundedInput.rows.map((r, i) => i === 3 ? '...525..' : r),
  evidence: [clue(27, 5), clue(28, 2), clue(29, 5)], target: { cell: 20, value: 1 },
};
const upperRounded = P.proveHint(upperRoundedInput, { alternatives: true });
assert.equal(upperRounded.method, '计数取整');
assert.deepEqual(P.proofComplexity(upperRounded.proof), { steps: 2, branches: 0 });
assert.match(P.renderProofText(upperRounded.proof), /≤ 1 \+ 2 × \(3,5\)[\s\S]*3 × \(3,5\) ≥ 1/);

const weightedRoundedInput = {
  ...upperRoundedInput, multi: true, evidence: [clue(27, 8), clue(28, 5), clue(29, 8)],
  rows: upperRoundedInput.rows.map((r, i) => i === 3 ? '...858..' : i === 4 ? '...1.1..' : r),
};
const weightedRounded = directCertificate(P.proveHint(weightedRoundedInput).proof, upperRounded.proof.root.steps[0].rule);
assert.match(P.renderProofText(weightedRounded), /2 × \(3,4\).*2 × \(3,6\).*≤ 4 \+ 2 × \(3,5\)/);
assert.equal(regionViews(P.renderProofHtml(weightedRounded)).length, 2);

// A projected count may provide the domain; it need not come from a clue.
const priorRounded = directCertificate(P.proveHint({
  ...roundedInput, evidence: [...roundedInput.evidence, clue(44, 1)],
  rows: roundedInput.rows.map((r, i) => i === 4 ? '...1.1..' : i === 5 ? '....1...' : r),
}).proof, { type: 'liar-count-chain', cell: 20, ops: [
  { kind: 'project-count', from: [{ clue: 28 }, { clue: 44 }], cells: [19, 20, 21] },
  { kind: 'count-cell-bound', from: [{ step: 1 }], cell: 20, sign: 1 },
  { kind: 'combine-bounds', from: [{ step: 2 }, { clue: 27, sign: -1 }, { clue: 29, sign: -1 }], keep: [20] },
] });
assert.deepEqual(P.proofComplexity(priorRounded), { steps: 3, branches: 0 });
assert.match(P.renderProofText(priorRounded), /结论 2：.*≥ 2 × \(3,5\)[\s\S]*结论 1：.*只能是 0 或 2 颗雷/);

console.log('PASS: [L] 恰差 1、两种符号、总数边界、22 个合法盘面、6 个提示及证明、作差、奇偶消元、区域计数复用、计数取整和复习裁剪');
