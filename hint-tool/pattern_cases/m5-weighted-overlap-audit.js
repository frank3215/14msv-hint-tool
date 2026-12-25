'use strict';

// Read-only audit probe for the 17 M5 formal replay failures at 5fd42c8.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const P = require('../prover.js');
const Weighted = require('../weighted_counts.js');

const UNK = -1;
const SAFE = 0;
const MINE = 1;
const inputPath = process.argv[2] || path.resolve(
  __dirname, '../../../14msv-proof-scan-data/m5-formal-errors-5fd42c8.json'
);
const records = JSON.parse(fs.readFileSync(inputPath, 'utf8')).errors;

const weightOf = (N, cell) =>
  ((Math.floor(cell / N) + cell % N) % 2 === 1 ? 2 : 1);

function parseRows(N, rows) {
  return rows.flatMap((row, r) => [...row].map((ch, c) => {
    if (ch === '.') return UNK;
    if (ch === 'F') return MINE;
    if (ch === '?') return SAFE;
    assert.match(ch, /[0-9A-D]/, `unexpected board character at (${r},${c}): ${ch}`);
    return SAFE;
  }));
}

function neighbours(N, cell) {
  const r = Math.floor(cell / N), c = cell % N, out = [];
  for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
    if (!dr && !dc) continue;
    const rr = r + dr, cc = c + dc;
    if (rr >= 0 && rr < N && cc >= 0 && cc < N) out.push(rr * N + cc);
  }
  return out;
}

function subsetSums(cells, N) {
  const sums = new Set([0]);
  for (const cell of cells) {
    for (const value of [...sums]) sums.add(value + weightOf(N, cell));
  }
  return sums;
}

function possibleGroupValues(group, other, need, N) {
  const otherSums = subsetSums(other, N);
  return [...subsetSums(group, N)].filter(value => otherSums.has(need - value)).sort((a, b) => a - b);
}

function satisfyingAssignments(N, clauses) {
  const cells = [...new Set(clauses.flatMap(clause => clause.cells))].sort((a, b) => a - b);
  const index = new Map(cells.map((cell, i) => [cell, i]));
  const weights = cells.map(cell => weightOf(N, cell));
  const totals = clauses.map(clause => clause.need);
  const clausesAt = cells.map(() => []);
  clauses.forEach((clause, i) => {
    for (const cell of clause.cells) clausesAt[index.get(cell)].push(i);
  });
  const remaining = totals.slice();
  const assignments = [];
  function visit(i, mask) {
    if (remaining.some(value => value < 0)) return;
    if (i === cells.length) {
      if (remaining.every(value => value === 0)) assignments.push({ mask, cells, index });
      return;
    }
    visit(i + 1, mask);
    for (const clauseIndex of clausesAt[i]) remaining[clauseIndex] -= weights[i];
    visit(i + 1, mask | (1 << i));
    for (const clauseIndex of clausesAt[i]) remaining[clauseIndex] += weights[i];
  }
  visit(0, 0);
  return assignments;
}

function valuesOn(assignments, cell) {
  return [...new Set(assignments.map(assignment => {
    const i = assignment.index.get(cell);
    return i === undefined ? null : (assignment.mask >> i) & 1;
  }))].sort();
}

function groupSum(assignment, cells, N) {
  return cells.reduce((sum, cell) => {
    const i = assignment.index.get(cell);
    return sum + (i === undefined ? 0 : ((assignment.mask >> i) & 1) * weightOf(N, cell));
  }, 0);
}

function sameConclusionSet(actual, expected) {
  const key = item => `${item.cell}:${item.val}`;
  return JSON.stringify(actual.map(key).sort()) === JSON.stringify(expected.map(key).sort());
}

function makeContext(record, facts) {
  const N = record.input.N, n = N * N;
  return {
    N, n, rows: record.input.rows.slice(), facts: facts.slice(),
    clues: record.input.evidence.map(item => ({ cell: item.cell, value: item.value })),
    multi: true, target: record.input.target,
    adj: Array.from({ length: n }, (_, cell) => neighbours(N, cell)),
  };
}

// Read-only model of the smallest v1 wiring that should be needed:
// guard the reading, recompute the effect, then compare declared assignments.
function candidateInspectWeightedOverlap(ctx, st, step) {
  if (!ctx.multi || ctx.liar) return null;
  const info = Weighted.inspectOverlap(step, ctx, st);
  const declared = step.conclusions;
  if (!info || !Array.isArray(declared) || !declared.length ||
      declared.length !== info.conclusions.length) return null;
  const expected = new Set(info.conclusions.map(item => `${item.cell}:${item.val}`));
  const seen = new Set();
  for (const item of declared) {
    const key = `${item?.cell}:${item?.val}`;
    if (!expected.has(key) || seen.has(key) ||
        !Number.isInteger(item.cell) || st[item.cell] !== UNK) return null;
    seen.add(key);
  }
  return {
    facts: [],
    assignments: declared.map(item => ({ cell: item.cell, val: item.val })),
    refs: [
      { kind: 'clue', cell: step.rule.source },
      { kind: 'clue', cell: step.rule.clue },
    ],
    reads: st.map((val, cell) => ({ cell, val })),
    trust: 'atomic',
    provider: 'weighted-overlap',
  };
}

const summary = records.map((record, index) => {
  const { input, proof } = record;
  const { N, rows, target } = input;
  const facts = parseRows(N, rows);

  assert.equal(proof.version, 1);
  assert.equal(proof.N, N);
  assert.deepEqual(proof.rows, rows);
  assert.deepEqual(proof.facts, facts);
  assert.deepEqual(proof.target, target);
  assert.equal(proof.multi, true);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert.equal(proof.root.assume, null);
  assert.equal(facts[target.cell], UNK);
  assert.equal(input.evidence.length, 2, 'all 17 failures use two evidence clues');
  assert.deepEqual(
    proof.clues,
    input.evidence.map(item => ({ cell: item.cell, value: item.value }))
  );
  assert.equal(proof.root.steps.length, 1);

  for (const item of input.evidence) {
    assert.equal(item.kind, 'clue');
    const shown = rows[Math.floor(item.cell / N)][item.cell % N];
    const displayed = /[0-9]/.test(shown) ? Number(shown) : 'ABCD'.indexOf(shown) + 10;
    assert.equal(displayed, item.value);
    assert.equal(facts[item.cell], SAFE);
  }
  assert.equal(new Set(input.evidence.map(item => item.cell)).size, 2);

  const step = proof.root.steps[0];
  const rule = step.rule;
  assert.equal(step.kind, 'weighted-overlap');
  assert.equal(rule.type, 'weighted-overlap');
  assert.ok(['bound-transfer', 'domain-intersection'].includes(rule.method));
  assert.ok(['shared', 'from', 'rest'].includes(rule.region));
  const evidenceCells = input.evidence.map(item => item.cell);
  assert.ok(evidenceCells.includes(rule.source));
  assert.ok(evidenceCells.includes(rule.clue));
  assert.notEqual(rule.source, rule.clue);

  const clueFacts = input.evidence.map(item => {
    const all = neighbours(N, item.cell);
    const known = all.filter(cell => facts[cell] === MINE)
      .reduce((sum, cell) => sum + weightOf(N, cell), 0);
    return {
      cell: item.cell,
      cells: all.filter(cell => facts[cell] === UNK),
      need: item.value - known,
    };
  });
  const source = clueFacts.find(item => item.cell === rule.source);
  const clue = clueFacts.find(item => item.cell === rule.clue);
  const shared = source.cells.filter(cell => clue.cells.includes(cell));
  const from = source.cells.filter(cell => !shared.includes(cell));
  const rest = clue.cells.filter(cell => !shared.includes(cell));
  const capacity = cells => cells.reduce((sum, cell) => sum + weightOf(N, cell), 0);
  assert.ok(shared.length > 0);

  const sourceValues = possibleGroupValues(shared, from, source.need, N);
  const clueValues = possibleGroupValues(shared, rest, clue.need, N);
  const common = sourceValues.filter(value => clueValues.includes(value));
  const assignments = satisfyingAssignments(N, [source, clue]);
  assert.ok(assignments.length > 0, 'the two evidence clues have a local satisfying layout');

  const group = { shared, from, rest }[rule.region];
  const groupCapacity = capacity(group);
  let expectedValue;
  if (rule.method === 'domain-intersection') {
    assert.equal(common.length, 1, 'domain intersection has one remaining value');
    const points = common[0];
    expectedValue = rule.region === 'shared' ? points
      : (rule.region === 'from' ? source.need - points : clue.need - points);
  } else {
    assert.equal(rule.region, 'shared');
    const lower = source.need - capacity(from);
    assert.ok(lower > Math.max(0, clue.need - capacity(rest)));
    const room = clue.need - lower;
    const restMax = Math.max(...[...subsetSums(rest, N)].filter(value => value <= room));
    const sharedMin = clue.need - restMax;
    assert.equal(sharedMin, groupCapacity);
    expectedValue = sharedMin;
  }
  assert.ok(expectedValue === 0 || expectedValue === groupCapacity);
  const expectedAssignments = group.map(cell => ({ cell, val: expectedValue === 0 ? 0 : 1 }));
  assert.ok(sameConclusionSet(step.conclusions, expectedAssignments));
  assert.equal(valuesOn(assignments, target.cell).length, 1);
  assert.equal(valuesOn(assignments, target.cell)[0], target.value);
  assert.ok(assignments.every(assignment => groupSum(assignment, group, N) === expectedValue));
  assert.ok(assignments.every(assignment => group.every(cell => {
    const i = assignment.index.get(cell);
    return ((assignment.mask >> i) & 1) === (expectedValue === 0 ? 0 : 1);
  })));

  const singleValues = [source, clue].map(item => valuesOn(
    satisfyingAssignments(N, [item]), target.cell
  ));
  const forcesTarget = values => values.length === 1 && values[0] !== null;
  assert.ok(singleValues.every(values => !forcesTarget(values)),
    'one evidence clue alone does not force the target on the local board');

  const ctx = makeContext(record, facts);
  const recomputed = Weighted.inspectOverlap(step, ctx, facts);
  assert.ok(recomputed, 'Weighted.inspectOverlap recomputes this step');
  assert.deepEqual(recomputed.sourceValues, sourceValues);
  assert.deepEqual(recomputed.clueValues, clueValues);
  assert.deepEqual(recomputed.common, common);
  assert.ok(sameConclusionSet(recomputed.conclusions, expectedAssignments));

  const wrongConclusion = {
    ...step,
    conclusions: step.conclusions.map(item => ({ ...item, val: 1 - item.val })),
  };
  assert.ok(Weighted.inspectOverlap(wrongConclusion, ctx, facts),
    'inspectOverlap recomputes an effect and does not examine declared conclusions');
  assert.ok(Weighted.inspectOverlap(step, { ...ctx, multi: false }, facts),
    'raw inspectOverlap does not enforce the [M] reading mode');
  assert.equal(Weighted.inspectOverlap(step, { ...ctx, clues: [ctx.clues[0]] }, facts), null);
  assert.equal(Weighted.inspectOverlap(step, { ...ctx, clues: [ctx.clues[1]] }, facts), null);

  const generated = Weighted.prove(ctx, facts, target);
  assert.deepEqual(generated, proof.root);
  assert.equal(Weighted.prove({ ...ctx, clues: [ctx.clues[0]] }, facts, target), null);
  assert.equal(Weighted.prove({ ...ctx, clues: [ctx.clues[1]] }, facts, target), null);

  const candidate = candidateInspectWeightedOverlap(ctx, facts, step);
  assert.ok(candidate);
  assert.equal(candidateInspectWeightedOverlap({ ...ctx, multi: false }, facts, step), null);
  assert.equal(candidateInspectWeightedOverlap(ctx, facts, wrongConclusion), null);
  assert.equal(candidateInspectWeightedOverlap(
    { ...ctx, clues: [ctx.clues[0]] }, facts, step
  ), null);
  assert.equal(candidateInspectWeightedOverlap(
    { ...ctx, clues: [ctx.clues[1]] }, facts, step
  ), null);
  for (const region of ['shared', 'from', 'rest']) {
    if (region === rule.region) continue;
    const regionChanged = structuredClone(step);
    regionChanged.rule.region = region;
    assert.equal(candidateInspectWeightedOverlap(ctx, facts, regionChanged), null);
  }
  if (rule.method === 'domain-intersection') {
    const methodChanged = structuredClone(step);
    methodChanged.rule.method = 'bound-transfer';
    assert.equal(candidateInspectWeightedOverlap(ctx, facts, methodChanged), null);
  }

  const text = P.renderProofText(proof);
  const html = P.renderProofHtml(proof);
  assert.ok(html.includes('weighted-overlap') || html.includes('pweighted'));
  assert.ok(text.length > 0);

  return {
    index, id: record.id, N, rows, target,
    evidence: input.evidence,
    method: rule.method,
    region: rule.region,
    source: rule.source,
    clue: rule.clue,
    needs: { source: source.need, clue: clue.need },
    weights: (cells => cells.reduce((sum, cell) => sum + weightOf(N, cell), 0)),
    regions: {
      shared, from, rest,
      sharedCap: capacity(shared), fromCap: capacity(from), restCap: capacity(rest),
    },
    sourceValues, clueValues, common, groupCapacity, expectedValue,
    satisfying: assignments.length,
    singleTargetValues: singleValues,
    evidenceCluesNecessaryLocally: singleValues.every(values => !forcesTarget(values)),
    conclusions: step.conclusions,
    text,
  };
});

assert.equal(summary.length, 17);
const counts = summary.reduce((out, item) => {
  out[item.method] = (out[item.method] || 0) + 1;
  return out;
}, {});

console.log(JSON.stringify({
  input: inputPath,
  cases: summary.length,
  methods: counts,
  candidateWiringAccepted: summary.length,
  candidateWiringRejectedTamperedConclusions: summary.length,
  candidateWiringRejectedEitherRemovedEvidenceClue: summary.length,
  allEvidenceCluesNecessaryLocally: summary.every(item =>
    item.evidenceCluesNecessaryLocally),
  unnecessaryLocally: summary.filter(item => !item.evidenceCluesNecessaryLocally).map(item => ({
    index: item.index,
    id: item.id,
    method: item.method,
    source: item.source,
    clue: item.clue,
    target: item.target,
    singleTargetValues: item.singleTargetValues,
  })),
  domainCases: summary.filter(item => item.method === 'domain-intersection').map(item => ({
    index: item.index,
    id: item.id,
    method: item.method,
    source: item.source,
    clue: item.clue,
    target: item.target,
    evidence: item.evidence,
    region: item.region,
    needs: item.needs,
    regions: item.regions,
    sourceValues: item.sourceValues,
    clueValues: item.clueValues,
    common: item.common,
    groupCapacity: item.groupCapacity,
    expectedValue: item.expectedValue,
    conclusions: item.conclusions,
    text: item.text,
  })),
  boundCases: summary.filter(item => item.method === 'bound-transfer').map(item => ({
    index: item.index,
    id: item.id,
    method: item.method,
    source: item.source,
    clue: item.clue,
    target: item.target,
    evidence: item.evidence,
    region: item.region,
    needs: item.needs,
    regions: item.regions,
    sourceValues: item.sourceValues,
    clueValues: item.clueValues,
    common: item.common,
    groupCapacity: item.groupCapacity,
    expectedValue: item.expectedValue,
    conclusions: item.conclusions,
    text: item.text,
  })),
}, null, 2));
