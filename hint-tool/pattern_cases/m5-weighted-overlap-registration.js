'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Certificate = require('../proof_certificate');
const Prover = require('../prover');
const State = require('../proof_state');
const Core = require('../proof_core');
const Weighted = require('../weighted_counts');

const records = require('./m5-weighted-overlap-fixtures');
assert.equal(records.length, 17);

// Archived scan data is optional; repository-local fixtures drive every test.
const archivePath = path.resolve(
  __dirname, '../../../14msv-proof-scan-data/m5-formal-errors-5fd42c8.json'
);
if (fs.existsSync(archivePath)) {
  const archive = JSON.parse(fs.readFileSync(archivePath, 'utf8')).errors;
  assert.deepEqual(records, archive.map(({ id, input, proof }) => ({
    id, input, expectedRoot: proof.root,
  })), 'local fixtures must match the archived minimal inputs and roots');
}

// Reuse the independent local enumeration from m5-weighted-overlap-audit.
// No Weighted projection, deduction, renderer or replacement checker is used.
const weightOf = (N, cell) => ((Math.floor(cell / N) + cell % N) % 2 ? 2 : 1);
function neighbours(N, cell) {
  const r = Math.floor(cell / N), c = cell % N, cells = [];
  for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
    if (!dr && !dc) continue;
    const rr = r + dr, cc = c + dc;
    if (rr >= 0 && rr < N && cc >= 0 && cc < N) cells.push(rr * N + cc);
  }
  return cells;
}
function parseRows(rows) {
  return rows.flatMap(row => [...row].map(ch => {
    if (ch === '.') return -1;
    if (ch === 'F') return 1;
    assert(ch === '?' || /^[0-9A-D]$/.test(ch));
    return 0;
  }));
}
function proofFor({ input, expectedRoot }) {
  return {
    version: 1, mode: 'direct', N: input.N, rows: input.rows.slice(),
    facts: parseRows(input.rows), multi: input.multi, total: null,
    clues: input.evidence.map(({ cell, value }) => ({ cell, value })),
    target: { ...input.target }, root: structuredClone(expectedRoot),
  };
}
function satisfyingAssignments(N, clauses) {
  const cells = [...new Set(clauses.flatMap(clause => clause.cells))].sort((a, b) => a - b);
  const index = new Map(cells.map((cell, i) => [cell, i]));
  const clausesAt = cells.map(() => []);
  clauses.forEach((clause, i) => {
    for (const cell of clause.cells) clausesAt[index.get(cell)].push(i);
  });
  const remaining = clauses.map(clause => clause.need), assignments = [];
  function visit(i, mask) {
    if (remaining.some(value => value < 0)) return;
    if (i === cells.length) {
      if (remaining.every(value => value === 0)) assignments.push(mask);
      return;
    }
    visit(i + 1, mask);
    for (const clause of clausesAt[i]) remaining[clause] -= weightOf(N, cells[i]);
    visit(i + 1, mask | (1 << i));
    for (const clause of clausesAt[i]) remaining[clause] += weightOf(N, cells[i]);
  }
  visit(0, 0);
  return { index, assignments };
}
function checkLocalMath(input, proof) {
  const { N, rows, evidence, target } = input, facts = parseRows(rows);
  assert.deepEqual(proof.facts, facts);
  assert.deepEqual(proof.rows, rows);
  assert.deepEqual(proof.target, target);
  assert.equal(facts[target.cell], -1);
  assert.equal(evidence.length, 2);
  assert.deepEqual(proof.clues, evidence.map(({ cell, value }) => ({ cell, value })));
  const clauses = evidence.map(({ kind, cell, value }) => {
    assert.equal(kind, 'clue');
    const shown = rows[Math.floor(cell / N)][cell % N];
    assert.equal('0123456789ABCD'.indexOf(shown), value);
    const all = neighbours(N, cell);
    return { cells: all.filter(c => facts[c] === -1),
      need: value - all.filter(c => facts[c] === 1).reduce((sum, c) => sum + weightOf(N, c), 0) };
  });
  const local = satisfyingAssignments(N, clauses);
  assert(local.assignments.length > 0, 'minimal evidence must be satisfiable');
  for (const { cell, val } of proof.root.steps[0].conclusions) {
    assert.equal(facts[cell], -1);
    assert(local.index.has(cell));
    assert(local.assignments.every(mask => ((mask >> local.index.get(cell)) & 1) === val),
      'independent enumeration must support every declared conclusion');
  }
  for (const clause of clauses) {
    const single = satisfyingAssignments(N, [clause]);
    assert(single.assignments.length > 0);
    assert(!single.index.has(target.cell) || single.assignments.some(mask =>
      ((mask >> single.index.get(target.cell)) & 1) === 1 - target.value),
    'either evidence clue alone must leave the opposite target possible');
  }
}

function context(proof, overrides = {}) {
  return { ...proof, n: proof.N * proof.N, adj: Core.buildAdj(proof.N), ...overrides };
}
function checkedTrace(proof) {
  const replay = Certificate.verifyProof(proof), publicReplay = Prover.verifyProof(proof);
  assert(replay.ok, replay.errors.join('；'));
  assert(publicReplay.ok, publicReplay.errors.join('；'));
  assert.deepEqual(publicReplay.trace, replay.trace);
  assert.equal(replay.trace.scope, 'root');
  assert.deepEqual(replay.trace.assumptions, []);
  assert.equal(replay.trace.steps.length, 1);
  const entry = replay.trace.steps[0], { rule, conclusions } = entry.step;
  assert.equal(entry.step.kind, 'weighted-overlap');
  assert.equal(entry.version, 1);
  assert.equal(entry.scope, 'root');
  assert.equal(entry.provider, 'weighted-overlap');
  assert.equal(entry.variant, 'weighted-overlap');
  assert.equal(entry.trust, 'legacy');
  assert.deepEqual(entry.facts, []);
  assert.deepEqual(entry.children, []);
  assert.deepEqual(entry.before, proof.facts);
  const expectedAfter = proof.facts.slice();
  for (const { cell, val } of conclusions) expectedAfter[cell] = val;
  assert.deepEqual(entry.after, expectedAfter);
  assert.deepEqual(entry.refs, [rule.source, rule.clue].map(cell => ({
    kind: 'clue', ...proof.clues.find(clue => clue.cell === cell),
  })));
  const support = [...new Set([rule.source, rule.clue].flatMap(cell =>
    neighbours(proof.N, cell)))].sort((a, b) => a - b);
  assert.deepEqual(entry.reads, support.map(cell => ({ cell, val: proof.facts[cell] })));
  assert.equal(entry.premises.source.cell, rule.source);
  assert.equal(entry.premises.clue.cell, rule.clue);
  assert.deepEqual(entry.premises.conclusions, conclusions);
  assert.deepEqual(State.snapshot(replay.state).facts, []);
  assert.equal(entry.after[proof.target.cell], proof.target.value);
  return replay;
}
function rejectProof(proof, change) {
  const other = structuredClone(proof);
  change(other);
  assert.notDeepEqual(other, proof);
  assert.equal(Certificate.verifyProof(other).ok, false);
  assert.equal(Prover.verifyProof(other).ok, false);
  const ctx = context(other), state = State.createState(ctx, other.facts, {
    scope: 'root', version: other.version,
  });
  const before = State.snapshot(state);
  assert.equal(Certificate.inspectOperator(ctx, state, other.root.steps[0]), null,
    'the first public operator must reject the changed premise or declaration');
  assert.deepEqual(State.snapshot(state), before, 'rejection must leave the state unchanged');
}
function checkPublicState(proof, index) {
  const ctx = context(proof), scope = 'weighted-audit/' + index;
  const state = State.createState(ctx, proof.facts, { scope, version: 1 });
  const step = proof.root.steps[0];
  const effect = Certificate.inspectOperator(ctx, state, step);
  assert(effect);
  assert.equal(effect.scope, scope);
  assert.deepEqual(effect.facts, []);
  assert.deepEqual(effect.assignments, step.conclusions);
  assert(effect.refs.every(ref => ref.scope === undefined && ref.id === undefined),
    'primitive clues are evidence references, not scoped stored facts');
  assert.deepEqual(State.snapshot(state).st, proof.facts, 'inspection must not commit');
  const next = State.commitChecked(state, effect);
  assert(next);
  assert.deepEqual(State.snapshot(next).facts, []);
  assert.equal(State.nextId(next, 'weighted-overlap'), 1, 'no persistent fact ID is allocated');
  assert.equal(Certificate.inspectOperator(ctx, next, step), null, 'known cells cannot be reassigned');
  assert.equal(Certificate.inspectOperator(ctx,
    State.createState(ctx, proof.facts, { scope, version: 2 }), step), null);
  for (const overrides of [{ multi: false }, { multi: 1 }, { liar: true }]) {
    const other = context(proof, overrides);
    assert.equal(Certificate.inspectOperator(other,
      State.createState(other, proof.facts, { scope, version: 1 }), step), null);
  }
}

function findProduction(ctx) {
  const methods = new Map(), proofs = [];
  for (const [index, record] of records.entries()) {
    const { input } = record, proof = proofFor(record);
    assert.equal(proof.version, 1);
    assert.equal(proof.multi, true);
    assert.equal(proof.total, null);
    assert.equal(proof.root.steps.length, 1);
    assert.equal(proof.root.assume, null);
    assert(proof.root.direct);
    const step = proof.root.steps[0], method = step.rule.method;
    methods.set(method, (methods.get(method) || 0) + 1);
    checkLocalMath(input, proof);
    checkedTrace(proof);
    checkPublicState(proof, index);

    const result = Prover.proveHint(structuredClone(input));
    assert(result.ok, record.id + ' ' + result.error);
    assert(result.proof.verified);
    assert.equal(result.proof.version, 1);
    assert.equal(result.proof.mode, 'direct');
    assert.equal(result.proof.total, null);
    assert.deepEqual(result.proof.clues, proof.clues);
    assert.deepEqual(result.proof.root, proof.root, 'default search must find the recorded certificate');
    checkedTrace(result.proof);
    proofs.push(result.proof);

    for (let i = 0; i < proof.clues.length; i++) {
      rejectProof(proof, other => { other.clues.splice(i, 1); });
      const without = structuredClone(input);
      without.evidence.splice(i, 1);
      assert.equal(Prover.proveHint(without).ok, false,
        'default search cannot force the target after removing an authorized clue');
    }
    rejectProof(proof, other => { other.multi = false; });
    rejectProof(proof, other => { other.liar = true; });
    for (let i = 0; i < step.conclusions.length; i++) {
      rejectProof(proof, other => { other.root.steps[0].conclusions[i].val ^= 1; });
    }
    for (const region of ['shared', 'from', 'rest']) {
      if (region !== step.rule.region)
        rejectProof(proof, other => { other.root.steps[0].rule.region = region; });
    }
    rejectProof(proof, other => { other.root.steps[0].conclusions.pop(); });
    rejectProof(proof, other => {
      other.root.steps[0].conclusions[1] = { ...other.root.steps[0].conclusions[0] };
    });
    rejectProof(proof, other => { other.root.steps[0].scope = 'root/other'; });
    if (method === 'domain-intersection')
      rejectProof(proof, other => { other.root.steps[0].rule.method = 'bound-transfer'; });

    // The raw mathematical inspector deliberately returns the recomputed effect.
    // Only the public registered effect checks reading mode and claimed values.
    const wrong = structuredClone(step);
    wrong.conclusions[0].val ^= 1;
    assert(Weighted.inspectOverlap(wrong, context(proof), proof.facts));
    assert(Weighted.inspectOverlap(step, context(proof, { multi: false }), proof.facts));
  }
  assert.equal(methods.get('domain-intersection'), 11);
  assert.equal(methods.get('bound-transfer'), 6);
  assert.deepEqual(ctx.rows, proofs[0].rows);
  assert.deepEqual(ctx.target, proofs[0].target);
  return proofs[0].root;
}

const representative = records[0].input;
module.exports = {
  board: { rows: representative.rows, multi: true,
    clues: representative.evidence.map(({ cell, value }) => ({ cell, value })),
    target: representative.target },
  find: findProduction,
  uses: ['weighted-overlap'],
};
