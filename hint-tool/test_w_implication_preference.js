'use strict';
// Narrow acceptance for strict explicit avoidImplications on structured [W]
// implications. Inputs are the frozen minimal hints; no target or evidence is
// widened. Explicit ON must not return a W-implication certificate; OFF and
// implicit calls keep the mathematical replay and independent Audit.
const assert = require('node:assert/strict');
const P = require('./prover.js');
const Audit = require('./scan_proof_audit.js');
const Core = require('./proof_core.js');
const WallEnumeration = require('./proof_wall_enumeration_view.js');
const { wallStepImplicationDependencies } = require('./proof_search.js');

const REPORTED = {
  N: 7,
  rows: ['...a...', '.g.?...', '..Fc...', '.c.....', 'Fca....', 'F..1...', '.......'],
  target: { cell: 15, value: 1 },
  evidence: [
    { kind: 'clue', cell: 8, value: 23 },
    { kind: 'clue', cell: 17, value: 13 },
    { kind: 'clue', cell: 22, value: 13 },
  ],
  wall: true,
};
const WALL_UNIT_IMPLICATION = {
  N: 5,
  rows: ['....2', '...F.', 'F....', '.c.j.', '.a...'],
  target: { cell: 11, value: 1 },
  evidence: [
    { kind: 'clue', cell: 16, value: 13 },
    { kind: 'clue', cell: 21, value: 11 },
  ],
  wall: true,
};
const ORDINARY_ENUMERATION = {
  N: 6,
  rows: ['......', '......', '..j...', '.2a...', '..a...', '......'],
  target: { cell: 27, value: 0 },
  evidence: [
    { kind: 'clue', cell: 14, value: 111 },
    { kind: 'clue', cell: 20, value: 11 },
  ],
  wall: true,
};
// Clean default wall-chain proof whose implication alternative must not be
// returned under explicit ON, while explicit OFF still offers it.
const SHARED_EXCLUDE = {
  N: 5,
  rows: ['.?.F.', '?....', '.1bF?', '.....', '..b..'],
  target: { cell: 17, value: 0 },
  evidence: [
    { kind: 'clue', cell: 12, value: 12 },
    { kind: 'clue', cell: 22, value: 12 },
    { kind: 'clue', cell: 11, value: 1 },
  ],
  wall: true,
};
const PREFS_ON = {
  avoidRefutation: true,
  avoidArithmetic: true,
  avoidCases: true,
  avoidImplications: true,
  avoidAttention: true,
};
const PREFS_OFF = { ...PREFS_ON, avoidImplications: false };
const clone = value => JSON.parse(JSON.stringify(value));

function wallImplicationDependencies(proof) {
  const checked = P.verifyProof(clone(proof));
  assert.equal(checked.ok, true, checked.errors.join('；'));
  const dependencies = [];
  const visit = trace => {
    for (const entry of trace?.steps || []) {
      const step = entry?.step;
      if (step?.kind === 'derive' &&
          (step.rule?.type === 'wall-chain' || step.rule?.type === 'wall-unit')) {
        for (const item of wallStepImplicationDependencies(proof, entry.before, step))
          dependencies.push({ ...item, rule: step.rule.type, index: entry.index });
      }
      for (const child of entry?.children || []) if (child?.trace) visit(child.trace);
    }
    for (const child of trace?.children || []) if (child?.trace) visit(child.trace);
  };
  visit(checked.trace);
  return dependencies;
}

function assertInputBoundary(input, proof) {
  assert.equal(proof.N, input.N);
  assert.deepEqual(proof.rows, input.rows);
  assert.equal(proof.wall, true);
  assert.deepEqual(proof.target, input.target);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues.map(({ cell, value }) => ({ cell, value })),
    input.evidence.filter(item => item.kind === 'clue').map(({ cell, value }) => ({ cell, value })));
  const checked = P.verifyProof(clone(proof));
  assert.equal(checked.ok, true, checked.errors.join('；'));
}

function assertNoWallImplicationResult(result, input, preferences) {
  assert.equal(result.ok, true, result.error);
  assertInputBoundary(input, result.proof);
  assert.deepEqual(result.proof.selection.preferences, preferences);
  assert.deepEqual(wallImplicationDependencies(result.proof), []);
  for (const alternative of result.alternatives || []) {
    assertInputBoundary(input, alternative.proof);
    assert.deepEqual(wallImplicationDependencies(alternative.proof), []);
  }
}

function assertPreferenceUnmet(result) {
  assert.equal(result.ok, false);
  assert.equal(Object.prototype.hasOwnProperty.call(result, 'proof'), false);
  assert.equal(result.proof, undefined);
  assert.deepEqual(result.alternatives, []);
  assert.equal(result.code, 'proof-preference-unmet');
  assert.deepEqual(result.unmet, ['avoidImplications']);
  assert.equal(result.error, '当前偏好下暂无满足要求的证明');
}

function auditOf(input, proof) {
  const audit = Audit.auditProof(clone(input), { ok: true, proof });
  assert.equal(audit.verified, true);
  return audit;
}

// 1. Reported frozen card: explicit ON returns no certificate; OFF and
//    implicit retain the original target/evidence mathematical replay and
//    Audit still independently reports the structured implication.
{
  for (const alternatives of [true, false]) {
    const before = clone(REPORTED);
    const result = P.proveHint(clone(REPORTED), { alternatives, preferences: { ...PREFS_ON } });
    assertPreferenceUnmet(result);
    assert.deepEqual(REPORTED, before);
  }
  const offBefore = clone(REPORTED);
  const off = P.proveHint(clone(REPORTED), { alternatives: true, preferences: { ...PREFS_OFF } });
  assert.equal(off.ok, true, off.error);
  assertInputBoundary(REPORTED, off.proof);
  assert.deepEqual(REPORTED, offBefore);
  assert.equal(off.proof.root.steps[0].rule.type, 'wall-chain');
  assert.deepEqual(off.proof.selection.unmet, []);
  const offDeps = wallImplicationDependencies(off.proof);
  assert.equal(offDeps.length, 2);
  assert(offDeps.every(item => item.fact.kind === 'exclude'));
  assert(offDeps.some(item => item.fact.cells.includes(9) && item.fact.cells.includes(23) &&
    item.fact.mask === 1), 'C 有雷 → B 有雷 must come from structured WallChain reading');
  assert(offDeps.some(item => item.fact.cells.includes(15) && item.fact.cells.includes(23) &&
    item.fact.mask === 2));
  const offText = P.renderProofText(off.proof, REPORTED);
  const offHtml = P.renderProofHtml(off.proof, REPORTED);
  assert.match(offText, /2 3/);
  assert.match(offText, /1 3/);
  assert.match(offHtml, /绿框/);
  const offAudit = auditOf(REPORTED, off.proof);
  assert(offAudit.unmet.includes('avoidImplications'));
  assert(offAudit.flags.includes('implication:wall-chain'));
  assert.deepEqual(offAudit.usedOperators, ['wall-chain']);

  const implicitBefore = clone(REPORTED);
  const implicit = P.proveHint(clone(REPORTED), { alternatives: true });
  assert.equal(implicit.ok, true, implicit.error);
  assertInputBoundary(REPORTED, implicit.proof);
  assert.deepEqual(REPORTED, implicitBefore);
  assert.equal(implicit.proof.root.steps[0].rule.type, 'wall-chain');
  assert.equal(implicit.proof.selection, undefined);
  assert.equal(wallImplicationDependencies(implicit.proof).length, 2);
  assert.equal(P.renderProofText(implicit.proof, REPORTED), offText);
  const implicitAudit = auditOf(REPORTED, implicit.proof);
  assert(implicitAudit.unmet.includes('avoidImplications'));
  assert(implicitAudit.flags.includes('implication:wall-chain'));
  assert.deepEqual(implicitAudit.usedOperators, ['wall-chain']);
}

// 2. wall-unit keeps the wallCardPlan structure path. Its implication-free
//    alternative is actually selected under explicit ON, and every returned
//    alternative is implication-free; OFF/implicit keep the wall-unit proof
//    and Audit independently reports implication:wall-unit.
{
  const off = P.proveHint(clone(WALL_UNIT_IMPLICATION),
    { alternatives: true, preferences: { ...PREFS_OFF } });
  assert.equal(off.ok, true, off.error);
  assertInputBoundary(WALL_UNIT_IMPLICATION, off.proof);
  assert.equal(off.proof.root.steps[0].rule.type, 'wall-unit');
  assert.deepEqual(off.proof.selection.unmet, []);
  const offDeps = wallImplicationDependencies(off.proof);
  assert(offDeps.length > 0);
  assert(offDeps.some(item => item.source === 'wall-unit' &&
    (item.fact.kind === 'same' || item.fact.kind === 'exclude')));
  const offAudit = auditOf(WALL_UNIT_IMPLICATION, off.proof);
  assert(offAudit.unmet.includes('avoidImplications'));
  assert(offAudit.flags.includes('implication:wall-unit'));

  const implicit = P.proveHint(clone(WALL_UNIT_IMPLICATION), { alternatives: true });
  assert.equal(implicit.ok, true, implicit.error);
  assertInputBoundary(WALL_UNIT_IMPLICATION, implicit.proof);
  assert.equal(implicit.proof.root.steps[0].rule.type, 'wall-unit');
  assert.equal(implicit.proof.selection, undefined);
  assert(wallImplicationDependencies(implicit.proof).length > 0);
  const implicitAudit = auditOf(WALL_UNIT_IMPLICATION, implicit.proof);
  assert(implicitAudit.unmet.includes('avoidImplications'));
  assert(implicitAudit.flags.includes('implication:wall-unit'));

  const on = P.proveHint(clone(WALL_UNIT_IMPLICATION),
    { alternatives: true, preferences: { ...PREFS_ON } });
  assertNoWallImplicationResult(on, WALL_UNIT_IMPLICATION, PREFS_ON);
  assert.notEqual(on.proof.root.steps?.[0]?.rule?.type, 'wall-unit');
  assert(on.proof.selection.unmet.includes('avoidRefutation'),
    'the selected implication-free refutation alternative keeps its own unmet flag');
  assert(!on.proof.selection.unmet.includes('avoidImplications'));
}

// 3. A legal complete visible W enumeration is not a structured implication
//    and must still be returned under explicit ON.
{
  const on = P.proveHint(clone(ORDINARY_ENUMERATION),
    { alternatives: true, preferences: { ...PREFS_ON } });
  assertNoWallImplicationResult(on, ORDINARY_ENUMERATION, PREFS_ON);
  const step = on.proof.root.steps[0];
  assert.equal(step.rule.type, 'wall-unit');
  assert(WallEnumeration.inspect(on.proof, on.proof.facts, step) !== null);
  assert.deepEqual(on.proof.selection.unmet, []);
  const audit = auditOf(ORDINARY_ENUMERATION, on.proof);
  assert(!audit.unmet.includes('avoidImplications'));
  assert(!audit.flags.includes('implication:wall-unit'));
  assert.equal(audit.classification, 'small-enumeration-candidate');
}

// 4. Returned alternatives obey the same explicit-ON rule, while explicit OFF
//    still offers the structured-implication alternative.
{
  const on = P.proveHint(clone(SHARED_EXCLUDE),
    { alternatives: true, preferences: { ...PREFS_ON } });
  assertNoWallImplicationResult(on, SHARED_EXCLUDE, PREFS_ON);
  const off = P.proveHint(clone(SHARED_EXCLUDE),
    { alternatives: true, preferences: { ...PREFS_OFF } });
  assert.equal(off.ok, true, off.error);
  assertInputBoundary(SHARED_EXCLUDE, off.proof);
  assert(off.alternatives.some(item => wallImplicationDependencies(item.proof).length > 0),
    'OFF must retain the implication alternative');
}

console.log('PASS: strict explicit avoidImplications excludes W-implication certificates (reported ON failure; OFF/implicit replay; wall-unit alternative; ordinary enumeration; alternatives and Audit)');
