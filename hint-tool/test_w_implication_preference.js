'use strict';
// Narrow acceptance for readable preference trade-offs on structured and
// hidden [W] reasoning. Valid, fully readable certificates are never dropped
// because an avoidance preference is unmet: unmet flags stay truthful, clean
// candidates come first, and alternatives remain available for active choice.
const assert = require('node:assert/strict');
const P = require('./prover.js');
const Audit = require('./scan_proof_audit.js');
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
const CLEAN_WALL = {
  N: 5,
  rows: ['.2...', '.....', '.i...', '.....', '.....'],
  target: { cell: 0, value: 0 },
  evidence: [
    { kind: 'clue', cell: 1, value: 2 },
    { kind: 'clue', cell: 11, value: 33 },
  ],
  wall: true,
};
const FORCE_ENUM_UNSUPPORTED = {
  N: 6,
  rows: ['......', '...b..', '...bFF', '...jk?', '.jkF5F', '?F?FFF'],
  target: { cell: 4, value: 0 },
  evidence: [
    { kind: 'clue', cell: 9, value: 12 },
    { kind: 'clue', cell: 15, value: 12 },
  ],
  wall: true,
};
const REFUTATION_INPUT = {
  N: 5,
  rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
  evidence: [{ kind: 'quad' }, ...[[21, 2], [9, 4], [5, 3], [11, 6]]
    .map(([cell, value]) => ({ kind: 'clue', cell, value }))],
  target: { cell: 1, value: 0 },
};
// Frozen nb07 input from dsh-only-wave-1798226703/next-basic-candidates/
// inputs/nb07-W-s5-wall-small-enumeration.proverInput.json (sha256 8a898f31…).
const NB07_SMALL_ENUMERATION = {
  N: 5,
  rows: ['....1', '..f..', '..2..', 'bbj..', '.....'],
  target: { cell: 2, value: 1 },
  evidence: [
    { kind: 'clue', cell: 7, value: 22 },
    { kind: 'clue', cell: 12, value: 2 },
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

function certificateIdentity(proof) {
  const copy = clone(proof);
  delete copy.stats;
  delete copy.verified;
  delete copy.verifyErrors;
  delete copy.selection;
  return JSON.stringify(copy);
}

function traitFlags(traits) {
  return {
    enumeration: traits.enumeration,
    cases: traits.cases,
    refutation: traits.refutation,
    implication: traits.implication,
    arithmetic: traits.arithmetic,
    attention: traits.attention,
    classification: traits.classification,
  };
}

function allCandidates(result) {
  return [{ method: result.method, proof: result.proof, traits: result.traits },
    ...(result.alternatives || [])];
}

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

function assertReadable(input, proof) {
  const text = P.renderProofText(proof, clone(input));
  const html = P.renderProofHtml(proof, clone(input));
  assert(text.trim().length > 0, 'candidate has readable text');
  assert(html.length > 0 && (html.includes('ptheorem') || html.includes('data-proof-number')),
    'candidate has complete rendered cards');
  return { text, html };
}

function assertCandidates(input, result, preferences) {
  assert.equal(result.ok, true, result.error);
  assert.equal('code' in result && result.code === 'proof-preference-unmet', false);
  const list = [{ method: result.method, proof: result.proof, traits: result.traits },
    ...(result.alternatives || [])];
  assert(list.length >= 1);
  const seen = new Set();
  for (const entry of list) {
    assert(entry.proof && typeof entry.proof === 'object');
    assertInputBoundary(input, entry.proof);
    assertReadable(input, entry.proof);
    const identity = JSON.stringify({ ...clone(entry.proof), stats: undefined, verified: undefined, verifyErrors: undefined });
    assert(!seen.has(identity), 'no duplicate proof offered only by stats');
    seen.add(identity);
    const unmet = entry.proof.selection.unmet;
    assert(Array.isArray(unmet));
    assert.deepEqual(entry.proof.selection.preferences, preferences);
    for (const key of Object.keys(preferences)) {
      if (preferences[key] !== true) continue;
      if (key === 'avoidImplications' && entry.traits?.implication === true)
        assert(unmet.includes('avoidImplications'), 'hidden implication trait must stay in selection.unmet');
      if (key === 'avoidCases' && entry.traits?.cases === true)
        assert(unmet.includes('avoidCases'), 'classification trait must stay in selection.unmet');
      if (key === 'avoidRefutation' && entry.traits?.refutation === true)
        assert(unmet.includes('avoidRefutation'), 'refutation trait must stay in selection.unmet');
    }
  }
  assert(result.proof.selection.unmet.length <= Math.min(...(result.alternatives || [])
    .map(item => item.proof.selection.unmet.length)));
  return list;
}

function auditOf(input, proof) {
  const audit = Audit.auditProof(clone(input), { ok: true, proof });
  assert.equal(audit.verified, true);
  return audit;
}

// 1. Reported frozen card: explicit ON no longer terminates. It returns the
//    original valid wall-chain certificate, preserves target/evidence, and
//    keeps avoidImplications in selection.unmet; OFF and implicit retain the
//    same mathematical replay and Audit still reports the structured relation.
{
  for (const alternatives of [true, false]) {
    const before = clone(REPORTED);
    const result = P.proveHint(clone(REPORTED), { alternatives, preferences: { ...PREFS_ON } });
    assertInputBoundary(REPORTED, result.proof);
    assertReadable(REPORTED, result.proof);
    assert.equal(result.proof.root.steps[0].rule.type, 'wall-chain');
    assert.deepEqual(result.proof.selection.preferences, PREFS_ON);
    assert.deepEqual(result.proof.selection.unmet, ['avoidImplications']);
    const deps = wallImplicationDependencies(result.proof);
    assert.equal(deps.length, 2);
    assert(deps.every(item => item.fact.kind === 'exclude'));
    assert.deepEqual(REPORTED, before);
    if (alternatives) {
      assert.equal(result.traits.implication, true);
      assert.equal(result.traits.classification.includes('implication'), true);
      assertCandidates(REPORTED, result, PREFS_ON);
    }
    else assert.equal('alternatives' in result, false);
  }
  const offBefore = clone(REPORTED);
  const off = P.proveHint(clone(REPORTED), { alternatives: true, preferences: { ...PREFS_OFF } });
  assert.equal(off.ok, true, off.error);
  assertInputBoundary(REPORTED, off.proof);
  assert.deepEqual(REPORTED, offBefore);
  assert.equal(off.proof.root.steps[0].rule.type, 'wall-chain');
  assert.deepEqual(off.proof.selection.unmet, []);
  assert.equal(off.traits.implication, true, 'implication marker stays visible even when preference is off');
  const offDeps = wallImplicationDependencies(off.proof);
  assert.equal(offDeps.length, 2);
  assert(offDeps.every(item => item.fact.kind === 'exclude'));
  assert(offDeps.some(item => item.fact.cells.includes(9) && item.fact.cells.includes(23) &&
    item.fact.mask === 1), 'C 有雷 → B 有雷 must come from structured WallChain reading');
  assert(offDeps.some(item => item.fact.cells.includes(15) && item.fact.cells.includes(23) &&
    item.fact.mask === 2));
  const offRender = assertReadable(REPORTED, off.proof);
  assert.match(offRender.text, /2 3/);
  assert.match(offRender.text, /1 3/);
  assert.match(offRender.html, /绿框/);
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
  assert.equal(P.renderProofText(implicit.proof, clone(REPORTED)), offRender.text);
  const implicitAudit = auditOf(REPORTED, implicit.proof);
  assert(implicitAudit.unmet.includes('avoidImplications'));
  assert(implicitAudit.flags.includes('implication:wall-chain'));
  assert.deepEqual(implicitAudit.usedOperators, ['wall-chain']);

  const bare = P.proveHint(clone(REPORTED));
  assert.equal(bare.ok, true, bare.error);
  assert.equal(bare.proof.selection, undefined);
  assert.equal('alternatives' in bare, false);
  assert.equal('method' in bare, false);
  assert.equal(wallImplicationDependencies(bare.proof).length, 2);
  assert.equal(P.renderProofText(bare.proof, clone(REPORTED)), offRender.text);
}

// 2. wall-unit keeps the wallCardPlan structure path. Explicit ON returns a
//    valid readable candidate and marks the implication trade-off instead of
//    hard-filtering the proof or its alternatives.
{
  const off = P.proveHint(clone(WALL_UNIT_IMPLICATION),
    { alternatives: true, preferences: { ...PREFS_OFF } });
  assert.equal(off.ok, true, off.error);
  assertInputBoundary(WALL_UNIT_IMPLICATION, off.proof);
  assert.equal(off.proof.root.steps[0].rule.type, 'wall-unit');
  assert.deepEqual(off.proof.selection.unmet, ['avoidArithmetic']);
  assert.equal(off.traits.implication, true);
  assert.equal(off.traits.arithmetic, true,
    'actual arithmetic wording in the rendered card is exposed as a trait');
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
  assert.equal(implicit.proof.selection, undefined);
  const implicitWallUnit = allCandidates(implicit).find(entry =>
    entry.proof.root.steps?.[0]?.rule?.type === 'wall-unit' &&
    wallImplicationDependencies(entry.proof).length > 0);
  assert(implicitWallUnit, 'structured wall-unit remains a readable alternative');
  assert.equal(implicitWallUnit.traits.implication, true);
  assert.equal(implicitWallUnit.traits.arithmetic, true);
  const implicitWallUnitAudit = auditOf(WALL_UNIT_IMPLICATION, implicitWallUnit.proof);
  assert(implicitWallUnitAudit.unmet.includes('avoidImplications'));
  assert(implicitWallUnitAudit.unmet.includes('avoidArithmetic'));
  assert(implicitWallUnitAudit.flags.includes('implication:wall-unit'));

  const on = P.proveHint(clone(WALL_UNIT_IMPLICATION),
    { alternatives: true, preferences: { ...PREFS_ON } });
  const candidates = assertCandidates(WALL_UNIT_IMPLICATION, on, PREFS_ON);
  const onWallUnit = candidates.find(entry => entry.proof.root.steps?.[0]?.rule?.type === 'wall-unit' &&
    wallImplicationDependencies(entry.proof).length > 0 &&
    entry.proof.selection.unmet.includes('avoidImplications'));
  assert(onWallUnit, 'the structured wall-unit card remains selectable with its unmet flag');
  assert.deepEqual(onWallUnit.proof.selection.unmet,
    ['avoidImplications', 'avoidArithmetic'],
    'both the implication and the actual arithmetic wording stay in unmet');
  assert(candidates.length >= 2, 'the independent refutation alternative is retained');
  assert.equal(on.proof.root.direct, undefined,
    'truthful arithmetic unmet lets the clean refutation lead while wall-unit stays selectable');
  assert.deepEqual(on.proof.selection.unmet, ['avoidRefutation']);
}

// 3. A legal complete visible W enumeration stays a clean small-enumeration
//    candidate (classification, not direct), with marked alternatives kept.
{
  const on = P.proveHint(clone(ORDINARY_ENUMERATION),
    { alternatives: true, preferences: { ...PREFS_ON } });
  const candidates = assertCandidates(ORDINARY_ENUMERATION, on, PREFS_ON);
  const step = on.proof.root.steps[0];
  assert.equal(step.rule.type, 'wall-unit');
  assert(WallEnumeration.inspect(on.proof, on.proof.facts, step) !== null);
  assert.deepEqual(on.proof.selection.unmet, []);
  assert.equal(on.traits.enumeration, true);
  assert.equal(on.traits.classification.includes('enumeration'), true);
  assert.equal(on.traits.classification === 'direct', false,
    'root.direct certificate must not be labeled direct when presentation enumerates');
  assert(candidates[0].proof.selection.unmet.length === 0);
  assert(candidates.some(entry => entry.proof.selection.unmet.includes('avoidRefutation')),
    'legitimate refutation alternative remains available and is marked');
  const audit = auditOf(ORDINARY_ENUMERATION, on.proof);
  assert(!audit.unmet.includes('avoidImplications'));
  assert(!audit.flags.includes('implication:wall-unit'));
  assert.equal(audit.classification, 'small-enumeration-candidate');
}

// 4. Hidden conditionals inside wall presentation are exposed as implication
//    traits, never washed out of selection.unmet; alternatives with more unmet
//    are retained.
{
  const on = P.proveHint(clone(SHARED_EXCLUDE),
    { alternatives: true, preferences: { ...PREFS_ON } });
  const candidates = assertCandidates(SHARED_EXCLUDE, on, PREFS_ON);
  assert.equal(on.traits.implication, true, 'hidden conditional implication trait is exposed');
  assert.deepEqual(on.proof.selection.unmet, ['avoidImplications']);
  assert(candidates.some(entry => entry.proof.selection.unmet.includes('avoidImplications') &&
    wallImplicationDependencies(entry.proof).length > 0),
    'implication alternative is retained with truthful unmet');
  assert(candidates.some(entry => entry.proof.selection.unmet.length > on.proof.selection.unmet.length),
    'alternative with more unmet is not deleted by preference filtering');
  const off = P.proveHint(clone(SHARED_EXCLUDE),
    { alternatives: true, preferences: { ...PREFS_OFF } });
  assert.equal(off.ok, true, off.error);
  assertInputBoundary(SHARED_EXCLUDE, off.proof);
  assert.deepEqual(off.proof.selection.unmet, []);
  assert.equal(off.traits.implication, true);
  assert(off.alternatives.some(item => wallImplicationDependencies(item.proof).length > 0),
    'OFF keeps the implication alternative without making it unmet');
}

// 5. A clean W presentation is selected first while other readable methods
//    stay available with accurate enumeration/classification/implication and
//    arithmetic marks from the actual rendered cards.
{
  const on = P.proveHint(clone(CLEAN_WALL),
    { alternatives: true, preferences: { ...PREFS_ON } });
  const candidates = assertCandidates(CLEAN_WALL, on, PREFS_ON);
  assert.equal(on.method, '雷段排布');
  assert.equal(on.proof.selection.unmet.length, 0);
  assert.equal(on.traits.classification, 'enumeration');
  assert.equal(on.traits.arithmetic, false);
  assert(candidates.some(entry => entry.method === '雷段排布' &&
    entry.traits.enumeration === true &&
    entry.proof.selection.unmet.length === 0),
    'complete W enumeration stays selectable and visibly marked as enumeration');
  const arithmeticAlt = candidates.find(entry => entry.method === '共有区计数');
  assert(arithmeticAlt, 'the direct counting alternative stays selectable');
  assert.equal(arithmeticAlt.traits.arithmetic, true,
    'actual equation wording in the counting card is exposed as arithmetic');
  assert.deepEqual(arithmeticAlt.proof.selection.unmet, ['avoidArithmetic']);
  assert(candidates.some(entry => entry.proof.selection.unmet.length > 0),
    'candidates with unmet preferences remain selectable');
  assert(candidates.every(entry => entry.proof.selection.unmet.length >= on.proof.selection.unmet.length));
}

// 6. Forced-type honesty: unsupported forced enumeration keeps the strict API
//    contract by default; the explicit UI fallback option returns other valid
//    readable candidates while recording forcedUnavailable without rewriting
//    the requested preferences. Forced refutation still selects refutations.
{
  const prefs = { ...PREFS_ON, forceEnumeration: true };
  const strict = P.proveHint(clone(FORCE_ENUM_UNSUPPORTED),
    { alternatives: true, preferences: clone(prefs) });
  assert.equal(strict.ok, false);
  assert.match(strict.error, /^当前提示尚不支持该证法/);
  assert.equal('proof' in strict, false);
  assert.equal('alternatives' in strict, false);

  const prefsBefore = clone(prefs);
  const fallback = P.proveHint(clone(FORCE_ENUM_UNSUPPORTED),
    { alternatives: true, preferences: clone(prefs), allowForcedFallback: true });
  assert.equal(fallback.ok, true, fallback.error);
  assert.deepEqual(prefs, prefsBefore, 'requested options are not rewritten');
  assert.equal(fallback.proof.selection.preferences.forceEnumeration, true);
  assert.equal(fallback.proof.selection.preferences.forceRefutation, false);
  assert.deepEqual(fallback.forcedUnavailable, ['forceEnumeration']);
  assert.deepEqual(fallback.proof.selection.forcedUnavailable, ['forceEnumeration']);
  const list = assertCandidates(FORCE_ENUM_UNSUPPORTED, fallback,
    fallback.proof.selection.preferences);
  assert(list.some(entry => entry.proof.selection.unmet.includes('avoidImplications')));
  assert(list.every(entry => entry.traits.forcedUnavailable?.includes('forceEnumeration')));
  assert(fallback.alternatives.length >= 1, 'other readable proofs are offered for active choice');

  const forcedRef = P.proveHint(clone(REFUTATION_INPUT), {
    alternatives: true,
    preferences: { ...PREFS_ON, forceRefutation: true },
    allowForcedFallback: true,
  });
  assert.equal(forcedRef.ok, true, forcedRef.error);
  const isRefutation = proof => proof.mode === 'refutation' || proof.root?.direct === false;
  assert.equal(isRefutation(forcedRef.proof), true);
  assert.equal(forcedRef.proof.selection.preferences.forceRefutation, true);
  assert.equal(forcedRef.proof.selection.preferences.avoidRefutation, false);
  assert.equal(forcedRef.forcedUnavailable, undefined);
  assert.equal(forcedRef.alternatives.every(item => isRefutation(item.proof) &&
    P.verifyProof(clone(item.proof)).ok), true);
}

// 7. Bare original API (no preferences) must expose the same actual
//    presentation traits as explicit preferences for the same certificate;
//    only selection.unmet / returned traits.unmet depend on the requested set.
//    Implicit default ordering uses those real traits instead of washed direct.
{
  const bareNb07 = P.proveHint(clone(NB07_SMALL_ENUMERATION), { alternatives: true });
  const onNb07 = P.proveHint(clone(NB07_SMALL_ENUMERATION),
    { alternatives: true, preferences: { ...PREFS_ON } });
  const offNb07 = P.proveHint(clone(NB07_SMALL_ENUMERATION),
    { alternatives: true, preferences: { ...PREFS_OFF } });
  for (const result of [bareNb07, onNb07, offNb07]) {
    assert.equal(result.ok, true, result.error);
    for (const entry of allCandidates(result)) {
      assertInputBoundary(NB07_SMALL_ENUMERATION, entry.proof);
      assertReadable(NB07_SMALL_ENUMERATION, entry.proof);
    }
  }
  assert.equal(bareNb07.proof.selection, undefined);
  assert.equal(bareNb07.proof.selection?.unmet, undefined);
  assert.notEqual(bareNb07.traits.classification, 'direct',
    'bare nb07 main certificate must not be washed to direct');
  assert.equal(bareNb07.traits.refutation, true);
  const bareNb07WallUnit = allCandidates(bareNb07).find(entry => entry.method === '雷段排布');
  assert(bareNb07WallUnit, 'nb07 real 3-branch wall-unit candidate is present without preferences');
  assert.equal(bareNb07WallUnit.traits.enumeration, true);
  assert.equal(bareNb07WallUnit.traits.cases, true);
  assert.equal(bareNb07WallUnit.traits.refutation, true);
  assert.notEqual(bareNb07WallUnit.traits.classification, 'direct');
  assert.match(bareNb07WallUnit.traits.classification, /enumeration/);
  const nb07Text = P.renderProofText(bareNb07WallUnit.proof, clone(NB07_SMALL_ENUMERATION));
  const nb07Html = P.renderProofHtml(bareNb07WallUnit.proof, clone(NB07_SMALL_ENUMERATION));
  assert.match(nb07Text, /行不通|排除/);
  assert.match(nb07Html, /ptheorem/);
  assert((nb07Html.match(/class="pstep(?![-])/g) || []).length >= 3,
    'nb07 public HTML really renders its branch cards');

  const bareOrdinary = P.proveHint(clone(ORDINARY_ENUMERATION), { alternatives: true });
  const onOrdinary = P.proveHint(clone(ORDINARY_ENUMERATION),
    { alternatives: true, preferences: { ...PREFS_ON } });
  assert.equal(bareOrdinary.ok, true, bareOrdinary.error);
  assert.equal(bareOrdinary.proof.selection, undefined);
  assert.equal(bareOrdinary.traits.enumeration, true,
    'ORDINARY bare API exposes its complete small enumeration');
  assert.equal(bareOrdinary.traits.cases, false);
  assert.equal(bareOrdinary.traits.refutation, false);
  assert.equal(bareOrdinary.traits.classification, 'enumeration');
  assert.notEqual(bareOrdinary.traits.classification, 'direct');
  assertInputBoundary(ORDINARY_ENUMERATION, bareOrdinary.proof);
  assertReadable(ORDINARY_ENUMERATION, bareOrdinary.proof);

  const bareShared = P.proveHint(clone(SHARED_EXCLUDE), { alternatives: true });
  const onShared = P.proveHint(clone(SHARED_EXCLUDE),
    { alternatives: true, preferences: { ...PREFS_ON } });
  const offShared = P.proveHint(clone(SHARED_EXCLUDE),
    { alternatives: true, preferences: { ...PREFS_OFF } });
  assert.equal(bareShared.ok, true, bareShared.error);
  assert.equal(bareShared.proof.selection, undefined);
  assert.equal(bareShared.traits.implication, true,
    'SHARED bare API exposes its hidden conditional implication');
  assert.equal(bareShared.traits.classification, 'implication');
  assertInputBoundary(SHARED_EXCLUDE, bareShared.proof);
  assertReadable(SHARED_EXCLUDE, bareShared.proof);

  const pairs = [
    ['nb07', bareNb07, onNb07, offNb07],
    ['ORDINARY', bareOrdinary, onOrdinary, null],
    ['SHARED', bareShared, onShared, offShared],
  ];
  for (const [name, bare, on, off] of pairs) {
    const bareMap = new Map(allCandidates(bare).map(entry => [certificateIdentity(entry.proof), entry]));
    const onMap = new Map(allCandidates(on).map(entry => [certificateIdentity(entry.proof), entry]));
    const offMap = off ? new Map(allCandidates(off).map(entry => [certificateIdentity(entry.proof), entry])) : null;
    let sharedCount = 0;
    for (const [identity, bareEntry] of bareMap) {
      const onEntry = onMap.get(identity);
      assert(onEntry, `${name}: explicit-preferences result keeps the same certificate`);
      sharedCount++;
      assert.deepEqual(traitFlags(bareEntry.traits), traitFlags(onEntry.traits),
        `${name}: same certificate has identical presentation traits with/without preferences`);
      const offEntry = offMap?.get(identity);
      if (offEntry) {
        assert.deepEqual(traitFlags(bareEntry.traits), traitFlags(offEntry.traits),
          `${name}: same certificate traits stay stable when an avoidance preference is off`);
      }
    }
    assert(sharedCount >= 2, `${name}: real shared certificates were compared`);
    for (const entry of allCandidates(bare)) {
      assert.deepEqual(entry.traits.unmet, [],
        `${name}: no requested preference set means no selection unmet`);
    }
  }
  const onNb07WallUnit = allCandidates(onNb07).find(entry => entry.method === '雷段排布');
  assert.deepEqual(onNb07WallUnit.traits.unmet, ['avoidRefutation', 'avoidCases']);
  const offNb07WallUnit = allCandidates(offNb07).find(entry => entry.method === '雷段排布');
  assert.deepEqual(offNb07WallUnit.traits.unmet, ['avoidRefutation', 'avoidCases'],
    'turning avoidImplications off changes only implication unmet, not the other flags');
  assert.equal(offNb07WallUnit.traits.implication, onNb07WallUnit.traits.implication);
  const onSharedRoot = allCandidates(onShared).find(entry =>
    certificateIdentity(entry.proof) === certificateIdentity(bareShared.proof));
  assert.deepEqual(onSharedRoot.traits.unmet, ['avoidImplications']);
  const offSharedRoot = allCandidates(offShared).find(entry =>
    certificateIdentity(entry.proof) === certificateIdentity(bareShared.proof));
  assert.deepEqual(offSharedRoot.traits.unmet, [],
    'OFF removes avoidImplications unmet but keeps the implication trait itself');
  assert.equal(offSharedRoot.traits.implication, true);
}

console.log('PASS: avoid* preferences rank/label without deleting readable W proofs; hidden implication/case/refutation traits stay in selection.unmet; bare API traits are stable with/without preferences (nb07/ORDINARY/SHARED) and implicit sorting uses real traits; clean candidates first; alternatives deduplicated; forced types stay honest');
