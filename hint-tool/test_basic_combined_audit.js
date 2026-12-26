'use strict';

/*
 * Combined acceptance for the audit wiring added during the basic release
 * assembly:
 *   - presentation traits come from the actual proof/presentation and stay
 *     identical for the same certificate with/without explicit preferences;
 *   - only selection.unmet depends on the requested preference set;
 *   - projected [W] enumeration no longer returns hard-coded unmet=[] and
 *     bypasses the presentation traits;
 *   - nb07 wall candidates (refutation, wall-unit enumeration, wall-chain)
 *     expose truthful traits/unmet and match audit without mismatches;
 *   - the [P] shared-chain atom and the [T] total/triple-capacity method are
 *     recognised only through their complete readable views;
 *   - forced enumeration and multi-candidate paths keep truthful metadata.
 *
 * All positive paths use the production Prover.proveHint entry and the public
 * verifier/renderers/audit. Frozen inputs and fixtures are only read.
 */

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const P = require('./prover.js');
const Audit = require('./scan_proof_audit.js');
const Simple = require('./proof_wall2_simple.js');
const PSupport = require('./pattern_cases/basic-next-p-noproof-support.js');
const POriginal = require('./pattern_cases/basic-next-p-noproof-original.js');
const PPromoted = require('./pattern_cases/basic-next-p-noproof-promoted.js');
const ProjectedFixture = require('./pattern_cases/wall-projected-enumeration.js');

const clone = value => structuredClone(value);
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const ALL_AVOID = Object.freeze({
  avoidRefutation: true, avoidCases: true, avoidAttention: true,
  avoidImplications: true, avoidArithmetic: true,
});
const OFF_IMPLICATION = Object.freeze({ ...ALL_AVOID, avoidImplications: false });
const PREFERENCE_ORDER = [
  'avoidRefutation', 'avoidCases', 'avoidArithmetic',
  'avoidImplications', 'avoidAttention',
];

// Frozen nb07 minimal input (same bytes as the saved prover input).
const NB07 = {
  N: 5,
  rows: ['....1', '..f..', '..2..', 'bbj..', '.....'],
  target: { cell: 2, value: 1 },
  evidence: [
    { kind: 'clue', cell: 7, value: 22 },
    { kind: 'clue', cell: 12, value: 2 },
  ],
  wall: true,
};

const T_INPUT_PATH =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/' +
  'dsh-dispatch-first-wave-candidates-20261225-164233-2642984-current/inputs/' +
  'fw28-T-s8-nondirect-3cf0e636.proverInput.json';
const T_INPUT_SHA = '39e505af669f11296ed3f3177bd1cc05599c77e490c415fa5eceff9280c35546';
const GATE_INPUT_ROOT =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/dsh-basic-release-public/';
const GATE_INPUT_SHA = {
  M: '770ff3ed70061d2cc8f2494509ed5befc98b35893d7703c056e3d312570f7584',
  N: '9f570718799a4540776e255969828297a157257c409b5453145234a1afddc873',
  O: '9314b51775c032a557afcdbbcd5bae9c3a82c11f605da48cf45fafbd8f6d6b5a',
  P: 'ba91908e4576d067bfca9f0387b531559c39b8cabf41013072cbdd7e9fe0bd3a',
  S: '6378ff0a785cbd5ae41222680d666428ef91ff782c6dbce84d8f779bd784221c',
  W: '4466383200a38ea900f144f85a203463e4d8ceaa0a64e119fca4322df0600010',
  X: '9c25db0c57a18204f83c15cbf02f09d470c67bcf7bc8709da2b566f5fbe1994e',
};
const CLEAN_B0 = {
  N: 5,
  rows: ['.2...', '.....', '.i...', '.....', '.....'],
  target: { cell: 0, value: 0 },
  evidence: [
    { kind: 'clue', cell: 1, value: 2 },
    { kind: 'clue', cell: 11, value: 33 },
  ],
  wall: true,
};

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
    enumeration: traits.enumeration === true,
    cases: traits.cases === true,
    refutation: traits.refutation === true,
    implication: traits.implication === true,
    arithmetic: traits.arithmetic === true,
    attention: traits.attention === true,
    classification: traits.classification,
  };
}

function expectedUnmetFromTraits(traits, preferences) {
  if (!preferences) return [];
  const used = new Set();
  if (traits.refutation) used.add('avoidRefutation');
  if (traits.cases) used.add('avoidCases');
  if (traits.arithmetic) used.add('avoidArithmetic');
  if (traits.implication) used.add('avoidImplications');
  if (traits.attention) used.add('avoidAttention');
  return PREFERENCE_ORDER.filter(key =>
    preferences[key] === true && used.has(key));
}

function candidatesOf(result) {
  return [
    { method: result.method, proof: result.proof, traits: result.traits },
    ...(result.alternatives || []),
  ];
}

function gateInput(name) {
  const raw = fs.readFileSync(GATE_INPUT_ROOT + name + '.input.json', 'utf8');
  assert.equal(sha256(raw), GATE_INPUT_SHA[name], name + ': frozen gate input hash');
  return JSON.parse(raw);
}

function findCandidateByRoot(result, predicate) {
  return candidatesOf(result).find(entry => predicate(entry.proof));
}

function assertCandidateReadable(input, entry, label) {
  assert.equal(P.verifyProof(clone(entry.proof)).ok, true,
    label + ': candidate must pass public replay');
  const text = P.renderProofText(clone(entry.proof), clone(input));
  const html = P.renderProofHtml(clone(entry.proof), clone(input));
  assert(text.length > 0 && html.length > 0, label + ': candidate must render');
  return { text, html };
}

function assertAuditTruthful(input, proof, traits, label, auditCache = new Map()) {
  const identity = certificateIdentity(proof) + '|' +
    JSON.stringify(proof.selection?.preferences || null) + '|' +
    JSON.stringify(proof.selection?.unmet || null);
  let audit = auditCache.get(identity);
  if (!audit) {
    audit = Audit.auditProof(clone(input), { ok: true, proof: clone(proof) });
    auditCache.set(identity, audit);
  }
  assert.equal(audit.verified, true, label + ': audit replay failed');
  assert.equal(audit.flags.includes('selection-unmet-mismatch'), false,
    label + ': selection.unmet does not match actual presentation traits; ' +
    'audit unmet=' + JSON.stringify(audit.unmet));
  const actual = PREFERENCE_ORDER.filter(key => audit.unmet.includes(key));
  assert.deepEqual(actual, expectedUnmetFromTraits(traits, {
    avoidRefutation: true, avoidCases: true, avoidAttention: true,
    avoidImplications: true, avoidArithmetic: true,
  }), label + ': audit unmet must equal the actual presentation traits');
  return audit;
}

function assertStyleAuditAlignment(input, entry, label, auditCache = new Map()) {
  assert(entry && entry.traits, label + ': production entry has public traits');
  const traits = entry.traits;
  const audit = assertAuditTruthful(input, entry.proof, traits, label, auditCache);
  for (const field of ['enumeration', 'cases', 'refutation', 'implication', 'arithmetic', 'attention']) {
    const flag = 'human-presentation-' + field;
    assert.equal(audit.flags.includes(flag), traits[field] === true,
      label + ': audit ' + flag + ' must match public trait ' + field);
  }
  const nonDirect = traits.enumeration === true || traits.cases === true || traits.refutation === true;
  assert.equal(audit.flags.includes('human-presentation-not-direct'), nonDirect,
    label + ': human directness follows real refutation/cases/enumeration');
  assert.equal(audit.flags.includes('human-presentation-direct'), !nonDirect,
    label + ': human direct flag mirrors directness');
  if (audit.flags.includes('certificate-mode-direct')) {
    assert.equal(audit.flags.includes('mode-direct'), !nonDirect,
      label + ': mode-direct only for direct human presentation');
  }
  if (entry.proof.selection) {
    const preferences = entry.proof.selection.preferences;
    const expected = expectedUnmetFromTraits(traits, preferences).sort();
    const actual = [...entry.proof.selection.unmet].sort();
    assert.deepEqual(actual, expected,
      label + ': selection.unmet reflects the actual request only');
  } else {
    assert.equal(traits.unmet.length, 0,
      label + ': unrequested traits.unmet is empty and not used as style truth');
  }
  return audit;
}

function checkMultiCandidateImplicitExplicit() {
  const bare = P.proveHint(clone(NB07), { alternatives: true });
  const on = P.proveHint(clone(NB07), {
    alternatives: true, preferences: { ...ALL_AVOID },
  });
  const off = P.proveHint(clone(NB07), {
    alternatives: true, preferences: { ...OFF_IMPLICATION },
  });
  const auditCache = new Map();
  for (const [name, result] of [['bare', bare], ['on', on], ['off', off]]) {
    assert.equal(result.ok, true, name + ': nb07 production entry failed');
    assert(candidatesOf(result).length >= 2,
      name + ': nb07 must expose multiple real candidates');
    for (const entry of candidatesOf(result)) {
      assertCandidateReadable(NB07, entry, 'nb07/' + name + '/' + entry.method);
      const expectedUnmet = name === 'bare' ? [] :
        expectedUnmetFromTraits(entry.traits, name === 'on' ? ALL_AVOID : OFF_IMPLICATION);
      if (name === 'bare') {
        assert.equal(entry.proof.selection, undefined,
          'bare API keeps no selection metadata');
      } else {
        assert.deepEqual([...entry.proof.selection.unmet].sort(),
          [...expectedUnmet].sort(),
          name + '/' + entry.method + ': selection.unmet depends only on the request');
      }
      const audit = assertAuditTruthful(NB07, entry.proof, entry.traits,
        name + '/' + entry.method, auditCache);
      if (entry.method === '雷段排布')
        assert.equal(audit.classification, 'small-enumeration-candidate',
          name + ': wall-unit enumeration keeps its own audit class');
    }
  }
  assert.equal(bare.proof.selection, undefined,
    'bare API keeps no selection metadata');
  assert.notEqual(bare.traits.classification, 'direct',
    'nb07 default presentation must not be washed to direct');
  assert.equal(bare.traits.refutation, true);
  const maps = [bare, on, off].map(result =>
    new Map(candidatesOf(result).map(entry =>
      [certificateIdentity(entry.proof), entry])));
  let shared = 0;
  for (const [identity, bareEntry] of maps[0]) {
    const onEntry = maps[1].get(identity);
    const offEntry = maps[2].get(identity);
    assert(onEntry && offEntry,
      'same real certificate pool is kept across implicit/explicit preferences');
    shared++;
    assert.deepEqual(traitFlags(bareEntry.traits), traitFlags(onEntry.traits),
      'same certificate has identical presentation traits with explicit preferences');
    assert.deepEqual(traitFlags(bareEntry.traits), traitFlags(offEntry.traits),
      'same certificate traits do not change when an avoidance preference is off');
  }
  assert(shared >= 2, 'at least two real certificates compared by identity');
}

function checkForceEnumeration() {
  const forcedNb07 = P.proveHint(clone(NB07), {
    alternatives: true,
    preferences: { ...ALL_AVOID, forceEnumeration: true },
  });
  assert.equal(forcedNb07.ok, true, forcedNb07.error);
  assert.equal(forcedNb07.proof.root.steps[0].rule.type, 'wall-unit');
  assert.deepEqual(forcedNb07.alternatives, []);
  assert.deepEqual(forcedNb07.proof.selection.unmet,
    ['avoidRefutation', 'avoidCases']);
  assert.equal(forcedNb07.traits.enumeration, true);
  assert.equal(forcedNb07.traits.cases, true);
  assert.equal(forcedNb07.traits.refutation, true);
  assert.equal(forcedNb07.traits.implication, false);
  assert.equal(forcedNb07.traits.arithmetic, false);
  const nbAudit = assertAuditTruthful(NB07, forcedNb07.proof, forcedNb07.traits,
    'forced nb07');
  assert.equal(nbAudit.classification, 'small-enumeration-candidate');
  assert.deepEqual(nbAudit.unmet, ['avoidRefutation', 'avoidCases']);

  const forcedOnlyImplication = P.proveHint(clone(NB07), {
    alternatives: true,
    preferences: { forceEnumeration: true, avoidImplications: true },
  });
  assert.equal(forcedOnlyImplication.ok, true, forcedOnlyImplication.error);
  assert.deepEqual(forcedOnlyImplication.proof.selection.unmet, []);
  const onlyAudit = assertAuditTruthful(NB07, forcedOnlyImplication.proof,
    forcedOnlyImplication.traits, 'forced nb07 only avoidImplications');
  assert.deepEqual(onlyAudit.unmet, ['avoidRefutation', 'avoidCases']);

  const projectedInput = clone(ProjectedFixture.ORIGINAL.input);
  const projected = P.proveHint(clone(projectedInput), {
    alternatives: true,
    preferences: { ...ALL_AVOID, forceEnumeration: true },
  });
  assert.equal(projected.ok, true, projected.error);
  assert.equal(projected.proof.root.steps[0].rule.type, 'wall-chain');
  assert.deepEqual(projected.proof.selection.presentation, {
    type: 'projected-wall-enumeration',
    mode: 'projected-enumeration',
    classification: 'small-enumeration-candidate',
  });
  assert.deepEqual(projected.proof.selection.unmet,
    ['avoidRefutation', 'avoidCases', 'avoidImplications']);
  assert.equal(projected.traits.enumeration, true);
  assert.equal(projected.traits.cases, true);
  assert.equal(projected.traits.refutation, true);
  assert.equal(projected.traits.implication, true);
  const projectedAudit = assertAuditTruthful(projectedInput, projected.proof,
    projected.traits, 'forced projected');
  assert.equal(projectedAudit.classification, 'small-enumeration-candidate');
  assert.deepEqual(projectedAudit.unmet,
    ['avoidRefutation', 'avoidCases', 'avoidImplications']);
  assert(projectedAudit.flags.includes('certificate-mode-direct'));
  assert(projectedAudit.flags.includes('human-presentation-not-direct'));
  assert(!projectedAudit.flags.includes('mode-direct'),
    'classified presentation is not reported as human direct');
  assert(projectedAudit.flags.includes('projected-wall-enumeration'));
  assert(projectedAudit.flags.includes('explicit-small-enumeration'));
  assert(projectedAudit.flags.includes('text-refutation-detected'));
  assert(projectedAudit.flags.includes('text-cases-detected'));
  assert(projectedAudit.flags.includes('implication:wall-chain'));
  assert(projectedAudit.flags.includes('human-review-required'));

  const projectedOnlyImplication = P.proveHint(clone(projectedInput), {
    alternatives: true,
    preferences: { forceEnumeration: true, avoidImplications: true },
  });
  assert.equal(projectedOnlyImplication.ok, true, projectedOnlyImplication.error);
  assert.deepEqual(projectedOnlyImplication.proof.selection.unmet,
    ['avoidImplications']);
  const onlyProjectedAudit = assertAuditTruthful(projectedInput,
    projectedOnlyImplication.proof, projectedOnlyImplication.traits,
    'forced projected only avoidImplications');
  assert.deepEqual(onlyProjectedAudit.unmet,
    ['avoidRefutation', 'avoidCases', 'avoidImplications']);
}

function checkPSharedChainAudit() {
  const fixtures = [
    ['original', POriginal],
    ['promoted', PPromoted],
  ];
  for (const [label, fixture] of fixtures) {
    const input = PSupport.publicInput(PSupport.context(fixture.board));
    const result = P.proveHint(clone(input));
    assert.equal(result.ok, true, 'P ' + label + ': production entry failed');
    const proof = result.proof;
    assert.equal(proof.mode, 'direct');
    assert.equal(proof.root.steps.length, 1);
    assert.equal(proof.root.steps[0].op, Simple.SHARED_CHAIN_SAFE);
    const audit = Audit.auditProof(clone(input), result);
    assert.equal(audit.verified, true);
    assert.equal(audit.classification, 'verified-simple-candidate',
      'P ' + label + ': readable shared-chain atom must be classified');
    assert.deepEqual(audit.unmet, []);
    assert(audit.usedOperators.includes(Simple.SHARED_CHAIN_SAFE));
    assert(!audit.flags.includes('unknown-operator'));
    assert(!audit.flags.includes('selection-unmet-mismatch'));
    const text = P.renderProofText(clone(proof), clone(input));
    const html = P.renderProofHtml(clone(proof), clone(input));
    assert(text.includes('要求的雷组已全部在'),
      'P ' + label + ': required plain-language amendment must be present');
    assert(text.includes('两环共享链与端旗雷组差'),
      'P ' + label + ': card must link the new P Wiki entry');
    assert(html.includes('p-shared-chain-flag-gap'),
      'P ' + label + ': HTML card must carry the new P Wiki anchor');
  }
}

function checkTotalTripleCapacityAudit() {
  const raw = fs.readFileSync(T_INPUT_PATH, 'utf8');
  assert.equal(sha256(raw), T_INPUT_SHA, 'frozen T input hash changed');
  const input = JSON.parse(raw);
  const bare = P.proveHint(clone(input), { alternatives: true });
  const explicit = P.proveHint(clone(input), {
    alternatives: true, preferences: { ...ALL_AVOID },
  });
  assert.equal(bare.ok, true, bare.error);
  assert.equal(explicit.ok, true, explicit.error);
  assert.equal(certificateIdentity(bare.proof), certificateIdentity(explicit.proof),
    'same T certificate for implicit/explicit preferences');
  assert.deepEqual(traitFlags(bare.traits), traitFlags(explicit.traits));
  assert.equal(explicit.proof.selection.unmet.length, 0);
  assert.equal(bare.proof.selection, undefined);
  assert.equal(bare.proof.root.steps[0].rule.type, 'total-triple-capacity');
  const audit = Audit.auditProof(clone(input), explicit);
  assert.equal(audit.verified, true);
  assert.equal(audit.classification, 'verified-simple-candidate',
    'simple total-triple-capacity cards must be classified');
  assert.deepEqual(audit.unmet, []);
  assert(audit.usedOperators.includes('total-triple-capacity'));
  assert(audit.flags.includes('mode-direct'));
  assert(audit.flags.includes('simple-total-triple-capacity'));
  assert(!audit.flags.includes('unknown-operator'));
  assert(!audit.flags.includes('selection-unmet-mismatch'));
  assert(!audit.flags.includes('definite-reject'));
  assert.equal(audit.renderedCardCount, 2);
  const text = P.renderProofText(clone(explicit.proof), clone(input));
  assert(text.includes('三组三连各至少有一格空'));
  assert(text.includes('组外未知格全是雷'));
}

const ISSUE_INPUT_ROOT =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/' +
  'dsh-basic-issue-and-empty-cards-1798268083/' +
  'w-issue-2-readability-fix-1798274506/inputs/';
const ISSUE_INPUT_SHA = {
  A: '8c2a2e2ebd7322376ef72dfb8d4b1d91f2118564b124b617677f9d556ab504a8',
  B: 'affe3c111f56d1e43e35ce28d1842290404f03d8c45a51360631808d81c77a32',
  C: '5bde712b5d53b67928073098dbd3673f2e0b3eb6cb0cdc9b527e75d72faf0dd6',
  G: '4af2f1529b8bd7ce0c99461424a441fdabef543baa7d9e3f7bc5b501e8536f87',
  M: '643e51f5b473d52e072c7a6aac9269fee7b3aad9f677e047ff58db19a93c3757',
};
const ISSUE_TRAITS = {
  A: { enumeration: true, cases: true, refutation: true, implication: false },
  B: { enumeration: true, cases: true, refutation: true, implication: true },
  C: { enumeration: true, cases: true, refutation: true, implication: false },
  G: { enumeration: true, cases: true, refutation: true, implication: false },
  M: { enumeration: true, cases: true, refutation: true, implication: false },
};

function issueInput(name) {
  const raw = fs.readFileSync(ISSUE_INPUT_ROOT + name + '.input.json', 'utf8');
  assert.equal(sha256(raw), ISSUE_INPUT_SHA[name], name + ': frozen issue input hash');
  return JSON.parse(raw);
}

function findLocalWallChain(result) {
  return candidatesOf(result).find(entry =>
    entry.proof?.root?.steps?.[0]?.rule?.type === 'wall-chain' &&
    entry.proof.root.steps[0].rule.ops?.length === 2 &&
    entry.proof.wall === true);
}

function checkIssueLocalArrangementPresentation() {
  for (const name of Object.keys(ISSUE_TRAITS)) {
    const input = issueInput(name);
    const expected = ISSUE_TRAITS[name];
    const bare = P.proveHint(clone(input), { alternatives: true });
    const on = P.proveHint(clone(input), {
      alternatives: true, preferences: { ...ALL_AVOID },
    });
    const off = P.proveHint(clone(input), {
      alternatives: true, preferences: { ...OFF_IMPLICATION },
    });
    for (const [label, result] of [['bare', bare], ['on', on], ['off', off]]) {
      assert.equal(result.ok, true, name + '/' + label + ': production entry failed');
      assert.equal(result.code, undefined, name + '/' + label + ': no preference-unmet error');
      assert(candidatesOf(result).length >= 1, name + '/' + label + ': has usable candidates');
      assert(findLocalWallChain(result), name + '/' + label + ': local wall-chain candidate remains selectable');
      assertCandidateReadable(input, findLocalWallChain(result), name + '/' + label);
    }
    const bareChain = findLocalWallChain(bare);
    const onChain = findLocalWallChain(on);
    const offChain = findLocalWallChain(off);
    assert.equal(certificateIdentity(bareChain.proof), certificateIdentity(onChain.proof),
      name + ': same wall-chain certificate with implicit/explicit preferences');
    assert.equal(certificateIdentity(bareChain.proof), certificateIdentity(offChain.proof),
      name + ': same wall-chain certificate when avoidImplications is off');
    for (const entry of [bareChain, onChain, offChain]) {
      const t = entry.traits;
      assert.equal(t.enumeration, expected.enumeration, name + ': enumeration trait from card/spec data');
      assert.equal(t.cases, expected.cases, name + ': cases trait from card/spec data');
      assert.equal(t.refutation, expected.refutation, name + ': refutation trait from card/spec data');
      assert.equal(t.implication, expected.implication, name + ': implication trait from card/spec data');
      assert.equal(t.arithmetic, false);
      assert.equal(t.attention, false);
    }
    assert.equal(bareChain.proof.selection, undefined, name + ': bare candidate has no selection');
    const expectedOn = expectedUnmetFromTraits(expected, ALL_AVOID);
    const expectedOff = expectedUnmetFromTraits(expected, OFF_IMPLICATION);
    assert.deepEqual([...onChain.proof.selection.unmet].sort(), [...expectedOn].sort(),
      name + ': explicit selection.unmet filtered by request');
    assert.deepEqual([...offChain.proof.selection.unmet].sort(), [...expectedOff].sort(),
      name + ': off selection.unmet filtered by request');
    const audit = assertAuditTruthful(input, onChain.proof, onChain.traits,
      name + ': local arrangement audit');
    assert.equal(audit.classification, 'small-enumeration-candidate',
      name + ': local arrangement cards keep small-enumeration classification');
    assert(audit.flags.includes('certificate-mode-direct'), name + ': certificate mode recorded');
    assert(audit.flags.includes('human-presentation-not-direct'), name + ': human presentation not direct');
    assert(audit.flags.includes('local-arrangement-cards'), name + ': local arrangement flag');
    assert(audit.flags.includes('human-presentation-cases'), name + ': human cases flag');
    assert(audit.flags.includes('human-presentation-refutation'), name + ': human refutation flag');
    assert.equal(audit.flags.includes('human-presentation-implication'), expected.implication,
      name + ': implication flag only from an actual implication card');
    assert.equal(audit.flags.includes('implication:wall-chain'), expected.implication,
      name + ': implication operator flag only when the presentation has it');
    assert(!audit.flags.includes('mode-direct'),
      name + ': classified presentation is not reported as human direct');
    // The truthful default proof may be another readable certificate; it must
    // still replay and audit without a selection-unmet mismatch.
    const defaultProof = P.proveHint(clone(input)).proof;
    assert.equal(P.verifyProof(clone(defaultProof)).ok, true,
      name + ': default proof replays');
    const defaultAudit = Audit.auditProof(clone(input), { ok: true, proof: clone(defaultProof) });
    assert.equal(defaultAudit.flags.includes('selection-unmet-mismatch'), false,
      name + ': default proof audit has no selection mismatch');
    // Forced enumeration keeps a readable fallback candidate for the UI path.
    const fallback = P.proveHint(clone(input), {
      alternatives: true,
      preferences: { ...ALL_AVOID, forceEnumeration: true },
      allowForcedFallback: true,
    });
    assert.equal(fallback.ok, true, name + ': forced fallback stays readable');
    assert.deepEqual(fallback.forcedUnavailable, ['forceEnumeration']);
    assert(candidatesOf(fallback).length >= 1, name + ': forced fallback has candidates');
    for (const entry of candidatesOf(fallback))
      assertCandidateReadable(input, entry, name + ': forced fallback candidate');
  }
}

function checkDirectnessAndStyleConsistency() {
  // 1. Clean B0 direct arithmetic alternative: public traits and audit
  //    both keep human presentation direct while reporting the style trait.
  //    The readable wall-unit enumeration remains a separate non-direct class.
  const cleanBare = P.proveHint(clone(CLEAN_B0), { alternatives: true });
  const cleanAll = P.proveHint(clone(CLEAN_B0), {
    alternatives: true, preferences: { ...ALL_AVOID },
  });
  const cleanBareDirect = findCandidateByRoot(cleanBare, proof =>
    proof.root?.steps?.[0]?.rule?.type === 'wall-overlap-fill');
  const cleanAllDirect = findCandidateByRoot(cleanAll, proof =>
    proof.root?.steps?.[0]?.rule?.type === 'wall-overlap-fill');
  assert(cleanBareDirect && cleanAllDirect,
    'clean B0: production exposes the direct arithmetic alternative');
  assert.equal(certificateIdentity(cleanBareDirect.proof),
    certificateIdentity(cleanAllDirect.proof),
    'clean B0: same direct arithmetic certificate with implicit/explicit preferences');
  assert.deepEqual(traitFlags(cleanBareDirect.traits), traitFlags(cleanAllDirect.traits),
    'clean B0: same certificate traits across requests');
  for (const entry of [cleanBareDirect, cleanAllDirect]) {
    assert.equal(P.verifyProof(clone(entry.proof)).ok, true,
      'clean B0: direct arithmetic certificate replays');
    assertCandidateReadable(CLEAN_B0, entry, 'clean B0 direct arithmetic');
    assert.equal(entry.traits.arithmetic, true, 'clean B0: truthful arithmetic trait');
    assert.equal(entry.traits.attention, false);
    assert.equal(entry.traits.cases, false);
    assert.equal(entry.traits.refutation, false);
    assert.equal(entry.traits.implication, false);
    assert.equal(entry.traits.enumeration, false);
    assert.equal(entry.traits.classification, 'direct');
    const audit = Audit.auditProof(clone(CLEAN_B0), { ok: true, proof: clone(entry.proof) });
    assert.equal(audit.verified, true, 'clean B0: direct arithmetic audit replay');
    assert.equal(audit.classification, 'unreviewed',
      'clean B0: wall-overlap style stays in the unreviewed/simple-standard family');
    assert(audit.unmet.includes('avoidArithmetic'));
    assert(audit.flags.includes('certificate-mode-direct'));
    assert(audit.flags.includes('human-presentation-direct'));
    assert(audit.flags.includes('mode-direct'));
    assert(audit.flags.includes('human-presentation-arithmetic'));
    assert(audit.flags.includes('arithmetic-text'));
    assert(!audit.flags.includes('human-presentation-not-direct'));
    assert(!audit.flags.includes('human-presentation-cases'));
    assert(!audit.flags.includes('human-presentation-refutation'));
    assert(!audit.flags.includes('human-presentation-enumeration'));
    assert(!audit.flags.includes('selection-unmet-mismatch'));
  }
  assert.equal(cleanBareDirect.proof.selection, undefined);
  assert.deepEqual([...cleanAllDirect.proof.selection.unmet].sort(), ['avoidArithmetic'],
    'clean B0: explicit unmet is request-scoped');
  assert.deepEqual([...cleanAllDirect.traits.unmet].sort(), ['avoidArithmetic']);
  const cleanEnumAudit = Audit.auditProof(clone(CLEAN_B0), cleanAll);
  assert.equal(cleanAll.proof.root.steps[0].rule.type, 'wall-unit');
  assert.equal(cleanEnumAudit.classification, 'small-enumeration-candidate');
  assert(cleanEnumAudit.flags.includes('human-presentation-not-direct'),
    'clean B0: enumeration stays non-direct');
  assert(cleanEnumAudit.flags.includes('human-presentation-enumeration'));
  assert(!cleanEnumAudit.flags.includes('mode-direct'));
  assertStyleAuditAlignment(CLEAN_B0, cleanBareDirect, 'clean B0 bare direct arithmetic');
  assertStyleAuditAlignment(CLEAN_B0, cleanAllDirect, 'clean B0 all direct arithmetic');

  // 1b. Readable weighted-capacity / weighted-difference direct proofs:
  //     the verified views count visible slots without formulas, so operator
  //     arithmetic is skipped in both public traits and audit.
  const weightedReadable = [
    {
      name: 'weighted-capacity-readable',
      ruleFlag: 'weighted-capacity-direct',
      input: {
        N: 5, rows: ['.....', '1....', '.....', '.....', '.....'],
        multi: true, target: { cell: 1, value: 0 },
        evidence: [{ kind: 'clue', cell: 5, value: 1 }],
      },
    },
    {
      name: 'weighted-difference-readable',
      ruleFlag: 'weighted-difference-direct',
      input: {
        N: 5, rows: ['.4...', '1.F..', '.3...', '3.5..', '.....'],
        multi: true, target: { cell: 2, value: 1 },
        evidence: [
          { kind: 'clue', cell: 1, value: 4 },
          { kind: 'clue', cell: 5, value: 1 },
        ],
      },
    },
  ];
  for (const fixture of weightedReadable) {
    const bare = P.proveHint(clone(fixture.input), { alternatives: true });
    const all = P.proveHint(clone(fixture.input), {
      alternatives: true, preferences: { ...ALL_AVOID },
    });
    assert.equal(bare.ok && all.ok, true, fixture.name + ': production entry succeeds');
    assert.equal(certificateIdentity(bare.proof), certificateIdentity(all.proof),
      fixture.name + ': same readable weighted certificate across requests');
    assert.deepEqual(traitFlags(bare.traits), traitFlags(all.traits),
      fixture.name + ': same readable weighted traits across requests');
    for (const [label, result] of [['bare', bare], ['all', all]]) {
      assert.equal(result.proof.root?.steps?.[0]?.rule?.type, 'weighted-balance',
        fixture.name + '/' + label + ': weighted-balance certificate');
      assert.deepEqual(traitFlags(result.traits), {
        enumeration: false, cases: false, refutation: false,
        implication: false, arithmetic: false, attention: false,
        classification: 'direct',
      }, fixture.name + '/' + label + ': readable view has no formula arithmetic/attention');
      assertCandidateReadable(fixture.input, result, fixture.name + '/' + label);
      const audit = assertStyleAuditAlignment(fixture.input, result, fixture.name + '/' + label);
      assert.equal(audit.classification, 'verified-simple-candidate');
      assert.deepEqual(audit.unmet, []);
      assert(audit.flags.includes(fixture.ruleFlag),
        fixture.name + '/' + label + ': verified readable flag');
      assert(!audit.flags.some(flag =>
        /arithmetic|attention|selection-unmet-mismatch|definite-reject/.test(flag)),
        fixture.name + '/' + label + ': no arithmetic/attention/mismatch');
    }
    assert.equal(bare.proof.selection, undefined);
    assert.deepEqual([...all.proof.selection.unmet], [],
      fixture.name + ': ALL_AVOID has no unmet for readable weighted view');
    assert.deepEqual([...all.traits.unmet], []);
  }

  // 2. Basic [M] (multi-rule) weighted-overlap direct proof: weighted-* is an
  //    arithmetic operator family in both public traits and audit. This is the
  //    basic [M] input, not a [W] retained-M diagram fixture.
  const mInput = gateInput('M');
  const mBare = P.proveHint(clone(mInput), { alternatives: true });
  const mAll = P.proveHint(clone(mInput), {
    alternatives: true, preferences: { ...ALL_AVOID },
  });
  assert.equal(mBare.ok && mAll.ok, true, 'gate M: production entry succeeds');
  for (const [label, result] of [['bare', mBare], ['all', mAll]]) {
    assert.equal(result.proof.root?.steps?.[0]?.rule?.type, 'weighted-overlap',
      'gate M/' + label + ': weighted-overlap certificate');
    assert.equal(result.traits.arithmetic, true, 'gate M/' + label + ': public arithmetic trait');
    assert.equal(result.traits.attention, false);
    assert.equal(result.traits.cases, false);
    assert.equal(result.traits.refutation, false);
    assert.equal(result.traits.implication, false);
    assert.equal(result.traits.enumeration, false);
    assert.equal(result.traits.classification, 'direct');
    assertCandidateReadable(mInput, result, 'gate M/' + label);
    const audit = assertAuditTruthful(mInput, result.proof, result.traits,
      'gate M/' + label);
    assertStyleAuditAlignment(mInput, result, 'gate M/' + label);
    assert.equal(audit.classification, 'arithmetic');
    assert.deepEqual(audit.unmet, ['avoidArithmetic']);
    assert(audit.flags.includes('certificate-mode-direct'));
    assert(audit.flags.includes('human-presentation-direct'));
    assert(audit.flags.includes('mode-direct'));
    assert(audit.flags.includes('human-presentation-arithmetic'));
    assert(audit.flags.includes('arithmetic-operator:weighted-overlap'));
    assert(audit.flags.includes('arithmetic-text'));
    assert(audit.flags.includes('definite-reject'));
    assert(!audit.flags.includes('human-presentation-not-direct'));
    assert(!audit.flags.includes('human-presentation-cases'));
    assert(!audit.flags.includes('human-presentation-refutation'));
  }
  assert.equal(certificateIdentity(mBare.proof), certificateIdentity(mAll.proof),
    'gate M: same weighted-overlap certificate with implicit/explicit preferences');
  assert.deepEqual(traitFlags(mBare.traits), traitFlags(mAll.traits),
    'gate M: same certificate traits across requests');
  assert.equal(mBare.proof.selection, undefined);
  assert.deepEqual([...mAll.proof.selection.unmet].sort(), ['avoidArithmetic']);
  assert.deepEqual([...mAll.traits.unmet].sort(), ['avoidArithmetic']);

  // 3. Basic [O] (outside) direct candidates: count.outside-safe-cut and
  //    bool.outside-corner-majority both expose attention truthfully; audit
  //    keeps them direct with style flags/unmet rather than cases-refutation.
  const oInput = gateInput('O');
  const oBare = P.proveHint(clone(oInput), { alternatives: true });
  const oAll = P.proveHint(clone(oInput), {
    alternatives: true, preferences: { ...ALL_AVOID },
  });
  assert.equal(oBare.ok && oAll.ok, true, 'gate O: production entry succeeds');
  assert(oBare.proof.root?.steps?.some(step => step.op === 'count.outside-safe-cut'),
    'gate O bare: default count.outside-safe-cut direct candidate restored');
  assert.equal(oBare.traits.arithmetic, true);
  assert.equal(oBare.traits.attention, true);
  const oSafeBare = findCandidateByRoot(oBare, proof =>
    proof.root?.steps?.some(step => step.op === 'count.outside-safe-cut'));
  const oSafeAll = findCandidateByRoot(oAll, proof =>
    proof.root?.steps?.some(step => step.op === 'count.outside-safe-cut'));
  assert(oSafeBare && oSafeAll,
    'gate O: count.outside-safe-cut direct candidate remains selectable');
  assert.equal(certificateIdentity(oSafeBare.proof), certificateIdentity(oSafeAll.proof),
    'gate O: same outside-safe-cut certificate across requests');
  assert.deepEqual(traitFlags(oSafeBare.traits), traitFlags(oSafeAll.traits),
    'gate O: same outside-safe-cut traits across requests');
  for (const [label, entry] of [['bare', oSafeBare], ['all', oSafeAll]]) {
    assert.equal(entry.traits.arithmetic, true, 'gate O/' + label + ': public arithmetic trait');
    assert.equal(entry.traits.attention, true, 'gate O/' + label + ': public attention trait');
    assert.equal(entry.traits.cases, false);
    assert.equal(entry.traits.refutation, false);
    assert.equal(entry.traits.implication, false);
    assert.equal(entry.traits.enumeration, false);
    assert.equal(entry.traits.classification, 'direct');
    const audit = assertAuditTruthful(oInput, entry.proof, entry.traits,
      'gate O/' + label + ' outside-safe-cut');
    assertStyleAuditAlignment(oInput, entry, 'gate O/' + label + ' outside-safe-cut');
    assert.equal(audit.classification, 'arithmetic');
    assert.deepEqual([...audit.unmet].sort(), ['avoidArithmetic', 'avoidAttention']);
    assert(audit.flags.includes('certificate-mode-direct'));
    assert(audit.flags.includes('human-presentation-direct'));
    assert(audit.flags.includes('mode-direct'));
    assert(audit.flags.includes('human-presentation-arithmetic'));
    assert(audit.flags.includes('human-presentation-attention'));
    assert(audit.flags.includes('attention:count.outside-safe-cut'));
    assert(audit.flags.includes('arithmetic-text'));
    assert(!audit.flags.includes('human-presentation-not-direct'));
    assert(!audit.flags.includes('human-presentation-cases'));
    assert(!audit.flags.includes('human-presentation-refutation'));
  }
  assert.equal(oSafeBare.proof.selection, undefined);
  assert.deepEqual([...oSafeAll.proof.selection.unmet].sort(),
    ['avoidArithmetic', 'avoidAttention']);
  assert.deepEqual([...oSafeAll.traits.unmet].sort(),
    ['avoidArithmetic', 'avoidAttention']);
  const oCorner = oAll.proof;
  assert(oCorner.root?.steps?.some(step => step.op === 'bool.outside-corner-majority'),
    'gate O all: bool.outside-corner-majority selected under explicit avoidance');
  assert.equal(oCorner.wall === true, false);
  assert.equal(oAll.traits.attention, true, 'gate O corner: public attention trait');
  assert.equal(oAll.traits.arithmetic, false);
  assert.equal(oAll.traits.cases, false);
  assert.equal(oAll.traits.refutation, false);
  assert.equal(oAll.traits.enumeration, false);
  assert.equal(oAll.traits.classification, 'direct');
  assert.deepEqual([...oAll.proof.selection.unmet].sort(), ['avoidAttention']);
  assert.deepEqual([...oAll.traits.unmet].sort(), ['avoidAttention']);
  const oCornerAudit = assertAuditTruthful(oInput, oCorner, oAll.traits,
    'gate O/all outside-corner-majority');
  assertStyleAuditAlignment(oInput, oAll, 'gate O/all outside-corner-majority');
  assert.equal(oCornerAudit.classification, 'implication/attention unmet');
  assert.deepEqual(oCornerAudit.unmet, ['avoidAttention']);
  assert(oCornerAudit.flags.includes('certificate-mode-direct'));
  assert(oCornerAudit.flags.includes('human-presentation-direct'));
  assert(oCornerAudit.flags.includes('mode-direct'));
  assert(oCornerAudit.flags.includes('human-presentation-attention'));
  assert(oCornerAudit.flags.includes('attention:bool.outside-corner-majority'));
  assert(!oCornerAudit.flags.includes('human-presentation-not-direct'));
  assert(!oCornerAudit.flags.includes('human-presentation-cases'));
  assert(!oCornerAudit.flags.includes('human-presentation-refutation'));
  // A real case/refutation presentation remains non-direct even in the same
  // production candidate pool.
  const oCases = findCandidateByRoot(oAll, proof =>
    proof.root?.steps?.some(step => step.rule?.type === 'clue-layout-cases'));
  assert(oCases, 'gate O: local layout cases candidate remains available');
  const oCasesAudit = assertStyleAuditAlignment(oInput, oCases,
    'gate O/all local-layout cases');
  assert(oCasesAudit.flags.includes('human-presentation-not-direct'),
    'gate O: cases/refutation presentation stays non-direct');
  assert(oCasesAudit.flags.includes('human-presentation-enumeration'));
  assert(oCasesAudit.flags.includes('human-presentation-cases'));
  assert(oCasesAudit.flags.includes('human-presentation-refutation'));
  assert(oCasesAudit.flags.includes('human-presentation-arithmetic'));
  assert(oCasesAudit.flags.includes('structural-cases-detected'));
  assert(!oCasesAudit.flags.includes('mode-direct'));
  assert.equal(oCases.traits.enumeration, true);
  assert.equal(oCases.traits.cases, true);
  assert.equal(oCases.traits.refutation, true);
  assert.equal(oCases.traits.arithmetic, true);
  assert.equal(oCases.traits.attention, false);
  assert.equal(oCases.traits.implication, false);
  assert.deepEqual([...oCases.proof.selection.unmet].sort(),
    ['avoidArithmetic', 'avoidCases', 'avoidRefutation']);
  // Explicit avoidCases=false must not wash the real cases trait; its unmet
  // is the request-filtered subset, and audit selection still agrees.
  const noCasesPrefs = {
    avoidRefutation: true, avoidCases: false, avoidAttention: true,
    avoidImplications: true, avoidArithmetic: true,
  };
  const oNoCases = P.proveHint(clone(oInput), {
    alternatives: true, preferences: { ...noCasesPrefs },
  });
  assert.equal(oNoCases.ok, true, 'gate O noCases: production entry succeeds');
  assert.equal(certificateIdentity(oNoCases.proof), certificateIdentity(oAll.proof),
    'gate O noCases: same default outside-corner certificate');
  const oNoCasesCases = findCandidateByRoot(oNoCases, proof =>
    proof.root?.steps?.some(step => step.rule?.type === 'clue-layout-cases'));
  assert(oNoCasesCases, 'gate O noCases: local layout cases candidate remains available');
  assert.equal(certificateIdentity(oNoCasesCases.proof), certificateIdentity(oCases.proof),
    'gate O: same cases certificate under both explicit requests');
  assert.deepEqual(traitFlags(oNoCasesCases.traits), traitFlags(oCases.traits),
    'gate O: same cases traits with implicit/explicit/avoidCases=false');
  assert.deepEqual([...oNoCasesCases.proof.selection.unmet].sort(),
    ['avoidArithmetic', 'avoidRefutation'],
    'gate O avoidCases=false: only requested unmet keys are recorded');
  assert.deepEqual([...oNoCasesCases.traits.unmet].sort(),
    ['avoidArithmetic', 'avoidRefutation']);
  const oNoCasesCasesAudit = assertStyleAuditAlignment(oInput, oNoCasesCases,
    'gate O noCases local-layout cases');
  assert.deepEqual([...oNoCasesCasesAudit.unmet].sort(),
    ['avoidArithmetic', 'avoidCases', 'avoidRefutation'],
    'gate O noCases: audit keeps true style unmet including cases');
  assert.equal(oNoCasesCasesAudit.flags.includes('selection-unmet-mismatch'), false);

  // 4. Existing wall-M default implication: implication is a style trait,
  //    so the human presentation stays direct and keeps mode-direct.
  const mIssueInput = issueInput('M');
  const mIssueBare = P.proveHint(clone(mIssueInput), { alternatives: true });
  const mIssueAll = P.proveHint(clone(mIssueInput), {
    alternatives: true, preferences: { ...ALL_AVOID },
  });
  assert.equal(mIssueBare.ok && mIssueAll.ok, true, 'wall-M: production entry succeeds');
  assert.equal(certificateIdentity(mIssueBare.proof), certificateIdentity(mIssueAll.proof),
    'wall-M: same default wall-unit certificate across requests');
  assert.deepEqual(traitFlags(mIssueBare.traits), traitFlags(mIssueAll.traits),
    'wall-M: same implication traits across requests');
  for (const entry of [mIssueBare, mIssueAll]) {
    assert.equal(P.verifyProof(clone(entry.proof)).ok, true, 'wall-M: certificate replays');
    assert.equal(entry.proof.root?.steps?.[0]?.rule?.type, 'wall-unit');
    assert.equal(entry.traits.implication, true, 'wall-M: truthful implication style trait');
    assert.equal(entry.traits.cases, false);
    assert.equal(entry.traits.refutation, false);
    assert.equal(entry.traits.enumeration, false);
    assert.equal(entry.traits.arithmetic, false);
    assert.equal(entry.traits.attention, false);
    const audit = Audit.auditProof(clone(mIssueInput), { ok: true, proof: clone(entry.proof) });
    assertStyleAuditAlignment(mIssueInput, entry, 'wall-M default implication');
    assert.equal(audit.verified, true);
    assert.equal(audit.classification, 'unreviewed');
    assert.deepEqual(audit.unmet, ['avoidImplications']);
    assert(audit.flags.includes('certificate-mode-direct'));
    assert(audit.flags.includes('human-presentation-direct'));
    assert(audit.flags.includes('mode-direct'));
    assert(audit.flags.includes('human-presentation-implication'));
    assert(audit.flags.includes('compact-w-wall-strict-shape-required'));
    assert(!audit.flags.includes('human-presentation-not-direct'));
    assert(!audit.flags.includes('human-presentation-cases'));
    assert(!audit.flags.includes('human-presentation-refutation'));
    assert(!audit.flags.includes('human-presentation-enumeration'));
    assert(!audit.flags.includes('selection-unmet-mismatch'));
  }
  assert.equal(mIssueBare.proof.selection, undefined);
  assert.deepEqual([...mIssueAll.proof.selection.unmet].sort(), ['avoidImplications']);
  assert.deepEqual([...mIssueAll.traits.unmet].sort(), ['avoidImplications']);

  // 5. P/S/W unknown-operator 15-gate rows keep direct human-presentation +
  //    mode-direct with unknown-review classification (no case/refutation).
  for (const name of ['P', 'S', 'W']) {
    const input = gateInput(name);
    const result = P.proveHint(clone(input), { alternatives: true });
    assert.equal(result.ok, true, name + ' gate: production entry succeeds');
    assert.equal(P.verifyProof(clone(result.proof)).ok, true, name + ' gate: replay passes');
    const audit = Audit.auditProof(clone(input), result);
    assert.equal(audit.verified, true);
    assert.equal(audit.classification, 'unreviewed',
      name + ' gate: unknown/covered operator stays unknown-review');
    assert(audit.flags.includes('certificate-mode-direct'));
    assert(audit.flags.includes('human-presentation-direct'));
    assert(audit.flags.includes('mode-direct'));
    assert(audit.flags.includes('unknown-operator'));
    assert(!audit.flags.includes('human-presentation-not-direct'));
    assert(!audit.flags.includes('human-presentation-cases'));
    assert(!audit.flags.includes('human-presentation-refutation'));
    assert(!audit.flags.includes('selection-unmet-mismatch'));
  }
}

function checkPWikiDirectNarrative() {
  const wiki = fs.readFileSync(
    path.join(__dirname, 'proof-wiki.html'), 'utf8');
  const article = wiki.match(/<article id="p-shared-chain-flag-gap"[\s\S]*?<\/article>/);
  assert(article, 'P Wiki article exists');
  const text = article[0];
  assert(wiki.includes('<a href="#p-shared-chain-flag-gap"><small>[P]</small>　两环共享链与端旗雷组差</a>'));
  assert(text.includes('多出的这 1 组只能由旗单独形成'));
  assert(text.includes('共享链恰好形成线索 1 要求的 a 组雷'));
  assert(text.includes('这些与共享链隔开的未知格都为空'));
  for (const banned of ['如果紧挨', '达不到', '若再有一颗', '若其他雷', '超过 a', '超过a'])
    assert(!text.includes(banned), 'P Wiki must use direct difference/occupancy narrative: ' + banned);
  assert.equal((text.match(/class="mini-board/g) || []).length, 2,
    'P Wiki keeps both complete checkable boards');
  assert(text.includes('pg-derived-safe'), 'P Wiki shows derived empty cells');
  assert(text.includes('<span class="pg-derived-mine">雷</span>'),
    'P Wiki marks the other blue cell as a derived mine, not a flag/unknown');
  assert(!text.includes('另一个蓝格仍是未知格'),
    'P Wiki after board no longer leaves the other blue cell unknown');
  assert(text.includes('已知雷（旗）'), 'P Wiki legend keeps known flag');
  assert(text.includes('推出为雷'), 'P Wiki legend distinguishes derived mine');
  assert(text.includes('推出为空'), 'P Wiki legend distinguishes derived empty');
  const caption = text.match(/<figcaption>[\s\S]*?<\/figcaption>/);
  assert(caption, 'P Wiki figure caption exists');
  assert(caption[0].includes('两格要形成 1 组') && caption[0].includes('邻旗格已空') &&
    caption[0].includes('另一格是雷'),
    'P Wiki caption explains the two-cell one-group conclusion directly');
  assert(!text.includes('这一步不把它单独说死'),
    'P Wiki no longer evades the two-cell example conclusion');
  assert(text.includes('共享链中的格子是否逐格确定，取决于链长和线索 1 需要的雷组数 a'),
    'P Wiki general paragraph states per-cell determination depends on chain length and a');
  assert(text.includes('共享链恰好形成线索 1 要求的 a 组雷'),
    'P Wiki keeps general a-group condition');
  assert(text.includes('读数差恰为 1'),
    'P Wiki keeps general cut/read-difference conditions');
}

function checkEarlyDirectForcedFallback() {
  const uiPrefs = {
    avoidRefutation: true, avoidArithmetic: true, avoidCases: true,
    avoidImplications: true, avoidAttention: true,
    excludeMisc: false, forceEnumeration: false, forceRefutation: false,
  };
  const forcedPrefs = { ...uiPrefs, forceRefutation: true };
  const unavailable = '强制反证：本次搜索未找到可校验的反证证明。可关闭“强制使用反证法”后尝试其他证法。';
  for (const name of ['N', 'X']) {
    const input = gateInput(name);
    const normal = P.proveHint(clone(input), { alternatives: true, preferences: { ...uiPrefs } });
    assert.equal(normal.ok, true, name + ' normal: production entry succeeds');
    assert.equal(normal.proof.mode, 'direct', name + ' normal: existing direct proof');
    assert.equal(P.verifyProof(clone(normal.proof)).ok, true, name + ' normal: replay');
    assert.equal(normal.forcedUnavailable, undefined, name + ' normal: no forced marker');
    assert.equal(normal.proof.selection?.forcedUnavailable, undefined, name + ' normal: no selection marker');
    const normalText = P.renderProofText(clone(normal.proof), clone(input));
    const normalHtml = P.renderProofHtml(clone(normal.proof), clone(input));
    assert(normalText.length > 0 && normalHtml.length > 0, name + ' normal: renders');

    const strict = P.proveHint(clone(input), { alternatives: true, preferences: { ...forcedPrefs } });
    assert.equal(strict.ok, false, name + ' strict forceRef: must not return pseudo direct success');
    assert.equal(strict.error, unavailable, name + ' strict forceRef: existing force-unavailable contract');
    assert.equal('proof' in strict, false, name + ' strict forceRef: no proof returned');

    const fallback = P.proveHint(clone(input), {
      alternatives: true, preferences: { ...forcedPrefs }, allowForcedFallback: true,
    });
    assert.equal(fallback.ok, true, name + ' UI fallback: returns valid direct proof instead of blank failure');
    assert.equal(fallback.proof.mode, 'direct', name + ' UI fallback: direct proof stays truthful');
    assert.equal(fallback.proof.root.direct, true, name + ' UI fallback: actual direct root');
    assert.equal(P.verifyProof(clone(fallback.proof)).ok, true, name + ' UI fallback: public replay');
    assert.deepEqual(fallback.forcedUnavailable, ['forceRefutation'], name + ' UI fallback: result marker');
    assert.deepEqual(fallback.proof.selection?.forcedUnavailable, ['forceRefutation'],
      name + ' UI fallback: selection marker');
    assert.equal(fallback.proof.selection.preferences.forceRefutation, true, name + ' fallback: requested force flag preserved');
    assert.equal(fallback.proof.selection.preferences.avoidRefutation, false, name + ' fallback: normalized avoidance preserved');
    assert.deepEqual(fallback.proof.selection.unmet, [], name + ' fallback: truthful unmet preserved');
    assert.equal(P.renderProofText(clone(fallback.proof), clone(input)), normalText, name + ' fallback: text unchanged');
    assert.equal(P.renderProofHtml(clone(fallback.proof), clone(input)), normalHtml, name + ' fallback: HTML unchanged');
    const audit = Audit.auditProof(clone(input), fallback);
    assert.equal(audit.verified, true, name + ' fallback: audit verified');
    assert(audit.flags.includes('certificate-mode-direct'), name + ' fallback: certificate direct');
    assert(audit.flags.includes('human-presentation-direct'), name + ' fallback: human-direct remains truthful');
    assert(audit.flags.includes('mode-direct'), name + ' fallback: mode-direct remains truthful');
    assert(!audit.flags.includes('human-presentation-not-direct'), name + ' fallback: no fake refutation');
    assert(!audit.flags.includes('selection-unmet-mismatch'), name + ' fallback: no selection mismatch');
  }
  const local = {
    N: 6, rows: ['2F4F..', '3F...1', 'F4.4..', '......', '......', '2.....'],
    evidence: [
      { kind: 'clue', cell: 11, value: 1 }, { kind: 'clue', cell: 15, value: 4 }, { kind: 'triple' },
    ],
    target: { cell: 4, value: 0 },
  };
  const refutation = {
    N: 5, rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
    evidence: [
      { kind: 'quad' },
      ...[[21, 2], [9, 4], [5, 3], [11, 6]].map(([cell, value]) => ({ kind: 'clue', cell, value })),
    ],
    target: { cell: 1, value: 0 },
  };
  for (const [name, input] of [['local', local], ['refutation', refutation]]) {
    const forced = P.proveHint(clone(input), {
      alternatives: true, preferences: { ...forcedPrefs }, allowForcedFallback: true,
    });
    assert.equal(forced.ok, true, 'forceRef ' + name + ': succeeds');
    assert(forced.proof.mode === 'refutation' || (forced.proof.version !== 2 && forced.proof.root?.direct !== true),
      'forceRef ' + name + ': returns real refutation');
    assert.equal(forced.forcedUnavailable, undefined, 'forceRef ' + name + ': no forcedUnavailable marker');
    assert.equal(forced.proof.selection?.forcedUnavailable, undefined,
      'forceRef ' + name + ': no selection forcedUnavailable marker');
  }
}

function main() {
  checkMultiCandidateImplicitExplicit();
  checkForceEnumeration();
  checkPSharedChainAudit();
  checkTotalTripleCapacityAudit();
  checkIssueLocalArrangementPresentation();
  checkDirectnessAndStyleConsistency();
  checkPWikiDirectNarrative();
  checkEarlyDirectForcedFallback();
  console.log('PASS: combined audit wiring — same-certificate implicit/explicit traits, ' +
    'forced enumeration, multi-candidate selection, projected unmet/mode flags, ' +
    'nb07 truthful presentation, P shared-chain atom, T total/triple-capacity method, ' +
    'issue A/B/C/G/M local-arrangement traits/audit/preferences, direct-vs-style flags, ' +
    'weighted/outside public-vs-audit traits, P Wiki direct two-cell conclusion, ' +
    'and N/X early-direct forceRef fallback truthfulness');
}

if (require.main === module) main();
module.exports = {
  NB07, checkMultiCandidateImplicitExplicit, checkForceEnumeration,
  checkPSharedChainAudit, checkTotalTripleCapacityAudit,
  checkDirectnessAndStyleConsistency, checkPWikiDirectNarrative,
  checkEarlyDirectForcedFallback,
};
