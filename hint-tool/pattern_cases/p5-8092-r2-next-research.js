'use strict';

/*
 * Exhaustive mathematical audit for:
 * normal:P:5x5/[P]5x5-10-8092@r2
 *
 * The production proof fixture lives in p5-8092-r2-next*.js. This script
 * independently enumerates all 3^8 known-safe/known-mine/unknown status
 * patterns on an eight-slot [P] ring and checks that the production analysis
 * matches the stated residual-saturation proposition.
 */

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');

const Wall2 = require('../wall2_core.js');
const Core = require('../proof_core.js');
const Simple = require('../proof_wall2_simple.js');
const Saturation = require('../proof_p_arc_saturation.js');
const Prover = require('../prover.js');
const Audit = require('../scan_proof_audit.js');

const SOURCE_JSONL =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/P-5/hints.jsonl';
const EXPECTED = Object.freeze({
  id: 'normal:P:5x5/[P]5x5-10-8092@r2',
  N: 5,
  rows: Object.freeze(['...11', '1.2..', '.2.2F', '....3', '1....']),
  target: Object.freeze({ cell: 18, value: 1 }),
  evidence: Object.freeze([
    Object.freeze({ kind: 'clue', cell: 19, value: 3, p: true }),
  ]),
});
const EVIDENCE_SHA =
  '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691';

function checkFrozenRecord() {
  if (!fs.existsSync(SOURCE_JSONL)) return null;
  const sourceLine = fs.readFileSync(SOURCE_JSONL, 'utf8').split(/\r?\n/)[2];
  assert.ok(sourceLine, '冻结 P-5 hints.jsonl 缺少第 3 行');
  const record = JSON.parse(sourceLine);
  assert.equal(record.id, EXPECTED.id);
  assert.equal(record.round, 2);
  assert.deepEqual(record.rows, Array.from(EXPECTED.rows));
  assert.deepEqual(record.target, EXPECTED.target);
  assert.deepEqual(record.evidence, Array.from(EXPECTED.evidence));
  assert.deepEqual(record.ruleOptions && Object.keys(record.ruleOptions)
    .filter(key => record.ruleOptions[key] === true), ['p']);
  return record;
}

function sha256(value) {
  return crypto.createHash('sha256').update(JSON.stringify(value)).digest('hex');
}

function residualSaturation(status, reading) {
  assert.equal(status.length, 8);
  assert.ok(status.every(value => value === -1 || value === 0 || value === 1));
  assert.ok(Number.isInteger(reading) && reading >= 0 && reading <= 4);

  // Every segment must be closed at both ends by a known-safe/off-board cut.
  // Without any cut, the whole ring is outside this proposition.
  const base = status.findIndex(value => value === 0);
  if (base < 0) return null;
  const segments = [];
  for (let offset = 0; offset < 8;) {
    const start = (base + offset) % 8;
    if (status[start] === 0) {
      offset++;
      continue;
    }
    const slots = [];
    while (offset < 8 && status[(base + offset) % 8] !== 0) {
      slots.push((base + offset) % 8);
      offset++;
    }
    const kinds = new Set(slots.map(slot => status[slot]));
    if (kinds.size !== 1) return null;
    const fixed = status[slots[0]] === 1;
    segments.push({
      kind: fixed ? 'fixed' : 'unknown',
      slots,
      length: slots.length,
      maxGroups: fixed ? 1 : Math.ceil(slots.length / 2),
    });
  }

  const fixed = segments.filter(segment => segment.kind === 'fixed');
  const unknown = segments.filter(segment => segment.kind === 'unknown');
  const upper = fixed.length +
    unknown.reduce((sum, segment) => sum + segment.maxGroups, 0);
  const saturated = unknown.length > 0 && reading === upper;
  const claims = [];
  if (saturated) {
    for (const segment of unknown) {
      if (segment.length % 2 === 0) continue;
      segment.slots.forEach((slot, index) => {
        claims.push({ slot, val: index % 2 === 0 ? 1 : 0 });
      });
    }
  }
  return {
    segments,
    fixedGroups: fixed.length,
    unknownArcs: unknown,
    upper,
    saturated,
    claims,
  };
}

function compatibleMasks(status, reading) {
  const unknown = status.flatMap((value, slot) => value === -1 ? [slot] : []);
  const masks = [];
  for (let bits = 0; bits < (1 << unknown.length); bits++) {
    let mask = 0;
    for (let slot = 0; slot < 8; slot++) {
      if (status[slot] === 1) mask |= 1 << slot;
    }
    unknown.forEach((slot, index) => {
      if ((bits >> index) & 1) mask |= 1 << slot;
    });
    if (Wall2.valueOfMask(mask) === reading) masks.push(mask);
  }
  return masks;
}

const CANONICAL_RING = Wall2.ring(3, 4);
function productionAnalyze(status, reading) {
  const grid = Array(9).fill('?');
  const state = Array(9).fill(0);
  grid[4] = String(reading);
  CANONICAL_RING.forEach((cell, slot) => {
    grid[cell] = status[slot] === -1 ? '.' : status[slot] === 1 ? 'F' : '?';
    state[cell] = status[slot];
  });
  const rows = [
    grid.slice(0, 3).join(''),
    grid.slice(3, 6).join(''),
    grid.slice(6, 9).join(''),
  ];
  const ctx = { N: 3, n: 9, rows, p: true, clues: [{ cell: 4, value: reading }] };
  const snapshot = { version: 2, st: state, scope: 'root', facts: [] };
  return Saturation.analyze(ctx, snapshot, { cell: 4, value: reading });
}

const frozen = checkFrozenRecord();
assert.equal(sha256(EXPECTED.evidence), EVIDENCE_SHA);

// The exact public input uses one authorized clue and the board's known
// mines/safes only. It deliberately omits the frozen total of 10.
const input = {
  N: EXPECTED.N,
  rows: Array.from(EXPECTED.rows),
  target: { ...EXPECTED.target },
  evidence: EXPECTED.evidence.map(clue => ({ ...clue })),
  p: true,
};
assert.equal(Object.prototype.hasOwnProperty.call(input, 'total'), false);

// 1. Actual public entry, verifier, renderers and audit.
const proved = Prover.proveHint(input);
assert.equal(proved.ok, true, proved.error);
assert.equal(proved.proof?.mode, 'direct');
assert.equal(proved.proof?.root?.steps?.length, 1);
assert.equal(proved.proof?.root?.steps?.[0]?.op, Saturation.OP);
const verified = Prover.verifyProof(proved.proof);
assert.equal(verified.ok, true, (verified.errors || []).join('；'));
const proofText = Prover.renderProofText(proved.proof);
const proofHtml = Prover.renderProofHtml(proved.proof);
assert.match(proofText, /固定形成 1 组雷/);
assert.match(proofText, /最多形成 2 组雷/);
assert.match(proofText, /第 1 步：已知雷段已占 1 组，未知段必须形成 2 组/);
assert.match(proofText, /第 2 步：A、C是雷，D为空/);
assert.equal((proofHtml.match(/p-arc-max-saturation-card/g) || []).length, 2);
const audited = Audit.auditProof(input, proved);
assert.equal(audited.classification, 'verified-simple-candidate', audited.reason);
assert.equal(audited.verified, true);
assert.equal(audited.renderedCardCount, 2);
assert.equal(audited.cardMetric.available, true);
assert(audited.flags.includes('checked-readable-relation:' + Saturation.OP));

// 2. Exact ring states and the current [P] operators.
const initial = Array.from(Core.parseRows(EXPECTED.N, EXPECTED.rows, false));
const ring = Wall2.ring(EXPECTED.N, 19);
assert.deepEqual(ring, [13, 14, -1, -1, -1, 24, 23, 18]);
const ringStatus = ring.map(cell => cell < 0 ? 0 : initial[cell]);
assert.deepEqual(ringStatus, [0, 1, 0, 0, 0, -1, -1, -1]);

const ctx = {
  N: EXPECTED.N,
  n: EXPECTED.N * EXPECTED.N,
  rows: Array.from(EXPECTED.rows),
  p: true,
  clues: [{ cell: 19, value: 3 }],
};
const snapshot = { version: 2, st: initial, scope: 'root', facts: [] };
assert.equal(Simple.analyze(ctx, snapshot, { cell: 19, value: 3 }), null);
const productionOriginal = Saturation.analyze(ctx, snapshot, { cell: 19, value: 3 });
assert.equal(productionOriginal.saturated, true);
assert.equal(productionOriginal.totalMax, 3);
assert.deepEqual(productionOriginal.fixedRuns.map(run => run.cells), [[14]]);
assert.deepEqual(productionOriginal.arcs.map(arc => arc.cells), [[24, 23, 18]]);
assert.deepEqual(productionOriginal.claims, [
  { cell: 18, val: 1 },
  { cell: 23, val: 0 },
  { cell: 24, val: 1 },
]);
const generated = [];
for (const [name, operator] of Object.entries(Simple.operators)) {
  for (const step of operator.generate(ctx, snapshot)) generated.push({ name, step });
}
for (const [name, operator] of Object.entries(Saturation.operators)) {
  for (const step of operator.generate(ctx, snapshot)) generated.push({ name, step });
}
assert.equal(generated.length, 1);
assert.equal(generated[0].name, Saturation.OP);

const originalDomain = Wall2.domain(EXPECTED.N, 19, 3, initial);
assert.deepEqual(originalDomain, [162]);
assert.equal(originalDomain[0].toString(2), '10100010');

// 3. The proposed residual-saturation proposition on the frozen original.
const originalInfo = residualSaturation(ringStatus, 3);
assert.equal(originalInfo.fixedGroups, 1);
assert.equal(originalInfo.unknownArcs.length, 1);
assert.equal(originalInfo.unknownArcs[0].length, 3);
assert.equal(originalInfo.upper, 3);
assert.equal(originalInfo.saturated, true);
assert.deepEqual(originalInfo.claims, [
  { slot: 5, val: 1 },
  { slot: 6, val: 0 },
  { slot: 7, val: 1 },
]);
assert.equal(ring[7], EXPECTED.target.cell);

// 4. Exhaustive soundness check over every known-safe/known-mine/unknown
// pattern and every legal [P] reading on an eight-slot ring.
let tested = 0;
let applicable = 0;
let saturatedCases = 0;
let checkedClaims = 0;
for (let code = 0; code < 3 ** 8; code++) {
  let value = code;
  const status = [];
  for (let slot = 0; slot < 8; slot++) {
    status.push((value % 3) - 1);
    value = Math.floor(value / 3);
  }
  for (let reading = 0; reading <= 4; reading++) {
    tested++;
    const info = residualSaturation(status, reading);
    const actual = productionAnalyze(status, reading);
    if (!info) {
      assert.equal(actual, null, '混合段必须拒绝');
      continue;
    }
    applicable++;
    assert(actual, '生产分析器应接受命题范围内的环状态');
    assert.equal(actual.fixedRuns.length, info.fixedGroups);
    assert.deepEqual(actual.arcs.map(arc => arc.length).sort((a, b) => a - b),
      info.unknownArcs.map(arc => arc.length).sort((a, b) => a - b));
    assert.equal(actual.totalMax, info.upper);
    assert.equal(actual.saturated, info.saturated);
    const actualClaims = actual.claims.map(claim => ({
      slot: CANONICAL_RING.indexOf(claim.cell),
      val: claim.val,
    })).sort((a, b) => a.slot - b.slot);
    const expectedClaims = info.claims.slice().sort((a, b) => a.slot - b.slot);
    assert.deepEqual(actualClaims, expectedClaims);
    if (!info.saturated) continue;
    saturatedCases++;
    const models = compatibleMasks(status, reading);
    assert(models.length > 0, '每个饱和实例都应有可行环布置');
    for (const mask of models) {
      for (const claim of info.claims) {
        checkedClaims++;
        assert.equal((mask >> claim.slot) & 1, claim.val);
      }
    }
  }
}

// 5. Key conditions that a production checker must keep.
const adjacentMineStatus = [0, 1, -1, 0, 0, 0, 0, 0];
assert.equal(residualSaturation(adjacentMineStatus, 1), null);
const adjacentModels = compatibleMasks(adjacentMineStatus, 1);
assert.deepEqual(adjacentModels, [2, 6]);
// The unknown beside the flag may be safe or a mine: both keep reading 1.

const loweredDomain = Wall2.domain(EXPECTED.N, 19, 2, initial);
assert.equal(loweredDomain.length, 6);
assert(loweredDomain.some(mask => ((mask >> 7) & 1) === 0));
assert(loweredDomain.some(mask => ((mask >> 7) & 1) === 1));

// 6. Two non-rotational promotions using the same proposition.
const promotionOne = {
  N: 3,
  rows: ['?FF', '.3?', '?..'],
  clue: { cell: 4, value: 3 },
  target: { cell: 3, value: 1 },
};
const promotionOneState = Array.from(
  Core.parseRows(promotionOne.N, promotionOne.rows, false));
const promotionOneRing = Wall2.ring(promotionOne.N, promotionOne.clue.cell);
const promotionOneStatus = promotionOneRing.map(cell =>
  cell < 0 ? 0 : promotionOneState[cell]);
assert.deepEqual(promotionOneStatus, [0, 1, 1, 0, -1, -1, 0, -1]);
const promotionOneInfo = residualSaturation(
  promotionOneStatus, promotionOne.clue.value);
assert.equal(promotionOneInfo.fixedGroups, 1);
assert.deepEqual(promotionOneInfo.unknownArcs.map(arc => arc.length), [2, 1]);
assert.equal(promotionOneInfo.saturated, true);
assert.deepEqual(promotionOneInfo.claims, [{ slot: 7, val: 1 }]);
const promotionOneDomain = Wall2.domain(
  promotionOne.N, promotionOne.clue.cell, promotionOne.clue.value,
  promotionOneState);
assert.equal(promotionOneDomain.length, 3);
const promotionOneTargetSlot = promotionOneRing.indexOf(promotionOne.target.cell);
assert(promotionOneDomain.every(mask =>
  ((mask >> promotionOneTargetSlot) & 1) === promotionOne.target.value));
const promotionOneProduction = productionAnalyze(
  promotionOneStatus, promotionOne.clue.value);
assert.equal(promotionOneProduction.saturated, true);
assert.equal(promotionOneProduction.fixedRuns.length, 1);
assert.deepEqual(promotionOneProduction.claims, [{ cell: 3, val: 1 }]);

const promotionTwo = {
  N: 3,
  rows: ['?F?', 'F4.', '?..'],
  clue: { cell: 4, value: 4 },
  target: { cell: 8, value: 0 },
};
const promotionTwoState = Array.from(
  Core.parseRows(promotionTwo.N, promotionTwo.rows, false));
const promotionTwoRing = Wall2.ring(promotionTwo.N, promotionTwo.clue.cell);
const promotionTwoStatus = promotionTwoRing.map(cell =>
  cell < 0 ? 0 : promotionTwoState[cell]);
assert.deepEqual(promotionTwoStatus, [0, 1, 0, -1, -1, -1, 0, 1]);
const promotionTwoInfo = residualSaturation(
  promotionTwoStatus, promotionTwo.clue.value);
assert.equal(promotionTwoInfo.fixedGroups, 2);
assert.deepEqual(promotionTwoInfo.unknownArcs.map(arc => arc.length), [3]);
assert.equal(promotionTwoInfo.saturated, true);
assert.deepEqual(promotionTwoInfo.claims, [
  { slot: 3, val: 1 },
  { slot: 4, val: 0 },
  { slot: 5, val: 1 },
]);
const promotionTwoDomain = Wall2.domain(
  promotionTwo.N, promotionTwo.clue.cell, promotionTwo.clue.value,
  promotionTwoState);
assert.equal(promotionTwoDomain.length, 1);
assert.equal(promotionTwoDomain[0], 170);
const promotionTwoTargetSlot = promotionTwoRing.indexOf(promotionTwo.target.cell);
assert(promotionTwoDomain.every(mask =>
  ((mask >> promotionTwoTargetSlot) & 1) === promotionTwo.target.value));
const promotionTwoProduction = productionAnalyze(
  promotionTwoStatus, promotionTwo.clue.value);
assert.equal(promotionTwoProduction.saturated, true);
assert.equal(promotionTwoProduction.fixedRuns.length, 2);
assert.deepEqual(promotionTwoProduction.claims, [
  { cell: 5, val: 1 },
  { cell: 7, val: 1 },
  { cell: 8, val: 0 },
]);

console.log(JSON.stringify({
  record: EXPECTED.id,
  frozenRecordChecked: !!frozen,
  evidenceSha256: EVIDENCE_SHA,
  publicInputKeys: Object.keys(input),
  proveHint: {
    ok: proved.ok,
    op: proved.proof?.root?.steps?.[0]?.op,
    claims: proved.proof?.root?.steps?.[0]?.claims?.map(claim => claim.prop.body),
  },
  verifier: verified,
  render: {
    textLength: proofText.length,
    htmlLength: proofHtml.length,
    actualHtmlCards: (proofHtml.match(/p-arc-max-saturation-card/g) || []).length,
  },
  audit: {
    classification: audited.classification,
    verified: audited.verified,
    cardMetricAvailable: audited.cardMetric.available,
    renderedCardCount: audited.renderedCardCount,
  },
  ring,
  ringStatus,
  originalDomain,
  existingPOperators: {
    wall2SimpleAnalyze: null,
    arcSaturationFixedRuns: productionOriginal.fixedRuns.length,
    arcSaturationArcs: productionOriginal.arcs.length,
    generatedCandidates: generated.length,
  },
  propositionCheck: {
    tested,
    applicable,
    saturatedCases,
    checkedClaims,
    productionMatchesProposition: true,
  },
  originalInfo,
  criticalChecks: {
    adjacentMineMasks: adjacentModels,
    loweredReadingMasks: loweredDomain,
  },
  promotions: {
    runLengthTwoAndEvenArc: {
      rows: promotionOne.rows,
      info: promotionOneInfo,
      compatibleMasks: promotionOneDomain,
    },
    twoClosedGroupsAndSafeTarget: {
      rows: promotionTwo.rows,
      info: promotionTwoInfo,
      compatibleMasks: promotionTwoDomain,
    },
  },
}, null, 2));
