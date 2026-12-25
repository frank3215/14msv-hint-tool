'use strict';

// Production-shaped regression for the basic P/M bounded fixes.
// P uses the exact index.html:2875 envelope (benign false/default reading
// fields, no top-level total) and the real scan_worker candidate path.
// M exercises a public verified exact-2 prerequisite through the light-source
// zero-group branch and checks the rendered two-mine wording.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const P = require('./prover.js');
const Certificate = require('./proof_certificate.js');
const PView = require('./proof_p_segment_groups_view.js');
const MView = require('./proof_weighted_group_bounds_view.js');
const Worker = require('./scan_worker.js');
const Audit = require('./scan_proof_audit.js');
const Original = require('./pattern_cases/p-current-segment-view-original.js');
const Promoted = require('./pattern_cases/p-current-segment-view-promoted.js');

const clone = value => structuredClone(value);
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const plainText = value => String(value).replace(/<[^>]*>/g, '');

function productionEnvelope(input) {
  const copy = clone(input);
  return {
    N: copy.N,
    rows: copy.rows.slice(),
    evidence: clone(copy.evidence),
    multi: false,
    liar: false,
    wall: false,
    p: true,
    e: false,
    snake: false,
    balance: false,
    cancellation: false,
    coloring: 'checker',
    cross: false,
    reach: 2,
    domino: false,
    target: { ...copy.target },
  };
}

function baselineRender(proof, trace, input) {
  const shown = PView.render(clone(proof), clone(trace), { input: clone(input) });
  assert(shown, '基础旧输入应能正常渲染');
  return shown;
}

function publicRender(proof, input) {
  return {
    text: P.renderProofText(clone(proof), clone(input)),
    html: P.renderProofHtml(clone(proof), clone(input)),
  };
}

function expectRejected(proof, trace, input, label) {
  assert.equal(PView.render(clone(proof), clone(trace), { input: clone(input) }),
    null, label + ': View 必须拒绝');
  assert.throws(() => P.renderProofText(clone(proof), clone(input)),
    /尚未支持|p\.segment-groups-exact/u, label + ': 公共 Text 必须拒绝');
  assert.throws(() => P.renderProofHtml(clone(proof), clone(input)),
    /尚未支持|p\.segment-groups-exact/u, label + ': 公共 HTML 必须拒绝');
}

function checkP(name, fixture) {
  const fixtureInput = clone(fixture.input);
  const envelope = productionEnvelope(fixtureInput);
  // This is the exact web shape: no top-level total, benign false/default flags.
  assert.equal(Object.prototype.hasOwnProperty.call(envelope, 'total'), false,
    name + ': Web envelope must not carry top-level total');
  for (const key of ['multi', 'liar', 'wall', 'e', 'snake', 'balance',
    'cancellation', 'cross', 'domino'])
    assert.equal(envelope[key], false, name + ': expected benign false ' + key);
  assert.equal(envelope.p, true);
  assert.equal(envelope.coloring, 'checker');
  assert.equal(envelope.reach, 2);
  assert.deepEqual(envelope.evidence, fixtureInput.evidence,
    name + ': selected evidence order/content must stay unchanged');

  const baseResult = P.proveHint(clone(fixtureInput));
  assert.equal(baseResult.ok, true, name + ': baseline production proof');
  const webResult = P.proveHint(clone(envelope));
  assert.equal(webResult.ok, true, name + ': Web-envelope production proof');
  assert.equal(webResult.error, undefined);
  assert.deepEqual(webResult.proof.root.steps, baseResult.proof.root.steps,
    name + ': Web envelope must not alter proof steps/claims');
  assert.deepEqual(webResult.proof.clues, baseResult.proof.clues);
  assert.deepEqual(webResult.proof.rows, baseResult.proof.rows);
  assert.deepEqual(webResult.proof.target, baseResult.proof.target);
  assert.equal(webResult.proof.total, baseResult.proof.total);
  assert.equal(P.verifyProof(clone(webResult.proof)).ok, true,
    name + ': Web-envelope public verify');

  const baseTrace = Certificate.verifyProof(clone(baseResult.proof)).trace;
  const webTrace = Certificate.verifyProof(clone(webResult.proof)).trace;
  const baseline = baselineRender(baseResult.proof, baseTrace, fixtureInput);
  const shown = PView.render(clone(webResult.proof), clone(webTrace), {
    input: clone(envelope),
  });
  assert(shown, name + ': Web envelope must render');
  assert.equal(shown.inputBound, true);
  assert.deepEqual(shown.recordIndices, [[0, 1], [2, 3], [4]],
    name + ': P three cards must cover recordIndices [0,1]/[2,3]/[4]');
  assert.equal(shown.cards.length, 3, name + ': three P cards');
  assert.deepEqual(shown.cards.map(card => card.recordIndices),
    [[0, 1], [2, 3], [4]], name + ': card record coverage');
  assert.deepEqual(shown.cards.map(card => card.proof),
    baseline.cards.map(card => card.proof),
    name + ': actual refs/premises/assignments must not change');
  assert.deepEqual(shown.cards.map(card => card.proof.cardReferences),
    [[], [1], [1, 2]], name + ': actual card references unchanged');
  assert.deepEqual(shown.cards.map(card => card.proof.atoms),
    [['source', 'remainder'],
      ['p.segment-groups-exact', 'bool.p-empty-segment-safe'],
      ['count-fill']], name + ': card atoms unchanged');
  assert.equal(shown.text, baseline.text, name + ': public Text bytes unchanged');
  assert.equal(shown.html, baseline.html, name + ': public HTML bytes unchanged');
  const baselinePublic = publicRender(baseResult.proof, fixtureInput);
  const rendered = publicRender(webResult.proof, envelope);
  assert.equal(rendered.text, baselinePublic.text,
    name + ': public Text with Web input');
  assert.equal(rendered.html, baselinePublic.html,
    name + ': public HTML with Web input');
  assert.equal(rendered.text.includes('尚未支持'), false);
  assert.equal(rendered.text.includes('第 4 步'), false);
  assert.equal(rendered.text.includes('第 3 步'), true);
  assert.equal((rendered.html.match(/p-segment-groups-card/g) || []).length >= 3, true);

  // A few benign extra false defaults (also public rule flags) are accepted.
  const withExtraDefaults = {
    ...clone(envelope), conn: false, outside: false, quad: false, triple: false,
    coloring: 'checker', reach: 2,
  };
  assert.equal(PView.render(clone(webResult.proof), clone(webTrace), {
    input: withExtraDefaults,
  }) !== null, true, name + ': benign false defaults accepted');

  // Full Web envelope with neutral null interpretation fields (and optional
  // top-level total absent or null) must pass production prove/verify/View/
  // Text/HTML exactly like the false/default envelope.
  const checkNeutralEnvelope = (label, neutralInput) => {
    for (const key of ['multi', 'liar', 'wall', 'e', 'snake', 'balance',
      'cancellation', 'cross', 'domino', 'conn', 'outside', 'quad', 'triple',
      'coloring', 'reach'])
      assert.equal(neutralInput[key], null, name + ': ' + label + ' null ' + key);
    const neutralResult = P.proveHint(clone(neutralInput));
    assert.equal(neutralResult.ok, true, name + ': ' + label + ' prove');
    assert.equal(P.verifyProof(clone(neutralResult.proof)).ok, true,
      name + ': ' + label + ' verify');
    const neutralTrace = Certificate.verifyProof(
      clone(neutralResult.proof)).trace;
    const neutralShown = PView.render(clone(neutralResult.proof), clone(neutralTrace), {
      input: clone(neutralInput),
    });
    assert(neutralShown, name + ': ' + label + ' View');
    assert.deepEqual(neutralShown.recordIndices, [[0, 1], [2, 3], [4]],
      name + ': ' + label + ' recordIndices');
    assert.equal(neutralShown.cards.length, 3, name + ': ' + label + ' cards');
    assert.deepEqual(neutralShown.cards.map(card => card.proof),
      baseline.cards.map(card => card.proof), name + ': ' + label + ' cards');
    assert.equal(neutralShown.text, baseline.text, name + ': ' + label + ' View text');
    assert.equal(neutralShown.html, baseline.html, name + ': ' + label + ' View html');
    const neutralPublic = publicRender(neutralResult.proof, neutralInput);
    assert.equal(neutralPublic.text, baselinePublic.text,
      name + ': ' + label + ' public Text');
    assert.equal(neutralPublic.html, baselinePublic.html,
      name + ': ' + label + ' public HTML');
    assert.equal(neutralPublic.text.includes('尚未支持'), false);
  };
  const neutralNullEnvelope = clone(envelope);
  for (const key of ['multi', 'liar', 'wall', 'e', 'snake', 'balance',
    'cancellation', 'cross', 'domino', 'conn', 'outside', 'quad', 'triple',
    'coloring', 'reach', 'total'])
    neutralNullEnvelope[key] = null;
  checkNeutralEnvelope('neutral nulls + top total null', neutralNullEnvelope);
  const neutralNullNoTopTotal = clone(neutralNullEnvelope);
  delete neutralNullNoTopTotal.total;
  checkNeutralEnvelope('neutral nulls + top total absent', neutralNullNoTopTotal);
  const neutralNullWithMatchingTopTotal = clone(neutralNullEnvelope);
  neutralNullWithMatchingTopTotal.total = fixtureInput.total;
  checkNeutralEnvelope('neutral nulls + matching numeric top total',
    neutralNullWithMatchingTopTotal);

  // Tampered / missing selected evidence and unauthorized total attempts.
  const badInputs = [
    ['missing total evidence', (() => {
      const bad = clone(envelope);
      bad.evidence = bad.evidence.filter(item => item.kind !== 'total');
      return bad;
    })()],
    ['top total without evidence total', (() => {
      const bad = clone(envelope);
      bad.evidence = bad.evidence.filter(item => item.kind !== 'total');
      bad.total = fixtureInput.total;
      return bad;
    })()],
    ['missing clue evidence', (() => {
      const bad = clone(envelope);
      bad.evidence = bad.evidence.filter(item => item.kind !== 'clue');
      return bad;
    })()],
    ['extra clue evidence', (() => {
      const bad = clone(envelope);
      bad.evidence.push({ kind: 'clue', cell: 0, value: 0, p: true });
      return bad;
    })()],
    ['changed clue evidence', (() => {
      const bad = clone(envelope);
      const clue = bad.evidence.find(item => item.kind === 'clue');
      clue.value += 1;
      return bad;
    })()],
    ['changed total evidence', (() => {
      const bad = clone(envelope);
      const total = bad.evidence.find(item => item.kind === 'total');
      total.value += 1;
      return bad;
    })()],
    ['conflicting top total', { ...clone(envelope), total: fixtureInput.total + 1 }],
    ['changed rows', (() => {
      const bad = clone(envelope);
      bad.rows[0] = bad.rows[0].replace('F', '?');
      return bad;
    })()],
    ['changed target', (() => {
      const bad = clone(envelope);
      bad.target = { cell: bad.target.cell + 1, value: 1 - bad.target.value };
      return bad;
    })()],
    ['unknown extra field', { ...clone(envelope), extra: true }],
    ['inactive P mode', { ...clone(envelope), p: false }],
    ['bad coloring default', { ...clone(envelope), coloring: 'other' }],
    ['bad reach default', { ...clone(envelope), reach: 3 }],
    ['neutral nulls missing total evidence', (() => {
      const bad = clone(neutralNullEnvelope);
      bad.evidence = bad.evidence.filter(item => item.kind !== 'total');
      return bad;
    })()],
    ['neutral nulls conflicting top total',
      { ...clone(neutralNullEnvelope), total: fixtureInput.total + 1 }],
    ['neutral nulls extra clue', (() => {
      const bad = clone(neutralNullEnvelope);
      bad.evidence.push({ kind: 'clue', cell: 0, value: 0, p: true });
      return bad;
    })()],
    ['neutral nulls changed clue', (() => {
      const bad = clone(neutralNullEnvelope);
      bad.evidence.find(item => item.kind === 'clue').value += 1;
      return bad;
    })()],
    ['neutral nulls changed total', (() => {
      const bad = clone(neutralNullEnvelope);
      bad.evidence.find(item => item.kind === 'total').value += 1;
      return bad;
    })()],
    ['neutral nulls changed rows', (() => {
      const bad = clone(neutralNullEnvelope);
      bad.rows[0] = bad.rows[0].replace('F', '?');
      return bad;
    })()],
    ['neutral nulls changed target', (() => {
      const bad = clone(neutralNullEnvelope);
      bad.target = { cell: bad.target.cell + 1, value: 1 - bad.target.value };
      return bad;
    })()],
    ['neutral nulls active multi', { ...clone(neutralNullEnvelope), multi: true }],
    ['neutral nulls active e', { ...clone(neutralNullEnvelope), e: true }],
    ['neutral nulls active cross', { ...clone(neutralNullEnvelope), cross: true }],
  ];
  for (const flag of ['multi', 'liar', 'wall', 'e', 'snake', 'balance',
    'cancellation', 'cross', 'domino', 'conn', 'outside', 'quad', 'triple']) {
    badInputs.push(['active conflicting ' + flag, { ...clone(envelope), [flag]: true }]);
    badInputs.push(['neutral nulls active conflicting ' + flag,
      { ...clone(neutralNullEnvelope), [flag]: true }]);
  }
  for (const [label, bad] of badInputs)
    expectRejected(webResult.proof, webTrace, bad, name + ' ' + label);

  // Old legitimate six-key + top-total input stays compatible.
  const oldShown = baselineRender(baseResult.proof, baseTrace, fixtureInput);
  assert.deepEqual(oldShown.recordIndices, [[0, 1], [2, 3], [4]]);
  assert.equal(oldShown.text, shown.text);
  const oldPublic = publicRender(baseResult.proof, fixtureInput);
  assert.equal(oldPublic.text, rendered.text);
  console.log(`PASS P production ${name} · Web envelope no-total · 3 cards [0,1]/[2,3]/[4] · refs/claims/evidence unchanged · rejects ${badInputs.length} tampered/un-authorized cases`);
  return {fixtureInput, envelope, webResult};
}

const pOriginal = checkP('original', Original);
const pPromoted = checkP('promoted', Promoted);

// Actual scan_worker runRound/proveTarget/candidate path with the same P input.
{
  const options = { p: true, conn: false, propagator: true };
  const request = {
    N: Original.input.N,
    rows: Original.input.rows.slice(),
    total: Original.input.total,
    options,
  };
  const round = Worker.runRound(request);
  assert.equal(round.kind, 'hint');
  assert.deepEqual(round.target, Original.input.target);
  assert.deepEqual(round.evidence, Original.input.evidence);
  assert.deepEqual(round.proofInput, {
    N: Original.input.N,
    rows: Original.input.rows.slice(),
    target: { ...Original.input.target },
    evidence: clone(Original.input.evidence),
    p: true,
    total: Original.input.total,
  }, 'scan_worker must keep one original proof input');
  assert.deepEqual(round.proofInput, Worker.proveTarget({
    N: Original.input.N, rows: Original.input.rows.slice(),
    target: round.target, evidence: round.evidence, options,
  }), 'worker candidate must receive the same proveTarget input');
  assert.equal(round.renderError, null);
  assert.equal(round.candidates.length > 0, true);
  for (const candidate of round.candidates) {
    assert.equal(candidate.verified, true);
    assert.equal(candidate.renderError, null);
    assert.equal(candidate.error, null);
    assert.equal(candidate.text,
      P.renderProofText(clone(candidate.proof), clone(round.proofInput)),
      'worker text must use the original proof input');
    assert.equal(candidate.renderedCardCount, 3);
    assert.equal(candidate.cardMetric.available, true);
  }
  assert.equal(round.text,
    P.renderProofText(clone(round.certificate), clone(round.proofInput)));
  assert.equal(round.renderedCardCount, 3);
  assert.equal(round.cardMetric.available, true);
  assert.equal(round.cardMetric.rendererVersion, Audit.CARD_METRIC_RENDERER_VERSION);
  assert.equal(round.check.cardMetricProofDigest,
    Audit.certificateDigest(round.certificate));
  const audit = Audit.auditProof(clone(round.proofInput), {
    ok: true, proof: clone(round.certificate), check: clone(round.check),
  });
  assert.equal(audit.renderedCardCount, 3);
  assert.equal(audit.cardMetric.source, round.cardMetric.source);
  console.log(`PASS P scan_worker runRound · target (${round.target.cell}=${round.target.value}) · actual input passed · Text ${round.text.length} · cards 3 · metric ${round.cardMetric.source}/${round.cardMetric.available}`);
}

// M exact-2 prerequisite through the public proven entry (no hand-built proof).
{
  const input = {
    N: 5,
    rows: ['.2???', '2.???', '.????', '?????', '?????'],
    multi: true,
    target: { cell: 10, value: 0 },
    evidence: [
      { kind: 'clue', cell: 1, value: 2 },
      { kind: 'clue', cell: 5, value: 2 },
    ],
  };
  const result = P.proveHint(clone(input));
  assert.equal(result.ok, true, 'M exact-2 public proveHint: ' + result.error);
  const proof = result.proof;
  assert.equal(P.verifyProof(clone(proof)).ok, true);
  assert.deepEqual(proof.root.steps.map(step => step.op || step.rule?.type),
    ['weighted.group-bounds', 'weighted.group-bounds', 'count-fill']);
  const firstClaim = proof.root.steps[0].claims[0];
  assert.deepEqual(firstClaim.prop.body,
    { cells: [0, 6], side: 'exact', value: 2 },
    'M fixture must genuinely have exact-2 premise');
  const secondClaim = proof.root.steps[1].claims[0];
  assert.deepEqual(secondClaim.prop.body,
    { cells: [10], side: 'exact', value: 0 },
    'M consumer claim exact-0');
  assert.equal(proof.root.steps[1].premises.some(ref =>
    ref.kind === 'prop' && ref.id === firstClaim.id), true,
  'M exact-0 step must consume the exact-2 fact');
  const trace = Certificate.verifyProof(clone(proof)).trace;
  const shown = MView.render(clone(proof), clone(trace), { input: clone(input) });
  assert(shown && shown.cards.length === 2);
  const cardText = plainText(shown.cards[1].text);
  assert.match(cardText, /蓝区的两颗雷已经满足剩下的读数/u,
    'M exact-2 wording must use actual count 2');
  assert.doesNotMatch(cardText, /蓝区的一颗雷已经满足剩下的读数/u,
    'M exact-2 must not claim a false single mine');
  const publicText = P.renderProofText(clone(proof), clone(input));
  const publicHtml = P.renderProofHtml(clone(proof), clone(input));
  assert.match(plainText(publicText), /第 1 张图卡已推出蓝区恰有两颗雷/u);
  assert.match(plainText(publicText), /蓝区的两颗雷已经满足剩下的读数/u);
  assert.doesNotMatch(plainText(publicText), /蓝区的一颗雷已经满足剩下的读数/u);
  assert.match(plainText(publicHtml), /蓝区的两颗雷已经满足剩下的读数/u);
  assert.doesNotMatch(plainText(publicHtml), /蓝区的一颗雷已经满足剩下的读数/u);
  const audit = Audit.auditProof(clone(input), clone(result));
  assert.equal(audit.classification, 'verified-simple-candidate');
  // Minimal evidence: removing either clue must stop the same default entry.
  for (const drop of [0, 1]) {
    const reduced = clone(input);
    reduced.evidence.splice(drop, 1);
    assert.equal(P.proveHint(clone(reduced)).ok, false,
      'M exact-2 fixture evidence must be minimal');
  }
  console.log(`PASS M exact-2 public proof · premise exact=2 -> claim exact=0 · cards 2 · Text ${publicText.length} · Audit ${audit.classification} · wording 两颗雷/no false 一颗`);
}

console.log('PASS test_basic_pm_production_input · P Web envelope + scan_worker pass-through + M exact-2 public verified regression · input sha256 ' + sha256(JSON.stringify(pOriginal.envelope)) + '/' + sha256(JSON.stringify(pPromoted.envelope)));
