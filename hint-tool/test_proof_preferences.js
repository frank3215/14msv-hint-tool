'use strict';
const assert = require('node:assert/strict'), crypto = require('node:crypto'), fs = require('node:fs'), P = require('./prover');
const Audit = require('./scan_proof_audit');
const UniqueChainView = require('./proof_unique_intersection_chain_view');
const local = { N: 6, rows: ['2F4F..', '3F...1', 'F4.4..', '......', '......', '2.....'],
  evidence: [{ kind: 'clue', cell: 11, value: 1 }, { kind: 'clue', cell: 15, value: 4 }, { kind: 'triple' }], target: { cell: 4, value: 0 } };
const refutation = { N: 5, rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
  evidence: [{ kind: 'quad' }, ...[[21, 2], [9, 4], [5, 3], [11, 6]].map(([cell, value]) => ({ kind: 'clue', cell, value }))], target: { cell: 1, value: 0 } };
const noQuadRefutation = { N: 5, rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
  evidence: [[21, 2], [9, 4], [5, 3], [11, 6]].map(([cell, value]) => ({ kind: 'clue', cell, value })), target: { cell: 1, value: 0 } };
const cases = { N: 8, rows: ['........', '3...3.FF', '....3.42', '....3.?0', '......?1', '......F2', '.....4F?', '........'],
  evidence: [{ kind: 'clue', cell: 12, value: 3 }, { kind: 'clue', cell: 28, value: 3 }, { kind: 'conn' }], target: { cell: 19, value: 0 } };
const PREFERENCE_ORDER = ['avoidRefutation', 'avoidCases', 'avoidArithmetic', 'avoidImplications', 'avoidAttention'];
const STYLE_FIELDS = ['enumeration', 'cases', 'refutation', 'implication', 'arithmetic', 'attention'];
function unmetFromTraits(traits, preferences) {
  const used = new Set();
  if (traits.refutation) used.add('avoidRefutation');
  if (traits.cases) used.add('avoidCases');
  if (traits.arithmetic) used.add('avoidArithmetic');
  if (traits.implication) used.add('avoidImplications');
  if (traits.attention) used.add('avoidAttention');
  return PREFERENCE_ORDER.filter(key => used.has(key) && (!preferences || preferences[key] === true));
}
function isRefutationProof(proof) {
  return proof.mode === 'refutation' ||
    (proof.version !== 2 && proof.root?.direct !== true);
}
function preferenceNoWorse(chosen, other) {
  if (chosen.length !== other.length) return chosen.length < other.length;
  return !chosen.includes('avoidCases') || other.includes('avoidCases');
}
function assertCandidates(input, result, label) {
  const entries = [
    { method: result.method, proof: result.proof, traits: result.traits },
    ...(result.alternatives || []).map(entry => ({ method: entry.method, proof: entry.proof, traits: entry.traits })),
  ];
  const preferences = result.proof.selection.preferences;
  for (const [index, entry] of entries.entries()) {
    const tag = label + ' candidate ' + index + ' ' + (entry.method || '');
    assert(entry.traits, tag + ': public traits required');
    assert.equal(P.verifyProof(structuredClone(entry.proof)).ok, true, tag + ': public replay');
    assert(Array.isArray(entry.proof.selection?.unmet), tag + ': selection.unmet array');
    assert.deepEqual(entry.proof.selection.preferences, preferences, tag + ': shared requested preferences');
    const refCert = isRefutationProof(entry.proof);
    if (refCert) assert.equal(entry.traits.refutation, true, tag + ': refutation certificate carries truthful refutation trait');
    const audit = Audit.auditProof(structuredClone(input), { ok: true, proof: structuredClone(entry.proof) });
    assert.equal(audit.verified, true, tag + ': audit replay');
    assert(!audit.flags.includes('selection-unmet-mismatch'), tag + ': no selection-unmet-mismatch');
    assert.deepEqual([...audit.unmet].sort(), unmetFromTraits(entry.traits, null).sort(),
      tag + ': audit unmet mirrors public traits');
    for (const field of STYLE_FIELDS) {
      assert.equal(audit.flags.includes('human-presentation-' + field), entry.traits[field] === true,
        tag + ': human style flag ' + field);
    }
    const nonDirect = Boolean(entry.traits.enumeration || entry.traits.cases || entry.traits.refutation);
    assert.equal(audit.flags.includes('human-presentation-not-direct'), nonDirect, tag + ': human not-direct');
    assert.equal(audit.flags.includes('human-presentation-direct'), !nonDirect, tag + ': human direct');
    assert.equal(audit.flags.includes('certificate-mode-refutation'), refCert, tag + ': certificate mode refutation');
    assert.equal(audit.flags.includes('certificate-mode-direct'), !refCert, tag + ': certificate mode direct');
    if (refCert) {
      assert(!audit.flags.includes('human-presentation-direct'), tag + ': refutation not pseudo-direct');
      assert(!audit.flags.includes('mode-direct'), tag + ': refutation lacks mode-direct');
    } else if (audit.flags.includes('certificate-mode-direct')) {
      assert.equal(audit.flags.includes('mode-direct'), !nonDirect, tag + ': mode-direct follows human directness');
    }
    assert.deepEqual([...entry.proof.selection.unmet].sort(), unmetFromTraits(entry.traits, preferences).sort(),
      tag + ': selection.unmet is request-filtered actual trait truth');
    const text = P.renderProofText(structuredClone(entry.proof), structuredClone(input));
    const html = P.renderProofHtml(structuredClone(entry.proof), structuredClone(input));
    assert(text.length > 0 && html.length > 0, tag + ': public text/html render');
  }
  const chosen = result.proof.selection.unmet;
  for (const alternative of result.alternatives || []) {
    assert(preferenceNoWorse(chosen, alternative.proof.selection.unmet),
      label + ': chosen proof must not have worse requested preference ordering than offered alternatives');
  }
  if (preferences.avoidRefutation === true) {
    const directOffered = entries.filter(entry => !isRefutationProof(entry.proof));
    if (directOffered.some(entry => preferenceNoWorse(entry.proof.selection.unmet, chosen)))
      assert(!isRefutationProof(result.proof), label + ': avoidRefutation with a comparable direct candidate must prefer direct');
  }
  return entries;
}
function check(input, preferences) {
  const r = P.proveHint(structuredClone(input), { alternatives: true, preferences });
  assert(r.ok, r.error);
  assert.deepEqual(r.proof.selection.preferences, preferences);
  assertCandidates(input, r, 'regular preferences');
  return r;
}
function titlesOfHtml(html) {
  return [...html.matchAll(/<b class="pstep-title">([\s\S]*?)<br>/g)]
    .map(match => match[1].replace(/<[^>]*>/g, '').trim());
}
for (let mask = 0; mask < 8; mask++) {
  const p = { avoidRefutation: Boolean(mask & 1), avoidCases: Boolean(mask & 2), avoidAttention: Boolean(mask & 4) };
  const r = check(local, p), proof = r.proof;
  assert(Number.isFinite(proof.stats.argumentCost), '满足偏好的候选必须有真实论证费用');
  if (p.avoidRefutation) {
    assert.equal(proof.mode, 'direct', 'avoidRefutation=true with available direct candidates prefers direct');
  } else {
    assert(proof.mode === 'direct' || isRefutationProof(proof), 'avoidRefutation=false allows either clean direct or clean refutation');
  }
}
let r = check(refutation, { avoidRefutation: true, avoidCases: false, avoidAttention: false });
assert.equal(r.proof.mode, 'direct'); assert(Number.isFinite(r.proof.stats.argumentCost));
r = check(refutation, { avoidRefutation: false, avoidCases: false, avoidAttention: false });
assert.deepEqual(r.proof.selection.unmet, []);
assert(r.proof.mode === 'direct' || isRefutationProof(r.proof));
r = check(cases, { avoidRefutation: true, avoidCases: true, avoidAttention: false });
assert.equal(r.proof.mode, 'direct'); assert.deepEqual(r.proof.selection.unmet, ['avoidCases']);
r = check(cases, { avoidRefutation: true, avoidCases: false, avoidAttention: false });
assert.deepEqual(r.proof.selection.unmet, []); assert.equal(P.proofComplexity(r.proof).branches, 2);
console.log('PASS: 8 toggle combinations, independent refutation/case policies, transparent fallback, truthful alternatives');
for (const [name, input] of [['local', local], ['refutation', refutation], ['refutation-no-quad', noQuadRefutation]]) {
  const r = P.proveHint(structuredClone(input), { alternatives: true, preferences: {
    forceRefutation: true, avoidRefutation: true, avoidCases: true, avoidAttention: true,
  } });
  assert(r.ok, r.error); assert(P.verifyProof(r.proof).ok);
  assert(!r.proof.root.direct);
  if(r.proof.version===2){assert.equal(r.proof.mode,'refutation');assert.deepEqual(r.proof.root.assumptions,[{kind:'cell',cell:input.target.cell,val:1-input.target.value}]);}
  else assert.deepEqual(r.proof.root.assume, { cell: input.target.cell, val: 1 - input.target.value });
  assert.equal(r.proof.selection.preferences.forceRefutation, true);
  assert.equal(r.proof.selection.preferences.avoidRefutation, false);
  const entries = assertCandidates(input, r, 'forceRef ' + name);
  assert(entries.every(entry => !entry.proof.root.direct && isRefutationProof(entry.proof)),
    'forceRef ' + name + ': every offered proof must be a checked refutation');
  const texts = entries.map(entry => P.renderProofText(structuredClone(entry.proof), structuredClone(input)));
  const htmls = entries.map(entry => P.renderProofHtml(structuredClone(entry.proof), structuredClone(input)));
  assert(texts.every(text => text.length > 0 && !/undefined|NaN/.test(text)),
    'forceRef ' + name + ': every selected/alternative text renders');
  assert(htmls.every(html => html.length > 0 && html.includes('phtml')),
    'forceRef ' + name + ': every selected/alternative HTML renders');
  if (name === 'local') {
    assert.deepEqual(r.proof.selection.unmet, [],
      'forceRef local: cleaner v1 refutation must win over worse-unmet v2 cases candidate');
    assert(r.alternatives.some(a => a.proof.selection.unmet.length > 0),
      'forceRef local: regression witness keeps the worse-unmet offered cases candidate as an alternative');
    const classified = r.alternatives.find(a => a.method === '分类讨论');
    assert(classified, 'forceRef local: classification alternative remains available');
    const classifiedHtml = P.renderProofHtml(structuredClone(classified.proof), structuredClone(input));
    const classifiedTitles = titlesOfHtml(classifiedHtml);
    assert(classifiedTitles.some(title => title.startsWith('假设 ') && /(有雷|为空|颗雷)/.test(title)),
      'generic tree assumption title states the concrete assumption with assumption label');
    assert(classifiedTitles.some(title => title.startsWith('分支 ') && /(为空|有雷)/.test(title)),
      'generic tree cases entry title states the concrete pending condition, not the method');
    assert(classifiedTitles.some(title => title.includes('所有分支假设均不成立')),
      'generic tree cases-refuted terminal title states the checked fact');
    for (const title of classifiedTitles) {
      assert(!['分支假设', '分类反驳', '分类讨论', '所有情况均被反驳', '合并分类'].includes(title.replace(/^\S+\s+\d+：/, '')),
        'generic tree title must not be a bare method/placeholder: ' + title);
    }
    for (const title of classifiedTitles.filter(title => title.startsWith('矛盾 '))) {
      assert(/(线索|下界|上界|颗雷|读数)/.test(title),
        'generic tree conflict title states checked clue/count facts, not just 矛盾: ' + title);
    }
  } else {
    assert.equal(r.proof.version, 2, 'forceRef ' + name + ': v2 unique-intersection refutation');
    assert.equal(r.proof.mode, 'refutation', 'forceRef ' + name + ': true refutation mode');
    assert.equal(r.proof.root.steps[0].op, 'bool.unique-intersection',
      'forceRef ' + name + ': unique-intersection step uses tree-card path');
    assert(texts[0].includes('反设不成立'), 'forceRef ' + name + ': refutation conclusion rendered');
    assert(/假设/.test(texts[0]) && /矛盾/.test(texts[0]),
      'forceRef ' + name + ': tree cards show assumption and conflict');
    const titles = titlesOfHtml(htmls[0]);
    assert(titles.length >= 3, 'forceRef ' + name + ': three generic tree cards');
    assert(titles[0].startsWith('假设 ') && !titles[0].includes('结论') && /(有雷|为空|颗雷)/.test(titles[0]),
      'forceRef ' + name + ': assumption card uses concrete assumption label, not 结论');
    assert(titles.some(title => title.startsWith('矛盾 ') && /(线索|下界|上界|颗雷|读数)/.test(title) &&
      !/^矛盾 \d+：矛盾$/.test(title)),
      'forceRef ' + name + ': conflict card title contains checked conflict facts');
    assert(htmls[0].includes('punified-card') && !htmls[0].includes('px-unique-intersection'),
      'forceRef ' + name + ': refutation uses generic tree cards, not direct-chain specialized card');
    if (name === 'refutation-no-quad') {
      assert.equal(r.proof.quad, false, 'forceRef no-quad: certificate does not enable [Q]');
      assert.deepEqual(r.proof.clues.map(c => ({ cell: c.cell, value: c.value })),
        noQuadRefutation.evidence.map(c => ({ cell: c.cell, value: c.value })),
        'forceRef no-quad: proof clues match the four-clue input exactly');
      assert(!JSON.stringify(r.proof.root).includes('"kind":"quad"'),
        'forceRef no-quad: proof steps do not reference quad evidence');
      const noQuadAudit = Audit.auditProof(structuredClone(input), { ok: true, proof: structuredClone(r.proof) });
      assert(noQuadAudit.flags.includes('evidence-boundary-verified'),
        'forceRef no-quad: audit verifies evidence boundary');
    }
  }
}
// Strict direct-chain validation is preserved, while the refutation
// certificate above is rejected by validateChain and rendered by tree cards.
{
  const directInput = {
    N: 5, rows: ['.....', '.F4?1', '?F?22', '?22FF', 'F11?2'],
    evidence: [
      { kind: 'clue', cell: 7, value: 4 },
      { kind: 'clue', cell: 9, value: 1 },
      { kind: 'total', value: 10 },
    ],
    target: { cell: 0, value: 1 },
  };
  const direct = P.proveHint(structuredClone(directInput));
  assert.equal(direct.ok, true, 'direct unique-intersection entry');
  assert.equal(direct.proof.mode, 'direct');
  assert.equal(direct.proof.root.steps[0].op, 'bool.unique-intersection');
  const checked = P.verifyProof(structuredClone(direct.proof));
  assert.equal(checked.ok, true);
  assert.doesNotThrow(() => UniqueChainView.validateChain(
    structuredClone(direct.proof), structuredClone(checked.trace), { input: structuredClone(directInput) }),
    'direct-chain validateChain stays strict and accepting');
  assert.doesNotThrow(() => UniqueChainView.validateClaimsContainers(
    structuredClone(direct.proof), { directChain: true }),
    'direct-chain claims containment accepts the checked direct certificate');
  const directText = P.renderProofText(structuredClone(direct.proof), structuredClone(directInput));
  const directHtml = P.renderProofHtml(structuredClone(direct.proof), structuredClone(directInput));
  assert(directText.length > 0 && directHtml.includes('phtml') &&
    directHtml.includes('px-unique-intersection') &&
    directHtml.includes('proof-wiki.html#unique-intersection'),
    'direct unique-intersection keeps specialized chain rendering and wiki link');
  const badClaims = structuredClone(direct.proof);
  badClaims.stats = { claims: [] };
  assert.throws(() => UniqueChainView.validateClaimsContainers(badClaims, { directChain: true }),
    /未授权 claims 容器/, 'direct-chain claims containment rejects unauthorized claims container');
  assert.throws(() => UniqueChainView.validateChain(
    structuredClone(badClaims), structuredClone(checked.trace), { input: structuredClone(directInput) }),
    /未授权 claims 容器/, 'validateChain rejects unauthorized claims container');
  const ref = P.proveHint(structuredClone(refutation), { alternatives: true, preferences: {
    forceRefutation: true, avoidRefutation: true, avoidCases: true, avoidAttention: true,
  } });
  const refChecked = P.verifyProof(structuredClone(ref.proof));
  assert.throws(() => UniqueChainView.validateChain(
    structuredClone(ref.proof), structuredClone(refChecked.trace), { input: structuredClone(refutation) }),
    /只接受闭合|direct/,
    'validateChain remains strict and rejects refutation certificates');
}

// C 15-gate input: the production-selected proof and every offered
// alternative are publicly replayed; the layout cases entry must state the
// actual checked cell mine/empty branches, not fall back to the group's
// generic mine count.
{
  const cPath = '/home/cgf/文档/GitHub/14msv-proof-scan-data/dsh-basic-release-public/C.input.json';
  const raw = fs.readFileSync(cPath);
  assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),
    '5b37fe31db48c52fbc9e2d05d7ed2ffb2a143a6b28abb5a1bf69c6193af90eda',
    'frozen C input hash unchanged');
  const cInput = JSON.parse(raw.toString('utf8'));
  const cResult = P.proveHint(structuredClone(cInput), { alternatives: true });
  assert.equal(cResult.ok, true, cResult.error);
  const cEntries = [{ method: cResult.method, proof: cResult.proof, traits: cResult.traits }, ...cResult.alternatives];
  for (const entry of cEntries) {
    const replay = P.verifyProof(structuredClone(entry.proof));
    assert.equal(replay.ok, true, 'C candidate public replay: ' + entry.method);
  }
  const layout = cEntries.find(entry => entry.method === '局部雷位枚举');
  assert(layout, 'C production offers layout cases alternative');
  const layoutChecked = P.verifyProof(structuredClone(layout.proof));
  const layoutAudit = Audit.auditProof(structuredClone(cInput), { ok: true, proof: structuredClone(layout.proof) });
  assert.equal(layoutAudit.verified, true, 'C layout candidate audit replay');
  assert(!layoutAudit.flags.includes('selection-unmet-mismatch'), 'C layout candidate audit match');
  const layoutHtml = P.renderProofHtml(structuredClone(layout.proof), structuredClone(cInput));
  const layoutText = P.renderProofText(structuredClone(layout.proof), structuredClone(cInput));
  const layoutTitles = titlesOfHtml(layoutHtml);
  assert.equal(layoutTitles[0], '结论 1：蓝区恰有 1 颗雷');
  assert.equal(layoutTitles[1], '分支 2：蓝区恰有 1 颗雷：B有雷或C有雷',
    'layout cases entry states concrete checked cell branches, not 雷数 fallback');
  assert.equal(layoutTitles[2], '假设 3：情况 1 · B有雷；C为空');
  assert.equal(layoutTitles[4], '假设 5：情况 2 · B为空；C有雷');
  assert.equal(layoutTitles[6], '结论 7：绿框 A有雷');
  assert(layoutTitles.every(title => !/雷数$/.test(title) && !['分支假设', '分类反驳', '分类讨论'].includes(title.replace(/^\S+\s+\d+：/, ''))),
    'C layout titles contain no generic mine-count fallback or bare method names');
  assert(layoutText.includes('分支 2：蓝区恰有 1 颗雷：B有雷或C有雷'));
  const layoutStep = layoutChecked.trace.steps.find(step => step.step?.rule?.type === 'cases');
  assert(layoutStep, 'C layout trace has verified cases step');
  assert.equal(layoutStep.step.rule.split.type, 'layout');
  assert.deepEqual(layoutStep.children.map(child => child.trace.assumptions), [
    [{ kind: 'cell', cell: 1, val: 1 }, { kind: 'cell', cell: 4, val: 0 }],
    [{ kind: 'cell', cell: 1, val: 0 }, { kind: 'cell', cell: 4, val: 1 }],
 ]);
  assert.deepEqual([...layoutHtml.matchAll(/data-proof-number="(\d+)"/g)].map(m => m[1]),
    ['1', '2', '3', '4', '5', '6', '7'], 'C layout card numbering preserved');
  assert.equal(layoutHtml.includes('data-proof-ref='), false, 'C layout has no refs expected');
}

console.log('PASS: force refutation is mandatory, overrides avoidance, all offered proofs are checked refutations');
