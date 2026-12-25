'use strict';

const assert = require('node:assert/strict');
const Prover = require('./prover');
const Audit = require('./scan_proof_audit');
const Worker = require('./scan_worker');
const Scan = require('./scan_simple_direct');

// Exact certificate and original minimal evidence saved by the fixed scan at
// normal:W:8x8/[W]8x8-26-9097@r49.  One atomic wall-unit step renders eleven
// real cards, so this is a saved long certificate rather than a constructed
// proof.  The value is copied unchanged from baseline-6e07c60/W-8/hints.jsonl.
const SAVED_LONG_INPUT = {
  N: 8,
  rows: [
    'FF1?....',
    'bba?..1.',
    'F21FF.2.',
    'FbjcFg..',
    'aF?FkFF.',
    'abmFb?F.',
    'aFFca2FF',
    'FcFF?13F',
  ],
  target: { cell: 13, value: 0 },
  evidence: [
    { kind: 'clue', cell: 14, value: 1 },
    { kind: 'clue', cell: 22, value: 2 },
  ],
  wall: true,
};

const SAVED_LONG_PROOF = {
  version: 1,
  mode: 'direct',
  N: 8,
  rows: [
    'FF1?....',
    'bba?..1.',
    'F21FF.2.',
    'FbjcFg..',
    'aF?FkFF.',
    'abmFb?F.',
    'aFFca2FF',
    'FcFF?13F',
  ],
  facts: [
    1, 1, 0, 0, -1, -1, -1, -1,
    0, 0, 0, 0, -1, -1, 0, -1,
    1, 0, 0, 1, 1, -1, 0, -1,
    1, 0, 0, 0, 1, 0, -1, -1,
    0, 1, 0, 1, 0, 1, 1, -1,
    0, 0, 0, 1, 0, 0, 1, -1,
    0, 1, 1, 0, 0, 0, 1, 1,
    1, 0, 1, 1, 0, 0, 0, 1,
  ],
  clues: [
    { cell: 14, value: 1 },
    { cell: 22, value: 2 },
  ],
  wall: true,
  target: { cell: 13, value: 0 },
  root: {
    assume: null,
    direct: true,
    steps: [
      {
        kind: 'derive',
        rule: { type: 'wall-unit', cells: [14, 22] },
        conclusions: [
          { cell: 13, val: 0 },
          { cell: 15, val: 0 },
          { cell: 21, val: 0 },
          { cell: 31, val: 1 },
        ],
      },
    ],
  },
};

// Core certificate produced by the default search for
// l-group-parity-original; non-certificate search statistics are omitted.
// Its 15 atomic steps are rendered by the current public writer as four cards.
const SAVED_L_DEFAULT_INPUT = {
  N: 6,
  rows: ['1.21..', '...4.0', '......', '...44.', '......', '?4..31'],
  liar: true,
  evidence: [
    { kind: 'clue', cell: 3, value: 1 },
    { kind: 'clue', cell: 9, value: 4 },
    { kind: 'clue', cell: 11, value: 0 },
  ],
  target: { cell: 5, value: 0 },
};

const SAVED_L_DEFAULT_PROOF = JSON.parse(String.raw`{"version":2,"mode":"direct","N":6,"rows":["1.21..","...4.0","......","...44.","......","?4..31"],"facts":[0,-1,0,0,-1,-1,-1,-1,-1,0,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,0,-1,-1,-1,-1,-1,-1,-1,0,0,-1,-1,0,0],"clues":[{"cell":3,"value":1},{"cell":9,"value":4},{"cell":11,"value":0}],"conn":false,"outside":false,"quad":false,"triple":false,"multi":false,"domino":false,"liar":true,"total":null,"target":{"cell":5,"value":0},"root":{"scope":"root","imports":[],"assumptions":[],"steps":[{"kind":"operator","op":"l.count-source","args":{"clue":{"cell":9,"value":4}},"premises":[],"claims":[{"id":1,"prop":{"theory":"count","body":{"cells":[4,8,10,14,15,16],"side":"min","value":3}}},{"id":2,"prop":{"theory":"count","body":{"cells":[4,8,10,14,15,16],"side":"max","value":5}}}],"children":[]},{"kind":"operator","op":"l.count-source","args":{"clue":{"cell":11,"value":0}},"premises":[],"claims":[{"id":3,"prop":{"theory":"count","body":{"cells":[4,5,10,16,17],"side":"min","value":1}}},{"id":4,"prop":{"theory":"count","body":{"cells":[4,5,10,16,17],"side":"max","value":1}}},{"id":5,"prop":{"theory":"count","body":{"cells":[4,5,10,16,17],"side":"exact","value":1}}}],"children":[]},{"kind":"operator","op":"group-parity.combine","args":{"clues":[{"cell":3,"value":1}]},"premises":[{"kind":"prop","scope":"root","id":5}],"claims":[{"id":6,"prop":{"theory":"group-parity","body":{"cells":[5,8,16,17],"value":1}}}],"children":[]},{"kind":"operator","op":"count.project","args":{},"premises":[{"kind":"prop","scope":"root","id":4}],"claims":[{"id":7,"prop":{"theory":"count","body":{"cells":[5,16,17],"side":"max","value":1}}}],"children":[]},{"kind":"operator","op":"count.source","args":{},"premises":[{"kind":"capacity","cells":[8]}],"claims":[{"id":8,"prop":{"theory":"count","body":{"cells":[8],"side":"max","value":1}}}],"children":[]},{"kind":"operator","op":"count.sum","args":{},"premises":[{"kind":"prop","scope":"root","id":7},{"kind":"prop","scope":"root","id":8}],"claims":[{"id":9,"prop":{"theory":"count","body":{"cells":[5,8,16,17],"side":"max","value":2}}}],"children":[]},{"kind":"operator","op":"group-parity.tight","args":{},"premises":[{"kind":"prop","scope":"root","id":6},{"kind":"prop","scope":"root","id":9}],"claims":[{"id":10,"prop":{"theory":"count","body":{"cells":[5,8,16,17],"side":"exact","value":1}}}],"children":[]},{"kind":"operator","op":"count.compare","args":{"signs":[1,-1]},"premises":[{"kind":"prop","scope":"root","id":5},{"kind":"prop","scope":"root","id":10}],"claims":[{"id":11,"prop":{"theory":"color-difference","body":{"positive":[4,10],"negative":[8],"side":"exact","value":0}}}],"children":[]},{"kind":"operator","op":"bool.difference-implication","args":{},"premises":[{"kind":"prop","scope":"root","id":11}],"claims":[{"id":12,"prop":{"theory":"implication","body":{"when":{"cell":4,"val":1},"then":{"cell":8,"val":1}}}},{"id":13,"prop":{"theory":"implication","body":{"when":{"cell":10,"val":1},"then":{"cell":8,"val":1}}}}],"children":[]},{"kind":"operator","op":"count.source","args":{},"premises":[{"kind":"capacity","cells":[14,15]}],"claims":[{"id":14,"prop":{"theory":"count","body":{"cells":[14,15],"side":"max","value":2}}}],"children":[]},{"kind":"operator","op":"bool.count-implication","args":{},"premises":[{"kind":"prop","scope":"root","id":10}],"claims":[{"id":15,"prop":{"theory":"implication","body":{"when":{"cell":8,"val":1},"then":{"cell":5,"val":0}}}},{"id":16,"prop":{"theory":"implication","body":{"when":{"cell":16,"val":1},"then":{"cell":5,"val":0}}}},{"id":17,"prop":{"theory":"implication","body":{"when":{"cell":17,"val":1},"then":{"cell":5,"val":0}}}}],"children":[]},{"kind":"operator","op":"bool.transitive","args":{},"premises":[{"kind":"prop","scope":"root","id":12},{"kind":"prop","scope":"root","id":15}],"claims":[{"id":18,"prop":{"theory":"implication","body":{"when":{"cell":4,"val":1},"then":{"cell":5,"val":0}}}}],"children":[]},{"kind":"operator","op":"bool.transitive","args":{},"premises":[{"kind":"prop","scope":"root","id":13},{"kind":"prop","scope":"root","id":15}],"claims":[{"id":19,"prop":{"theory":"implication","body":{"when":{"cell":10,"val":1},"then":{"cell":5,"val":0}}}}],"children":[]},{"kind":"operator","op":"count.remainder","args":{},"premises":[{"kind":"prop","scope":"root","id":1},{"kind":"prop","scope":"root","id":14}],"claims":[{"id":20,"prop":{"theory":"count","body":{"cells":[4,8,10,16],"side":"min","value":1}}}],"children":[]},{"kind":"operator","op":"bool.cover","args":{},"premises":[{"kind":"prop","scope":"root","id":20},{"kind":"prop","scope":"root","id":18},{"kind":"prop","scope":"root","id":15},{"kind":"prop","scope":"root","id":19},{"kind":"prop","scope":"root","id":16}],"claims":[{"id":21,"prop":{"theory":"bool","body":{"cell":5,"val":0}}}],"children":[]}],"finish":{"type":"goal"},"direct":true}}`);

function normalized(audit) {
  return Scan.normalizeAuditOutcome(audit, { fn: () => {} }, null);
}

function classTokenCount(html, name) {
  return [...String(html || '').matchAll(/class="([^"]*)"/g)]
    .filter(match => match[1].split(/\s+/).includes(name)).length;
}

function testThresholdAndRecording() {
  const build = (count, body = '雷') => Array.from({ length: count }, (_, index) => ({
    number: index + 1,
    title: `结论 ${index + 1}`,
    body,
  }));
  const ten = Audit.evaluateRenderedCards(build(10));
  const eleven = Audit.evaluateRenderedCards(build(11));
  assert.equal(ten.renderedCardCount, 10);
  assert.equal(ten.longProof, false);
  assert.equal(ten.longProofReviewRequired, false);
  assert.equal(eleven.renderedCardCount, 11);
  assert.equal(eleven.longProof, true);
  assert.equal(eleven.longProofReviewRequired, true);

  // Text volume is observational only.  A very long ten-card proof remains
  // short by card count, while an eleven-card proof of one-character prose
  // crosses the card-count boundary.
  const longWords = Audit.evaluateRenderedCards(build(10, '很长的说明'.repeat(200)));
  const tinyWords = Audit.evaluateRenderedCards(build(11, '雷'));
  assert.equal(longWords.longProof, false);
  assert.equal(tinyWords.longProof, true);
  assert.equal(longWords.cards[0].textLength, 3 + 5 * 200);
  assert.equal(tinyWords.cards[0].textLength, 4);
  assert.equal(longWords.cardTextLengths.length, 10);

  const repeated = Audit.evaluateRenderedCards([
    { number: 1, title: 'A 必为空', body: '第一条原因。' },
    { number: 2, title: 'A 必为空', body: '第二条原因。' },
    { number: 3, title: 'B 必为雷', body: '另一条结论。' },
  ]);
  assert.equal(repeated.repeatedConclusionCandidates.length, 1);
  assert.equal(repeated.repeatedConclusionCandidates[0].conclusion, 'A 必为空');
  assert.equal(repeated.repeatedConclusionCandidates[0].occurrences, 2);
  assert.deepEqual(
    repeated.repeatedConclusionCandidates[0].cards.map(card => card.number),
    [1, 2],
  );
  assert.deepEqual(
    repeated.cardTextLengths,
    repeated.cards.map(card => card.textLength),
  );
}

function testSavedLongCertificate() {
  const checked = Prover.verifyProof(SAVED_LONG_PROOF);
  assert.equal(checked.ok, true, checked.errors.join('；'));
  assert.equal(SAVED_LONG_PROOF.root.steps.length, 1, 'fixture 必须保持原始单原子步骤');

  const audit = Audit.auditProof(SAVED_LONG_INPUT, {
    ok: true,
    proof: SAVED_LONG_PROOF,
  });
  assert.equal(audit.renderedCardCount, 11, '实际渲染卡数不能取自原子步骤数');
  assert.equal(audit.cardMetric.available, true);
  assert.equal(audit.cardMetric.source, 'html', '旧版文本不能可靠表示实际渲染页数时必须使用一次 HTML');
  assert.equal(audit.longProof, true);
  assert.equal(audit.longProofReviewRequired, true);
  assert.equal(audit.longProofCardThreshold, 10);
  assert.equal(audit.classification, 'unreviewed',
    'unsupported wall-unit without a complete WallEnumeration View is not simple-candidate');
  assert.equal(audit.verified, true, '实际卡数过长不能把数学有效的证明改判 invalid');
  assert.equal(audit.needsHumanReview, true);
  assert(audit.flags.includes('long-proof-human-review-required'));
  assert(!audit.flags.includes('definite-reject'));
  assert.equal(audit.cardTextLengths.length, 11);
  assert(audit.cardTextLengths.every(length => Number.isInteger(length) && length > 0));
  assert.equal(audit.cardMetric.totalTextLength,
    audit.cardTextLengths.reduce((sum, length) => sum + length, 0));
  assert(Array.isArray(audit.repeatedConclusionCandidates));
  for (const candidate of audit.repeatedConclusionCandidates) {
    assert(candidate.occurrences > 1);
    assert.equal(candidate.cards.length, candidate.occurrences);
    assert(candidate.cards.every(card => typeof card.conclusion === 'string' || card.title !== undefined));
  }

  const outcome = normalized(audit);
  assert.equal(outcome.status, 'pending');
  assert.equal(outcome.ok, null);
  assert.equal(outcome.accepted, false);
  assert.equal(outcome.pending, true);
  assert.equal(outcome.needsHumanReview, true);

  const offline = Audit.auditSavedRecord({
    id: 'normal:W:8x8/[W]8x8-26-9097@r49',
    proverInput: SAVED_LONG_INPUT,
    proof: { ...SAVED_LONG_PROOF, ok: true, verified: true },
    check: null,
  });
  assert.equal(offline.renderedCardCount, 11);
  assert.equal(offline.longProof, true);
  assert.equal(offline.classification, audit.classification);
}

function testDefaultLFourCards() {
  const result = {
    ok: true,
    proof: structuredClone(SAVED_L_DEFAULT_PROOF),
  };
  assert.equal(result.proof.version, 2);
  assert.equal(result.proof.root.steps.length, 15, '保存的默认 L 原例证书必须保持 15 个原子步骤');

  const proofText = Prover.renderProofText(result.proof);
  const html = Prover.renderProofHtml(result.proof);
  assert.equal((proofText.match(/^第 \d+ 步：/gm) || []).length, 4);
  assert.equal(classTokenCount(html, 'pstep'), 4, '公共 HTML 实际只有四张证明卡');

  const audit = Audit.auditProof(SAVED_L_DEFAULT_INPUT, result);
  assert.equal(audit.renderedCardCount, 4, '15 个原子步骤必须计为 4 张卡');
  assert.equal(audit.cardMetric.source, 'proof-text');
  assert.equal(audit.cardMetric.rendererVersion, Audit.CARD_METRIC_RENDERER_VERSION);
  assert.equal(audit.longProof, false);
  assert.equal(audit.cardTextLengths.length, 4);
  assert.equal(audit.verified, true);
  assert.notEqual(audit.classification, 'invalid-proof');
}

function testStaleSavedCardMetric() {
  const savedProof = {
    ...structuredClone(SAVED_L_DEFAULT_PROOF),
    ok: true,
    verified: true,
  };
  const currentDigest = Audit.certificateDigest(savedProof);
  const staleCards = Array.from({ length: 15 }, (_, index) => ({
    index: index + 1,
    number: index + 1,
    title: `旧卡 ${index + 1}`,
    conclusion: `旧卡 ${index + 1}`,
    titleLength: 4,
    bodyLength: 2,
    textLength: 6,
  }));
  const staleCheck = {
    ok: true,
    errors: [],
    cardMetric: {
      available: true,
      source: 'html',
      rendererVersion: Audit.CARD_METRIC_RENDERER_VERSION,
      threshold: 10,
      renderedCardCount: 15,
      longProof: true,
      longProofReviewRequired: true,
      repeatedConclusionCandidates: [],
      cards: staleCards,
      cardTextLengths: staleCards.map(card => card.textLength),
      totalTextLength: 90,
      reason: '旧写出器记录的 15 张卡',
      renderError: null,
    },
    cardMetricProofDigest: currentDigest,
  };
  assert.equal(staleCheck.cardMetricProofDigest, Audit.certificateDigest(savedProof),
    '旧缓存必须确实能通过仅绑定证书的摘要核对');

  const savedRecord = {
    id: 'saved-L-15-steps-stale-15-card-cache',
    proverInput: structuredClone(SAVED_L_DEFAULT_INPUT),
    proof: savedProof,
    check: staleCheck,
  };
  const originalProveHint = Prover.proveHint;
  Prover.proveHint = function forbiddenSearch() {
    throw new Error('离线卡片审核不得重新运行证明搜索');
  };
  let audit;
  try {
    audit = Audit.auditSavedRecord(savedRecord);
  } finally {
    Prover.proveHint = originalProveHint;
  }

  assert.equal(savedRecord.check.cardMetric.renderedCardCount, 15);
  assert.equal(audit.renderedCardCount, 4, '同证书必须按当前 writer 重测为 4，不能沿用旧 15 卡缓存');
  assert.equal(audit.cardMetric.source, 'proof-text');
  assert.equal(audit.cardMetric.rendererVersion, Audit.CARD_METRIC_RENDERER_VERSION);
  assert.equal(audit.longProof, false);
  assert(!audit.flags.includes('long-proof-human-review-required'));
}

function testWallThreeCardsAndStale35Cache() {
  assert.equal(Audit.CARD_METRIC_RENDERER_VERSION, 36);
  const input = {
    N: 5,
    rows: ['....?', '....a', '.....', '.c...', '.2...'],
    target: { cell: 10, value: 1 },
    evidence: [
      { kind: 'clue', cell: 16, value: 13 },
      { kind: 'clue', cell: 21, value: 2 },
    ],
    wall: true,
  };
  const result = Prover.proveHint(structuredClone(input));
  assert.equal(result.ok, true, result.error);
  const audit = Audit.auditProof(input, result);
  assert.equal(audit.renderedCardCount, 3, 'W compact proof实际渲染3张卡');
  assert.equal(audit.classification, 'small-enumeration-candidate');
  assert.deepEqual(audit.unmet, []);
  assert.equal(audit.cardMetric.rendererVersion, 36);
  assert.equal(audit.cardMetric.source, 'proof-text');
  assert.equal(audit.longProof, false);

  const staleCards = [1, 2].map(index => ({
    index, number: index, title: `旧卡 ${index}`, conclusion: `旧卡 ${index}`,
    titleLength: 4, bodyLength: 2, textLength: 6,
  }));
  const staleCheck = {
    ok: true,
    errors: [],
    cardMetric: {
      available: true,
      source: 'html',
      rendererVersion: 35,
      threshold: 10,
      renderedCardCount: 2,
      longProof: true,
      longProofReviewRequired: true,
      repeatedConclusionCandidates: [],
      cards: staleCards,
      cardTextLengths: staleCards.map(card => card.textLength),
      totalTextLength: 12,
      reason: '旧 35 版缓存记录为 2 张卡',
      renderError: null,
    },
    cardMetricProofDigest: Audit.certificateDigest(result.proof),
  };
  const saved = Audit.auditProof(input, {
    ok: true,
    proof: structuredClone(result.proof),
    check: staleCheck,
  });
  assert.equal(saved.renderedCardCount, 3, '旧 35 版 2 卡缓存必须被当前 writer 重测为 3 张卡');
  assert.equal(saved.cardMetric.rendererVersion, 36);
  assert.equal(saved.cardMetric.source, 'proof-text');
  assert.equal(saved.longProof, false);
  assert.equal(saved.classification, 'small-enumeration-candidate');
}

function testRendererPaths() {
  // v2 unified text already contains one writer line per card, so the metric
  // reuses it and does not render HTML a second time.
  const simple = require('./pattern_cases/p-simple-zero-original').board;
  const simpleInput = {
    N: simple.rows.length,
    rows: simple.rows.slice(),
    evidence: [
      ...simple.clues.map(clue => ({ kind: 'clue', cell: clue.cell, value: clue.value })),
      { kind: 'p' },
    ],
    target: { ...simple.target },
    p: true,
  };
  const simpleResult = Prover.proveHint(simpleInput);
  assert.equal(simpleResult.ok, true, simpleResult.error);
  assert.equal(simpleResult.proof.version, 2);
  const originalRenderHtml = Prover.renderProofHtml;
  let htmlRenders = 0;
  Prover.renderProofHtml = function countedRenderHtml(...args) {
    htmlRenders++;
    return originalRenderHtml.apply(this, args);
  };
  try {
    const v2Metric = Audit.measureRenderedCards(simpleResult.proof, {
      proofText: Prover.renderProofText(simpleResult.proof),
    });
    assert.equal(v2Metric.source, 'proof-text');
    assert.equal(v2Metric.renderedCardCount, 1);
    assert.equal(htmlRenders, 0);

    const v2Audit = Audit.auditProof(simpleInput, simpleResult);
    assert.equal(v2Audit.renderedCardCount, 1);
    assert.equal(htmlRenders, 0, 'v2 已由 proofText 给出卡数时不得额外渲染 HTML');
  } finally {
    Prover.renderProofHtml = originalRenderHtml;
  }

  const v2Html = Prover.renderProofHtml(simpleResult.proof);
  assert.match(v2Html, /data-proof-number="1"/);
  const v2HtmlMetric = Audit.measureRenderedCards(simpleResult.proof);
  assert.equal(v2HtmlMetric.source, 'html');
  assert.equal(v2HtmlMetric.renderedCardCount, 1);

  // v1 legacy case cards have pcase nodes without data-proof-number.  Count
  // every actual pstep node, not just one marker name.
  const clue = (cell, value) => ({ kind: 'clue', cell, value });
  const caseInput = {
    N: 8,
    rows: [
      '........',
      '3...3.FF',
      '....3.42',
      '....3.?0',
      '......?1',
      '......F2',
      '.....4F?',
      '........',
    ],
    evidence: [clue(12, 3), clue(28, 3), { kind: 'conn' }],
    target: { cell: 19, value: 0 },
  };
  const caseResult = Prover.proveHint(caseInput);
  assert.equal(caseResult.ok, true, caseResult.error);
  const caseHtml = Prover.renderProofHtml(caseResult.proof);
  assert.equal(classTokenCount(caseHtml, 'pstep'), 5, '旧版 HTML 含 1 张开局局面卡和 4 张证明卡');
  assert.equal(classTokenCount(caseHtml, 'poverview'), 1);
  assert.equal(classTokenCount(caseHtml, 'pcase'), 2);
  const caseAudit = Audit.auditProof(caseInput, caseResult);
  assert.equal(caseAudit.cardMetric.source, 'html');
  assert.equal(caseAudit.renderedCardCount, 4);
  assert.equal(caseAudit.longProof, false);
  assert.equal(caseAudit.classification, 'structural-refutation/cases');
  assert(caseAudit.flags.includes('definite-reject'));
  const caseOutcome = normalized(caseAudit);
  assert.equal(caseOutcome.status, 'failed');
  assert.equal(caseOutcome.accepted, false);
  assert.equal(caseOutcome.pending, false);

  // W small enumeration renders two numbered conclusion cards plus the
  // excluded overview card.  Its existing pending classification is intact.
  const wallInput = {
    N: 6,
    rows: ['......', '......', '..j...', '.2a...', '..a...', '......'],
    wall: true,
    evidence: [
      { kind: 'clue', cell: 14, value: 111 },
      { kind: 'clue', cell: 20, value: 11 },
    ],
    target: { cell: 27, value: 0 },
  };
  const wallResult = Prover.proveHint(wallInput);
  assert.equal(wallResult.ok, true, wallResult.error);
  const wallHtml = Prover.renderProofHtml(wallResult.proof);
  assert.equal(classTokenCount(wallHtml, 'pstep'), 3, 'W HTML 含 1 张开局局面卡和 2 张证明卡');
  assert.equal(classTokenCount(wallHtml, 'poverview'), 1);
  assert.equal((wallHtml.match(/data-proof-number="/g) || []).length, 2);
  const wallAudit = Audit.auditProof(wallInput, wallResult);
  assert.equal(wallAudit.renderedCardCount, 2);
  assert.equal(wallAudit.cardMetric.source, 'html');
  assert.equal(wallAudit.longProof, false);
  assert.equal(wallAudit.classification, 'small-enumeration-candidate');
  assert(wallAudit.flags.includes('explicit-small-enumeration'));
  assert(!wallAudit.flags.includes('long-proof-human-review-required'));
  const wallOutcome = normalized(wallAudit);
  assert.equal(wallOutcome.status, 'pending');
  assert.equal(wallOutcome.pending, true);
  assert.equal(wallOutcome.accepted, false);
}

function testWorkerCacheAndEvidenceBoundary() {
  const originalRenderHtml = Prover.renderProofHtml;
  let htmlRenders = 0;
  Prover.renderProofHtml = function countedRenderHtml(...args) {
    htmlRenders++;
    return originalRenderHtml.apply(this, args);
  };
  try {
    const candidate = Worker.inspectCandidate(
      structuredClone(SAVED_LONG_PROOF),
      'saved-long-fixture',
      0,
      true,
      null,
    );
    assert.equal(candidate.verified, true);
    assert.equal(candidate.cardMetric.renderedCardCount, 11);
    assert.equal(candidate.cardMetric.longProof, true);
    assert.equal(candidate.cardMetric.rendererVersion, Audit.CARD_METRIC_RENDERER_VERSION);
    assert.equal(candidate.check.cardMetric.renderedCardCount, 11);
    assert.equal(htmlRenders, 1, 'worker 对旧版文本只补一次 HTML 渲染');

    const audit = Audit.auditProof(SAVED_LONG_INPUT, {
      ok: true,
      proof: structuredClone(SAVED_LONG_PROOF),
      check: candidate.check,
    });
    assert.equal(audit.renderedCardCount, 11);
    assert.equal(audit.longProof, true);
    assert.equal(audit.cardMetric.rendererVersion, Audit.CARD_METRIC_RENDERER_VERSION);
    assert.equal(htmlRenders, 1, '缓存摘要匹配时 audit 复用 worker 结果，不再渲染 HTML');
  } finally {
    Prover.renderProofHtml = originalRenderHtml;
  }

  const narrowed = {
    ...SAVED_LONG_INPUT,
    evidence: [SAVED_LONG_INPUT.evidence[0]],
  };
  const rejected = Audit.auditProof(narrowed, {
    ok: true,
    proof: structuredClone(SAVED_LONG_PROOF),
  });
  assert.equal(rejected.classification, 'invalid-proof');
  assert.equal(rejected.verified, false);
  assert.equal(rejected.renderedCardCount, null);
  assert(!rejected.flags.includes('long-proof-human-review-required'));
  const rejectedOutcome = normalized(rejected);
  assert.equal(rejectedOutcome.status, 'failed');
  assert.equal(rejectedOutcome.accepted, false);
  assert.equal(rejectedOutcome.pending, false);
}

testThresholdAndRecording();
testSavedLongCertificate();
testDefaultLFourCards();
testStaleSavedCardMetric();
testWallThreeCardsAndStale35Cache();
testRendererPaths();
testWorkerCacheAndEvidenceBoundary();
console.log('PASS scan card count: real 1-step/11-card saved proof, L 15-step/4-card proof, stale 15-card cache rejection without search, threshold 10/11, v1/v2/W renderer paths, duplicate and text-volume records, worker cache, rejection/pending/evidence semantics');
