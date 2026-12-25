'use strict';

const IHS = require('./ihs');
const Prover = require('./prover');
const {
  measureRenderedCards,
  unavailableCardMetric,
  certificateDigest,
} = require('./scan_proof_audit');

const PROOF_PREFERENCES = Object.freeze({
  avoidRefutation: true,
  avoidArithmetic: true,
  avoidCases: true,
  avoidImplications: true,
  avoidAttention: true,
});

function candidateToEvidence(candidate) {
  if (!candidate || typeof candidate !== 'object') throw new Error('无效的候选证据');
  if (candidate.kind === 'clue') {
    const evidence = { kind: 'clue', cell: candidate.cell, value: candidate.value };
    if (candidate.cancellation) {
      evidence.cancellation = true;
      evidence.coloring = candidate.coloring || 'checker';
    }
    if (candidate.cross) {
      evidence.cross = true;
      evidence.reach = Number.isInteger(candidate.reach) ? candidate.reach : 2;
    }
    if (candidate.p === true) evidence.p = true;
    if (candidate.e === true) evidence.e = true;
    return evidence;
  }
  if (candidate.kind === 'total') return { kind: 'total', value: candidate.value };
  if (['conn', 'outside', 'quad', 'triple', 'domino', 'snake', 'balance'].includes(candidate.kind)) return { kind: candidate.kind };
  const copy = { ...candidate };
  delete copy._ci;
  return copy;
}

function countUnknown(rows) {
  let count = 0;
  for (const row of rows) for (const ch of row) if (ch === '.') count++;
  return count;
}

function proveTarget({ N, rows, target, evidence, options }) {
  const kinds = new Set(evidence.map(e => e.kind));
  const input = {
    N,
    rows: rows.slice(),
    target: { cell: target.cell, value: target.value },
    evidence,
  };
  // These flags define how clue values are interpreted. The remaining
  // rules are supplied only when the selected evidence contains them.
  if (options.multi === true) input.multi = true;
  if (options.liar === true) input.liar = true;
  if (options.wall === true) input.wall = true;
  if (options.p === true) input.p = true;
  if (options.e === true) input.e = true;
  if (options.cancellation === true) {
    input.cancellation = true;
    input.coloring = options.coloring || 'checker';
  }
  if (options.cross === true) {
    input.cross = true;
    input.reach = Number.isInteger(options.reach) ? options.reach : 2;
  }
  if (kinds.has('conn')) input.conn = true;
  if (kinds.has('outside')) input.outside = true;
  if (kinds.has('quad')) input.quad = true;
  if (kinds.has('triple')) input.triple = true;
  if (kinds.has('domino')) input.domino = true;
  if (kinds.has('snake')) input.snake = true;
  if (kinds.has('balance')) input.balance = true;
  if (kinds.has('total')) {
    const totalEvidence = evidence.find(e => e.kind === 'total');
    if (totalEvidence) input.total = totalEvidence.value;
  }
  return input;
}

function inspectCandidate(proof, method, index, isDefault, proverError, input) {
  const certificate = proof || null;
  let check = null;
  let cardMetric = unavailableCardMetric('候选尚未通过公共证明回放');
  if (certificate) {
    try {
      const checked = Prover.verifyProof(certificate);
      check = {
        ok: checked.ok === true,
        errors: Array.isArray(checked.errors) ? checked.errors.slice() : [],
      };
      if (checked.ok && checked.trace) {
        check.traceSteps = Array.isArray(checked.trace.steps) ? checked.trace.steps.length : null;
      }
    } catch (error) {
      check = { ok: false, errors: ['verifyProof 异常：' + (error.message || String(error))] };
    }
  }
  let text = null;
  let renderError = null;
  if (certificate) {
    try {
      text = input === undefined
        ? Prover.renderProofText(certificate)
        : Prover.renderProofText(certificate, input);
    } catch (error) {
      renderError = 'renderProofText 异常：' + (error.message || String(error));
    }
  }
  if (certificate && check && check.ok === true) {
    cardMetric = measureRenderedCards(certificate, {
      proofText: renderError === null ? text : null,
      ...(input === undefined ? {} : { input }),
    });
    if (cardMetric.available) {
      const digest = certificateDigest(certificate);
      if (digest) {
        check.cardMetric = cardMetric;
        check.cardMetricProofDigest = digest;
      }
    }
  }
  const steps = certificate
    ? (certificate.root && certificate.root.steps || certificate.steps || [])
    : null;
  const error = proverError
    || (!certificate ? 'Prover 未返回证明对象' : null)
    || renderError
    || (check && !check.ok ? check.errors.join('；') : null);
  return {
    index,
    candidateIndex: index,
    isDefault: isDefault === true,
    method: method || null,
    proof: certificate,
    check,
    text,
    steps,
    renderError,
    error,
    verified: !!(check && check.ok),
    cardMetric,
    renderedCardCount: cardMetric.renderedCardCount,
    longProof: cardMetric.longProof,
    longProofReviewRequired: cardMetric.longProofReviewRequired,
    repeatedConclusionCandidates: cardMetric.repeatedConclusionCandidates,
    cardTextLengths: cardMetric.cardTextLengths,
  };
}

function runRound(request, onSelected = () => {}) {
  const startedAt = Date.now();
  const N = request.N;
  const rows = request.rows.slice();
  const options = { ...(request.options || {}) };
  if (Number.isInteger(request.total)) options.total = request.total;
  else delete options.total;
  options.propagator = true;

  const ihsStarted = Date.now();
  const ctx = IHS.buildCtx(N, rows, options);
  const computed = IHS.computeHintsJs(N, rows, options);
  const ihsMs = Date.now() - ihsStarted;

  if (!computed || computed.err) {
    return {
      kind: 'ihs_error',
      error: (computed && computed.err) || 'IHS 未返回结果',
      stats: computed && computed.stats ? computed.stats : null,
      timing: { ihsMs, totalMs: Date.now() - startedAt },
    };
  }

  const evidenceAt = index => {
    if (!Number.isInteger(index) || index < 0 || index >= ctx.cands.length) {
      throw new Error('IHS 返回了越界候选索引：' + index);
    }
    return candidateToEvidence(ctx.cands[index]);
  };

  const entries = [];
  for (const hint of computed.hints || []) {
    const indices = Array.isArray(hint.evidence) ? hint.evidence.slice() : [];
    const target = Array.isArray(hint.targets) && hint.targets.length
      ? { cell: hint.targets[0].cell, value: hint.targets[0].value }
      : { cell: hint.cell, value: hint.value };
    entries.push({
      target,
      cost: hint.cost,
      evidenceIndices: indices,
      evidence: indices.map(evidenceAt),
      fallback: false,
    });
  }

  // Same ordering and fallback construction as the page: keep found hints in
  // the IHS order, then append unfound backbone targets with the full original
  // candidate list. Do not resort here.
  if (Array.isArray(computed.unfound) && computed.unfound.length) {
    const allIndices = ctx.cands.map((_, index) => index);
    const fullEvidence = allIndices.map(evidenceAt);
    for (const unfound of computed.unfound) {
      const cell = unfound.cell;
      if (entries.some(entry => entry.target.cell === cell)) continue;
      entries.push({
        target: { cell, value: unfound.value },
        cost: fullEvidence.length,
        evidenceIndices: allIndices.slice(),
        evidence: fullEvidence.map(item => ({ ...item })),
        fallback: true,
      });
    }
  }

  const unknown = countUnknown(rows);
  if (!entries.length) {
    return {
      kind: 'no_hint',
      unknown,
      foundHintCount: (computed.hints || []).length,
      unfoundCount: (computed.unfound || []).length,
      backboneCount: (computed.backbone || []).length,
      stats: computed.stats || null,
      timing: { ihsMs, totalMs: Date.now() - startedAt },
    };
  }

  const selected = entries[0];
  const target = selected.target;
  const evidence = selected.evidence;
  const proofInput = proveTarget({ N, rows, target, evidence, options });
  onSelected({
    kind: 'hint', N, rows, options,
    total: Number.isInteger(request.total) ? request.total : null,
    unknown, target, cost: selected.cost, evidence,
    evidenceIndices: selected.evidenceIndices, fallback: selected.fallback === true,
    hintCount: entries.length, foundHintCount: (computed.hints || []).length,
    unfoundCount: (computed.unfound || []).length,
    backboneCount: (computed.backbone || []).length,
    proofInput, stats: computed.stats || null,
    timing: { ihsMs, ihs: computed.timing || null },
  });

  const proofStarted = Date.now();
  let proverResult = null;
  let thrown = null;
  try {
    proverResult = Prover.proveHint(proofInput, {
      alternatives: true,
      preferences: { ...PROOF_PREFERENCES },
    });
  } catch (error) {
    thrown = error && error.message ? error.message : String(error);
  }
  const proofMs = Date.now() - proofStarted;
  const proverOk = !!(proverResult && proverResult.ok);
  const candidates = [];
  const seenProofs = new Set();
  const addCandidate = (proof, method, isDefault, error) => {
    if (!proof) {
      if (isDefault && error) {
        candidates.push(inspectCandidate(null, method, candidates.length, true, error, proofInput));
      }
      return;
    }
    if (seenProofs.has(proof)) return;
    seenProofs.add(proof);
    candidates.push(inspectCandidate(proof, method, candidates.length, isDefault, error, proofInput));
  };
  addCandidate(
    proverResult && proverResult.proof,
    proverResult && proverResult.method,
    true,
    thrown || (proverResult && !proverResult.ok ? (proverResult.error || 'Prover 未找到证明') : null),
  );
  for (const alternative of Array.isArray(proverResult && proverResult.alternatives) ? proverResult.alternatives : []) {
    addCandidate(alternative && alternative.proof, alternative && alternative.method, false, alternative && alternative.error || null);
  }
  const verifiedCandidates = candidates.filter(candidate => candidate.verified);
  const defaultError = thrown
    || (proverResult && !proverResult.ok ? (proverResult.error || null) : null)
    || (candidates.length ? candidates[0].error : 'Prover 未返回证明对象');
  const defaultCardMetric = candidates.length
    ? candidates[0].cardMetric
    : unavailableCardMetric('Prover 未返回证明对象');

  return {
    kind: 'hint',
    N,
    rows,
    options,
    total: Number.isInteger(request.total) ? request.total : null,
    unknown,
    target,
    cost: selected.cost,
    evidence,
    evidenceIndices: selected.evidenceIndices,
    fallback: selected.fallback === true,
    hintCount: entries.length,
    foundHintCount: (computed.hints || []).length,
    unfoundCount: (computed.unfound || []).length,
    backboneCount: (computed.backbone || []).length,
    proofInput,
    proverResult: {
      ok: proverOk,
      error: thrown || (proverResult && !proverResult.ok ? (proverResult.error || null) : null),
      method: proverResult && proverResult.method ? proverResult.method : null,
      alternativeCount: Array.isArray(proverResult && proverResult.alternatives) ? proverResult.alternatives.length : 0,
    },
    candidates,
    verifiedCandidateCount: verifiedCandidates.length,
    defaultProofError: defaultError,
    // Kept as conveniences for callers that only need the default candidate;
    // the runner evaluates every entry in `candidates`.
    certificate: candidates.length ? candidates[0].proof : null,
    check: candidates.length ? candidates[0].check : null,
    text: candidates.length ? candidates[0].text : null,
    renderError: candidates.length ? candidates[0].renderError : null,
    steps: candidates.length ? candidates[0].steps : null,
    cardMetric: defaultCardMetric,
    renderedCardCount: defaultCardMetric.renderedCardCount,
    longProof: defaultCardMetric.longProof,
    longProofReviewRequired: defaultCardMetric.longProofReviewRequired,
    repeatedConclusionCandidates: defaultCardMetric.repeatedConclusionCandidates,
    cardTextLengths: defaultCardMetric.cardTextLengths,
    stats: computed.stats || null,
    timing: {
      ihsMs,
      proofMs,
      totalMs: Date.now() - startedAt,
      ihs: computed.timing || null,
    },
  };
}

if (require.main === module) {
  process.on('message', message => {
    const requestId = message && message.requestId;
    try {
      const result = runRound(message, selected => {
        process.send({ requestId, phase: 'selected', result: selected });
      });
      process.send({ requestId, ok: true, result }, () => process.exit(0));
    } catch (error) {
      const payload = {
        requestId,
        ok: false,
        error: error && error.message ? error.message : String(error),
        stack: error && error.stack ? error.stack : null,
      };
      if (process.connected && typeof process.send === 'function') {
        process.send(payload, () => process.exit(1));
      } else {
        process.exit(1);
      }
    }
  });
  process.on('disconnect', () => process.exit(0));
}

module.exports = {
  runRound,
  candidateToEvidence,
  countUnknown,
  proveTarget,
  PROOF_PREFERENCES,
  inspectCandidate,
};
