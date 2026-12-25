'use strict';

/*
 * Read-only audit for frozen B-7 line 2889, [B]7x7-21-8503@r5.
 *
 * This is a research artifact, not a production fixture and not a handwritten
 * proof. Positive results below come only from public proveHint/verifyProof/
 * render/audit entries. The preference run is explicitly diagnostic and is
 * never presented as the no-options default.
 */
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const P = require('../prover');
const Audit = require('../scan_proof_audit');

const FROZEN = '/home/cgf/文档/GitHub/14msv-proof-scan-data/b-scan-e57ed28/B-7/hints.jsonl';
const LINE_NUMBER = 2889;
const PREFERENCES = {
  avoidArithmetic: true,
  avoidCases: true,
  avoidRefutation: true,
  avoidAttention: true,
  avoidImplications: true,
};

function frozenRecord() {
  const raw = fs.readFileSync(FROZEN, 'utf8').split(/\n/)[LINE_NUMBER - 1];
  assert(raw, `missing frozen line ${LINE_NUMBER}`);
  const record = JSON.parse(raw);
  assert.equal(record.id, 'normal:B:7x7/[B]7x7-21-8503@r5');
  assert.deepEqual(record.rows, [
    '.......', '.......', '.......', '.......', '.......', '2.5.4FF', '...1.F3',
  ]);
  assert.deepEqual(record.target, { cell: 28, value: 0 });
  assert.deepEqual(record.evidence, [
    { kind: 'clue', cell: 35, value: 2 },
    { kind: 'clue', cell: 37, value: 5 },
    { kind: 'clue', cell: 45, value: 1 },
  ]);
  return {
    record,
    source: {
      file: FROZEN,
      line: LINE_NUMBER,
      rawSha256: crypto.createHash('sha256').update(raw).digest('hex'),
    },
  };
}

function proofReport(input, result) {
  assert.equal(result.ok, true);
  const proof = result.proof;
  const verified = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert.equal(verified.ok, true, verified.errors.join('; '));
  const text = P.renderProofText(proof);
  const html = P.renderProofHtml(proof);
  const cards = Audit.measureRenderedCards(proof, { html });
  const audit = Audit.auditProof(input, result);
  return {
    proofVersion: proof.version,
    mode: proof.mode,
    operators: (proof.root?.steps || []).map(step => step.op || step.rule?.type || step.kind),
    verify: { ok: verified.ok, traceSteps: verified.trace?.steps?.length || 0 },
    render: {
      textLength: text.length,
      htmlLength: html.length,
      renderedCardCount: cards.renderedCardCount,
      longProof: cards.longProof,
      totalTextLength: cards.totalTextLength,
      cards: cards.cards.map(card => ({ number: card.number, title: card.title, textLength: card.textLength })),
      text,
    },
    audit: {
      classification: audit.classification,
      renderedCardCount: audit.renderedCardCount,
      longProof: audit.longProof,
      unmet: audit.unmet,
      reason: audit.reason,
    },
  };
}

function clone(value) {
  return JSON.parse(JSON.stringify(value));
}

function main() {
  const { record, source } = frozenRecord();
  const input = clone(record.proverInput);

  const noOptions = proofReport(input, P.proveHint(clone(input)));
  const explicitBalanceInput = {
    ...clone(input),
    balance: true,
    evidence: [...clone(input.evidence), { kind: 'balance' }],
  };
  const explicitBalance = proofReport(
    explicitBalanceInput,
    P.proveHint(clone(explicitBalanceInput)),
  );

  const frozenLongProof = clone(record.proofCandidates[1]);
  const frozenLongVerified = P.verifyProof(clone(frozenLongProof));
  assert.equal(frozenLongVerified.ok, true, frozenLongVerified.errors.join('; '));
  const frozenLongText = P.renderProofText(frozenLongProof);
  const frozenLongHtml = P.renderProofHtml(frozenLongProof);
  const frozenLongCards = Audit.measureRenderedCards(frozenLongProof, { html: frozenLongHtml });
  const frozenLongAudit = Audit.auditProof(input, { proof: clone(frozenLongProof) });

  // Diagnostic only: this proves that the existing atoms can compose the
  // qualitative three-card proof. It does not describe the no-options default.
  const diagnostic = proofReport(input, P.proveHint(clone(input), { preferences: PREFERENCES }));

  return {
    source,
    record: {
      id: record.id,
      round: record.round,
      rules: record.rules,
      ruleOptions: record.ruleOptions,
      target: record.target,
      evidence: record.evidence,
      rows: record.rows,
    },
    noOptionsDefault: noOptions,
    explicitBalanceNoOptions: explicitBalance,
    frozenLongCandidate: {
      candidateIndex: 1,
      isDefault: record.proofCandidates[1].isDefault,
      selected: record.proofCandidates[1].selected,
      verify: { ok: frozenLongVerified.ok, traceSteps: frozenLongVerified.trace?.steps?.length || 0 },
      renderedCardCount: frozenLongCards.renderedCardCount,
      longProof: frozenLongCards.longProof,
      totalTextLength: frozenLongCards.totalTextLength,
      cards: frozenLongCards.cards.map(card => ({
        number: card.number,
        title: card.title,
        textLength: card.textLength,
      })),
      text: frozenLongText,
      audit: {
        classification: frozenLongAudit.classification,
        renderedCardCount: frozenLongAudit.renderedCardCount,
        longProof: frozenLongAudit.longProof,
        unmet: frozenLongAudit.unmet,
        reason: frozenLongAudit.reason,
      },
    },
    nonDefaultPreferenceDiagnostic: diagnostic,
    selectedLongCandidateCount: 0,
    conclusion: {
      noOptionsIsLongByCardCount: noOptions.render.longProof,
      noOptionsIsSimple: noOptions.audit.classification === 'verified-simple-candidate',
      frozenLongCandidateWasSelected: record.proofCandidates[1].selected === true,
      existingQualitativeAtomsPassPublicAuditUnderExplicitPreference:
        diagnostic.audit.classification === 'verified-simple-candidate',
    },
  };
}

const report = main();
const out = process.argv[2];
if (out) fs.writeFileSync(out, JSON.stringify(report, null, 2) + '\n');
else process.stdout.write(JSON.stringify(report, null, 2) + '\n');
