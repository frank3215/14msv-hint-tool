'use strict';
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const { performance } = require('node:perf_hooks');
const Cases = require('./proof_cases.js');
const Composition = require('./proof_composition.js');
const P = require('./prover.js');

const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const roundMs = value => Math.round(value * 1000) / 1000;

// Exact original V proverInput from
// dsh-only-wave-1798226703/v-first-gap/input.json (original.proverInput).
const ORIGINAL_INPUT = {
  N: 7,
  rows: [
    '1.?22..',
    '....F42',
    '..6.FF1',
    '....44?',
    '...?F2F',
    '...?121',
    '.?.????',
  ],
  target: { cell: 8, value: 1 },
  evidence: [
    { kind: 'clue', cell: 3, value: 2 },
    { kind: 'clue', cell: 16, value: 6 },
    { kind: 'clue', cell: 25, value: 4 },
  ],
};
const ORIGINAL_INPUT_SHA256 = 'd2f1a708ddad45af6ec34f7b4b7b83a6558ef99c25af47b7ac859ab287e061a7';

const argv = process.argv.slice(2);
let unitOnly = false, outDir = null;
for (let i = 0; i < argv.length; i++) {
  if (argv[i] === '--unit-only') unitOnly = true;
  else if (argv[i] === '--out' && argv[i + 1]) outDir = path.resolve(argv[++i]);
  else throw new Error('unknown argument: ' + argv[i]);
}

assert.equal(sha256(JSON.stringify(ORIGINAL_INPUT)), ORIGINAL_INPUT_SHA256,
  'embedded input must be byte-identical to original V input');

// Optional JSON fields: undefined stays undefined, null stays null.
assert.equal(Cases.cloneJSON(undefined), undefined);
assert.equal(Cases.cloneJSON(null), null);
assert.deepEqual(Cases.cloneJSON({ a: 1, b: undefined, c: null }), { a: 1, c: null });
assert.equal(JSON.stringify(Cases.cloneJSON({ a: 1, b: undefined, c: null })), '{"a":1,"c":null}');
assert.equal(JSON.stringify(Cases.cloneJSON({ cells: [8, 22], side: 'min', value: 2 })),
  '{"cells":[8,22],"side":"min","value":2}');

// Real production operator refute step without bound (built by the same
// Composition.refute constructor used in proof_cases.js:396).
const realOperator = Composition.refute(
  1,
  Composition.count({ cells: [8, 22], side: 'min', value: 2 }),
  [{
    scope: 'root/refute:11',
    imports: [],
    assumptions: [{ kind: 'count', cells: [8, 22], side: 'max', value: 1 }],
    steps: [],
    finish: {
      type: 'conflict',
      conflict: {
        type: 'bound-conflict',
        from: { kind: 'bound', scope: 'root/refute:11', id: 1 },
        cells: [],
        side: 'max',
        remaining: -1,
      },
    },
  }],
);
assert.equal(Object.prototype.hasOwnProperty.call(realOperator, 'bound'), false);
const operatorSignature = Cases.clueSignature(realOperator);
assert.equal('bound' in operatorSignature, false);
assert.equal(JSON.stringify(operatorSignature).includes('"bound":null'), false);
assert.equal(operatorSignature.kind, 'operator');
assert.equal(operatorSignature.op, 'refute');
assert.deepEqual(operatorSignature.args, {});
assert.equal(operatorSignature.claims.length, 1);
assert.deepEqual(JSON.parse(JSON.stringify(operatorSignature)), operatorSignature);
assert.equal(JSON.parse(JSON.stringify({ signature: operatorSignature, error: 'replay-open' })).bound, undefined);
assert.equal(JSON.stringify({ signature: operatorSignature, error: 'replay-open' }).includes('"bound":null'), false);

// Representative old bound signature must stay byte-identical to the old
// bound payload (clone(step.bound) in the old failure record).
const legacyBoundStep = {
  kind: 'bound',
  id: 1,
  bound: { cells: [8, 22], side: 'min', value: 2 },
  rule: {
    type: 'count-refutation',
    proof: { scope: 'root/refute:1', imports: [], assumptions: [], steps: [], finish: { type: 'goal' } },
  },
};
const legacyBoundJsonBefore = JSON.stringify(legacyBoundStep);
const boundSignature = Cases.clueSignature(legacyBoundStep);
assert.equal(JSON.stringify(boundSignature), '{"cells":[8,22],"side":"min","value":2}');
assert.equal(JSON.stringify(boundSignature), JSON.stringify(JSON.parse(JSON.stringify(legacyBoundStep.bound))));
assert.equal(
  JSON.stringify({ bound: Cases.clueSignature(legacyBoundStep), error: 'replay-open' }),
  JSON.stringify({ bound: JSON.parse(JSON.stringify(legacyBoundStep.bound)), error: 'replay-open' }),
  'old bound failure record bytes must stay verbatim',
);
assert.equal(JSON.stringify(legacyBoundStep), legacyBoundJsonBefore);

// Representative old cases step signature remains stable and retains split.
const legacyCasesStep = {
  kind: 'derive',
  rule: {
    type: 'cases',
    split: { type: 'cell', cell: 8 },
    cases: [{ value: 0, node: {} }, { value: 1, node: {} }],
  },
  conclusions: [{ cell: 8, val: 1 }],
};
const casesSignature = Cases.clueSignature(legacyCasesStep);
assert.equal(JSON.stringify(casesSignature),
  '{"kind":"derive","ruleType":"cases","split":{"type":"cell","cell":8}}');
assert.equal(JSON.stringify(Cases.clueSignature(legacyCasesStep)), JSON.stringify(casesSignature));

// Two semantically different operators must not merge.
const otherClaimsOperator = Composition.refute(
  1,
  Composition.count({ cells: [15, 22], side: 'min', value: 2 }),
  [],
);
const argsOperator = {
  kind: 'operator',
  op: 'refute',
  premises: [],
  args: { signs: [-1, 1] },
  claims: realOperator.claims,
  children: [],
};
const casesOperator = {
  kind: 'operator',
  op: 'cases',
  premises: [],
  args: { split: { type: 'cell', cell: 8 } },
  claims: realOperator.claims,
  children: [],
};
const premisesOperator = { ...realOperator, premises: [{ kind: 'clue', cell: 3 }] };
const distinctSignatures = [
  operatorSignature,
  Cases.clueSignature(otherClaimsOperator),
  Cases.clueSignature(argsOperator),
  Cases.clueSignature(casesOperator),
  Cases.clueSignature(premisesOperator),
].map(value => JSON.stringify(value));
assert.equal(new Set(distinctSignatures).size, distinctSignatures.length,
  'different operator semantics/args/claims/premises must have different signatures');

if (unitOnly) {
  console.log(JSON.stringify({
    ok: true,
    unitOnly: true,
    inputSha256: ORIGINAL_INPUT_SHA256,
    realOperatorSignature: operatorSignature,
    legacyBoundSignature: boundSignature,
    legacyCasesSignature: casesSignature,
    distinctOperatorSignatures: distinctSignatures.length,
  }));
  process.exit(0);
}

// One fresh public proveHint call on the original V input, default options.
const input = structuredClone(ORIGINAL_INPUT);
const inputBeforeSha = sha256(JSON.stringify(input));
const proveStart = performance.now();
let result = null, proveError = null;
try {
  result = P.proveHint(input);
} catch (error) {
  proveError = error && error.message ? error.message : String(error);
}
const proveMs = roundMs(performance.now() - proveStart);
const inputAfterSha = sha256(JSON.stringify(input));
assert.equal(inputBeforeSha, ORIGINAL_INPUT_SHA256);
assert.equal(inputAfterSha, inputBeforeSha, 'public proveHint must not mutate input');
assert.equal(proveError, null, 'public proveHint threw: ' + proveError);

const summary = {
  schemaVersion: 1,
  task: 'v-signature-fix',
  publicEntry: 'hint-tool/prover.js P.proveHint (default options)',
  callCount: 1,
  inputSha256: inputBeforeSha,
  inputUnchangedAfterProve: true,
  proveMs,
  proveError,
  resultIsNull: result === null || result === undefined,
  resultOk: !!(result && result.ok === true),
  resultError: result && result.error ? result.error : null,
  resultMethod: result && result.method ? result.method : null,
  hasProof: !!(result && result.proof),
  proof: null,
  verification: null,
  complexity: null,
  render: null,
  arithmetic: null,
  simpleCertificate: false,
  simpleCertificateReason: null,
  unifiedSearch: null,
};

if (result && result.proof) {
  const verifyStart = performance.now();
  const verification = P.verifyProof(structuredClone(result.proof));
  const verifyMs = roundMs(performance.now() - verifyStart);
  summary.verification = {
    ok: !!(verification && verification.ok === true),
    errors: verification && Array.isArray(verification.errors) ? verification.errors : [],
    verifyMs,
    traceStatus: verification && verification.trace ? verification.trace.status : null,
    traceSteps: verification && verification.trace && Array.isArray(verification.trace.steps)
      ? verification.trace.steps.length : null,
  };
  assert.equal(summary.verification.ok, true, JSON.stringify(summary.verification.errors));

  const complexity = P.proofComplexity(structuredClone(result.proof));
  summary.complexity = { cards: complexity.steps, branches: complexity.branches };
  summary.proof = {
    ...(result.proof.version !== undefined ? { version: result.proof.version } : {}),
    ...(result.proof.mode !== undefined ? { mode: result.proof.mode } : {}),
    rootStepCount: Array.isArray(result.proof.root?.steps) ? result.proof.root.steps.length : null,
    rootSteps: Array.isArray(result.proof.root?.steps)
      ? result.proof.root.steps.map(step => {
          const item = {};
          if (step.kind !== undefined) item.kind = step.kind;
          if (step.op !== undefined) item.op = step.op;
          if (step.rule?.type !== undefined) item.ruleType = step.rule.type;
          if (step.bound !== undefined) item.bound = step.bound;
          return item;
        })
      : [],
  };

  const textStart = performance.now();
  const text = P.renderProofText(structuredClone(result.proof), structuredClone(ORIGINAL_INPUT));
  const textMs = roundMs(performance.now() - textStart);
  const htmlStart = performance.now();
  const html = P.renderProofHtml(structuredClone(result.proof), structuredClone(ORIGINAL_INPUT));
  const htmlMs = roundMs(performance.now() - htmlStart);
  assert.equal(typeof text, 'string');
  assert.equal(typeof html, 'string');
  summary.render = {
    textLength: text.length,
    textSha256: sha256(text),
    textMs,
    htmlLength: html.length,
    htmlSha256: sha256(html),
    htmlMs,
  };

  const arithmeticMarkers = [];
  // Clue coordinates such as (1,4)=2 are evidence notation, not arithmetic.
  const bodyText = text.replace(/\(\d+,\d+\)\s*=\s*\d+/g, '');
  const arithmeticPatterns = [
    [/正项|负项/, '正项/负项'],
    [/算式/, '算式'],
    [/\d+\s*[−+]\s*\d+/, '数值加减'],
    [/\d+\s*[−+]\s*\(/, '数值算式'],
    [/\d+\s*[−+]\s*[^。；\n]*[=＝]/, '数值等式'],
    [/扣减|扣除|扣去|减去|相减/, '文字扣减'],
  ];
  for (const [pattern, label] of arithmeticPatterns)
    if (pattern.test(bodyText)) arithmeticMarkers.push(label);
  const abstractTerms = ['名额', '容量', '份雷计数', '扣减'].filter(term => text.includes(term));
  summary.arithmetic = {
    markers: arithmeticMarkers,
    hasArithmetic: arithmeticMarkers.length > 0,
    abstractTerms,
  };

  const cards = summary.complexity.cards, branches = summary.complexity.branches;
  const simple = summary.verification.ok && cards <= 1 && branches === 0 &&
    arithmeticMarkers.length === 0 && abstractTerms.length === 0;
  summary.simpleCertificate = simple;
  summary.simpleCertificateReason = simple
    ? 'verified, single card, no branches, no arithmetic/abstract narration markers'
    : [
        summary.verification.ok ? null : 'verify failed',
        cards > 1 ? `cards=${cards}` : null,
        branches > 0 ? `branches=${branches}` : null,
        arithmeticMarkers.length ? 'arithmetic: ' + arithmeticMarkers.join(',') : null,
        abstractTerms.length ? 'abstract terms: ' + abstractTerms.join(',') : null,
      ].filter(Boolean).join('; ');

  const stats = result.proof.stats && result.proof.stats.unifiedSearch;
  if (stats) {
    const failures = Array.isArray(stats.countLemmaFailures) ? stats.countLemmaFailures : [];
    summary.unifiedSearch = {
      countLemmas: Array.isArray(stats.countLemmas) ? stats.countLemmas.length : 0,
      countLemmaFailures: failures.length,
      failuresWithBound: failures.filter(item => item && item.bound !== undefined).length,
      failuresWithSignature: failures.filter(item => item && item.signature !== undefined).length,
      failuresWithNullBound: failures.filter(item => item && item.bound === null).length,
      distinctFailureSignatures: new Set(failures.map(item =>
        JSON.stringify(item && item.signature !== undefined ? item.signature : item && item.bound))).size,
    };
  }

  if (outDir) {
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, 'proof.json'), JSON.stringify(result.proof, null, 2) + '\n');
    fs.writeFileSync(path.join(outDir, 'verification.json'), JSON.stringify({
      ok: summary.verification.ok,
      errors: summary.verification.errors,
      verifyMs: summary.verification.verifyMs,
      trace: verification && verification.trace ? verification.trace : null,
    }, null, 2) + '\n');
    fs.writeFileSync(path.join(outDir, 'proof.txt'), text);
    fs.writeFileSync(path.join(outDir, 'proof.html'), html);
    fs.writeFileSync(path.join(outDir, 'fresh_proveHint_result.json'), JSON.stringify(summary, null, 2) + '\n');
  }
} else {
  summary.simpleCertificate = false;
  summary.simpleCertificateReason = 'public proveHint returned no proof';
  if (outDir) {
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, 'fresh_proveHint_result.json'), JSON.stringify(summary, null, 2) + '\n');
  }
}

console.log(JSON.stringify(summary));
