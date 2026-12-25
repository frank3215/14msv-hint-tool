'use strict';
const assert = require('node:assert/strict');
const P = require('./prover.js');
const Local = require('./local_clue_rules.js');
const Operators = require('./proof_operators.js');
const Certificate = require('./proof_certificate.js');
const LocalView = require('./proof_local_clue_view.js');
const fixtures = {
  main: require('./pattern_cases/rainbow-x-v.js'),
  promoted: require('./pattern_cases/rainbow-x-v-promoted.js'),
  flag: require('./pattern_cases/rainbow-x-v-flag.js'),
};
const clone = value => JSON.parse(JSON.stringify(value));
const plain = value => String(value).replace(/<[^>]*>/g, '');
const sourceSteps = proof => proof.root.steps.filter(step => step.op === 'local.clue-source');
const sourceStepsInTrace = trace => trace.steps.filter(entry => entry.step.op === 'local.clue-source');

function assertPublicProof(fx) {
  const { input } = fx;
  const compiled = Local.compileLocalEvidence(input);
  const result = P.proveHint(input);
  assert.equal(result.ok, true, `${fx.name} should prove: ${result.error}`);
  const proof = result.proof;
  assert.equal(proof.evidence.length, input.evidence.length);
  assert.equal(proof.evidence.every(item => item.kind === 'clue' && item.rule), true);
  assert.equal(Local.sameCanonical(proof.evidence, compiled.evidence), true);
  assert.equal(Local.sameCanonical(proof.clues, compiled.clues), true);
  assert.equal(Local.isLocalProof(proof), true);
  assert.equal(proof.verified, true);
  assert.deepEqual(proof.verifyErrors, []);
  const verified = P.verifyProof(proof);
  assert.equal(verified.ok, true, `${fx.name} verify failed: ${verified.errors?.join('; ')}`);
  assert.equal(verified.trace.steps.length, 3);
  assert.equal(verified.trace.steps.every(entry => !entry.children.length), true);
  assert.deepEqual(verified.trace.steps.map(entry => entry.step.op),
    ['local.clue-source', 'local.clue-source', 'bool.unique-intersection']);

  const sources = sourceSteps(proof);
  assert.equal(sources.length, 2);
  for (const step of sources) {
    assert.equal(step.kind, 'operator');
    assert.deepEqual(step.premises, []);
    assert.deepEqual(step.children, []);
    assert.equal(step.claims.length, 1);
    assert.equal(step.claims[0].prop.theory, 'count');
    assert.equal(step.claims[0].prop.body.side, 'exact');
    assert.equal(Local.authorizedLocalClue(compiled.clues, step.args.clue) !== null, true);
    assert.equal(step.args.clue.rule.scope, 'clue');
    assert.equal(step.args.clue.source !== null, true);
  }
  // Each source publishes one unknown-cell exact count, never booleans.
  const countSources = verified.trace.steps.filter(entry => entry.step.op === 'local.clue-source');
  for (const entry of countSources) {
    assert.equal(entry.facts.length, 1);
    assert.equal(entry.facts[0].content.theory, 'count');
    assert.equal(entry.facts[0].content.body.side, 'exact');
    assert.equal(entry.facts[0].content.body.cells.includes(proof.target.cell),
      entry.facts[0].content.body.cells.includes(proof.target.cell));
  }
  // Public render routes through the local view and ProofWriter.
  const text = P.renderProofText(proof, input);
  const html = P.renderProofHtml(proof, input);
  assert.equal(typeof text, 'string');
  assert.equal(typeof html, 'string');
  assert.ok(text.length > 50 && html.length > 100);
  assert.ok(!/undefined|NaN|\u0001|\u0002/.test(text + html));
  assert.ok(text.includes('大十字线规则'));
  assert.ok(text.includes('普通规则'));
  assert.ok(text.includes('共同格'));
  assert.ok(text.includes('独有格'));
  assert.ok(text.includes('盘面显示读数'));
  assert.ok(text.includes('盘面已知雷'));
  const view = LocalView.render(proof, input);
  assert.equal(view.cards.length, 3);
  for (const card of view.cards) {
    assert.equal(card.scope, 'root');
    assert.equal(card.role, 'derive');
    assert.ok(card.title.replace(/<[^>]*>/g, '').length > 0);
    assert.ok(!/undefined|NaN/.test(card.text));
  }
  // Cross-card same group/cell color and single-cell letter.
  const commonCells = verified.trace.steps.at(-1).premises[0].fact.cells
    .filter(cell => verified.trace.steps.at(-1).premises.every(premise => premise.fact.cells.includes(cell)));
  const cardColors = view.cards.map(card => new Map(card.opts && card.opts.regionColors || []));
  const targetLetters = view.cards
    .map(card => card.opts && card.opts.letters instanceof Map ? card.opts.letters.get(proof.target.cell) : null)
    .filter(Boolean);
  assert.equal(new Set(targetLetters).size, 1, `${fx.name} target letter must be stable`);
  assert.equal(targetLetters[0], 'A');
  if (commonCells.length > 1 && cardColors.some(colors => commonCells.every(cell => colors.has(cell)))) {
    const usedColors = cardColors.filter(colors => commonCells.every(cell => colors.has(cell)))
      .map(colors => commonCells.map(cell => colors.get(cell)).join(','));
    assert.equal(new Set(usedColors).size, 1, `${fx.name} common group color must be stable across cards`);
  }
  return { result, proof, compiled, text, html, view, trace: verified.trace };
}

function assertRejectsLocal(fx, name, expected) {
  const input = fx.mutations[name];
  assert.ok(input, `missing mutation ${fx.name}.${name}`);
  const result = P.proveHint(input);
  assert.equal(result.ok, false, `${fx.name}.${name} must not prove target`);
  if (expected) assert.ok(String(result.error).includes(expected),
    `${fx.name}.${name} error should include ${expected}, got ${result.error}`);
}

// 1. Registered schema and default public runtime include the local source.
assert.equal(Operators.registry.some(entry => entry.key === 'local.clue-source' &&
  entry.trust === 'atomic' && entry.versions.includes(2)), true);
assert.equal(typeof Operators.localClueSourceOperator.check, 'function');
assert.equal(typeof Operators.localClueSourceOperator.generate, 'function');
assert.equal(!!Certificate.createRuntime().registry.operators['local.clue-source'], true);
assert.equal(!!Certificate.registry.operators['local.clue-source'], true);

// 2. Three production fixtures: P.proveHint -> P.verifyProof -> P.renderProofText/Html.
const proved = {};
for (const key of ['main', 'promoted', 'flag']) proved[key] = assertPublicProof(fixtures[key]);

// 3. The known-flag fixture really changes source counts (not rotation).
const flagInput = fixtures.flag.input;
const flagCompiled = proved.flag.compiled;
const flagFacts = sourceStepsInTrace(proved.flag.trace).map(entry => ({
  clue: entry.step.args.clue.cell,
  cells: entry.facts[0].content.body.cells,
  value: entry.facts[0].content.body.value,
}));
assert.deepEqual(flagFacts, [
  { clue: 1, cells: [5, 9], value: 1 },
  { clue: 2, cells: [5], value: 0 },
]);
for (const entry of sourceStepsInTrace(proved.flag.trace)) {
  assert.equal(entry.reads.some(read => read.cell === 3 && read.val === 1), true,
    'known flag at cell 3 must be read by both source steps');
}
const removeFlagCompiled = Local.compileLocalEvidence(fixtures.flag.mutations.removeFlag);
const noFlagFacts = removeFlagCompiled.clues.map(clue => {
  const derived = Local.deriveSourceFact(removeFlagCompiled.N, removeFlagCompiled.facts, clue);
  return { clue: clue.cell, cells: derived.cells, value: derived.value };
});
assert.deepEqual(noFlagFacts, [
  { clue: 1, cells: [5, 9], value: 2 },
  { clue: 2, cells: [5], value: 1 },
]);
assert.ok(proved.flag.text.includes('盘面已知雷'));
assert.ok(proved.flag.text.includes('读数为 2'));
assert.ok(proved.flag.text.includes('读数为 1'));

// 4. Counterexamples: delete any clue, swap rules, change readings, opposite target.
for (const key of ['main', 'promoted', 'flag']) {
  assertRejectsLocal(fixtures[key], 'deleteFirst');
  assertRejectsLocal(fixtures[key], 'deleteSecond');
  const opposite = { ...fixtures[key].input, target: { ...fixtures[key].input.target, value: 0 } };
  assert.equal(P.proveHint(opposite).ok, false, `${fixtures[key].name} opposite target must fail`);
}
assertRejectsLocal(fixtures.main, 'swapRules');
assertRejectsLocal(fixtures.promoted, 'swapRules');
assertRejectsLocal(fixtures.main, 'changeReadingPlus');
assertRejectsLocal(fixtures.main, 'changeReadingMinus');
assertRejectsLocal(fixtures.promoted, 'changeReadingX');
assertRejectsLocal(fixtures.promoted, 'changeReadingV');
assertRejectsLocal(fixtures.flag, 'changeReadingX');

// Non-evidence board digit is not injected as an authorization.
const nonEvidence = P.proveHint(fixtures.main.mutations.nonEvidenceDigit);
assert.equal(nonEvidence.ok, true);
assert.equal(P.verifyProof(nonEvidence.proof).ok, true);
assert.equal(nonEvidence.proof.evidence.some(item => item.cell === 0), false);
assert.equal(nonEvidence.proof.clues.some(clue => clue.cell === 0), false);

// 5. Missing rule / mixed / scope confusion / unsupported rules reject with no V fallback.
const main = fixtures.main.input;
const oneWithoutRule = clone(main);
delete oneWithoutRule.evidence[1].rule;
{
  const r = P.proveHint(oneWithoutRule);
  assert.equal(r.ok, false);
  assert.ok(String(r.error).includes('LOCAL_RULE_MISSING'), String(r.error));
}
{
  const r = P.proveHint({ ...main, mixed: true, evidence: main.evidence.map(({ rule, ...rest }) => rest) });
  assert.equal(r.ok, false);
  assert.ok(String(r.error).includes('LOCAL_RULE_MISSING'), String(r.error));
}
{
  const r = P.proveHint({ ...main, rainbow: true, evidence: main.evidence.map(({ rule, ...rest }) => rest) });
  assert.equal(r.ok, false);
  assert.ok(String(r.error).includes('LOCAL_RULE_MISSING'), String(r.error));
}
for (const [label, mutate, code] of [
  ['scope board', rule => ({ ...rule, scope: 'board' }), 'LOCAL_RULE_SCOPE_CONFLICT'],
  ['scope missing', rule => { const copy = { ...rule }; delete copy.scope; return copy; }, 'LOCAL_RULE_SCOPE_MISSING'],
  ['global multi', input => ({ ...input, multi: true }), 'LOCAL_RULE_SCOPE_CONFLICT'],
  ['global cross', input => ({ ...input, cross: true }), 'LOCAL_RULE_SCOPE_CONFLICT'],
  ['rule mixes multi', input => ({ ...input, evidence: input.evidence.map((item, i) => i ? item : { ...item, rule: { ...item.rule, multi: true } }) }), 'LOCAL_RULE_SCOPE_CONFLICT'],
  ['evidence mixes cross', input => ({ ...input, evidence: input.evidence.map((item, i) => i ? item : { ...item, cross: true }) }), 'LOCAL_RULE_SCOPE_CONFLICT'],
  ['unsupported M', input => ({ ...input, evidence: input.evidence.map((item, i) => i ? item : { ...item, rule: { scope: 'clue', code: 'M' } }) }), 'LOCAL_RULE_UNSUPPORTED'],
  ['unsupported glyph', input => ({ ...input, evidence: input.evidence.map((item, i) => i ? item : { ...item, rule: { scope: 'clue', code: 'X', reach: 2, rawGlyph: 'm' } }) }), 'LOCAL_RULE_UNSUPPORTED'],
  ['X reach 1', input => ({ ...input, evidence: input.evidence.map((item, i) => i ? item : { ...item, rule: { scope: 'clue', code: 'X', reach: 1 } }) }), 'LOCAL_RULE_PARAM_INVALID'],
  ['X missing reach', input => ({ ...input, evidence: input.evidence.map((item, i) => i ? item : { ...item, rule: { scope: 'clue', code: 'X' } }) }), 'LOCAL_RULE_PARAM_MISSING'],
  ['encoding conflict', input => ({ ...input, evidence: input.evidence.map((item, i) => i ? item : { ...item, rule: { scope: 'clue', code: 'V', rawGlyph: 'z' } }) }), 'LOCAL_RULE_ENCODING_CONFLICT'],
]) {
  const altered = typeof mutate === 'function' && (label === 'scope board' || label === 'scope missing')
    ? { ...main, evidence: [{ ...main.evidence[0], rule: mutate({ ...main.evidence[0].rule }) }, main.evidence[1]] }
    : mutate(clone(main));
  const r = P.proveHint(altered);
  assert.equal(r.ok, false, label + ' must reject');
  assert.ok(String(r.error).includes(code), `${label}: expected ${code}, got ${r.error}`);
}
{
  const readingRange = clone(main);
  readingRange.evidence[0].value = 6;
  readingRange.rows[0] = '?61.';
  const r = P.proveHint(readingRange);
  assert.equal(r.ok, false);
  assert.ok(String(r.error).includes('LOCAL_CLUE_READING_RANGE'), String(r.error));
}
{
  const mismatch = clone(main);
  mismatch.rows[0] = '?31.';
  mismatch.evidence[0].value = 2;
  const r = P.proveHint(mismatch);
  assert.equal(r.ok, false);
  assert.ok(String(r.error).includes('LOCAL_CLUE_READING_MISMATCH'), String(r.error));
}
{
  const conflict = clone(fixtures.flag.input);
  conflict.rows = ['?21F', '?.??', '?.??', '????'];
  conflict.evidence[1].value = 3;
  conflict.rows[0] = '?23F';
  // cell 2 is a V clue with display 3; one known flag leaves only one unknown
  // cell, so the reading is impossible from board facts.
  const r = P.proveHint(conflict);
  assert.equal(r.ok, false);
  assert.ok(String(r.error).includes('LOCAL_CLUE_CONFLICT'), String(r.error));
}

// 6. Public default verifyProof rejects metadata/source/authorization changes.
const good = proved.main.proof;
const tamperCases = [
  ['clue source metadata', proof => { proof.clues[0].source = { tampered: true }; }],
  ['clue rule metadata', proof => { proof.clues[0].rule = { scope: 'clue', code: 'V' }; }],
  ['evidence rule', proof => { proof.evidence[0].rule = { scope: 'clue', code: 'V' }; }],
  ['evidence extra field', proof => { proof.evidence[0].note = 'extra'; }],
  ['clue missing', proof => { proof.clues.pop(); }],
  ['step source identity', proof => { proof.root.steps[0].args.clue.source = { tampered: true }; }],
  ['step rule identity', proof => { proof.root.steps[0].args.clue.rule = { scope: 'clue', code: 'V' }; }],
  ['source claim value', proof => { proof.root.steps[0].claims[0].prop.body.value += 1; }],
  ['unique claim value', proof => { proof.root.steps.at(-1).claims[0].prop.body.val = 0; }],
  ['target value', proof => { proof.target.value = 0; }],
  ['rows changed', proof => { proof.rows[0] = '?22.'; }],
  ['global rule metadata', proof => { proof.multi = true; }],
];
for (const [name, mutate] of tamperCases) {
  const tampered = clone(good);
  mutate(tampered);
  const checked = P.verifyProof(tampered);
  assert.equal(checked.ok, false, 'verifyProof must reject: ' + name);
}
// Same source step with the authorizing clue removed and metadata consistently
// reduced must still be rejected by the atomic operator check during replay.
{
  const reduced = Local.compileLocalEvidence({
    ...main, evidence: [main.evidence[1]],
  });
  const tampered = clone(good);
  tampered.evidence = reduced.evidence;
  tampered.clues = reduced.clues;
  const checked = P.verifyProof(tampered);
  assert.equal(checked.ok, false);
  assert.equal(tampered.root.steps[0].op, 'local.clue-source');
  assert.ok(checked.errors.some(message => /步骤/.test(message)), checked.errors.join('；'));
}
// View rejects proof/input mismatch and tampered proof metadata.
assert.throws(() => P.renderProofText(good, { ...main, target: { cell: 9, value: 0 } }), /图卡/);
assert.throws(() => P.renderProofHtml(good, { ...main, rows: ['?21F', '..??', '....', '....'] }), /图卡/);
assert.throws(() => P.renderProofText(good, {
  ...main, evidence: [{ ...main.evidence[0], source: { other: true } }, main.evidence[1]],
}), /图卡/);
{
  const tampered = clone(good);
  tampered.clues[0].source = { tampered: true };
  assert.throws(() => P.renderProofText(tampered, main), /图卡/);
}
// All public local render paths share the raw-data claims guard, before
// metadata is compiled or a fresh trace is cloned.
for (const metadata of [
  { stats: { deep: { claims: [{ cell: main.target.cell, val: main.target.value }] } } },
  { evidence: [{ deep: { claims: [] } }] },
]) {
  const tampered = clone(good);
  Object.assign(tampered, metadata);
  assert.throws(() => P.renderProofText(tampered, main), /claims/);
  assert.throws(() => P.renderProofHtml(tampered, main), /claims/);
}

// 7. Old no-rule entry is unchanged (no local metadata, no local operator).
{
  const oldInput = {
    N: 3, rows: ['121', '...', '???'],
    evidence: [
      { kind: 'clue', cell: 0, value: 1 },
      { kind: 'clue', cell: 1, value: 2 },
      { kind: 'clue', cell: 2, value: 1 },
    ],
    target: { cell: 4, value: 0 },
  };
  const result = P.proveHint(oldInput);
  assert.equal(result.ok, true);
  assert.equal(Local.isLocalProof(result.proof), false);
  assert.equal(Object.prototype.hasOwnProperty.call(result.proof, 'evidence'), false);
  assert.equal(result.proof.root.steps.some(step => step.op === 'local.clue-source'), false);
  assert.equal(P.verifyProof(result.proof).ok, true);
  assert.ok(P.renderProofText(result.proof, oldInput).length > 0);
}

// 8. No DP/extra boolean source publication; local ctx keeps ordinary adj.
{
  const adj = require('./proof_core.js').buildAdj(main.N);
  assert.equal(adj[1].includes(0) && adj[1].includes(2) && adj[1].includes(4) &&
    adj[1].includes(5) && adj[1].includes(6), true);
  assert.equal(adj[1].includes(9), false, 'ordinary adj must stay eight-neighbour only');
  assert.equal(adj[1].length, 5);
  const rules = proved.main.trace.steps
    .filter(entry => entry.step.op === 'local.clue-source')
    .map(entry => entry.step.args.clue.rule);
  assert.deepEqual(rules.map(rule => rule.code), ['X', 'V']);
  assert.equal(rules[0].scope, 'clue');
  assert.equal(rules[0].reach, 2);
  // Ordinary ctx.clues cannot authorize a local source; only ctx.localClues.
  const entry = proved.main.trace.steps[0];
  const snap = { version: 2, st: Array.from(proved.main.trace.before), scope: 'root', facts: [] };
  const ordinaryCtx = { N: main.N, clues: proved.main.compiled.clues, localClues: [], adj };
  assert.equal(Operators.localClueSourceOperator.check(ordinaryCtx, snap,
    { step: entry.step, claims: entry.step.claims, premises: [] }), false);
  const localCtx = { ...ordinaryCtx, clues: [], localClues: proved.main.compiled.clues };
  assert.equal(!!Operators.localClueSourceOperator.check(localCtx, snap,
    { step: entry.step, claims: entry.step.claims, premises: [] }), true);
  // Source metadata is identity only, not a mathematical premise.
  const clue = proved.main.compiled.clues[0];
  const factA = Local.deriveSourceFact(main.N, proved.main.trace.before, clue);
  const factB = Local.deriveSourceFact(main.N, proved.main.trace.before,
    { ...clue, source: { fixture: 'metadata-only', note: 'does not add mines' } });
  assert.deepEqual(factB.cells, factA.cells);
  assert.equal(factB.value, factA.value);
}

{
  const { input } = fixtures.flag;
  const view = LocalView.render(proved.flag.proof, input);
  const source = proved.flag.trace.steps[1];
  const emptyCell = source.facts[0].content.body.cells[0];
  assert.equal(source.facts[0].content.body.value, 0);
  assert.equal(source.after[emptyCell], -1, 'source still publishes only a count');
  assert.equal(view.cards[0].after[emptyCell], -1, 'earlier card cannot use future count');
  assert.equal(view.cards[1].after[emptyCell], 0, 'checked zero count paints empty now');
  assert.equal(view.cards[2].after[emptyCell], 0, 'later card retains the proven empty');
}

console.log('PASS local clue rules: ' + Object.keys(fixtures).join(', ') +
  ' · proveHint -> verifyProof -> renderProofText/Html');
