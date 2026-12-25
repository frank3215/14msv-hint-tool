'use strict';
// Narrow production acceptance for the [D] + local X relay. All positive
// proofs come from the real public P.proveHint entry; no proof node is filled
// by hand and no temporary Search bridge is used.
const assert = require('node:assert/strict');
const P = require('./prover.js');
const Local = require('./local_clue_rules.js');
const Audit = require('./scan_proof_audit.js');
const LocalView = require('./proof_local_clue_view.js');

const fixtures = [
  ['original', require('./pattern_cases/global-local-d-x.js')],
  ['promoted', require('./pattern_cases/global-local-d-x-promoted.js')],
];
const clone = value => JSON.parse(JSON.stringify(value));
const plain = value => String(value).replace(/<[^>]*>/g, '');
const EXPECTED_OPS = [
  'local.clue-source',
  'count.domino-known-mine-contact-cap',
  'bool.domino-partner-cover-safe',
  'count-fill',
];
let checks = 0;

for (const [key, fx] of fixtures) {
  const input = fx.input;
  const started = Date.now();
  const result = P.proveHint(input);
  assert.equal(result.ok, true, `${key}: proveHint failed: ${result.error}`);
  const proof = result.proof;
  checks++;
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.domino, true);
  assert.equal(proof.root.scope, 'root');
  assert.equal(proof.root.direct, true);
  assert.deepEqual(proof.root.finish, { type: 'goal' });
  assert.deepEqual(proof.evidence.map(item => item.kind), ['domino', 'clue']);
  assert.equal(proof.clues.length, 1);
  assert.equal(proof.clues[0].evidenceIndex, 1);
  assert.equal(proof.clues[0].rule.scope, 'clue');
  assert.equal(proof.clues[0].source.fixture, fx.name);
  assert.deepEqual(proof.root.steps.map(step => step.op || step.rule?.type), EXPECTED_OPS);
  const verified = P.verifyProof(proof);
  assert.equal(verified.ok, true, verified.errors.join('; '));
  assert.deepEqual(verified.trace.steps.map(entry => entry.step.op || entry.step.rule?.type), EXPECTED_OPS);
  assert.equal(verified.trace.steps.every(entry => !entry.children.length), true);
  assert.equal(verified.trace.assumptions.length, 0);
  assert.equal(verified.trace.imports.length, 0);
  assert.equal(verified.trace.steps[0].facts.length, 1);
  assert.equal(verified.trace.steps[0].facts[0].content.theory, 'count');
  assert.equal(verified.trace.steps[0].facts[0].content.body.side, 'exact');
  assert.equal(proof.root.steps[0].args.clue.evidenceIndex, 1);
  assert.equal(proof.root.steps[0].claims.length, 1);
  assert.equal(proof.root.steps[0].claims[0].prop.theory, 'count');
  checks++;

  const text = P.renderProofText(proof, input);
  const html = P.renderProofHtml(proof, input);
  const view = LocalView.render(proof, input);
  assert.equal(view.cards.length, 4);
  assert.equal(view.cards.every(card => card.opts.regionColors.size === 0), true,
    `${key}: three-cell example should use letters, not hard color fills`);
  assert.ok(!html.includes('wr-blue') && !html.includes('wr-orange') && !html.includes('wr-violet'));
  assert.ok(!/蓝区|橙区|紫区|青区|粉区|金区|靛区|绿区/.test(text));
  assert.equal(plain(view.cards[0].title), 'A、B中恰有 1 颗雷');
  assert.equal(plain(view.cards[1].title), 'C、B中至多有 1 颗雷');
  assert.equal(plain(view.cards[2].title), 'B为空');
  assert.equal(plain(view.cards[3].title), 'A是雷');
  const cards = view.cards.map(card => plain(card.text));
  assert.ok(text.includes('盘面显示读数为 1'));
  assert.ok(cards[0].includes('当前未知格是 A、B；所以 A、B中恰有 1 颗雷'));
  assert.ok(cards[1].startsWith('[D] 每颗雷上下左右恰好挨着一颗雷'));
  assert.ok(cards[1].includes('已知D是雷。C挨着已知雷D，C、B不能同时是雷，否则C会挨着两颗雷。所以C、B中至多有 1 颗雷。'));
  assert.ok(!cards[1].includes('只能与') && !cards[1].includes('C已是雷'));
  assert.ok(cards[2].includes('由线索 ①（大十字线规则），A、B中恰有 1 颗雷，所以A、B中至多有 1 颗雷。'));
  assert.ok(cards[2].includes('已知D是雷，C挨着已知雷D，C、B不能同时是雷，否则C会挨着两颗雷，所以C、B中至多有 1 颗雷。'));
  assert.ok(cards[2].includes('候选A与B同在A、B这个至多一颗雷的组里，因此候选A不能与B同时是雷。'));
  assert.ok(cards[2].includes('候选C与B同在C、B这个至多一颗雷的组里，因此候选C不能与B同时是雷。'));
  assert.ok(cards[2].includes('每颗雷都必须有一个上下左右相邻的雷搭档；B的所有可能搭档都不能与它同时是雷，所以B为空。'));
  assert.equal(cards[3], '由第 3 步，B为空；线索 ① 在 A、B 中恰有 1 颗雷，这一颗雷只能在 A，所以 A是雷。');
  assert.ok(!text.includes('B为空时') && !text.includes('时，A是雷'));
  assert.ok(!text.includes('如果') && !text.includes('假设') && !text.includes('反证') && !text.includes('联立后必然'));
  assert.ok(html.includes('plocal-clue-source') && html.includes('pd-domino-known-mine-contact') &&
    html.includes('pd-domino-partner-cover') && html.includes('plocal-count-fill'));
  assert.ok(html.includes('plocal-mixed-d'));
  checks++;

  const audit = Audit.auditProof(input, result);
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert.equal(audit.renderedCardCount, 4);
  assert.equal(audit.needsHumanReview, true);
  assert.ok(audit.flags.includes('formal-verified'));
  assert.ok(audit.flags.includes('evidence-boundary-verified'));
  assert.deepEqual(audit.unmet, []);
  checks++;

  // Reversed evidence still preserves the real clue index 0 and public replay.
  const reversed = P.proveHint(fx.reversedEvidence);
  assert.equal(reversed.ok, true, reversed.error);
  assert.equal(P.verifyProof(reversed.proof).ok, true);
  assert.equal(reversed.proof.clues[0].evidenceIndex, 0);
  assert.deepEqual(reversed.proof.evidence.map(item => item.kind), ['clue', 'domino']);
  assert.equal(reversed.proof.root.steps[0].args.clue.evidenceIndex, 0);
  assert.ok(P.renderProofText(reversed.proof, fx.reversedEvidence).includes('A、B中恰有 1 颗雷'));
  checks++;

  // Necessity: delete either rule or flip the target; real P.proveHint fails.
  for (const mutation of ['removeDomino', 'removeX', 'oppositeTarget']) {
    const negative = P.proveHint(fx.mutations[mutation], { ms: 800, work: 35000, checks: 1400 });
    assert.equal(negative.ok, false, `${fx.name}.${mutation} must not prove target`);
  }

  // Scope/authorization/hidden metadata entry boundaries.
  const localErrorCases = [
    ['explicitTrueWithoutEvidence', 'LOCAL_RULE_SCOPE_CONFLICT'],
    ['explicitFalseWithEvidence', 'LOCAL_RULE_SCOPE_CONFLICT'],
    ['dominoInClueRule', 'LOCAL_RULE_SCOPE_CONFLICT'],
    ['globalSwitch', 'LOCAL_RULE_SCOPE_CONFLICT'],
    ['totalEvidence', 'UNSUPPORTED_LOCAL_EVIDENCE'],
    ['hiddenTruth', 'HIDDEN_FIELD_REJECTED'],
    ['hiddenSolutionSummary', 'HIDDEN_FIELD_REJECTED'],
    ['hiddenClueRows', 'HIDDEN_FIELD_REJECTED'],
    ['hiddenProofBoard', 'HIDDEN_FIELD_REJECTED'],
  ];
  for (const [name, code] of localErrorCases) {
    let error = null;
    try { Local.compileLocalEvidence(fx.mutations[name]); } catch (caught) { error = caught; }
    assert.ok(error, `${fx.name}.${name} must reject`);
    assert.equal(error.code, code, `${fx.name}.${name}: expected ${code}, got ${error.code}`);
  }
  {
    const missingRule = clone(input);
    delete missingRule.evidence[1].rule;
    missingRule.mixed = true;
    const rejected = P.proveHint(missingRule);
    assert.equal(rejected.ok, false);
    assert.ok(String(rejected.error).includes('LOCAL_RULE_MISSING'));
  }
  {
    const wrongScope = clone(input);
    wrongScope.evidence[1].rule.scope = 'board';
    const rejected = P.proveHint(wrongScope);
    assert.equal(rejected.ok, false);
    assert.ok(String(rejected.error).includes('LOCAL_RULE_SCOPE_CONFLICT'));
  }
  checks++;

  // Proof tamper boundaries: metadata, top-level D, source/rule rewrite,
  // forged safe, removed premise, hidden fields.
  const tamperCases = [
    ['missing domino flag', p => { delete p.domino; }],
    ['false domino flag', p => { p.domino = false; }],
    ['evidence D removed', p => { p.evidence = [clone(p.evidence[1])]; }],
    ['clue source rewritten', p => { p.clues[0].source = { tampered: true }; }],
    ['evidence source rewritten', p => { p.evidence[1].source = { tampered: true }; }],
    ['step source rewritten', p => { p.root.steps[0].args.clue.source = { tampered: true }; }],
    ['step rule rewritten', p => { p.root.steps[0].args.clue.rule = { scope: 'clue', code: 'V' }; }],
    ['forged safe cell', p => { p.root.steps[2].claims[0].prop.body.cell = 4; }],
    ['removed cover premise', p => { p.root.steps[2].premises = [p.root.steps[2].premises[0]]; }],
    ['source claim changed', p => { p.root.steps[0].claims[0].prop.body.value = 0; }],
    ['fill conclusion changed', p => {
      if (p.root.steps[3].kind === 'derive') p.root.steps[3].conclusions[0].val = 0;
      else p.root.steps[3].claims[0].prop.body.val = 0;
    }],
    ['hidden truth in proof', p => { p.truth = [[0, 1, 0, 0]]; }],
    ['hidden proofBoard in proof', p => { p.proofBoard = p.rows.slice(); }],
    ['global multi metadata', p => { p.multi = true; }],
  ];
  for (const [name, mutate] of tamperCases) {
    const tampered = clone(proof);
    mutate(tampered);
    assert.equal(P.verifyProof(tampered).ok, false, `${fx.name}: verify must reject ${name}`);
  }
  {
    const forged = clone(proof);
    forged.root.steps.splice(1, 2);
    assert.equal(P.verifyProof(forged).ok, false);
  }
  for (const [name, mutate] of [
    ['metadata claims', p => { p.metadata = { claims: [] }; }],
    ['argument claims', p => { p.root.steps[0].args.claims = []; }],
    ['nested claim claims', p => { p.root.steps[0].claims[0].prop.claims = []; }],
    ['derive claims', p => { p.root.steps[3].claims = []; }],
  ]) {
    const tampered = clone(proof);
    mutate(tampered);
    assert.throws(() => P.renderProofText(tampered, input), /图卡/, name);
    assert.throws(() => P.renderProofHtml(tampered, input), /图卡/, `${name} html`);
  }
  assert.throws(() => P.renderProofText(proof, { ...input, target: { ...input.target, value: 0 } }), /图卡/);
  assert.throws(() => P.renderProofHtml(proof, {
    ...input, rows: input.rows.map((row, i) => i === input.N - 1 ? row.slice(0, -1) + '.' : row),
  }), /图卡/);
  assert.throws(() => P.renderProofText(proof, {
    ...input, evidence: [fx.domino, { ...fx.xClue, source: { tampered: true } }],
  }), /图卡/);
  assert.throws(() => P.renderProofText(proof, { ...input, evidence: [fx.xClue] }), /图卡/);
  checks++;
  console.log(`PASS ${fx.name}: 4-step direct, public verify/render/Audit, ${Date.now() - started}ms`);
}

// Old D-only public path stays stable and direct.
{
  const input = { N: 4, rows: ['F.??', '..??', '?1??', '????'],
    evidence: [{ kind: 'domino' }], target: { cell: 5, value: 0 } };
  const result = P.proveHint(input);
  assert.equal(result.ok, true, result.error);
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.root.steps[0].rule.type, 'domino-reverse-shared-partner-safe');
  assert.equal(P.verifyProof(result.proof).ok, true);
  assert.ok(P.renderProofText(result.proof, input).includes('必为空'));
  assert.equal(P.proveHint({ ...input, target: { cell: 1, value: 1 } }).ok, false);
  console.log('PASS old D-only direct path stable');
}
console.log(`PASS test_global_local_clue_rules: ${checks} checks · real P.proveHint · 2 fixtures · public verify/Text/Html/Audit`);
