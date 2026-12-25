'use strict';

/*
 * Research/support checks for normal:E:5x5/[E]5x5-10-11045@r4 and the
 * standalone eye-visible-length relation module.
 *
 * The pattern fixtures use the production Prover. This file additionally
 * checks theory negation, min/max difference consumption, strengthening by
 * published length facts, derived-safe intervals in reads, and the view.
 * It never registers or mutates shared production.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const Prover = require('../prover.js');
const Audit = require('../scan_proof_audit.js');
const Core = require('../proof_core.js');
const State = require('../proof_state.js');
const Composition = require('../proof_composition.js');
const Certificate = require('../proof_certificate.js');
const Relation = require('../proof_eye_visible_relation.js');
const RelationView = require('../proof_eye_visible_relation_view.js');

const SOURCE =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/E-5/hints.jsonl';
const EXPECTED_ID = 'normal:E:5x5/[E]5x5-10-11045@r4';
const record = JSON.parse(
  fs.readFileSync(SOURCE, 'utf8').split(/\r?\n/).filter(Boolean)[4]);
assert.equal(record.id, EXPECTED_ID);
const ORIGINAL = record.proverInput;

const PROMOTION = Object.freeze({
  N: 7,
  rows: [
    '??.????',
    '..8..F.',
    '???????',
    '???????',
    '?F5....',
    '??.????',
    '??.????',
  ],
  target: { cell: 8, value: 0 },
  evidence: [
    { kind: 'clue', cell: 9, value: 8, e: true },
    { kind: 'clue', cell: 30, value: 5, e: true },
  ],
  e: true,
});

const TRANSPOSED = Object.freeze({
  N: 5,
  rows: ['..2..', '..F..', '.75..', '.7?..', '....4'],
  target: { cell: 6, value: 0 },
  evidence: [
    { kind: 'clue', cell: 11, value: 7, e: true },
    { kind: 'clue', cell: 12, value: 5, e: true },
  ],
  e: true,
});

const NEGATIVE_DELTA = Object.freeze({
  N: 5,
  rows: ['....4', '.....', '2F5?.', '..77.', '.....'],
  target: { cell: 16, value: 0 },
  evidence: [
    { kind: 'clue', cell: 12, value: 5, e: true },
    { kind: 'clue', cell: 17, value: 7, e: true },
  ],
  e: true,
});

function contextFromInput(input) {
  const N = input.N;
  const rows = input.rows.slice();
  const facts = Array.from(Core.parseRows(N, rows, false));
  const clues = input.evidence
    .filter(item => item.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  assert.equal(Core.clueEvidenceError(N, rows, facts, clues,
    false, false, false, false, { e: true }), null);
  return {
    N, n: N * N, rows, facts, clues, evidence: input.evidence,
    adj: Core.buildAdj(N), target: { ...input.target },
    e: true, multi: false, liar: false, wall: false,
    cancellation: false, cross: false, p: false, version: 2,
  };
}

function prove(input) {
  const result = Prover.proveHint(structuredClone(input));
  assert.equal(result.ok, true, result.error || '生产 Prover 未找到证明');
  assert.equal(result.proof?.verified, true);
  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, checked.errors?.join('；'));
  return { result, checked };
}

function expectViewReject(label, proof, trace) {
  assert.throws(
    () => RelationView.render(proof, trace),
    error => error instanceof Error &&
      error.message.startsWith('E 可见长度关系图卡：'),
    label + ' 必须拒绝整条卡链');
}

function remapStepIds(step, delta) {
  const copy = structuredClone(step);
  for (const claim of copy.claims || []) claim.id += delta;
  for (const premise of copy.premises || [])
    if (premise.id !== undefined) premise.id += delta;
  return copy;
}

// Used by the pattern fixtures' standard production find entry.
function findProduction(ctx, initial, target) {
  const result = Prover.proveHint({
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: ctx.clues.map(clue => ({ kind: 'clue', ...clue, e: true })),
    e: true,
  });
  assert.equal(result.ok, true,
    '生产 no-options Prover 尚未接入 E 可见长度关系：' + (result.error || '未知失败'));
  return result.proof.root;
}

function propOf(body) {
  return { theory: Relation.THEORY_DIFFERENCE, body };
}

function lengthPropOf(body) {
  return { theory: Relation.THEORY_LENGTH, body };
}

function testProductionAndView() {
  const { result, checked } = prove(ORIGINAL);
  const ops = checked.trace.steps.map(entry => entry.step.op);
  assert.deepEqual(ops, [
    Relation.OP_DIFFERENCE,
    Relation.OP_LENGTH_LOWER,
    Relation.OP_PREFIX_SAFE,
  ]);
  assert.equal(checked.trace.after[ORIGINAL.target.cell], 0);
  assert.equal(Certificate.directGoalSteps(
    checked.trace, contextFromInput(ORIGINAL).target).length, 3);

  const rendered = RelationView.render(result.proof, checked.trace);
  assert.equal(rendered.cards.length, 2,
    '三条原子步骤应折成“方向差”和“目标为空”两张可读卡');
  assert.deepEqual(rendered.items.map(item => item.kind), ['difference', 'length-prefix']);
  assert.match(rendered.cards[0].title, /多看见 2 格/);
  assert.match(rendered.cards[1].title, /为空/);
  assert.match(rendered.text,
    /只看右方：线索 ①最多看见 2 格，线索 ②至少看见 1 格，所以右方线索 ①最多比线索 ②多 1 格/);
  assert.match(rendered.text, /前面的比较表明：两边合计，线索 ①比线索 ②多 2 格/);
  assert.match(rendered.text,
    /右方线索 ①最多比线索 ②多 1 格，合计却多 2 格，其余至少 1 格只能在左方/);
  assert.match(rendered.text,
    /线索 ②在左方至少看见 0 格，而左方线索 ①至少比线索 ②多 1 格，所以线索 ①在左方至少看见 1 格/);
  assert.match(rendered.text,
    /既然能看见至少 1 格，左方紧邻线索的一格就在第一颗雷或盘边之前/);
  assert.match(rendered.text, /A为空。$/);
  assert.doesNotMatch(rendered.text, /如果|扣掉|反证/);
  assert.doesNotMatch(rendered.text, /已发表|下界|前缀|差关系/);
  assert.ok(rendered.html.length > 0);
  assert.equal(rendered.cards[0].scope, 'root');
  assert.equal(rendered.cards[0].role, 'derive');
  assert.equal(rendered.cards[1].scope, 'root');
  assert.equal(rendered.cards[1].role, 'derive');

  // The view independently replays every primitive against entry.before,
  // statement premises and the exact reads emitted by the checker.
  for (const entry of checked.trace.steps) {
    const inspected = RelationView.inspect(result.proof, entry);
    assert.ok(inspected);
    assert.deepEqual(inspected.reads, entry.reads);
  }

  let publicRender;
  try {
    publicRender = {
      ok: true,
      html: Prover.renderProofHtml(result.proof),
      text: Prover.renderProofText(result.proof),
    };
  } catch (error) {
    publicRender = { ok: false, error: error.message };
  }
  const audit = Audit.auditProof(structuredClone(ORIGINAL), result);
  assert.equal(publicRender.ok, true, publicRender.error);
  assert.ok(publicRender.html.length > 0);
  assert.ok(publicRender.text.length > 0);
  assert.equal(audit.renderedCardCount, 2,
    '生产 audit 必须实际数到两张卡');
  return { ops, cards: rendered.cards.length, publicRender, audit };
}

function testStrictViewRejections() {
  const { result, checked } = prove(ORIGINAL);
  const proof = result.proof, trace = checked.trace;

  expectViewReject('步骤数组子集', proof, trace.steps.slice(0, 2));
  expectViewReject('trace.steps 子集', proof,
    { ...structuredClone(trace), steps: trace.steps.slice(0, 2) });
  expectViewReject('追加 trace 步骤', proof,
    { ...structuredClone(trace), steps: [...trace.steps, trace.steps[2]] });

  const wrongScope = structuredClone(trace);
  wrongScope.scope = 'root/other';
  expectViewReject('trace scope 被改', proof, wrongScope);
  const wrongImports = structuredClone(trace);
  wrongImports.imports = [{ kind: 'prop', scope: 'root', id: 1 }];
  expectViewReject('trace imports 非空', proof, wrongImports);
  const wrongAssumptions = structuredClone(trace);
  wrongAssumptions.assumptions = [{ kind: 'cell', cell: 0, val: 0 }];
  expectViewReject('trace assumptions 非空', proof, wrongAssumptions);
  const wrongChildren = structuredClone(trace);
  wrongChildren.steps[0].children = [{ value: 0, status: 'proved' }];
  expectViewReject('trace step children 非空', proof, wrongChildren);
  const wrongStep = structuredClone(trace);
  wrongStep.steps[1].step.args.direction = 3;
  expectViewReject('trace step 与 root 不一致', proof, wrongStep);

  const badRootScope = structuredClone(proof);
  badRootScope.root.scope = 'other';
  expectViewReject('根 scope 非 root', badRootScope, undefined);
  const badImports = structuredClone(proof);
  badImports.root.imports = [{ kind: 'prop', scope: 'root', id: 1 }];
  expectViewReject('根 imports 非空', badImports, undefined);
  const badAssumptions = structuredClone(proof);
  badAssumptions.root.assumptions = [{ kind: 'cell', cell: 0, val: 0 }];
  expectViewReject('根 assumptions 非空', badAssumptions, undefined);
  const badChildren = structuredClone(proof);
  badChildren.root.steps[0].children = [{}];
  expectViewReject('根 step children 非空', badChildren, undefined);
  const badSourcePrefix = structuredClone(proof);
  badSourcePrefix.root.steps[1].premises = [];
  expectViewReject('source 前缀被切断', badSourcePrefix, undefined);

  // This proof is formally valid, but its first checked step is an existing E
  // primitive that this relation view does not explain. A filtering renderer
  // would silently drop it and still show two cards.
  const extraUnhandled = structuredClone(proof);
  extraUnhandled.rows[0] = '6....';
  extraUnhandled.facts = Array.from(Core.parseRows(5, extraUnhandled.rows, false));
  extraUnhandled.clues.push({ cell: 0, value: 6 });
  const existingPrefix = {
    kind: 'operator', op: 'bool.eye-visible-prefix-safe',
    args: { clue: { cell: 0, value: 6 } }, premises: [],
    claims: [
      { id: 1, prop: { theory: 'bool', body: { cell: 1, val: 0 } } },
      { id: 2, prop: { theory: 'bool', body: { cell: 5, val: 0 } } },
    ],
    children: [],
  };
  extraUnhandled.root.steps = [
    existingPrefix,
    ...extraUnhandled.root.steps.map(step => remapStepIds(step, 2)),
  ];
  const extraUnhandledChecked = Certificate.verifyProof(extraUnhandled);
  assert.equal(extraUnhandledChecked.ok, true,
    extraUnhandledChecked.errors?.join('；'));
  expectViewReject('有效但未解释的额外步骤',
    extraUnhandled, extraUnhandledChecked.trace);

  // A different valid extra step uses one of this view's own primitives, but
  // is published after the target and is not an ancestor of the target.
  const extraUnused = structuredClone(proof);
  extraUnused.rows[1] = '6.77.';
  extraUnused.facts = Array.from(Core.parseRows(5, extraUnused.rows, false));
  extraUnused.clues.unshift({ cell: 5, value: 6 });
  extraUnused.root.steps.push({
    kind: 'operator', op: Relation.OP_DIFFERENCE,
    args: { first: { cell: 5, value: 6 }, second: { cell: 7, value: 7 } },
    premises: [],
    claims: [{
      id: 4,
      prop: propOf({
        positive: [
          { clue: { cell: 5, value: 6 }, direction: 0 },
          { clue: { cell: 5, value: 6 }, direction: 2 },
        ],
        negative: [
          { clue: { cell: 7, value: 7 }, direction: 0 },
          { clue: { cell: 7, value: 7 }, direction: 2 },
        ],
        side: 'exact', value: -1,
      }),
    }],
    children: [],
  });
  const extraUnusedChecked = Certificate.verifyProof(extraUnused);
  assert.equal(extraUnusedChecked.ok, true,
    extraUnusedChecked.errors?.join('；'));
  assert.equal(Certificate.directGoalSteps(
    extraUnusedChecked.trace, extraUnused.target).length, 3);
  expectViewReject('不参与目标推导的额外关系步骤',
    extraUnused, extraUnusedChecked.trace);
}

function testTheoryNegation() {
  const ctx = contextFromInput(ORIGINAL);
  const snapshot = {
    st: Array.from(ctx.facts), facts: [], scope: 'root', version: 2,
  };
  const rayA = { clue: { cell: 7, value: 7 }, direction: 1 };
  const rayB = { clue: { cell: 12, value: 5 }, direction: 1 };
  const exact = {
    positive: [
      { clue: { cell: 7, value: 7 }, direction: 1 },
      { clue: { cell: 7, value: 7 }, direction: 3 },
    ],
    negative: [
      { clue: { cell: 12, value: 5 }, direction: 1 },
      { clue: { cell: 12, value: 5 }, direction: 3 },
    ],
    side: 'exact', value: 2,
  };
  const exactProp = propOf(exact);
  const negated = Composition.negate(exactProp, snapshot, ctx);
  assert.deepEqual(negated.map(group =>
    group.map(prop => [prop.body.side, prop.body.value]).sort()), [
    [['max', 1]],
    [['min', 3]],
  ]);
  assert.deepEqual(
    Composition.negate(propOf({ ...exact, side: 'min', value: 2 }),
      snapshot, ctx).map(group =>
      group.map(prop => [prop.body.side, prop.body.value])),
    [[['max', 1]]]);
  assert.deepEqual(
    Composition.negate(propOf({ ...exact, side: 'max', value: 2 }),
      snapshot, ctx).map(group =>
      group.map(prop => [prop.body.side, prop.body.value])),
    [[['min', 3]]]);

  const swapped = Relation.normalizeDifferenceBody({
    positive: exact.negative, negative: exact.positive,
    side: 'exact', value: -2,
  }, snapshot, ctx);
  assert.deepEqual(swapped, exact);
  const swappedMin = Relation.normalizeDifferenceBody({
    positive: exact.negative, negative: exact.positive,
    side: 'min', value: -2,
  }, snapshot, ctx);
  assert.equal(swappedMin.side, 'max');
  assert.equal(swappedMin.value, 2);

  const lengthMin = lengthPropOf({ ray: rayA, side: 'min', value: 1 });
  assert.deepEqual(
    Composition.negate(lengthMin, snapshot, ctx).map(group =>
      [group[0].body.side, group[0].body.value]),
    [['max', 0]]);
  assert.deepEqual(
    Composition.negate(lengthPropOf({ ray: rayA, side: 'max', value: 1 }),
      snapshot, ctx).map(group =>
      [group[0].body.side, group[0].body.value]),
    [['min', 2]]);
  assert.deepEqual(
    Composition.negate(lengthPropOf({ ray: rayA, side: 'exact', value: 1 }),
      snapshot, ctx).map(group =>
      [group[0].body.side, group[0].body.value]),
    [['max', 0], ['min', 2]]);
  assert.equal(Composition.split(lengthMin, snapshot, ctx), null,
    '可见长度关系只做直接证明，不提供分类拆分');

  // The immediate known mine on clue 12's left ray determines exact length 0
  // without requiring every unrelated board cell to be assigned.
  assert.equal(Relation.holdsLength({
    ray: { clue: { cell: 12, value: 5 }, direction: 1 },
    side: 'exact', value: 0,
  }, snapshot, ctx), true);
  assert.equal(Relation.holdsDifference(exact, snapshot, ctx), true);
  assert.equal(Relation.holdsDifference({ ...exact, value: 1 }, snapshot, ctx), false);

  // Reversing the clue arguments still normalizes to the same positive/negative
  // fact, while the public signed readings follow that normalized fact.
  const reversedClaim = { id: 2, prop: exactProp };
  const reversedStep = {
    kind: 'operator', op: Relation.OP_DIFFERENCE,
    args: {
      first: { cell: 12, value: 5 },
      second: { cell: 7, value: 7 },
    },
    premises: [], claims: [reversedClaim], children: [],
  };
  const reversed = Relation.inspectDifference(ctx, snapshot, {
    step: reversedStep,
    claims: [reversedClaim],
    premises: [],
  });
  assert.ok(reversed);
  assert.deepEqual(
    reversed.reads.filter(read => read.kind === 'clue-reading')
      .map(read => [read.cell, read.sign]),
    [[7, 1], [12, -1]]);
  return { rayA, rayB, exact, exactProp, snapshot, ctx };
}

function testMinMaxConsumers(base) {
  const { ctx, snapshot, exact, exactProp, rayA } = base;
  const otherA = { clue: { cell: 7, value: 7 }, direction: 3 };
  const exactLower = Relation.deriveLengthLower(
    ctx, snapshot, exact, rayA, []);
  assert.equal(exactLower.lower, 1);

  // The consumer takes the published relation as its constraint. A weaker min
  // bound can still be positive or can fail to reach a positive prefix; it is
  // not replaced by re-reading the current exact clue difference.
  assert.equal(Relation.deriveLengthLower(
    ctx, snapshot, { ...exact, side: 'min', value: 2 }, rayA, []).lower, 1);
  assert.equal(Relation.deriveLengthLower(
    ctx, snapshot, { ...exact, side: 'min', value: 1 }, rayA, []).lower, 0);
  assert.equal(Relation.deriveLengthLower(
    ctx, snapshot, { ...exact, side: 'max', value: 2 }, rayA, []), null);

  // A published max bound on the same clue's opposite ray strengthens the
  // target lower bound from 1 to 2.
  const priorMax = {
    ray: otherA, side: 'max', value: 1,
  };
  const strengthened = Relation.deriveLengthLower(
    ctx, snapshot, exact, rayA, [priorMax]);
  assert.equal(strengthened.lower, 2);
  assert.equal(Relation.deriveLengthLower(ctx, snapshot, exact, rayA, [{
    ray: { clue: { cell: 7, value: 7 }, direction: 0 },
    side: 'max', value: 0,
  }]), null, 'length 前提必须属于该差关系的四条方向');
  const priorProp = lengthPropOf(priorMax);
  const claimMin2 = {
    id: 3, prop: lengthPropOf({ ray: rayA, side: 'min', value: 2 }),
  };
  const step = {
    kind: 'operator',
    op: Relation.OP_LENGTH_LOWER,
    args: { clue: rayA.clue, direction: rayA.direction },
    premises: [
      { kind: 'prop', scope: 'root', id: 1 },
      { kind: 'prop', scope: 'root', id: 2 },
    ],
    claims: [claimMin2],
    children: [],
  };
  const checked = Relation.inspectLengthLower(ctx, snapshot, {
    step,
    claims: [claimMin2],
    premises: [
      { ref: step.premises[0], prop: exactProp, fact: null },
      { ref: step.premises[1], prop: priorProp, fact: null },
    ],
  });
  assert.ok(checked, '已发表 length max 应能加强对侧目标射线的正下界');
  const withoutPrior = Relation.inspectLengthLower(ctx, snapshot, {
    ...{
      step: { ...step, premises: [step.premises[0]] },
      claims: [claimMin2],
    },
    premises: [{ ref: step.premises[0], prop: exactProp, fact: null }],
  });
  assert.equal(withoutPrior, null,
    '没有先前 max 事实时，同一 min2 声明必须被拒绝');

  // Negative-difference target: side=max suppresses D from above and gives a
  // lower bound on a negative-side ray. The exact -2 board is the reflected
  // fixture, whose production chain is checked separately.
  const flippedCtx = contextFromInput(NEGATIVE_DELTA);
  const flippedSnap = {
    st: Array.from(flippedCtx.facts), facts: [], scope: 'root', version: 2,
  };
  const flippedProof = prove(NEGATIVE_DELTA).checked;
  const flippedBody = flippedProof.trace.steps[0].facts[0]
    .content.body;
  assert.equal(flippedBody.value, -2);
  const negativeTarget = { clue: { cell: 17, value: 7 }, direction: 1 };
  assert.equal(Relation.deriveLengthLower(
    flippedCtx, flippedSnap, flippedBody, negativeTarget, []).lower, 1);
  assert.equal(Relation.deriveLengthLower(
    flippedCtx, flippedSnap, { ...flippedBody, side: 'max', value: -2 },
    negativeTarget, []).lower, 1);
  assert.equal(Relation.deriveLengthLower(
    flippedCtx, flippedSnap, { ...flippedBody, side: 'max', value: -1 },
    negativeTarget, []).lower, 0);
  assert.equal(Relation.deriveLengthLower(
    flippedCtx, flippedSnap, { ...flippedBody, side: 'min', value: -2 },
    negativeTarget, []), null);
}

function testRealMinMaxComposition() {
  const runtime = Certificate.createRuntime(Composition.registry);
  const seed = (input, props) => {
    const ctx = contextFromInput(input);
    const root = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
    const state = State.forkState(
      root,
      props.map(prop => ({ kind: 'prop', prop })),
      { scope: 'root', imports: [] });
    assert.ok(state, '应能在真实作用域中放置已校验性质');
    return { ctx, state };
  };
  const candidatesFor = (ctx, state, cell, direction) => {
    const all = [...Relation.generateLengthLower(ctx, State.snapshot(state))];
    for (const step of all)
      assert.ok(runtime.inspectOperator(ctx, state, step),
        'generator 不得发布 checker 拒绝的候选');
    return {
      all,
      target: all.find(step =>
        step.args.clue.cell === cell && step.args.direction === direction),
    };
  };
  const manualMin = (clue, direction) => ({
    kind: 'operator', op: Relation.OP_LENGTH_LOWER,
    args: { clue: { ...clue }, direction },
    premises: [{ kind: 'prop', scope: 'root', id: 1 }],
    claims: [{
      id: 2,
      prop: lengthPropOf({
        ray: { clue: { ...clue }, direction }, side: 'min', value: 1,
      }),
    }],
    children: [],
  });

  const exactPositive = {
    positive: [
      { clue: { cell: 7, value: 7 }, direction: 1 },
      { clue: { cell: 7, value: 7 }, direction: 3 },
    ],
    negative: [
      { clue: { cell: 12, value: 5 }, direction: 1 },
      { clue: { cell: 12, value: 5 }, direction: 3 },
    ],
    side: 'exact', value: 2,
  };
  const minDifference = {
    ...exactPositive, side: 'min', value: 1,
  };
  const priorLengthMax = {
    ray: { clue: { cell: 7, value: 7 }, direction: 3 },
    side: 'max', value: 1,
  };

  // The published minimum is 1 although the current signed clue-reading
  // difference is 2. Together with a previously published opposite-ray max 1
  // it lowers the target ray to at least 1; a consumer that rechecks equality
  // against the raw reading difference would reject this real state.
  const minOnly = seed(ORIGINAL, [propOf(minDifference)]);
  assert.equal(
    candidatesFor(minOnly.ctx, minOnly.state, 7, 1).target, undefined,
    '没有先前 length max 时，min=1 不足以压出正下界');
  assert.equal(runtime.inspectOperator(
    minOnly.ctx, minOnly.state, manualMin({ cell: 7, value: 7 }, 1)), null);

  const positive = seed(ORIGINAL, [
    propOf(minDifference), lengthPropOf(priorLengthMax),
  ]);
  const positiveGenerated = candidatesFor(positive.ctx, positive.state, 7, 1);
  assert.ok(positiveGenerated.target,
    'min 差事实应给 positive 目标射线下界，并接受已发表 length max 加强');
  assert.deepEqual(positiveGenerated.target.premises.map(ref => ref.id), [1, 2]);
  assert.equal(positiveGenerated.target.claims[0].prop.body.side, 'min');
  assert.equal(positiveGenerated.target.claims[0].prop.body.value, 1);
  const positiveEffect = runtime.inspectOperator(
    positive.ctx, positive.state, positiveGenerated.target);
  assert.ok(positiveEffect, '真实 min 差事实必须经公共 runtime 重放');
  assert.deepEqual(
    positiveEffect.reads.filter(read => read.kind === 'clue-reading')
      .map(read => [read.cell, read.sign]),
    [[7, 1], [12, -1]]);
  const positiveLengthState = State.commitChecked(positive.state, positiveEffect);
  assert.ok(positiveLengthState, '已检查的 length min 应提交到真实状态');
  const positivePrefix = commitGenerated(
    positive.ctx, positiveLengthState,
    Relation.generateLengthPrefix(positive.ctx, State.snapshot(positiveLengthState)),
    step => step.claims.some(claim => claim.prop.body.cell === 6));
  assert.ok(positivePrefix, '真实状态中的 length min 应继续推出安全前缀');
  assert.equal(State.snapshot(positivePrefix.state).st[6], 0);

  // A max difference constrains only the negative-side target. It must neither
  // generate nor validate a positive-side lower bound.
  const positiveMax = seed(ORIGINAL, [
    propOf({ ...exactPositive, side: 'max', value: 2 }),
  ]);
  assert.equal(
    candidatesFor(positiveMax.ctx, positiveMax.state, 7, 1).target, undefined,
    'max 差不得给 positive 生成下界');
  assert.equal(runtime.inspectOperator(
    positiveMax.ctx, positiveMax.state,
    manualMin({ cell: 7, value: 7 }, 1)), null,
  'max 差不得通过 positive 目标检查');

  // Change the negative fixture's raw reading difference from -2 to -3 while
  // publishing a genuine max -2. The target bound is then 1 without equalling
  // the raw reading difference.
  const unequalNegative = structuredClone(NEGATIVE_DELTA);
  unequalNegative.rows[3] = '..87.';
  unequalNegative.evidence = unequalNegative.evidence.map(item =>
    item.cell === 17 ? { ...item, value: 8 } : item);
  const exactNegative = {
    positive: [
      { clue: { cell: 12, value: 5 }, direction: 1 },
      { clue: { cell: 12, value: 5 }, direction: 3 },
    ],
    negative: [
      { clue: { cell: 17, value: 8 }, direction: 1 },
      { clue: { cell: 17, value: 8 }, direction: 3 },
    ],
    side: 'exact', value: -3,
  };
  const negative = seed(unequalNegative, [
    propOf({ ...exactNegative, side: 'max', value: -2 }),
  ]);
  const negativeGenerated = candidatesFor(negative.ctx, negative.state, 17, 1);
  assert.ok(negativeGenerated.target,
    'max 差事实应给 negative 目标射线下界，且不得重查原始读数差等值');
  assert.equal(negativeGenerated.target.claims[0].prop.body.value, 1);
  const negativeEffect = runtime.inspectOperator(
    negative.ctx, negative.state, negativeGenerated.target);
  assert.ok(negativeEffect);
  const negativeLengthState = State.commitChecked(negative.state, negativeEffect);
  assert.ok(negativeLengthState);
  const negativePrefix = commitGenerated(
    negative.ctx, negativeLengthState,
    Relation.generateLengthPrefix(negative.ctx, State.snapshot(negativeLengthState)),
    step => step.claims.some(claim => claim.prop.body.cell === 16));
  assert.ok(negativePrefix);
  assert.equal(State.snapshot(negativePrefix.state).st[16], 0);

  // Conversely, a min difference cannot yield a lower bound on the negative
  // target: D >= -3 does not bound that target from below.
  const negativeMin = seed(unequalNegative, [
    propOf({ ...exactNegative, side: 'min', value: -3 }),
  ]);
  assert.equal(
    candidatesFor(negativeMin.ctx, negativeMin.state, 17, 1).target, undefined,
    'min 差不得给 negative 生成下界');
  assert.equal(runtime.inspectOperator(
    negativeMin.ctx, negativeMin.state,
    manualMin({ cell: 17, value: 8 }, 1)), null,
  'min 差不得通过 negative 目标检查');

  return {
    positiveGenerated: positiveGenerated.target,
    negativeGenerated: negativeGenerated.target,
    positivePrefix: positivePrefix.step,
    negativePrefix: negativePrefix.step,
  };
}

function testPrefixConsumesOnlyLengthFacts(base) {
  const { ctx, snapshot, exactProp, rayA } = base;
  const lengthMin = lengthPropOf({ ray: rayA, side: 'min', value: 1 });
  const claim = { id: 2, prop: { theory: 'bool', body: { cell: 6, val: 0 } } };
  const step = {
    kind: 'operator', op: Relation.OP_PREFIX_SAFE,
    args: { clue: rayA.clue },
    premises: [{ kind: 'prop', scope: 'root', id: 1 }],
    claims: [claim], children: [],
  };
  const checked = Relation.inspectLengthPrefix(ctx, snapshot, {
    step, claims: [claim],
    premises: [{ ref: step.premises[0], prop: lengthMin, fact: null }],
  });
  assert.ok(checked);
  assert.deepEqual(checked.reads, [{
    cell: 6, val: -1, kind: 'length-prefix',
    rayDirection: 1, lowerBound: 1,
  }]);
  assert.equal(Relation.inspectLengthPrefix(ctx, snapshot, {
    step, claims: [claim],
    premises: [{ ref: step.premises[0], prop: exactProp, fact: null }],
  }), null, 'prefix checker 不得直接消费 difference');
  const maxOnly = lengthPropOf({ ray: rayA, side: 'max', value: 2 });
  assert.equal(Relation.inspectLengthPrefix(ctx, snapshot, {
    step, claims: [claim],
    premises: [{ ref: step.premises[0], prop: maxOnly, fact: null }],
  }), null, 'prefix checker 只由正 min/exact 长度推出安全前缀');

  const mixedStep = {
    ...step,
    premises: [
      ...step.premises,
      { kind: 'prop', scope: 'root', id: 2 },
    ],
  };
  assert.equal(Relation.inspectLengthPrefix(ctx, snapshot, {
    step: mixedStep, claims: [claim],
    premises: [
      { ref: step.premises[0], prop: lengthMin, fact: null },
      { ref: mixedStep.premises[1], prop: maxOnly, fact: null },
    ],
  }), null, 'prefix checker 不得夹带不参与的 max 前提');
}

function commitGenerated(ctx, state, iterator, choose) {
  for (const step of iterator) {
    if (choose && !choose(step)) continue;
    const effect = Certificate.createRuntime(Composition.registry)
      .inspectOperator(ctx, state, step);
    if (!effect) continue;
    const next = State.commitChecked(state, effect);
    if (next) return { state: next, step };
  }
  return null;
}

function testDerivedSafeInterval() {
  // Add an authorised clue at cell 5 whose reading is realised by an original
  // minimal-evidence model. Before prefix derives cell 6 safe, the pair (5,7)
  // is not a common-safe row run. After that exact prefix step it is.
  const withThird = structuredClone(ORIGINAL);
  withThird.rows[1] = '6.77.';
  withThird.evidence = [
    { kind: 'clue', cell: 5, value: 6, e: true },
    ...withThird.evidence,
  ];
  const ctx = contextFromInput(withThird);
  const runtime = Certificate.createRuntime(Composition.registry);
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });

  let snapshot = State.snapshot(state);
  const first = commitGenerated(ctx, state,
    Relation.generateDifference(ctx, snapshot), step =>
      step.args.first.cell === 7 && step.args.second.cell === 12);
  assert.ok(first, '7/12 的公共安全列应发布差事实');
  state = first.state;

  snapshot = State.snapshot(state);
  const length = commitGenerated(ctx, state,
    Relation.generateLengthLower(ctx, snapshot));
  assert.ok(length, '差事实应发布正长度下界');
  state = length.state;

  snapshot = State.snapshot(state);
  const prefix = commitGenerated(ctx, state,
    Relation.generateLengthPrefix(ctx, snapshot), step =>
      step.claims.some(claim => claim.prop.body.cell === 6));
  assert.ok(prefix, '长度下界应通过专有 prefix 推出格 6');
  state = prefix.state;
  snapshot = State.snapshot(state);
  assert.equal(snapshot.st[6], 0);

  const later = commitGenerated(ctx, state,
    Relation.generateDifference(ctx, snapshot), step =>
      step.args.first.cell === 5 && step.args.second.cell === 7);
  assert.ok(later, '前一步推出的格 6 应使 5/7 成为同一连续安全行段');
  const effect = runtime.inspectOperator(ctx, state, later.step);
  assert.ok(effect);
  const safeRead = effect.reads.find(read =>
    read.cell === 6 && read.kind === 'interval-safe' &&
    read.interval === 'common-axis');
  assert.ok(safeRead, '后一步 reads 必须把格 6 记录为当前已知安全间隔');
  assert.equal(safeRead.val, 0);
  assert.equal(state !== null && State.snapshot(
    State.commitChecked(state, effect)).st[6], 0);
  return { before: first.step, length: length.step, prefix: prefix.step,
    after: later.step, safeRead };
}

function testPromotions() {
  const promotion = prove(PROMOTION);
  assert.deepEqual(promotion.checked.trace.steps.map(entry => entry.step.op), [
    Relation.OP_DIFFERENCE,
    Relation.OP_LENGTH_LOWER,
    Relation.OP_PREFIX_SAFE,
  ]);
  assert.equal(promotion.checked.trace.after[8], 0);
  const promotionRendered =
    RelationView.render(promotion.result.proof, promotion.checked.trace);
  assert.equal(promotionRendered.cards.length, 2);

  const transposed = prove(TRANSPOSED);
  assert.deepEqual(transposed.checked.trace.steps.map(entry => entry.step.op), [
    Relation.OP_DIFFERENCE,
    Relation.OP_LENGTH_LOWER,
    Relation.OP_PREFIX_SAFE,
  ]);
  assert.equal(transposed.checked.trace.after[6], 0);
  const transposedRendered =
    RelationView.render(transposed.result.proof, transposed.checked.trace);
  assert.equal(transposedRendered.cards.length, 2);

  const negative = prove(NEGATIVE_DELTA);
  assert.equal(negative.checked.trace.steps[0].facts[0].content.body.value, -2);
  assert.equal(negative.checked.trace.after[16], 0);
  const negativeRendered =
    RelationView.render(negative.result.proof, negative.checked.trace);
  assert.equal(negativeRendered.cards.length, 2);
  assert.match(negativeRendered.text, /线索 ②比线索 ①多 2 格/);
  for (const rendered of [promotionRendered, transposedRendered, negativeRendered])
    assert.doesNotMatch(rendered.text, /已发表|下界|前缀|差关系|如果|扣掉|反证/);

  const weakened = structuredClone(PROMOTION);
  weakened.rows[1] = '..8....';
  const failed = Prover.proveHint(weakened);
  assert.equal(failed.ok, false,
    '撤去格 12 的已知旗后，右方上限不再压出正长度');
  return { promotion, transposed, negative, weakenedFailed: failed.ok };
}

function main() {
  const production = testProductionAndView();
  testStrictViewRejections();
  const base = testTheoryNegation();
  testMinMaxConsumers(base);
  const composed = testRealMinMaxComposition();
  testPrefixConsumesOnlyLengthFacts(base);
  const derived = testDerivedSafeInterval();
  const promotions = testPromotions();

  console.log(
    `PASS r4 production · no-options Prover verified · ` +
    `${production.ops.join(' → ')} · view ${production.cards} 张卡`);
  console.log('PASS r4 public Render · HTML/文本均由公共入口生成');
  console.log(
    `INFO r4 audit · classification=${production.audit.classification} · ` +
    `renderedCardCount=${production.audit.renderedCardCount} · ` +
    `flags=${production.audit.flags.join(',') || '-'}`);
  console.log(
    'PASS r4 strict View · 完整根 v2 trace；子集、未解释步骤、未用步骤、' +
    'scope/imports/assumptions/children/source 前缀/step 不一致均拒绝整链');
  console.log(
    'PASS r4 theories · difference/length normalize + 真否定 · no split · '
    + 'exact length 在已知雷限定的射线上可成立');
  console.log(
    'PASS r4 min/max consumers · min→positive lower · max→negative lower · '
    + '已有 length max 加强新下界');
  console.log(
    'PASS r4 real composition · seeded min/max difference → generator → ' +
    '公共 runtime inspect/commit → prefix；min≠raw diff 也真实通过，反侧无候选');
  console.log(
    'PASS r4 prefix boundary · 只消费 length min/exact · 拒绝 difference/max-only');
  console.log(
    `PASS r4 derived safe interval · 后一步 reads 记录格 6 val=0 ` +
    `(${derived.safeRead.interval})`);
  console.log(
    'PASS r4 promotions · 7×7 间隔 2/读数差 3 · 转置行轴 · 负差 -2 · '
    + '撤格 12 的旗后生产搜索诚实失败');
  console.log('PASS e5-11045-r4-next · 未修改共享生产文件');
  return { production, composed, derived, promotions };
}

if (require.main === module) main();

module.exports = {
  ORIGINAL,
  PROMOTION,
  TRANSPOSED,
  NEGATIVE_DELTA,
  findProduction,
  contextFromInput,
  main,
};
