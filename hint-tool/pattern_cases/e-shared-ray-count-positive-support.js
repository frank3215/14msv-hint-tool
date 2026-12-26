'use strict';

/*
 * Support checks for the four E shared-ray count-positive atoms.
 *
 * The three pattern fixtures use the production no-options Prover to find the
 * five-step direct certificate. This file only replays public checks, inspects
 * the real cards/HTML/Text, and runs the same-command negative checks:
 *   - A4=4: non-safe cell 24 lies outside clue19's up ray -> transfer rejects;
 *   - delete the count premise -> steps 1-2 still valid, step 3 rejects;
 *   - N8 flag 47 deletion is exercised by check_pattern.js's reject hook.
 */
const assert = require('node:assert/strict');
const Prover = require('../prover.js');
const Core = require('../proof_core.js');
const State = require('../proof_state.js');
const Operators = require('../proof_operators.js');
const Certificate = require('../proof_certificate.js');
const Eye = require('../eye_core.js');
const Relation = require('../proof_eye_visible_relation.js');
const RelationView = require('../proof_eye_visible_relation_view.js');

const EXPECTED_OPS = [
  Relation.OP_UPPER,
  Relation.OP_PREFIX_POSITIVE,
  Relation.OP_UPPER_FROM_POSITIVE,
  Relation.OP_LOWER_READING,
  Relation.OP_PREFIX_SAFE,
];
const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|如果|否则|undefined|NaN|\u0001|\u0002/;

function contextFromInput(input) {
  const N = input.N;
  const rows = input.rows.slice();
  const facts = Array.from(Core.parseRows(N, rows, false));
  const clues = input.evidence.filter(e => e.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  assert.equal(Core.validRows(N, rows, false), true);
  assert.equal(Core.validTarget(input.target, N * N), true);
  assert.equal(Core.clueEvidenceError(N, rows, facts, clues,
    false, false, false, false, { e: true }), null);
  return {
    N, n: N * N, rows, facts, clues, evidence: input.evidence,
    adj: Core.buildAdj(N), target: { ...input.target }, e: true,
    multi: false, liar: false, wall: false, cancellation: false,
    cross: false, p: false, total: null, version: 2,
  };
}

function inputFromContext(ctx, target) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: ctx.clues.map(clue => ({ kind: 'clue', cell: clue.cell, value: clue.value, e: true })),
    e: true,
  };
}

function verifyWitness(N, rows, evidence, mines, targetCell, targetValue, label) {
  const board = Array.from({ length: N * N }, (_, cell) => mines.includes(cell) ? 1 : 0);
  for (const ev of evidence.filter(item => item.kind === 'clue'))
    assert.equal(Eye.clue(board, N, ev.cell), ev.value, label + ': clue reading');
  const facts = Array.from(Core.parseRows(N, rows, false));
  for (let cell = 0; cell < N * N; cell++) {
    if (facts[cell] === 0) assert.equal(board[cell], 0, label + ': known safe cell ' + cell);
    if (facts[cell] === 1) assert.equal(board[cell], 1, label + ': flag cell ' + cell);
  }
  assert.equal(board[targetCell], targetValue, label + ': target value');
}

function a4GuardRejection() {
  const rows = ['....4', '.....', '.....', '...?6', '.....'];
  const input = {
    N: 5, rows: rows.slice(), target: { cell: 16, value: 0 },
    evidence: [
      { kind: 'clue', cell: 4, value: 4, e: true },
      { kind: 'clue', cell: 19, value: 6, e: true },
    ],
    e: true,
  };
  const ctx = contextFromInput(input);
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const upper = [...Relation.generateLengthUpper(ctx, State.snapshot(state))]
    .find(step => step.args.clue.cell === 4 && step.args.direction === 2);
  assert.ok(upper, 'A4=4: production generator must propose clue4 down max');
  assert.equal(upper.claims[0].prop.body.value, 3);
  let effect = Operators.inspectOperator(ctx, state, upper);
  assert.ok(effect, 'A4=4: step1 must be accepted');
  state = State.commitChecked(state, effect);
  assert.ok(state);
  const positive = [...Relation.generateLengthPrefixPositive(ctx, State.snapshot(state))]
    .find(step => step.args.clue.cell === 4 && step.args.direction === 2);
  assert.ok(positive, 'A4=4: production generator must propose count group');
  assert.deepEqual(positive.claims[0].prop.body, {
    cells: [9, 14, 19, 24], side: 'min', value: 1,
  });
  effect = Operators.inspectOperator(ctx, state, positive);
  assert.ok(effect, 'A4=4: step2 must be accepted');
  state = State.commitChecked(state, effect);
  assert.ok(state);
  const transfers = [...Relation.generateLengthUpperFromPositive(ctx, State.snapshot(state))];
  assert.equal(transfers.some(step => step.args.clue.cell === 19 && step.args.direction === 0),
    false, 'A4=4: production generator must not transfer outside non-safe cell 24');
  const wouldBe = {
    kind: 'operator', op: Relation.OP_UPPER_FROM_POSITIVE,
    args: { clue: { cell: 19, value: 6 }, direction: 0 },
    premises: [{ kind: 'prop', scope: 'root', id: positive.claims[0].id }],
    claims: [{
      id: positive.claims[0].id + 1,
      prop: {
        theory: Relation.THEORY_LENGTH,
        body: { ray: { clue: { cell: 19, value: 6 }, direction: 0 }, side: 'max', value: 1 },
      },
    }],
    children: [],
  };
  assert.equal(Operators.inspectOperator(ctx, state, wouldBe), null,
    'A4=4: transfer from non-safe group with outside cell 24 must be rejected');
  verifyWitness(5, rows, input.evidence, [3, 16, 24], 16, 1, 'A4=4 witness');
}

function deleteCountPremiseRejected(input, result) {
  const proof = structuredClone(result.proof);
  const stepIndex = proof.root.steps.findIndex(step => step.op === Relation.OP_UPPER_FROM_POSITIVE);
  assert.ok(stepIndex > 0, 'proof must contain the transfer step');
  const ctx = contextFromInput(input);
  let state = State.createState(ctx, ctx.facts, { scope: proof.root.scope || 'root', version: 2 });
  for (let i = 0; i < stepIndex; i++) {
    const effect = Operators.inspectOperator(ctx, state, proof.root.steps[i]);
    assert.ok(effect, '删除 count 前提前第 ' + (i + 1) + ' 步必须仍有效');
    state = State.commitChecked(state, effect);
    assert.ok(state);
  }
  proof.root.steps[stepIndex].premises = [];
  const bad = Prover.verifyProof(proof);
  assert.equal(bad.ok, false, '删除 count 前提后 verifyProof 必须拒绝');
  const marker = '步骤' + (stepIndex + 1);
  assert.ok((bad.errors || []).some(error => error.includes(marker)),
    '拒绝必须发生在步骤 ' + (stepIndex + 1) + '：' + (bad.errors || []).join('；'));
}

function checkProof(input, result, ctx) {
  assert.equal(result.ok, true, result.error || '默认 proveHint 未找到证明');
  assert.equal(result.proof?.verified, true, 'proof.verified');
  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert.deepEqual(trace.steps.map(entry => entry.step.op), EXPECTED_OPS, '五步原子链');
  assert.equal(result.proof.root.steps.length, 5);
  assert.equal(Certificate.directGoalSteps(trace, result.proof.target).length, 5,
    '五步必须全部参与目标推导');
  assert.equal(trace.after[result.proof.target.cell], result.proof.target.value);
  assert.equal(result.proof.total == null, true, '无 total');
  assert.equal(result.proof.clues.length, 2, '只含两条最小 evidence 线索');
  assert.equal(input.evidence.length, 2);

  // Replay every step independently and compare public reads.
  for (const entry of trace.steps) {
    const inspected = RelationView.inspect(result.proof, entry);
    assert.ok(inspected, '独立重放拒绝第 ' + (entry.index + 1) + ' 步');
    assert.deepEqual(inspected.reads, entry.reads, '读取记录不一致');
    assert.deepEqual(Array.from(inspected.after), Array.from(entry.after), '重放后状态不一致');
  }
  const transfer = RelationView.inspect(result.proof, trace.steps[2]);
  assert.deepEqual(transfer.checks.nonSafe.slice().sort((a, b) => a - b),
    ctx.N === 8 ? [15, 23] : [9, 14]);
  const lower = RelationView.inspect(result.proof, trace.steps[3]);
  assert.equal(lower.checks.rawLower, 3);
  assert.deepEqual(lower.checks.upperBounds, ctx.N === 8 ? [1, 7, 1, 0] : [1, 4, 1, 0]);
  if (ctx.N === 8) {
    assert.deepEqual(lower.checks.boardBounds[2], { lower: 0, upper: 1, stop: 47 },
      'N8 下方必须由已知旗 47 封口');
    assert.deepEqual(RelationView.inspect(result.proof, trace.steps[1]).checks.prefixCells,
      [15, 23, 31]);
    assert.equal(trace.steps[2].before[31], 0, '31 是已知安全线索格');
    assert.equal(trace.steps[2].before[47], 1, '47 是已知雷');
  } else if (input.rows[0] === '....3') {
    assert.deepEqual(RelationView.inspect(result.proof, trace.steps[1]).checks.prefixCells,
      [9, 14, 19]);
    assert.equal(trace.steps[2].before[19], 0, '19 是已知安全线索格');
    assert.deepEqual(RelationView.inspect(result.proof, trace.steps[1]).checks.nonSafe, [9, 14]);
  } else {
    assert.deepEqual(RelationView.inspect(result.proof, trace.steps[1]).checks.prefixCells, [9, 14]);
  }

  const rendered = RelationView.render(result.proof, trace);
  assert.equal(rendered.cards.length, 3, '默认 3 张卡');
  assert.equal(rendered.text, RelationView.text(result.proof, trace));
  const publicText = Prover.renderProofText(result.proof);
  const publicHtml = Prover.renderProofHtml(result.proof);
  assert.equal((publicText.match(/^第 \d+ 步：/gm) || []).length, 3, '公共文本 3 张卡');
  assert.equal((publicHtml.match(/data-proof-title=/g) || []).length, 3, '公共 HTML 3 张卡');
  assert.equal((publicHtml.match(/peye-visible-length-card/g) || []).length, 3);
  assert.match(publicText, /读数是 6，包含线索格自己 1 格/);
  assert.match(publicText, /上方最多看见 1 格/);
  assert.match(publicText, /下方到.*只有 1 格，最多看见 1 格/);
  assert.match(publicText, /右方没有格子/);
  assert.match(publicText, /这三条射线最多占 2 格/);
  assert.match(publicText, /向左至少看见 3 格/);
  assert.match(publicText, /目标 A 就在/);
  assert.doesNotMatch(publicText, BANNED);
  assert.doesNotMatch(publicHtml, BANNED);
  assert.match(publicHtml, /proof-wiki\.html#e-visible-length-prefix-positive/);
  assert.match(publicHtml, /proof-wiki\.html#e-visible-length-reading-bounds/);
  const target = result.proof.target.cell;
  for (const card of rendered.cards) {
    if (card.opts.letters.has(target))
      assert.equal(card.opts.letters.get(target), 'A', '目标字母必须固定 A');
    assert.doesNotMatch(card.title, /[？?]/, '标题必须是结论而不是问句');
  }
  assert.equal(rendered.cards[2].opts.letters.get(target), 'A');
  assert.match(rendered.cards[2].title, /A.*为空/);
  return { checked, rendered, publicText, publicHtml };
}

function generatorGuards() {
  const makeCtx = (rows, clues, target) => {
    const N = rows.length;
    const facts = Array.from(Core.parseRows(N, rows, false));
    return {
      N, n: N * N, rows, facts, clues, adj: Core.buildAdj(N), target,
      e: true, multi: false, liar: false, wall: false, cancellation: false,
      cross: false, p: false, version: 2,
    };
  };
  // rawUpper < boardLower: clue 4 = 1 with cell 3 known safe. No max
  // candidate may be generated for this inconsistent reading.
  const rows1 = ['...?1', '.....', '.....', '.....', '.....'];
  const ctx1 = makeCtx(rows1, [{ cell: 4, value: 1 }], { cell: 16, value: 0 });
  const state1 = State.createState(ctx1, ctx1.facts, { scope: 'root', version: 2 });
  assert.equal([...Relation.generateLengthUpper(ctx1, State.snapshot(state1))].length, 0,
    'rawUpper < boardLower 时生成器不得产出候选');

  // All-safe count-positive prefix: a max fact whose first m+1 cells are all
  // known safe must not generate a count min1 candidate.
  const rows2 = ['....2', '....?', '....?', '.....', '.....'];
  const ctx2 = makeCtx(rows2, [{ cell: 4, value: 2 }], { cell: 16, value: 0 });
  const state2 = State.createState(ctx2, ctx2.facts, { scope: 'root', version: 2 });
  const snap2 = State.snapshot(state2);
  snap2.facts.push({
    kind: 'prop', scope: 'root', id: 1,
    content: {
      theory: Relation.THEORY_LENGTH,
      body: { ray: { clue: { cell: 4, value: 2 }, direction: 2 }, side: 'max', value: 1 },
    },
  });
  const positive = [...Relation.generateLengthPrefixPositive(ctx2, snap2)];
  assert.equal(positive.some(step => step.args.clue.cell === 4 && step.args.direction === 2), false,
    '前缀全为已知安全格时生成器不得产出 count min1 候选');

  // exact-positive count prop.body is accepted; a non-count prop theory is rejected.
  const rows3 = ['....2', '.....', '.....', '...?6', '.....'];
  const ctx3 = makeCtx(rows3, [{ cell: 4, value: 2 }, { cell: 19, value: 6 }], { cell: 16, value: 0 });
  const state3 = State.createState(ctx3, ctx3.facts, { scope: 'root', version: 2 });
  const snap3 = State.snapshot(state3);
  const step = {
    kind: 'operator', op: Relation.OP_UPPER_FROM_POSITIVE,
    args: { clue: { cell: 19, value: 6 }, direction: 0 },
    premises: [{ kind: 'prop', scope: 'root', id: 1 }],
    claims: [{
      id: 2,
      prop: {
        theory: Relation.THEORY_LENGTH,
        body: { ray: { clue: { cell: 19, value: 6 }, direction: 0 }, side: 'max', value: 1 },
      },
    }],
    children: [],
  };
  const body = { cells: [9, 14], side: 'exact', value: 1 };
  assert.ok(Relation.inspectLengthUpperFromPositive(ctx3, snap3, {
    step, claims: step.claims,
    premises: [{ prop: { theory: 'count', body }, fact: body }],
  }), 'exact-positive count prop.body 必须被接受');
  assert.equal(Relation.inspectLengthUpperFromPositive(ctx3, snap3, {
    step, claims: step.claims,
    premises: [{ prop: { theory: 'bool', body }, fact: body }],
  }), null, '非 count 理论前提必须被拒绝');

  // Known mine outside the target ray: keep it in nonSafe and reject the
  // transfer; residual via projectKnown drops the known mine (min1 -> min0,
  // min2 -> min1) instead of keeping the original positive bound.
  const rows4 = ['....2', '.....', '.....', '...?6', '....F'];
  const ctx4 = makeCtx(rows4, [{ cell: 4, value: 2 }, { cell: 19, value: 6 }], { cell: 16, value: 0 });
  const state4 = State.createState(ctx4, ctx4.facts, { scope: 'root', version: 2 });
  const snap4 = State.snapshot(state4);
  assert.equal(snap4.st[24], 1);
  const withMine = { cells: [9, 14, 24], side: 'min', value: 1 };
  snap4.facts.push({
    kind: 'prop', scope: 'root', id: 1,
    content: { theory: 'count', body: withMine },
  });
  assert.equal([...Relation.generateLengthUpperFromPositive(ctx4, snap4)]
    .some(step => step.args.clue.cell === 19 && step.args.direction === 0), false,
    '组内含目标射线外已知雷时生成器不得转上界');
  assert.equal(Relation.inspectLengthUpperFromPositive(ctx4, snap4, {
    step, claims: step.claims,
    premises: [{ prop: { theory: 'count', body: withMine }, fact: withMine }],
  }), null, '组内含目标射线外已知雷时检查器必须拒绝');
  const residual1 = State.projectKnown(withMine, snap4);
  assert.deepEqual(residual1.cells, [9, 14]);
  assert.equal(residual1.value, 0);
  const residual2 = State.projectKnown({ ...withMine, value: 2 }, snap4);
  assert.deepEqual(residual2.cells, [9, 14]);
  assert.equal(residual2.value, 1);
}

let guardChecked = false;

function findProduction(ctx, initial, target) {
  const input = inputFromContext(ctx, target);
  const result = Prover.proveHint(structuredClone(input));
  checkProof(input, result, ctx);
  deleteCountPremiseRejected(input, result);
  if (!guardChecked) {
    guardChecked = true;
    generatorGuards();
    a4GuardRejection();
    verifyWitness(5, ['....3', '.....', '.....', '...?6', '.....'], [
      { kind: 'clue', cell: 4, value: 3, e: true },
      { kind: 'clue', cell: 19, value: 6, e: true },
    ], [1, 9, 15], 16, 0, 'A4=3 witness');
    verifyWitness(8, ['.......3', '........', '........', '.......6',
      '........', '.......F', '........', '........'], [
      { kind: 'clue', cell: 7, value: 3, e: true },
      { kind: 'clue', cell: 31, value: 6, e: true },
    ], [5, 23, 26, 47], 28, 0, 'N8 witness');
    verifyWitness(8, ['.......3', '........', '........', '.......6',
      '........', '........', '........', '........'], [
      { kind: 'clue', cell: 7, value: 3, e: true },
      { kind: 'clue', cell: 31, value: 6, e: true },
    ], [5, 23, 28, 63], 28, 1, 'N8 flag-removed witness');
  }
  return result.proof.root;
}

module.exports = { findProduction, checkProof, contextFromInput };
