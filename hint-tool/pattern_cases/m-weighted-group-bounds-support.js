'use strict';

const assert = require('node:assert/strict');
const Core = require('../proof_core.js');
const State = require('../proof_state.js');
const Composition = require('../proof_composition.js');
const Operators = require('../proof_operators.js');
const Certificate = require('../proof_certificate.js');
const GroupBounds = require('../proof_weighted_group_bounds.js');
const WeightedView = require('../proof_weighted_group_bounds_view.js');
const Prover = require('../prover.js');

const ORIGINAL_BOARD = Object.freeze({
  rows: Object.freeze(['.1?..', '2.443', 'F3...', '35...', '2F...']),
  multi: true,
  target: Object.freeze({ cell: 6, value: 1 }),
  clues: Object.freeze([
    Object.freeze({ cell: 7, value: 4 }),
    Object.freeze({ cell: 9, value: 3 }),
  ]),
});

const K2_BOARD = Object.freeze({
  rows: Object.freeze([
    '???????',
    '?2..???',
    '?.5..??',
    '??.2???',
    '??.????',
    '???????',
    '???????',
  ]),
  multi: true,
  target: Object.freeze({ cell: 18, value: 0 }),
  clues: Object.freeze([
    Object.freeze({ cell: 8, value: 2 }),
    Object.freeze({ cell: 16, value: 5 }),
    Object.freeze({ cell: 24, value: 2 }),
  ]),
});

const UNSAFE_GROUP_BOARD = Object.freeze({
  rows: Object.freeze([
    '???????',
    '?2..???',
    '?.2..??',
    '??.????',
    '???????',
    '???????',
    '???????',
  ]),
  multi: true,
  target: Object.freeze({ cell: 10, value: 0 }),
  clues: Object.freeze([
    Object.freeze({ cell: 8, value: 2 }),
    Object.freeze({ cell: 16, value: 2 }),
  ]),
});

const defaultCache = new Map();

function inputOf(board) {
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    multi: true,
    target: { ...board.target },
    evidence: board.clues.map(({ cell, value }) => ({
      kind: 'clue', cell, value,
    })),
  };
}

function contextOf(input) {
  const N = input.N;
  const facts = Array.from(Core.parseRows(N, input.rows));
  const clues = input.evidence.filter(item => item.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  return {
    ...structuredClone(input), N, n: N * N, facts, clues,
    adj: Core.buildAdj(N),
  };
}

// Genuine no-options production entry. The result is cached only to keep the
// one-command check short; every consumer receives a fresh copy.
function defaultProof(board) {
  const input = inputOf(board);
  const key = JSON.stringify(input);
  if (!defaultCache.has(key)) {
    const result = Prover.proveHint(structuredClone(input));
    assert.equal(result.ok, true, result.error);
    assert.equal(result.proof.verified, true);
    defaultCache.set(key, result);
  }
  return structuredClone(defaultCache.get(key));
}

function findDefault(board) {
  return defaultProof(board).proof.root;
}

function freshState(input) {
  const ctx = contextOf(input);
  return {
    ctx,
    state: State.createState(ctx, ctx.facts, { scope: 'root', version: 2 }),
  };
}

function commit(ctx, state, step) {
  const effect = Operators.inspectOperator(ctx, state, structuredClone(step));
  assert(effect, '默认公共校验拒绝生成步骤：' + JSON.stringify(step));
  const next = State.commitChecked(state, effect);
  assert(next);
  return next;
}

function generatedStep(run, predicate) {
  const snapshot = State.snapshot(run.state);
  for (const proposal of GroupBounds.generate(
    run.ctx, snapshot, run.ctx.target,
  )) {
    const step = proposal.steps[0];
    if (predicate(step)) return structuredClone(step);
  }
  assert.fail('真实生成器没有给出符合条件的步骤');
}

function countProp(cells, side, value) {
  return {
    theory: 'count',
    body: {
      cells: cells.slice().sort((a, b) => a - b), side, value,
    },
  };
}

function countFillStep(snapshot, cells, val) {
  const key = cells.slice().sort((a, b) => a - b).join(',');
  const fact = snapshot.facts.find(item =>
    item.kind === 'prop' && item.content?.theory === 'count' &&
    item.content.body.cells.join(',') === key);
  assert(fact);
  const id = 1 + Math.max(0, ...snapshot.facts
    .filter(item => item.kind === 'prop')
    .map(item => item.id));
  return {
    kind: 'operator',
    op: 'count.fill',
    premises: [{ kind: 'prop', scope: 'root', id: fact.id }],
    args: {},
    claims: cells.slice().sort((a, b) => a - b).map((cell, index) => ({
      id: id + index,
      prop: { theory: 'bool', body: { cell, val } },
    })),
    children: [],
  };
}

function proofOf(input, steps) {
  const N = input.N;
  const facts = Array.from(Core.parseRows(N, input.rows));
  const clues = input.evidence.filter(item => item.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  return {
    version: 2,
    N,
    rows: input.rows.slice(),
    facts,
    clues,
    multi: true,
    target: { ...input.target },
    root: {
      scope: 'root', imports: [], assumptions: [], direct: true,
      steps, finish: { type: 'goal' },
    },
    mode: 'direct',
  };
}

// Strengthened k=2 chain: the first clue fixes four count-twice cells at two
// mines without fixing any one cell; the second fixes a heavy pair; existing
// count.remainder leaves the other heavy pair; the last clue empties its light
// group. This is a hand-picked independent replay, not the default finder.
function buildManualK2Proof() {
  const input = inputOf(K2_BOARD);
  const run = freshState(input);
  const steps = [];

  let step = generatedStep(run,
    item => item.args.clue === 16 &&
      item.args.group.join(',') === '9,15,17,23' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'exact' &&
      item.claims[0].prop.body.value === 2);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = generatedStep(run,
    item => item.args.clue === 8 &&
      item.args.group.join(',') === '9,15' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'exact' &&
      item.claims[0].prop.body.value === 1);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  let snapshot = State.snapshot(run.state);
  const whole = snapshot.facts.find(item =>
    item.kind === 'prop' && item.content?.theory === 'count' &&
    item.content.body.cells.join(',') === '9,15,17,23');
  const pair = snapshot.facts.find(item =>
    item.kind === 'prop' && item.content?.theory === 'count' &&
    item.content.body.cells.join(',') === '9,15');
  assert(whole && pair);
  const nextId = 1 + Math.max(0, ...snapshot.facts
    .filter(item => item.kind === 'prop').map(item => item.id));
  step = {
    kind: 'operator',
    op: 'count.remainder',
    premises: [
      { kind: 'prop', scope: 'root', id: whole.id },
      { kind: 'prop', scope: 'root', id: pair.id },
    ],
    args: {},
    claims: [{ id: nextId, prop: countProp([17, 23], 'exact', 1) }],
    children: [],
  };
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = generatedStep(run,
    item => item.args.clue === 24 &&
      item.args.group.join(',') === '18,30' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'exact' &&
      item.claims[0].prop.body.value === 0);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = countFillStep(State.snapshot(run.state), [18, 30], 0);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);
  assert.equal(State.snapshot(run.state).st[18], 0);
  return proofOf(input, steps);
}

// A checked proof outside the strict reader family: clue 16 leaves the heavy
// pair 17,23 uncovered while the exact pair 9,15 already supplies the whole
// reading. The math verifier accepts it; the reader rejects that wider shape.
function buildUnsupportedGroupProof() {
  const input = inputOf(UNSAFE_GROUP_BOARD);
  const run = freshState(input);
  const steps = [];

  let step = generatedStep(run,
    item => item.args.clue === 8 &&
      item.args.group.join(',') === '9,15' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'exact' &&
      item.claims[0].prop.body.value === 1);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = generatedStep(run,
    item => item.args.clue === 16 &&
      item.args.group.join(',') === '10' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'exact' &&
      item.claims[0].prop.body.value === 0);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = countFillStep(State.snapshot(run.state), [10], 0);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);
  return proofOf(input, steps);
}

// One valid but unused group-bound is prepended to the original proof. The
// target ancestry still uses only the later steps.
function buildExtraSourceProof() {
  const input = inputOf(ORIGINAL_BOARD);
  const run = freshState(input);
  const steps = [];

  let step = generatedStep(run,
    item => item.args.clue === 7 &&
      item.args.group.join(',') === '3,13' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'min' &&
      item.claims[0].prop.body.value === 1);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = generatedStep(run,
    item => item.args.clue === 9 &&
      item.args.group.join(',') === '3,13' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'exact' &&
      item.claims[0].prop.body.value === 1);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = generatedStep(run,
    item => item.args.clue === 7 &&
      item.args.group.join(',') === '6,12' &&
      item.claims.length === 1 &&
      item.claims[0].prop.body.side === 'exact' &&
      item.claims[0].prop.body.value === 2);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);

  step = countFillStep(State.snapshot(run.state), [6, 12], 1);
  steps.push(step);
  run.state = commit(run.ctx, run.state, step);
  return proofOf(input, steps);
}

function checked(proof) {
  const replay = Certificate.verifyProof(structuredClone(proof));
  assert.equal(replay.ok, true, (replay.errors || []).join('；'));
  assert(replay.trace && replay.trace.status === 'proved');
  return replay.trace;
}

function stepNames(proof) {
  return proof.root.steps.map(step => step.op || step.rule?.type);
}

function plainCard(value) {
  return String(value || '').replace(/<br>/g, ' ').replace(/<[^>]*>/g, '');
}

function assertPublicCards(rendered, expected, label) {
  assert.equal(rendered.cards.length, expected.length, label + ' 卡数');
  expected.forEach((wanted, index) => {
    const card = rendered.cards[index];
    assert.equal(plainCard(card.title), wanted.title, `${label} 第 ${index + 1} 卡标题`);
    assert.equal(plainCard(card.text), wanted.text, `${label} 第 ${index + 1} 卡正文`);
    assert.equal(plainCard(card.figureCaption), wanted.caption,
      `${label} 第 ${index + 1} 卡图下注`);
  });
  rendered.cards.forEach((card, index) => {
    const text = plainCard(card.text);
    assert.doesNotMatch(
      text,
      /少于|达不到|仍少于|不能再|如果|若.*则|反设|反证/u,
      `${label} 第 ${index + 1} 卡不得用反设或否定假设描述`,
    );
  });
  const chain = rendered.chain.slice();
  for (const [index, kind] of chain.entries()) {
    const text = plainCard(rendered.cards[index].text);
    if (kind === 'squeeze' || kind === 'min-heavy')
      assert.match(text, /计两次/u, `${label} 第 ${index + 1} 卡须写明双计次`);
    if (kind === 'finish-group+fill') {
      assert.match(text, /只计一次/u, `${label} 第 ${index + 1} 卡须写明单计次组`);
      assert.match(text, /计两次/u, `${label} 第 ${index + 1} 卡须写明双计次组`);
    }
  }
}

function assertStableCells(cards, cells, indices, color, label) {
  for (const index of indices) {
    for (const cell of cells) {
      assert.equal(cards[index].opts.regionColors.get(cell), color,
        `${label} 格 ${cell} 在第 ${index + 1} 卡应保持 ${color}`);
    }
  }
}

function assertReaderRejects(proof, trace, label) {
  for (const entry of [WeightedView.inspect, WeightedView.render]) {
    assert.throws(() => entry(structuredClone(proof), structuredClone(trace)),
      label + ' 应被严格 View 拒绝');
  }
}

function assertRawTraceRejected(proof, trace, label) {
  for (const entry of [WeightedView.inspect, WeightedView.render]) {
    assert.throws(() => entry(structuredClone(proof), trace),
      label + ' 应被严格 View 拒绝');
  }
}

function checkedClaim(ctx, snapshot, base, side, value) {
  const cells = base.step.claims[0].prop.body.cells;
  const step = structuredClone(base.step);
  step.claims = [{
    id: 99,
    prop: countProp(cells, side, value),
  }];
  return !!GroupBounds.check(ctx, snapshot, {
    step,
    claims: step.claims,
    premises: structuredClone(base.premises),
  });
}

function checkedClaims(ctx, snapshot, base, claims) {
  const cells = base.step.claims[0].prop.body.cells;
  const step = structuredClone(base.step);
  step.claims = claims.map((claim, index) => ({
    id: 90 + index,
    prop: countProp(cells, claim.side, claim.value),
  }));
  return !!GroupBounds.check(ctx, snapshot, {
    step,
    claims: step.claims,
    premises: structuredClone(base.premises),
  });
}

function withClueReading(board, cell, value) {
  const changed = structuredClone(board);
  const N = changed.rows.length;
  const row = Math.floor(cell / N), col = cell % N;
  changed.rows[row] = changed.rows[row].slice(0, col) +
    String(value) + changed.rows[row].slice(col + 1);
  changed.clues.find(clue => clue.cell === cell).value = value;
  return changed;
}

function runAll() {
  const originalProof = defaultProof(ORIGINAL_BOARD).proof;
  const originalTrace = checked(originalProof);
  assert.deepEqual(stepNames(originalProof), [
    'weighted.group-bounds', 'weighted.group-bounds', 'count-fill',
  ]);
  const originalCards = WeightedView.render(
    structuredClone(originalProof), structuredClone(originalTrace));
  assert.equal(originalCards.cards.length, 2);
  assertPublicCards(originalCards, [
    {
      title: '蓝区恰有一颗雷',
      text: '蓝区里的雷在线索 ②中都计两次，橙区里的雷都只计一次。 ' +
        '线索 ②的读数是 3。 橙区只有两格，每格只计一次，最多数到 2，' +
        '所以读数 3 里还须有蓝区的雷。 蓝区里的雷每颗计两次，' +
        '读数 3 最多只够一颗。 因此恰有一颗雷。',
      caption: '蓝区里的雷在线索中计两次，橙区里的雷只计一次；单格用字母标出。',
    },
    {
      title: '紫区全是雷',
      text: '紫区里的雷在线索 ①中只计一次，蓝区里的雷都计两次。 ' +
        '线索 ①的读数是 4。 第 1 张图卡已经推出蓝区中恰有一颗雷，' +
        '在线索 ①中计 2 次。 线索还差 2 次；紫区中每颗雷只计一次，' +
        '要补足这些，紫区的每一格都必须是雷。 最后，A是雷。',
      caption: '紫区是这一步定下的整组格，蓝区是已经数过的格子；' +
        '格面直接显示推出的雷或空。',
    },
  ], '原盘');
  assertStableCells(originalCards.cards, [3, 13], [0, 1], 'blue', '原盘共享组');
  assertStableCells(originalCards.cards, [6, 12], [1], 'violet', '原盘收束组');
  assert.equal(originalTrace.after[6], 1);

  const k2Proof = defaultProof(K2_BOARD).proof;
  const k2Trace = checked(k2Proof);
  assert.deepEqual(stepNames(k2Proof), [
    'weighted.group-bounds', 'weighted.group-bounds',
    'weighted.group-bounds', 'count-fill',
  ]);
  const k2Cards = WeightedView.render(
    structuredClone(k2Proof), structuredClone(k2Trace));
  assert.equal(k2Cards.cards.length, 3);
  assert.deepEqual(k2Cards.chain, [
    'squeeze', 'min-heavy', 'finish-group+fill',
  ]);
  assertPublicCards(k2Cards, [
    {
      title: '蓝区恰有一颗雷',
      text: '蓝区里的雷在线索 ①中都计两次。 线索 ①的读数是 2。 ' +
        '读数 2 还须靠蓝区的雷来达到。 蓝区里的雷每颗计两次，' +
        '读数 2 最多只够一颗。 因此恰有一颗雷。',
      caption: '蓝区里的雷在线索中计两次；单格用字母标出。',
    },
    {
      title: '橙区至少有一颗雷',
      text: '橙区和蓝区里的雷在线索 ②中都计两次，B是雷时只计一次。 ' +
        '线索 ②的读数是 5。 第 1 张图卡已经推出蓝区中恰有一颗雷，' +
        '这些雷在线索 ②中计 2 次。 B只有一格，是雷时只计一次；' +
        'B和蓝区合起来最多只计到 3，读数 5 还差 2 次。 ' +
        '还差的次数只能由橙区的雷补上；橙区里的雷每颗计两次，' +
        '因此橙区里至少有一颗雷。',
      caption: '橙区是待判断的格子，蓝区是上一张图卡已经数过的格子；' +
        '这些格里的雷都计两次，B是雷时只计一次。',
    },
    {
      title: '紫区全为空',
      text: '紫区里的雷在线索 ③中只计一次，橙区里的雷都计两次。 ' +
        '线索 ③的读数是 2。 第 2 张图卡已经推出橙区中至少有一颗雷；' +
        '这些雷每颗计两次，已经至少计到 2，正好用完全部读数 2。 ' +
        '橙区已经用足线索 ③的全部读数，紫区里每颗雷还会再计一次，' +
        '因此紫区里没有雷。 最后，A为空。',
      caption: '紫区是这一步定下的整组格，橙区是已经数过的格子；' +
        '格面直接显示推出的雷或空。',
    },
  ], '默认 k2');
  assertStableCells(k2Cards.cards, [9, 15], [0, 1], 'blue', 'k2 首组');
  assertStableCells(k2Cards.cards, [17, 23], [1, 2], 'orange', 'k2 次组');
  assertStableCells(k2Cards.cards, [18, 30], [2], 'violet', 'k2 末组');
  assert.equal(k2Trace.after[18], 0);
  for (const cell of [9, 15, 17, 23])
    assert.equal(k2Trace.after[cell], -1, 'k=2 共同组不得被逐格定值');
  assert.deepEqual(k2Trace.steps.map(step => step.reads.map(read => read.cell)), [
    [0, 1, 2, 7, 9, 14, 15, 16],
    [8, 9, 10, 15, 17, 22, 23, 24],
    [16, 17, 18, 23, 25, 30, 31, 32],
    [18, 30],
  ]);
  assert.deepEqual(k2Trace.steps[1].premises.map(item => item.fact), [
    { cells: [9, 15], side: 'exact', value: 1 },
  ]);
  assert.deepEqual(k2Trace.steps[2].premises.map(item => item.fact), [
    { cells: [17, 23], side: 'min', value: 1 },
  ]);
  assert.deepEqual(Certificate.directGoalSteps(k2Trace, k2Proof.target)
    .map(entry => entry.index), [0, 1, 2, 3]);

  const manual = buildManualK2Proof();
  const manualTrace = checked(manual);
  const manualCards = WeightedView.render(
    structuredClone(manual), structuredClone(manualTrace));
  assert.equal(manualCards.cards.length, 4);
  assert.deepEqual(manualCards.chain, [
    'squeeze', 'squeeze', 'remainder', 'finish-group+fill',
  ]);
  assertPublicCards(manualCards, [
    {
      title: '蓝区、橙区恰有两颗雷',
      text: '蓝区、橙区里的雷在线索 ②中都计两次，B是雷时只计一次。 ' +
        '线索 ②的读数是 5。 B只有一格，是雷时只计一次，最多数到 1；' +
        '读数 5 余下的部分都须由蓝区、橙区的雷提供。 ' +
        '蓝区、橙区里一颗雷连同B最多只计到 3；读数 5 还要更多，' +
        '所以蓝区、橙区里至少有两颗雷。 ' +
        '蓝区、橙区里的雷每颗计两次，读数 5 最多只够两颗。 ' +
        '因此恰有两颗雷。',
      caption: '蓝区、橙区里的雷在线索中计两次，B是雷时只计一次；' +
        '单格用字母标出。',
    },
    {
      title: '蓝区恰有一颗雷',
      text: '蓝区里的雷在线索 ①中都计两次。 线索 ①的读数是 2。 ' +
        '读数 2 还须靠蓝区的雷来达到。 蓝区里的雷每颗计两次，' +
        '读数 2 最多只够一颗。 因此恰有一颗雷。',
      caption: '蓝区里的雷在线索中计两次；单格用字母标出。',
    },
    {
      title: '橙区恰有一颗雷',
      text: '第 1 张图卡已推出蓝区、橙区合计恰有两颗雷。 ' +
        '第 2 张图卡已推出其中蓝区恰有一颗雷。 ' +
        '从图上看，蓝区和橙区正好合起来是整组；去掉蓝区，' +
        '剩下的只有橙区，所以橙区恰有一颗雷。',
      caption: '蓝区、橙区合在一起看；蓝区是其中一部分，' +
        '橙区是去掉蓝区后剩下的部分。同一格只显示一种底色。',
    },
    {
      title: '紫区全为空',
      text: '紫区里的雷在线索 ③中只计一次，橙区里的雷都计两次。 ' +
        '线索 ③的读数是 2。 第 3 张图卡已经推出橙区中恰有一颗雷，' +
        '在线索 ③中计 2 次，正好用完全部读数 2。 ' +
        '橙区已经用足线索 ③的全部读数，紫区里每颗雷还会再计一次，' +
        '因此紫区里没有雷。 最后，A为空。',
      caption: '紫区是这一步定下的整组格，橙区是已经数过的格子；' +
        '格面直接显示推出的雷或空。',
    },
  ], '强 k2');
  assertStableCells(manualCards.cards, [9, 15], [0, 1, 2], 'blue', '强 k2 蓝组');
  assertStableCells(manualCards.cards, [17, 23], [0, 2, 3], 'orange', '强 k2 橙组');
  assertStableCells(manualCards.cards, [18, 30], [3], 'violet', '强 k2 末组');
  for (const cell of [9, 15, 17, 23])
    assert.equal(manualTrace.after[cell], -1);

  // Both public reader entries replay independently and require the complete
  // supplied trace: prototypes, ordered own keys and every data descriptor.
  class FakeFinish {
    constructor(finish) { Object.assign(this, finish); }
  }
  const exoticTraceMutations = [
    ['partial', trace => { trace.steps = trace.steps.slice(0, -1); }],
    ['step-array-only', () => k2Trace.steps],
    ['extra-field', trace => { trace.extra = true; }],
    ['extra-undefined-field', trace => { trace.extra = undefined; }],
    ['array-hole', trace => { delete trace.steps[1]; }],
    ['nested-array-hole', trace => { delete trace.before[1]; }],
    ['array-undefined', trace => { trace.steps[1] = undefined; }],
    ['nested-array-undefined', trace => { trace.before[1] = undefined; }],
    ['array-extra-element', trace => {
      trace.steps.push(structuredClone(trace.steps[0]));
    }],
    ['array-extra-property', trace => { trace.steps.extra = true; }],
    ['nested-array-extra-property', trace => { trace.before.extra = true; }],
    ['array-hidden-property', trace => {
      Object.defineProperty(trace.steps, 'hidden', {
        value: true, enumerable: false, configurable: true, writable: true,
      });
    }],
    ['root-symbol-key', trace => { trace[Symbol('extra')] = true; }],
    ['nested-symbol-key', trace => {
      trace.finish[Symbol('extra')] = true;
    }],
    ['symbol-value', trace => { trace.finish.type = Symbol('goal'); }],
    ['undefined-value', trace => { trace.finish.type = undefined; }],
    ['hidden-existing-property', trace => {
      const descriptor = Object.getOwnPropertyDescriptor(trace, 'status');
      Object.defineProperty(trace, 'status', {
        ...descriptor, enumerable: false,
      });
    }],
    ['nonwritable-existing-property', trace => {
      const descriptor = Object.getOwnPropertyDescriptor(trace, 'status');
      Object.defineProperty(trace, 'status', {
        ...descriptor, writable: false,
      });
    }],
    ['accessor-property', trace => {
      Object.defineProperty(trace, 'status', {
        get() { return 'proved'; }, configurable: true, enumerable: true,
      });
    }],
    ['date', trace => {
      trace.finish = Object.assign(new Date(0), trace.finish);
    }],
    ['map', trace => {
      trace.finish = Object.assign(new Map(), trace.finish);
    }],
    ['set', trace => {
      trace.finish = Object.assign(new Set(), trace.finish);
    }],
    ['regexp', trace => {
      trace.finish = Object.assign(/goal/u, trace.finish);
    }],
    ['typed-array', trace => {
      trace.before = Int8Array.from(trace.before);
    }],
    ['array-buffer', trace => {
      trace.before = new ArrayBuffer(trace.before.length);
    }],
    ['data-view', trace => {
      trace.before = new DataView(new ArrayBuffer(trace.before.length));
    }],
    ['null-prototype', trace => {
      trace.finish = Object.assign(Object.create(null), trace.finish);
    }],
    ['class-instance', trace => {
      trace.finish = new FakeFinish(trace.finish);
    }],
    ['negative-zero', trace => { trace.after[1] = -0; }],
    ['nan', trace => { trace.after[1] = NaN; }],
    ['bigint', trace => { trace.version = 2n; }],
    ['function', trace => { trace.finish.type = () => 'goal'; }],
    ['cyclic-reference', trace => { trace.target = trace; }],
    ['null-prototype-root', trace => {
      Object.setPrototypeOf(trace, null);
    }],
    ['sealed-root', trace => { Object.seal(trace); }],
    ['reordered-root-keys', trace => {
      return Object.fromEntries(
        Object.keys(trace).reverse().map(key => [key, trace[key]]));
    }],
    ['reordered-step-keys', trace => {
      const step = trace.steps[0].step;
      trace.steps[0].step = Object.fromEntries(
        Object.keys(step).reverse().map(key => [key, step[key]]));
    }],
    ['step-array-accessor', trace => {
      const original = trace.steps[1];
      Object.defineProperty(trace.steps, '1', {
        get() { return original; }, enumerable: true, configurable: true,
      });
    }],
    ['nested-hidden-property', trace => {
      Object.defineProperty(trace.steps[0].step, 'hidden', {
        value: true, enumerable: false, configurable: true, writable: true,
      });
    }],
    ['typed-array-after', trace => {
      trace.after = Int8Array.from(trace.after);
    }],
    ['trace-scope', trace => { trace.scope = 'child'; }],
    ['trace-version', trace => { trace.version = 1; }],
    ['trace-status', trace => { trace.status = 'open'; }],
    ['trace-before', trace => { trace.before[0] = 1 - trace.before[0]; }],
    ['trace-assumed', trace => { trace.assumed[0] = 1 - trace.assumed[0]; }],
    ['trace-after', trace => { trace.after[0] = 1 - trace.after[0]; }],
    ['trace-target', trace => { trace.target.cell = 0; }],
    ['trace-finish', trace => { trace.finish.type = 'import'; }],
    ['trace-imports', trace => {
      trace.imports.push({ kind: 'lemma', id: 1 });
    }],
    ['trace-assumptions', trace => {
      trace.assumptions.push({ kind: 'cell', cell: 0, val: 0 });
    }],
    ['trace-children', trace => { trace.children = [{ scope: 'root' }]; }],
    ['trace-step-order', trace => {
      const first = trace.steps[0];
      trace.steps[0] = trace.steps[1];
      trace.steps[1] = first;
    }],
    ['entry-index', trace => { trace.steps[0].index = 1; }],
    ['entry-scope', trace => { trace.steps[0].scope = 'child'; }],
    ['entry-version', trace => { trace.steps[0].version = 1; }],
    ['entry-before', trace => {
      trace.steps[0].before[0] = 1 - trace.steps[0].before[0];
    }],
    ['entry-after', trace => {
      trace.steps[0].after[0] = 1 - trace.steps[0].after[0];
    }],
    ['entry-premises', trace => { trace.steps[1].premises.pop(); }],
    ['entry-reads', trace => { trace.steps[1].reads.pop(); }],
    ['entry-facts', trace => { trace.steps[0].facts.pop(); }],
    ['entry-provider', trace => { trace.steps[0].provider = 'count'; }],
    ['entry-variant', trace => { trace.steps[0].variant = 'other'; }],
    ['entry-trust', trace => { trace.steps[0].trust = 'composed'; }],
    ['entry-children', trace => { trace.steps[0].children = [{}]; }],
    ['entry-extra-undefined', trace => {
      trace.steps[0].extra = undefined;
    }],
    ['step-op', trace => { trace.steps[0].step.op = 'count.other'; }],
    ['step-args', trace => { trace.steps[0].step.args.clue += 1; }],
    ['step-claims', trace => {
      trace.steps[0].step.claims[0].prop.body.value += 1;
    }],
    ['step-premises', trace => { trace.steps[1].step.premises.pop(); }],
    ['finish-hidden', trace => {
      Object.defineProperty(trace.finish, 'hidden', {
        value: true, enumerable: false, configurable: true, writable: true,
      });
    }],
    ['finish-symbol', trace => {
      trace.finish[Symbol('hidden')] = true;
    }],
    ['finish-undefined', trace => { trace.finish.type = undefined; }],
  ];
  for (const [label, mutate] of exoticTraceMutations) {
    const candidate = structuredClone(k2Trace);
    const result = mutate(candidate);
    assertRawTraceRejected(k2Proof, result === undefined ? candidate : result,
      'exotic trace: ' + label);
  }

  // These mutations must reach the original reader without being cloned first.
  const rawProofMutations = [
    ['imports extra', proof => { proof.root.imports.extra = undefined; }],
    ['imports symbol', proof => { proof.root.imports[Symbol('extra')] = true; }],
    ['assumptions hidden', proof => {
      Object.defineProperty(proof.root.assumptions, 'hidden', { value: undefined });
    }],
    ['imports length descriptor', proof => {
      Object.defineProperty(proof.root.imports, 'length', { writable: false });
    }],
    ['steps extra', proof => { proof.root.steps.extra = undefined; }],
    ['steps symbol', proof => { proof.root.steps[Symbol('extra')] = true; }],
    ['imports prototype', proof => { Object.setPrototypeOf(proof.root.imports, null); }],
    ['steps prototype', proof => { Object.setPrototypeOf(proof.root.steps, null); }],
    ['root direct descriptor', proof => {
      Object.defineProperty(proof.root, 'direct', { writable: false });
    }],
    ['root scope accessor', proof => {
      Object.defineProperty(proof.root, 'scope', { get() { throw new Error('不可读取访问器'); } });
    }],
    ['root steps descriptor', proof => {
      Object.defineProperty(proof.root, 'steps', { configurable: false });
    }],
    ['negative zero', proof => { proof.root.steps[0].args.group[0] = -0; }],
    ['steps hole', proof => { delete proof.root.steps[0]; }],
    ['raw cycle', proof => { proof.root.steps.extra = proof; }],
    ['extra root field', proof => { proof.root.extra = undefined; }],
    ['extra proof field', proof => { proof.extra = undefined; }],
  ];
  for (const [label, mutate] of rawProofMutations) {
    const proof = structuredClone(originalProof);
    mutate(proof);
    for (const entry of [WeightedView.inspect, WeightedView.render])
      assert.throws(() => entry(proof, structuredClone(originalTrace)),
        /原 proof 的类型、原型、数组字段或属性描述符|完整直接证明|只解释/u,
        'raw proof: ' + label);
  }

  const imported = structuredClone(originalProof);
  imported.root.imports.push({ kind: 'lemma', id: 1 });
  assertReaderRejects(imported, originalTrace, 'import');
  const assumed = structuredClone(originalProof);
  assumed.root.assumptions.push({ kind: 'cell', cell: 0, val: 0 });
  assertReaderRejects(assumed, originalTrace, 'assumption');

  // A valid extra group-bound exists before the target chain, but it is not in
  // directGoalSteps: the complete-index check rejects it.
  const extra = buildExtraSourceProof();
  const extraTrace = checked(extra);
  assert.equal(extraTrace.steps.length, 4);
  assertReaderRejects(extra, extraTrace, 'extra source');
  const extraClue = structuredClone(originalProof);
  extraClue.clues.push({ cell: 1, value: 1 });
  const extraClueTrace = checked(extraClue);
  assertReaderRejects(extraClue, extraClueTrace, 'unused authorized clue');

  // The wider math checker accepts this proof, yet it is outside the strict
  // readable family because the finishing clue leaves heavy cells uncovered.
  const wider = buildUnsupportedGroupProof();
  const widerTrace = checked(wider);
  assert(
    GroupBounds.check(
      contextOf(inputOf(UNSAFE_GROUP_BOARD)),
      { st: widerTrace.steps[1].before, facts: widerTrace.steps[0].facts,
        scope: 'root', version: 2 },
      { step: widerTrace.steps[1].step,
        claims: widerTrace.steps[1].step.claims,
        premises: widerTrace.steps[1].premises }),
  );
  assertReaderRejects(wider, widerTrace, 'unsupported wider bounds');

  // Every one of the three k=2 clue readings and the already-published
  // premise chain is necessary for the adopted certificate.
  const first = k2Trace.steps[0];
  const middle = k2Trace.steps[1];
  // The math operator rechecks each exact/min/max claim on its own.  A
  // degenerate interval accepts exact only at its single point; a nondegenerate
  // interval rejects exact and checks min/max against their own sides, including
  // when both are published in the same step.
  const claimContext = contextOf(inputOf(K2_BOARD));
  const exactSnapshot = { st: first.before, facts: [], scope: 'root', version: 2 };
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'exact', 1), true);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'exact', 0), false);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'exact', 2), false);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'min', 0), true);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'min', 1), true);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'min', 2), false);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'max', 0), false);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'max', 1), true);
  assert.equal(checkedClaim(claimContext, exactSnapshot, first, 'max', 2), true);

  const intervalSnapshot = {
    st: middle.before, facts: first.facts, scope: 'root', version: 2,
  };
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'exact', 1), false);
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'exact', 2), false);
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'min', 0), true);
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'min', 1), true);
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'min', 2), false);
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'max', 0), false);
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'max', 1), false);
  assert.equal(checkedClaim(claimContext, intervalSnapshot, middle, 'max', 2), true);
  assert.equal(checkedClaims(claimContext, intervalSnapshot, middle, [
    { side: 'min', value: 1 }, { side: 'max', value: 2 },
  ]), true);
  assert.equal(checkedClaims(claimContext, intervalSnapshot, middle, [
    { side: 'min', value: 2 }, { side: 'max', value: 2 },
  ]), false, '同一步的合法 max 不能掩盖非法 min');
  assert.equal(checkedClaims(claimContext, intervalSnapshot, middle, [
    { side: 'min', value: 1 }, { side: 'max', value: 1 },
  ]), false, '同一步的合法 min 不能掩盖非法 max');

  const changedFirst = contextOf(inputOf(withClueReading(K2_BOARD, 8, 1)));
  assert.equal(
    GroupBounds.check(
      changedFirst,
      { st: first.before, facts: [], scope: 'root', version: 2 },
      { step: first.step, claims: first.step.claims, premises: [] }),
    false,
  );

  const baseContext = contextOf(inputOf(K2_BOARD));
  const removedMiddle = structuredClone(middle.step);
  removedMiddle.premises = [];
  assert.equal(
    GroupBounds.check(
      baseContext,
      { st: middle.before, facts: first.facts, scope: 'root', version: 2 },
      { step: removedMiddle, claims: removedMiddle.claims, premises: [] }),
    false,
  );
  const changedMiddle = contextOf(inputOf(withClueReading(K2_BOARD, 16, 3)));
  assert.equal(
    GroupBounds.check(
      changedMiddle,
      { st: middle.before, facts: first.facts, scope: 'root', version: 2 },
      { step: middle.step, claims: middle.step.claims,
        premises: middle.premises }),
    false,
  );

  // Removing the already-published pair fact from the last k=2 clue destroys
  const last = k2Trace.steps[2];
  const priorFacts = [...first.facts, ...middle.facts];
  const snapshot = { st: last.before.slice(), facts: priorFacts,
    scope: 'root', version: 2 };
  const removed = structuredClone(last.step);
  removed.premises = [];
  assert.equal(
    GroupBounds.check(
      baseContext,
      snapshot,
      { step: removed, claims: removed.claims, premises: [] }),
    false,
  );
  const changedLast = contextOf(inputOf(withClueReading(K2_BOARD, 24, 1)));
  assert.equal(
    GroupBounds.check(
      changedLast, snapshot,
      { step: last.step, claims: last.step.claims,
        premises: last.premises }),
    false,
  );

  // The first imported copy of the module cannot change the default registry.
  assert.equal(
    Composition.registry.operators[GroupBounds.OPERATOR].check,
    GroupBounds.operators[GroupBounds.OPERATOR].check,
    '默认注册表使用同一校验函数，重复导入没有副作用',
  );
  assert.equal(
    Composition.registry.operators[GroupBounds.OPERATOR].generate,
    GroupBounds.operators[GroupBounds.OPERATOR].generate,
    '默认注册表使用同一生成函数，重复导入没有副作用',
  );

  console.log(
    'PASS default/view · original 3 trace steps -> 2 cards · ' +
      'k2 4 trace steps -> 3 cards · stronger manual k2 -> 4 cards · ' +
      'exact titles/text/captions, visible one/two weights, positive bounds ' +
      'and stable cross-card colors',
  );
  console.log(
    'PASS count sides · exact/min/max each checked independently; ' +
      'valid sibling claim cannot hide an invalid min or max',
  );
  console.log(
    'PASS strict view rejection · partial/extra trace, import, assumption, ' +
    'extra source, unsupported wider bounds, ' +
      'key order, holes, extra array fields, undefined, symbol, ' +
      'nonenumerable/accessor/sealed, Date/Map/Set/RegExp/typed-array',
  );
  console.log(
    'PASS k2 read dependency · all three clue readings and both published ' +
    'premises are necessary; four heavy cells remain individually unknown',
  );
}

module.exports = Object.freeze({
  ORIGINAL_BOARD, K2_BOARD, UNSAFE_GROUP_BOARD,
  inputOf, contextOf, defaultProof, findDefault,
  buildManualK2Proof, buildUnsupportedGroupProof, buildExtraSourceProof,
  checked, stepNames, runAll,
});

if (require.main === module) runAll();
