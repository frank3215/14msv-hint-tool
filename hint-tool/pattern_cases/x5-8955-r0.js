'use strict';
// X source research acceptance for X5-8955 r0.
//
// Both the original board and a changed-premise promotion call the same
// production search entry: Cases.generateProof with an explicit registry
// extension containing only the independent X source operator. No count step,
// premise choice or composition is written by hand in this file.
const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Count = require('../count_bounds_core');
const Cases = require('../proof_cases');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const State = require('../proof_state');
const Operators = require('../proof_operators');
const Source = require('../proof_cross_count_source');
const CrossView = require('../proof_cross_count_view');

const ORIGINAL = {
  rows: ['...1.', '3....', '.....', '3..42', '.....'],
  reach: 2,
  clues: [
    { cell: 3, value: 1, cross: true, reach: 2 },
    { cell: 18, value: 4, cross: true, reach: 2 },
  ],
  target: { cell: 1, value: 0 },
};

// Changed premises: 6x6 instead of 5x5, reach 1 instead of 2, clipped top arms,
// and a known flag on the higher clue's cross line.
const PROMOTION = {
  rows: ['..1...', '......', '.F4...', '......', '......', '......'],
  reach: 1,
  clues: [
    { cell: 2, value: 1, cross: true, reach: 1 },
    { cell: 14, value: 4, cross: true, reach: 1 },
  ],
  target: { cell: 1, value: 0 },
};

const SEARCH_OPTIONS = Object.freeze({
  ms: 4000, work: 120000, checks: 7000, maxDepth: 0, avoidRefutation: true,
});
const LOW_ONLY = [1, 2, 4];
const SHARED = [8, 13];
const HIGH_ONLY = [16, 17, 23];
const ORIGINAL_VIEW = [
  { clue: 3, badge: '①', reach: 2, cells: [1, 2, 4, 8, 13], flags: [], need: 1,
    title: '蓝区恰有 1 颗雷' },
  { clue: 18, badge: '②', reach: 2, cells: [8, 13, 16, 17, 23], flags: [], need: 4,
    title: '蓝区恰有 4 颗雷' },
];
const PROMOTION_VIEW = [
  { clue: 2, badge: '①', reach: 1, cells: [1, 3, 8], flags: [], need: 1,
    title: '蓝区恰有 1 颗雷' },
  { clue: 14, badge: '②', reach: 1, cells: [8, 15, 20], flags: [13], need: 3,
    title: '蓝区全为雷' },
];

function makeContext(board, clues = board.clues) {
  const N = board.rows.length;
  const facts = Array.from(Core.parseRows(N, board.rows));
  return {
    N, n: N * N, rows: board.rows.slice(), facts,
    clues: clues.map(clue => ({ ...clue })), adj: Core.buildAdj(N),
    cross: true, reach: board.reach, total: null,
    target: { ...board.target }, version: 2,
    multi: false, liar: false, wall: false, cancellation: false,
  };
}

function extensionServices() {
  const registry = Composition.registry.operators[Source.OPERATOR]
    ? Composition.registry
    : Composition.createRegistry({ operators: Source.extension.operators });
  const runtime = Certificate.createRuntime(registry);
  return {
    registry, runtime,
    services: {
      registry,
      inspectOperator: runtime.inspectOperator,
      generateOperators: runtime.generateOperators,
      replayNode: runtime.replayNode,
      createReplayHandle: runtime.createReplayHandle,
      createConflictHandle: runtime.createConflictHandle,
    },
  };
}

function searchOnce(ctx, target = ctx.target, options = SEARCH_OPTIONS) {
  const env = extensionServices();
  const result = Cases.generateProof(ctx, Array.from(ctx.facts), target, { ...options }, env.services);
  return { ...env, result };
}

function initialState(ctx) {
  return State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
}

function inspectSourceStep(ctx, step, claims = step.claims) {
  const snap = State.snapshot(initialState(ctx));
  return Source.check(ctx, snap, { step, claims, premises: [] });
}

function stepName(step) {
  return step.op || step.rule?.type || step.kind;
}

function runAcceptedSearch(board) {
  const ctx = makeContext(board);
  const searched = searchOnce(ctx);
  assert.equal(searched.result.status, 'proved', '生产搜索未找到 X source 证书');
  const root = searched.result.node;
  assert(root.direct && !root.assumptions.length && !root.imports.length,
    '生产搜索应返回无假设的直接证书');
  const proof = {
    version: 2, N: ctx.N, rows: ctx.rows.slice(), facts: Array.from(ctx.facts),
    clues: ctx.clues.map(clue => ({ ...clue })), cross: true, reach: ctx.reach,
    total: null, target: { ...board.target }, mode: 'direct', root,
  };
  const checked = searched.runtime.verifyProof(proof);
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  assert(!checked.trace.assumptions.length);
  assert(checked.trace.steps.every(entry => !entry.children?.length &&
    !['cases', 'refute', 'lemma'].includes(entry.step.op) &&
    !['cases', 'refutation'].includes(entry.step.rule?.type)),
  '生产搜索应给出无分支直接证书');
  return {
    ctx, proof, checked, runtime: searched.runtime, registry: searched.registry,
    stats: searched.result.stats, ops: checked.trace.steps.map(entry => stepName(entry.step)),
  };
}

function searchRejectsChangedBoard(board, clues) {
  const ctx = makeContext(board, clues);
  const searched = searchOnce(ctx);
  assert.notEqual(searched.result.status, 'proved',
    '缺少关键授权线索后，同一生产搜索不应仍证明目标');
  return searched.result.status;
}

function plain(text) {
  return String(text).replace(/<br\s*\/?>/g, ' ').replace(/<[^>]*>/g, '');
}

function assertSourceViews(run, board, expected, label) {
  assert.equal(CrossView.handles('x.count-source'), true);
  assert.equal(CrossView.handles('x.count-project'), false);
  const entries = run.checked.trace.steps.filter(entry =>
    CrossView.handles(entry.step.op));
  assert.equal(entries.length, expected.length, label + ' 的 replay 来源步骤数不符');
  const outputs = entries.map((entry, index) => {
    const want = expected[index];
    const rendered = CrossView.renderStep(run.proof, entry, { number: index + 1 });
    assert(rendered, label + ' 来源卡片未渲染');
    const analysis = rendered.analysis, card = rendered.card;
    assert.equal(analysis.op, 'x.count-source');
    assert.equal(analysis.clue.cell, want.clue);
    assert.equal(analysis.reach, want.reach);
    assert.deepEqual(analysis.cells, want.cells);
    assert.deepEqual(analysis.flags, want.flags);
    assert.equal(analysis.need, want.need);
    assert.deepEqual(Array.from(card.after), Array.from(entry.before),
      '来源卡片前后不得改变定格');
    assert.equal(plain(card.title), want.title);
    assert.deepEqual([...card.opts.regionColors.keys()].sort((a, b) => a - b), want.cells,
      '着色未知组必须恰为 X 自身十字线格组');
    assert.equal(card.opts.clueBadges.get(want.clue), want.badge);
    assert(card.references.clues.includes(want.clue));
    for (const flag of want.flags)
      assert(card.opts.letters.has(flag), '已知旗没有用字母标记');
    if (want.cells.includes(board.target.cell)) {
      assert(card.opts.letters.has(board.target.cell), '组内目标没有单列字母');
      assert(rendered.text.includes('绿框'));
    } else {
      assert.equal(card.opts.letters.has(board.target.cell), false,
        '组外目标不应被该来源卡单列');
    }
    assert(rendered.text.includes('按 [X] 规则'));
    assert(rendered.text.includes(`各到第 ${want.reach} 格`));
    assert(rendered.text.includes('棋盘边界外的部分裁短'));
    assert(!/八邻|周围八格|名额|容量/.test(rendered.text + plain(card.title)),
      '卡片文案不得使用普通八邻或禁用抽象词');
    assert(rendered.html.includes(`data-proof-number="${index + 1}"`));
    assert(rendered.html.includes('wr-blue'));
    assert.equal(CrossView.html(run.proof, entry, { number: index + 1 }), rendered.html);
    assert.equal(CrossView.text(run.proof, entry, { number: index + 1 }), rendered.text);
    const custom = CrossView.card(run.proof, entry,
      { number: index + 7, writer: rendered.writer });
    assert.equal(custom.card.number, index + 7);
    return rendered;
  });
  const traced = CrossView.renderTrace(run.proof, run.checked.trace, { number: 1 });
  assert.equal(traced.items.length, expected.length);
  assert(traced.html.includes('px-count-source'));
  assert(traced.text.includes('按 [X] 规则'));
  return outputs;
}

function assertViewRejects(proof, entry, pattern, message) {
  assert.throws(() => CrossView.card(proof, entry), error =>
    pattern.test(error?.message || ''), message);
}

function inspectResearch() {
  const original = runAcceptedSearch(ORIGINAL);
  const promotion = runAcceptedSearch(PROMOTION);
  assert.deepEqual(original.ops, [
    'x.count-source', 'x.count-source', 'remainder', 'bool.unique-intersection',
  ]);
  assert.deepEqual(promotion.ops, [
    'x.count-source', 'x.count-source', 'count-fill', 'count-fill',
  ]);

  // The exact X regions and flag subtraction are checked independently of adj.
  const originalInitial = initialState(original.ctx);
  const lowInfo = Source.analyze(original.ctx, State.snapshot(originalInitial), { cell: 3, value: 1 });
  const highInfo = Source.analyze(original.ctx, State.snapshot(originalInitial), { cell: 18, value: 4 });
  assert.deepEqual(lowInfo.cells, [...LOW_ONLY, ...SHARED].sort((a, b) => a - b));
  assert.deepEqual(highInfo.cells, [...SHARED, ...HIGH_ONLY].sort((a, b) => a - b));
  assert.deepEqual(lowInfo.flags, []);
  assert.deepEqual(highInfo.flags, []);
  assert.deepEqual(original.ctx.adj, Core.buildAdj(original.ctx.N),
    '生产搜索上下文不应改写普通八邻表');

  const promotionInitial = initialState(promotion.ctx);
  const promotedLow = Source.analyze(promotion.ctx, State.snapshot(promotionInitial), { cell: 2, value: 1 });
  const promotedHigh = Source.analyze(promotion.ctx, State.snapshot(promotionInitial), { cell: 14, value: 4 });
  assert.deepEqual(promotedLow.cells, [1, 3, 8]);
  assert.deepEqual(promotedHigh.cells, [8, 15, 20]);
  assert.deepEqual(promotedHigh.flags, [13]);
  assert.equal(promotedHigh.need, 3);
  const originalViews = assertSourceViews(original, ORIGINAL, ORIGINAL_VIEW, '原盘');
  const promotionViews = assertSourceViews(promotion, PROMOTION, PROMOTION_VIEW, '推广盘');

  // The source reads only authorized clues and independently recomputes X geometry.
  const originalSnap = State.snapshot(originalInitial);
  assert.equal(Source.analyze(original.ctx, originalSnap, { cell: 3, value: 2 }), null,
    '授权读数不符时来源必须拒绝');
  const spoofedRowsBoard = {
    ...ORIGINAL,
    rows: ORIGINAL.rows.map((row, r) => r === 3 ? '3..32' : row),
  };
  const spoofedRowsCtx = makeContext(spoofedRowsBoard);
  assert.equal(Source.analyze(spoofedRowsCtx, State.snapshot(initialState(spoofedRowsCtx)),
    { cell: 18, value: 4 }), null, '盘面数字与授权读数不一致时来源必须拒绝');
  const noLowCtx = makeContext(ORIGINAL, [ORIGINAL.clues[1]]);
  assert.equal(Source.analyze(noLowCtx, State.snapshot(initialState(noLowCtx)),
    { cell: 3, value: 1 }), null, '未授权的盘面数字不能成为来源');

  // A separate unit probe shows that X geometry does not come from ctx.adj.
  // Production searches above keep the real Core.buildAdj table and ctx.cross.
  const withoutAdj = { ...original.ctx, adj: undefined };
  assert.deepEqual(
    Source.analyze(withoutAdj, originalSnap, { cell: 3, value: 1 }).cells,
    lowInfo.cells, 'X 来源不应依赖 ctx.adj');
  const sourceStep = original.proof.root.steps[0];
  assert(inspectSourceStep(original.ctx, sourceStep), '正确的 X 来源步骤应通过独立 check');
  const ordinaryCells = original.ctx.adj[3]
    .filter(cell => original.ctx.facts[cell] === -1).sort((a, b) => a - b);
  assert.notDeepEqual(ordinaryCells, lowInfo.cells, '本盘普通八邻与十字线必须不同');
  const forgedClaims = structuredClone(sourceStep.claims);
  forgedClaims[0].prop.body.cells = ordinaryCells;
  assert.equal(inspectSourceStep(original.ctx, sourceStep, forgedClaims), false,
    'X 来源 check 必须重算十字线并拒绝普通八邻格');

  // View checks consume only real replayed entries, then reject tampered copies.
  const originalLowEntry = original.checked.trace.steps.find(entry =>
    entry.step.op === 'x.count-source' && entry.step.args.clue.cell === 3);
  const promotionHighEntry = promotion.checked.trace.steps.find(entry =>
    entry.step.op === 'x.count-source' && entry.step.args.clue.cell === 14);
  const forgedViewEntry = structuredClone(originalLowEntry);
  forgedViewEntry.step.claims[0].prop.body.cells = ordinaryCells;
  forgedViewEntry.facts[0].content.body.cells = ordinaryCells;
  assertViewRejects(original.proof, forgedViewEntry, /独立重算/,
    'view 必须经 Source.check 拒绝普通八邻格');
  const wrongSide = structuredClone(originalLowEntry);
  wrongSide.step.claims[0].prop.body.side = 'min';
  wrongSide.facts[0].content.body.side = 'min';
  assertViewRejects(original.proof, wrongSide, /普通精确计数|独立重算/,
    'view 必须拒绝非 exact 计数');
  const mismatchedFact = structuredClone(originalLowEntry);
  mismatchedFact.facts[0].content.body.value = 2;
  assertViewRejects(original.proof, mismatchedFact, /重放事实/,
    'view 必须核对重放 facts 与 claims');
  const movedAfter = structuredClone(originalLowEntry);
  movedAfter.after[1] = 0;
  assertViewRejects(original.proof, movedAfter, /前后不得改变/,
    'view 必须拒绝来源步骤夹带定格');
  const withPremise = structuredClone(originalLowEntry);
  withPremise.step.premises = [{ kind: 'clue', cell: 3 }];
  withPremise.premises = [{ ref: { kind: 'clue', cell: 3 }, fact: null }];
  assertViewRejects(original.proof, withPremise, /不能带前提/,
    'view 必须拒绝带前提的来源步骤');
  const twoClaims = structuredClone(originalLowEntry);
  twoClaims.step.claims.push(structuredClone(twoClaims.step.claims[0]));
  assertViewRejects(original.proof, twoClaims, /恰有一个结论/,
    'view 必须拒绝多结论来源步骤');
  const missingClueProof = {
    ...original.proof,
    clues: original.proof.clues.filter(clue => clue.cell !== 3),
  };
  assertViewRejects(missingClueProof, originalLowEntry, /独立重算/,
    'view 必须拒绝未授权线索');
  const changedReachProof = {
    ...original.proof, reach: 1,
    clues: original.proof.clues.map(clue => ({ ...clue, reach: 1 })),
  };
  assertViewRejects(changedReachProof, originalLowEntry, /独立重算/,
    'view 必须按授权 reach 重算并拒绝旧声明');
  const noFlagRows = PROMOTION.rows.map((row, r) => r === 2 ? '..4...' : row);
  const noFlagProof = {
    ...promotion.proof, rows: noFlagRows,
    facts: Array.from(Core.parseRows(promotion.ctx.N, noFlagRows)),
  };
  const noFlagEntry = structuredClone(promotionHighEntry);
  noFlagEntry.before[13] = -1;
  noFlagEntry.after[13] = -1;
  assertViewRejects(noFlagProof, noFlagEntry, /独立重算/,
    'view 必须按当前 known flags 重算并拒绝旧计数');

  // Removed known flag and changed reach invalidate the old source declaration.
  const movedFlagBoard = {
    ...PROMOTION,
    rows: PROMOTION.rows.map((row, r) => r === 2 ? '..4...' : row),
  };
  const movedFlagCtx = makeContext(movedFlagBoard);
  const promotionSourceStep = promotion.proof.root.steps[1];
  assert.equal(inspectSourceStep(movedFlagCtx, promotionSourceStep), false,
    '撤去已知旗后，旧剩余雷数声明必须被拒绝');
  const movedFlagInfo = Source.analyze(movedFlagCtx, State.snapshot(initialState(movedFlagCtx)),
    { cell: 14, value: 4 });
  assert.deepEqual(movedFlagInfo.flags, []);
  assert.deepEqual(movedFlagInfo.cells, [8, 13, 15, 20]);
  assert.equal(movedFlagInfo.need, 4);

  const reachTwoBoard = {
    ...PROMOTION,
    reach: 2,
    clues: PROMOTION.clues.map(clue => ({ ...clue, reach: 2 })),
  };
  const reachTwoCtx = makeContext(reachTwoBoard);
  assert.equal(inspectSourceStep(reachTwoCtx, promotionSourceStep), false,
    '改变 reach 后，旧十字线声明必须被拒绝');
  const reachTwoInfo = Source.analyze(reachTwoCtx, State.snapshot(initialState(reachTwoCtx)),
    { cell: 14, value: 4 });
  assert.deepEqual(reachTwoInfo.flags, [13]);
  assert.deepEqual(reachTwoInfo.cells, [8, 12, 15, 16, 20, 26]);
  assert.equal(reachTwoInfo.need, 3);

  // The ordinary clue guards remain untouched; only the new source reads X.
  assert.equal(Count.physicalClue(original.ctx, original.ctx.facts, 3), null,
    'physicalClue 的 cross 守卫被改动');
  const ordinarySource = {
    kind: 'operator', op: 'count.source', args: {}, children: [],
    premises: [{ kind: 'clue', cell: 3 }],
    claims: [{ id: 1, prop: { theory: 'count',
      body: { cells: [...LOW_ONLY, ...SHARED].sort((a, b) => a - b), side: 'exact', value: 1 } } }],
  };
  assert.equal(Operators.inspectOperator(original.ctx, originalInitial, ordinarySource), null,
    'clueInfo 的 cross 守卫被改动');

  // Same production search with either authorized clue removed.
  const negativeSearch = {
    originalNoHigh: searchRejectsChangedBoard(ORIGINAL, [ORIGINAL.clues[0]]),
    originalNoLow: searchRejectsChangedBoard(ORIGINAL, [ORIGINAL.clues[1]]),
    promotionNoHigh: searchRejectsChangedBoard(PROMOTION, [PROMOTION.clues[0]]),
    promotionNoLow: searchRejectsChangedBoard(PROMOTION, [PROMOTION.clues[1]]),
  };
  const withoutHighCtx = makeContext(ORIGINAL, [ORIGINAL.clues[0]]);
  assert.equal(Source.analyze(withoutHighCtx, State.snapshot(initialState(withoutHighCtx)),
    { cell: 18, value: 4 }), null);

  const defaultChecked = Certificate.verifyProof(original.proof);
  const defaultRegistered = Composition.registry.operators[Source.OPERATOR] !== undefined;
  assert(defaultChecked.ok || /未注册算子/.test(defaultChecked.errors.join('；')),
    '默认校验既未通过，也不应给出与未登记无关的错误');
  const plannedCards = Certificate.planProofCards(original.checked.trace).map(card =>
    card.step?.op || card.step?.rule?.type || card.type);

  return {
    searchEntry: 'Cases.generateProof(..., services={registry,generateOperators,inspectOperator,replayNode,createReplayHandle,createConflictHandle})',
    original: {
      ops: original.ops,
      steps: original.proof.root.steps.length,
      verified: original.checked.ok,
      sourceExact: [
        { cells: lowInfo.cells, value: lowInfo.need },
        { cells: highInfo.cells, value: highInfo.need },
      ],
    },
    promotion: {
      size: promotion.ctx.N,
      reach: promotion.ctx.reach,
      ops: promotion.ops,
      steps: promotion.proof.root.steps.length,
      verified: promotion.checked.ok,
      sourceExact: [
        { cells: promotedLow.cells, value: promotedLow.need },
        { cells: promotedHigh.cells, flags: promotedHigh.flags, value: promotedHigh.need },
      ],
    },
    guards: { physicalClue: false, clueInfo: false },
    independentCheck: {
      usesCrossRegion: true,
      ordinaryEightNeighborRejected: ordinaryCells,
      authorizedValueMismatchRejected: true,
      boardDigitMismatchRejected: true,
      unauthorizedClueRejected: true,
      flagRemovedRejectsOldClaim: true,
      reachChangedRejectsOldClaim: true,
      ctxAdjUnchanged: true,
    },
    negativeSearch,
    defaultRegistered,
    defaultVerify: defaultChecked.ok ? 'ok' : defaultChecked.errors[0],
    plannedCards,
    viewChecks: {
      entrySource: 'verified runtime replay steps',
      originalTitles: originalViews.map(item => plain(item.card.title)),
      promotionTitles: promotionViews.map(item => plain(item.card.title)),
      interfaces: ['handles', 'card', 'html', 'text', 'renderStep', 'renderTrace'],
      crossOnlyColoring: true,
      cluesNumbered: true,
      flagsLettered: true,
      targetInGroupLettered: true,
      noStateAssignment: true,
      rejectedTampers: [
        'ordinary-eight-neighbor-cells', 'non-exact-claim', 'fact-claim-mismatch',
        'after-state-assignment', 'nonempty-premises', 'multiple-claims',
        'unauthorized-clue', 'changed-reach', 'removed-known-flag',
      ],
    },
  };
}

function find(ctx, st, goal) {
  const searched = searchOnce(ctx, goal);
  return searched.result.status === 'proved' ? searched.result.node : null;
}

module.exports = {
  board: {
    N: 5, cross: true, reach: 2, rows: ORIGINAL.rows.slice(),
    clues: ORIGINAL.clues.map(clue => ({ ...clue })), target: { ...ORIGINAL.target },
  },
  find,
  uses: ['x.count-source', 'remainder', 'bool.unique-intersection'],
  maxSteps: 4,
  reject: {
    op: 'x.count-source',
    change(board) {
      board.clues = board.clues.filter(clue => clue.cell !== 3);
    },
  },
  inspectResearch,
};

if (require.main === module) {
  const report = inspectResearch();
  console.log('PASS x5-8955-r0 production X source search');
  console.log(JSON.stringify(report, null, 2));
}
