'use strict';

/*
 * Public-entry checks for the frozen r6 row and its genuine promotion.
 *
 * Both fixtures call Prover.proveHint with no options.  The support code also
 * exercises the local generator/checker directly and verifies the complete
 * public replay plus the reader view.  It never supplies a hand-written
 * certificate to the production search.
 */

const assert = require('node:assert/strict');
const P = require('../prover.js');
const Core = require('../proof_core.js');
const Rules = require('../proof_rules.js');
const SnakeProof = require('../snake_proof.js');
const View = require('../proof_no_mine_neighbor_view.js');

const ORIGINAL = require('./s5-12508-r6.js');
const PROMOTED = require('./s5-12508-r6-promoted.js');

const NO_PARTNER = 'bool.domino-no-partner-safe';
const BANNED = /容量|名额|份雷|计数扣减|联立|反向|反证|分类|假设|枚举|矛盾|如果|若|有雷时|undefined|NaN|\u0001|\u0002/;
const stripHtml = value => String(value || '').replace(/<[^>]*>/g, '');
const sorted = cells => Array.from(cells).sort((a, b) => a - b);

function assertEvidence(board) {
  assert(Array.isArray(board.rows) && board.rows.length >= 1, '盘面 rows 无效');
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows, board.wall === true), '盘面编码无效');
  assert(Core.validTarget(board.target, N * N), '目标格无效');
  assert(Array.isArray(board.evidence), '缺少精确 evidence');
  const allowed = new Set(['clue', 'total', 'snake', 'domino']);
  assert(board.evidence.every(item => item && allowed.has(item.kind)),
    '本样例的 evidence 只含已授权规则或线索');
  const evidenceClues = board.evidence
    .filter(item => item.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  assert.deepEqual(evidenceClues, board.clues || [],
    'board.clues 必须与 evidence 中的线索完全一致');
  if (board.total !== undefined && board.total !== null)
    assert.equal(board.total, board.evidence.find(item => item.kind === 'total')?.value,
      '盘面总雷数必须由 evidence 授权');
  else assert(!board.evidence.some(item => item.kind === 'total'),
    '没有授权总雷数时不得放入 total');
}

function inputOf(board) {
  assertEvidence(board);
  const input = {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence: structuredClone(board.evidence),
  };
  if (board.snake === true) input.snake = true;
  if (board.domino === true) input.domino = true;
  if (Number.isInteger(board.total)) input.total = board.total;
  return input;
}

function contextOf(board) {
  const N = board.rows.length;
  const rows = board.rows.slice();
  const facts = Array.from(Core.parseRows(N, rows, board.wall === true));
  return {
    N, n: N * N, rows, facts,
    clues: structuredClone(board.clues || []),
    adj: Core.buildAdj(N),
    target: { ...board.target },
    snake: board.snake === true,
    domino: board.domino === true,
    multi: false, liar: false, wall: board.wall === true,
    conn: false, outside: false, quad: false, triple: false,
    cancellation: false, cross: false, p: false, e: false,
    total: Number.isInteger(board.total) ? board.total : null,
    version: 2,
  };
}

function noPartnerCandidates(ctx, facts) {
  return Rules.createLocalRules(ctx).capacityCandidates(facts)
    .filter(step => step.rule?.type === 'domino-no-partner-safe');
}

function legacyNoPartner(rule) {
  return {
    kind: 'derive',
    rule: {
      type: 'domino-no-partner-safe',
      target: rule.target,
      neighbors: rule.neighbors.slice(),
    },
    conclusions: [{ cell: rule.target, val: 0 }],
  };
}

function checkLocalRules() {
  const originalCtx = contextOf(ORIGINAL.board);
  const originalCandidates = noPartnerCandidates(originalCtx, originalCtx.facts);
  assert.equal(originalCandidates.length, 1, '原盘 S 应生成恰好一条无雷邻候选');
  const rule = originalCandidates[0].rule;
  assert.equal(rule.target, 6);
  assert.deepEqual(sorted(rule.neighbors), [1, 5, 7, 11]);
  assert.equal(Rules.verifyDerive(originalCtx, legacyNoPartner(rule), originalCtx.facts, new Map()), null,
    '原盘 S 无雷邻步骤应通过独立 checker');
  const generatedByNext = Rules.createLocalRules(originalCtx).next(originalCtx.facts, false, false);
  assert.equal(generatedByNext?.rule?.type, 'domino-no-partner-safe',
    'dominoCapacity 上游入口应对 S 返回基础无雷邻步骤');

  const removed = originalCtx.facts.slice();
  removed[1] = -1;
  assert.ok(Rules.verifyDerive(originalCtx, legacyNoPartner(rule), removed, new Map()),
    '移除安全正交邻 1 后 checker 必须拒绝原盘步骤');
  assert.equal(noPartnerCandidates(originalCtx, removed).some(step => step.rule.target === 6), false);

  // S may use the shared necessary condition, but never D's stronger
  // partner/uniqueness theorems.
  const dOnly = Rules.verifyDerive(originalCtx, {
    kind: 'derive',
    rule: { type: 'domino-shared-partner-safe' },
    conclusions: [{ cell: 6, val: 0 }],
  }, originalCtx.facts, new Map());
  assert.ok(dOnly && dOnly.includes('[D]'), 'S 不得获得 D 专属搭档规则');
  assert.equal(Rules.verifyDerive({ ...originalCtx, domino: false, snake: false }, legacyNoPartner(rule),
    originalCtx.facts, new Map())?.includes('[D]'), true, '关闭 S/D 后无雷邻定理必须拒绝');
  // Ordinary [D] and [S] accept the legacy state-only rule.
  const dCtx = { ...originalCtx, snake: false, domino: true };
  assert.equal(Rules.verifyDerive(dCtx, legacyNoPartner(rule), dCtx.facts, new Map()), null,
    '普通 [D] 无雷邻步骤应通过独立 checker');
  // Keep the original N/X reader guard unchanged: the v2 public atom will
  // independently read board state after mixed-mode safe facts are checked.
  for (const [mode, prefix] of [['cancellation', '[N]'], ['cross', '[X]']]) {
    const guarded = { ...originalCtx, [mode]: true };
    const error = Rules.verifyDerive(guarded, legacyNoPartner(rule), guarded.facts, new Map());
    assert.ok(error && error.includes(prefix) && error.includes('普通线索规则'),
      `${mode} 下原始 legacy 无雷邻必须由原 reader guard 拒绝`);
  }
  return {
    originalCandidate: originalCandidates[0],
    dOnlyRejected: true,
    removedRejected: true,
    legacyNxRejected: true,
  };
}

function checkV1DView() {
  const N = 3, rows = ['???', '?.?', '???'];
  const facts = Array.from(Core.parseRows(N, rows, false));
  const proof = {
    version: 1, N, rows, facts, clues: [], domino: true,
    target: { cell: 4, value: 0 }, mode: 'direct',
    root: {
      direct: true,
      steps: [{
        kind: 'derive',
        rule: { type: 'domino-no-partner-safe', target: 4, neighbors: [1, 3, 5, 7] },
        conclusions: [{ cell: 4, val: 0 }],
      }],
    },
  };
  const replay = P.verifyProof(structuredClone(proof));
  assert.equal(replay.ok, true, 'v1 [D] 证书应通过公共重放');
  const verdict = View.verify(structuredClone(proof), structuredClone(replay.trace));
  assert.equal(verdict.ok, true, 'View.verify 应默认支持 v1 完整整链');
  const rendered = View.render(structuredClone(proof), structuredClone(replay.trace));
  assert.equal(rendered.cards.length, 1, 'v1 [D] 无雷邻应只有一张卡');
  assert.equal(stripHtml(rendered.cards[0].title).trim(), 'A为空');
  assert(stripHtml(rendered.text).includes('[D] 中每颗雷的上下左右必须有一个雷搭档'),
    'v1 [D] 卡面应保留多米诺的搭档说法');
  return { cards: 1, title: 'A为空' };
}

function checkPromotedSnakeCompletion() {
  const board = PROMOTED.board, N = board.rows.length;
  const facts = Array.from(Core.parseRows(N, board.rows, false));
  const afterClue = facts.slice();
  afterClue[7] = Core.SAFE;
  const afterGoal = afterClue.slice();
  afterGoal[12] = Core.SAFE;
  const complete = state => state.map((value, cell) =>
    cell === 23 || cell === 24 ? Core.MINE : value === Core.MINE ? Core.MINE : Core.SAFE);
  for (const [name, state] of [['clue0', afterClue], ['goal', afterGoal]]) {
    const full = complete(state);
    assert.equal(SnakeProof.checkClues(full, N, board.clues).ok, true,
      `${name}: 完成盘面必须仍满足授权线索`);
    const snake = SnakeProof.inspectSnake(full, N);
    assert.equal(snake.ok, true, `${name}: 完成盘面必须仍有一条合法蛇`);
    assert.deepEqual(snake.mines, [23, 24], `${name}: 两雷蛇应保持足够构造`);
    assert.deepEqual(snake.endpoints, [23, 24], `${name}: 合法蛇应恰有两个端点`);
  }
  return { afterClueSnake: true, afterGoalSnake: true };
}

function checkSample(name, fixture) {
  const board = fixture.board;
  assertEvidence(board);
  const input = inputOf(board);
  const found = P.proveHint(structuredClone(input));
  assert.equal(found.ok, true,
    `${name}: 无 options 公共 Prover.proveHint 未找到证明：${found.error || 'unknown'}`);
  const proof = found.proof;
  assert.equal(proof.mode, 'direct', `${name}: 必须是直接证明`);
  assert.equal(proof.version, 2, `${name}: [S] 必须走 v2 证书`);
  assert.equal(proof.root.direct, true, `${name}: 根证明必须是直接证明`);
  assert.deepEqual(proof.clues, board.clues || [], `${name}: 证明不得加入未授权线索`);
  assert.equal(proof.total ?? null, null, `${name}: 证明不得加入总雷数`);
  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true,
    `${name}: 公共 Certificate.verifyProof 失败：${checked.errors.join('；')}`);
  const trace = checked.trace;
  assert.equal(trace.status, 'proved');
  assert.equal(trace.scope, 'root');
  assert.equal(trace.assumptions.length, 0);
  assert(trace.steps.every(entry => !entry.children?.length), `${name}: 不允许分支`);
  const expectedOps = name === 'original'
    ? [NO_PARTNER]
    : ['clue-unit', NO_PARTNER];
  assert.deepEqual(trace.steps.map(entry => entry.step.op || entry.step.rule?.type),
    expectedOps, `${name}: 生产入口必须生成约定的无雷邻链`);
  for (const entry of trace.steps) {
    for (const ref of entry.step.premises || []) {
      if (ref.kind === 'clue')
        assert((board.clues || []).some(clue => clue.cell === ref.cell &&
          (ref.value === undefined || ref.value === clue.value)),
        `${name}: 引用了未授权线索`);
    }
  }

  const verified = View.verify(structuredClone(proof), structuredClone(trace));
  assert.equal(verified.ok, true, `${name}: View.verify 拒绝公共整链：${verified.errors.join('；')}`);
  const rendered = View.render(structuredClone(proof), structuredClone(trace));
  for (const output of [P.renderProofText(proof), P.renderProofHtml(proof)])
    assert(stripHtml(output).includes('A为空'), `${name}: 共享生产渲染必须保留明确结论`);
  assert.equal(rendered.cards.length, name === 'original' ? 1 : 2,
    `${name}: 每步都应有明确图卡归属`);
  for (const [index, card] of rendered.cards.entries()) {
    assert.deepEqual(Array.from(card.after), Array.from(trace.steps[index].after),
      `${name}: 第 ${index + 1} 张图卡没有落到对应重放后状态`);
    const visible = stripHtml(card.title) + stripHtml(card.text) + stripHtml(card.figureCaption);
    assert(!BANNED.test(visible), `${name}: 图卡出现禁用抽象词或未解析占位符：${visible}`);
  }
  assert.equal(rendered.items.length, trace.steps.length,
    `${name}: 公共 trace 的每一步都必须归入一张卡`);
  if (name === 'original') {
    const card = rendered.cards[0];
    assert.equal(stripHtml(card.title).trim(), 'A为空');
    assert.equal(card.after[board.target.cell], 0);
    assert.deepEqual(rendered.items[0].info.neighbors, [1, 5, 7, 11]);
    const body = stripHtml(card.text);
    assert(body.includes('每颗雷的上下左右必须紧挨着另一颗雷'), '原盘卡必须写出 [S] 的必要性质');
    assert(body.includes('A的上下左右邻格'), '原盘卡必须点名目标四邻');
    assert(body.includes('所以A为空'), '原盘卡必须直接收束到 A 为空');
    assert(!card.references?.clues?.length, '原盘无授权线索，卡面不得引用线索');
  } else {
    const first = rendered.cards[0], last = rendered.cards[1];
    assert.equal(stripHtml(first.title).trim(), 'B为空');
    assert.equal(stripHtml(last.title).trim(), 'A为空');
    assert.equal(rendered.items[0].info.kind, 'clue-unit');
    assert.equal(rendered.items[1].info.kind, 'no-neighbor');
    assert.equal(rendered.items[0].info.clue.cell, 2);
    assert.deepEqual(rendered.items[0].info.cells, [7]);
    assert.deepEqual(rendered.items[1].info.neighbors, [7, 11, 13, 17]);
    assert.equal(first.after[7], 0);
    assert.equal(last.after[12], 0);
    assert(first.references.clues.includes(2), '线索前置卡必须标出授权线索 2');
    assert(stripHtml(first.text).includes('读数是 0'), '线索前置卡必须写出读数 0');
    assert(stripHtml(last.text).includes('每颗雷的上下左右必须紧挨着另一颗雷'));
  }

  // A supplied trace cannot omit or alter any checked step.
  const omitted = { ...trace, steps: trace.steps.slice(0, -1) };
  assert.equal(View.verify(structuredClone(proof), omitted).ok, false,
    `${name}: 省略末步必须拒绝`);
  const altered = structuredClone(trace);
  altered.steps[0].after[board.target.cell] = 1;
  assert.equal(View.verify(structuredClone(proof), altered).ok, false,
    `${name}: 篡改重放后状态必须拒绝`);

  return { input, found, proof, checked, trace, rendered };
}

function find(ctx, initial, target, fixture) {
  assert(fixture && fixture.board, '必须传入含 board 的独占样例');
  if (ctx) {
    assert.deepEqual(ctx.rows, fixture.board.rows, 'ctx.rows 与样例不符');
    assert.deepEqual(ctx.target, fixture.board.target, 'ctx.target 与样例不符');
    if (fixture.board.clues)
      assert.deepEqual(ctx.clues, fixture.board.clues, 'ctx.clues 与样例不符');
  }
  if (initial && target)
    assert.equal(initial[target.cell], -1, '目标格在传入状态中必须未定');
  return checkSample(fixture === ORIGINAL ? 'original' : 'promoted', fixture).proof.root;
}

function main() {
  const rules = checkLocalRules();
  const v1D = checkV1DView();
  const promotedSnake = checkPromotedSnakeCompletion();
  const original = checkSample('original', ORIGINAL);
  const promoted = checkSample('promoted', PROMOTED);
  console.log(JSON.stringify({
    rules: {
      originalTarget: rules.originalCandidate.rule.target,
      dOnlyRejected: rules.dOnlyRejected,
      removedRejected: rules.removedRejected,
      legacyNxRejected: rules.legacyNxRejected,
    },
    v1D,
    promotedSnake,
    original: {
      ops: original.trace.steps.map(entry => entry.step.op || entry.step.rule?.type),
      cards: original.rendered.cards.length,
      cardsTitle: original.rendered.cards.map(card => stripHtml(card.title).trim()),
    },
    promoted: {
      ops: promoted.trace.steps.map(entry => entry.step.op || entry.step.rule?.type),
      cards: promoted.rendered.cards.length,
      cardsTitle: promoted.rendered.cards.map(card => stripHtml(card.title).trim()),
    },
  }, null, 2));
}

if (require.main === module)
  main();

module.exports = {
  find,
  checkLocalRules,
  checkV1DView,
  checkPromotedSnakeCompletion,
  checkSample,
  contextOf,
  inputOf,
  noPartnerCandidates,
};
