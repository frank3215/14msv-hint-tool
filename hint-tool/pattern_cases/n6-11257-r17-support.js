'use strict';

/*
 * Shared acceptance support for the two cancellation zero-fill samples.
 * Both samples use the default public prover with their original evidence.
 * No sample generator, operator registry or proof template is injected.
 */

const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Engine = require('../engine');
const State = require('../proof_state');
const Certificate = require('../proof_certificate');
const Prover = require('../prover');
const ColorDifference = require('../proof_color_difference');
const ZeroFill = require('../proof_cancellation_zero_fill');
const ZeroFillView = require('../proof_cancellation_zero_fill_view');

const plain = value => String(value).replace(/<[^>]*>/g, '');
const sorted = cells => Array.from(cells).sort((a, b) => a - b);
const sameCells = (a, b) => a.length === b.length &&
  a.every((cell, index) => cell === b[index]);
const stepName = step => step.op || step.rule?.type;

function context(board) {
  const N = board.rows.length, n = N * N;
  const rows = board.rows.slice();
  const facts = Array.from(Core.parseRows(N, rows));
  const clues = (board.clues || []).map(clue => ({
    cell: clue.cell,
    value: clue.value,
  }));
  assert(Core.validRows(N, rows), '样例盘面无效');
  assert(Core.validTarget(board.target, n), '样例目标无效');
  assert.equal(facts[board.target.cell], -1, '目标格必须是未知格');
  assert.equal(Core.clueEvidenceError(N, rows, facts, clues,
    false, false, false, board.cancellation === true, false), null,
  '线索证据与盘面不符');
  return {
    ...board,
    N,
    n,
    rows,
    facts,
    clues,
    adj: Core.buildAdj(N),
    target: { ...board.target },
    version: 2,
    cancellation: board.cancellation === true,
    coloring: board.coloring || 'checker',
  };
}

function unknownCells(ctx) {
  return ctx.facts.flatMap((value, cell) => value === -1 ? [cell] : []);
}

function flagCells(ctx) {
  return ctx.facts.flatMap((value, cell) => value === 1 ? [cell] : []);
}

function checkFixture(ctx, fixture) {
  assert(ctx.cancellation === true && ctx.coloring === 'checker',
    '样例必须使用 checker [N] 相消');
  assert.equal(ctx.clues.length, 1, '最小证据只允许一条线索');
  assert.equal(ctx.clues[0].value, 0, '零线索相消需要读数为 0');
  assert(Number.isInteger(ctx.total), '最小证据需要总雷数');
  assert(Array.isArray(fixture.fullMines) && fixture.fullMines.length,
    '需要完整布局作样例自检');
  const mines = new Set(fixture.fullMines);
  assert.equal(mines.size, fixture.fullMines.length, '完整布局不能重复列格');
  assert.equal(mines.size, ctx.total, '完整布局雷数与总雷数不符');
  for (const flag of flagCells(ctx))
    assert(mines.has(flag), '完整布局遗漏已知旗 ' + flag);
  for (const cell of mines)
    assert(ctx.facts[cell] === 1 || ctx.facts[cell] === -1,
      '完整布局把已知安全格 ' + cell + ' 设成了雷');
  assert(mines.has(ctx.target.cell), '完整布局中目标格应为雷');

  for (let cell = 0; cell < ctx.n; cell++) {
    const clue = Engine.clueValue(
      ctx.rows[Math.floor(cell / ctx.N)][cell % ctx.N], false);
    if (clue < 0) continue;
    let signed = 0;
    for (const neighbor of ctx.adj[cell]) {
      if (mines.has(neighbor))
        signed += Engine.cancellationSign(ctx.N, neighbor, 'checker');
    }
    assert.equal(Math.abs(signed), clue,
      '完整布局不符合盘面线索 ' + cell);
  }
}

function inputFor(ctx, target = ctx.target) {
  assert(Array.isArray(ctx.evidence), '默认入口必须使用样例的原始 evidence');
  const evidence = structuredClone(ctx.evidence);
  assert.deepEqual(evidence.filter(entry => entry.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value })), ctx.clues,
  '默认入口的授权线索必须与 ctx.clues 一致');
  const total = evidence.find(entry => entry.kind === 'total');
  assert.equal(total?.value ?? null, ctx.total ?? null,
    '默认入口的总雷数必须与 evidence 一致');
  assert(evidence.every(entry => ['clue', 'total'].includes(entry.kind)),
    '默认入口只传原始线索与总数证据');
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    cancellation: ctx.cancellation === true,
    coloring: ctx.coloring,
    evidence,
    target: { ...target },
  };
}

function search(ctx, target = ctx.target) {
  return Prover.proveHint(inputFor(ctx, target));
}

function validateProof(ctx, target, proof, checked) {
  const goal = Certificate.directGoalSteps(checked.trace, target);
  const names = goal.map(entry => stepName(entry.step));
  assert.deepEqual(names, [
    ColorDifference.OP_BALANCE,
    ColorDifference.OP_UPPER_BOUND,
    'remainder',
  ], '目标依赖链应为相消、上界、余数填满三步');
  assert.equal(proof.root.steps.length, 3, '证书应恰好三步');
  assert.equal(checked.trace.assumptions.length, 0, '直接证明不能含假设');
  assert(checked.trace.steps.every(entry => !(entry.step.children || []).length),
    '直接证明不能含分支');

  const balance = proof.root.steps[0].claims[0].prop.body;
  const upper = proof.root.steps[1].claims[0].prop.body;
  const fill = proof.root.steps[2];
  assert.deepEqual(balance.positive,
    sorted(ctx.adj[ctx.clues[0].cell].filter(cell =>
      ctx.facts[cell] === -1 &&
      Engine.cancellationSign(ctx.N, cell, 'checker') > 0)),
  '正色组必须是零线索邻域内的未知格');
  assert.deepEqual(balance.negative,
    sorted(ctx.adj[ctx.clues[0].cell].filter(cell =>
      ctx.facts[cell] === -1 &&
      Engine.cancellationSign(ctx.N, cell, 'checker') < 0)),
  '负色组必须是零线索邻域内的未知格');
  assert.equal(balance.side, 'exact');
  assert.equal(balance.value, 0, '本组样例的已知旗不会改变两色相等');
  assert.equal(upper.side, 'max');
  assert.deepEqual(upper.cells, balance.negative,
    '相消方向应从较小正色组限制负色组');
  assert.equal(upper.value, Math.min(
    balance.positive.length, balance.negative.length),
  '负色组上限应来自相反颜色组的大小');

  assert.equal(fill.kind, 'bound');
  assert.equal(fill.rule.type, 'remainder');
  assert.deepEqual(fill.rule.from[0], { kind: 'total' },
    '全盘填满必须读取总雷数');
  assert.deepEqual(fill.rule.from.slice(1),
    [{ kind: 'prop', scope: 'root', id: proof.root.steps[1].claims[0].id }],
  '余数必须直接读取刚推出的负色组上限');
  assert.equal(fill.bound.side, 'min');
  assert.equal(fill.bound.value, fill.bound.cells.length,
    '剩余格必须恰好全部放雷');
  assert(fill.bound.cells.includes(target.cell),
    '目标格必须位于被填满的剩余组中');
  const expectedOutside = unknownCells(ctx).filter(cell =>
    !balance.negative.includes(cell));
  assert(sameCells(fill.bound.cells, expectedOutside),
    '剩余组应为全盘未知格扣除负色组');
  assert.equal(fill.conclusions.length, expectedOutside.length,
    '填满结论应列出剩余组全部格子');
  assert(fill.conclusions.every(item => item.val === 1),
    '剩余组每个格都应为雷');
  assert(checked.trace.steps[0].reads.some(read =>
    read.cell === ctx.clues[0].cell && read.val === 0),
  '第一步必须读取授权零线索');
  assert.equal(checked.trace.steps[0].reads.length, 1,
    '第一步不应读取其他数字线索');
  return { balance, upper, fill };
}

function assertReadableText(text) {
  assert(!/名额|容量|份雷|联立|坐标|格号/.test(text),
    '图卡不应使用抽象容量词、联立或坐标：' + text);
  assert(!/[=≤≥−+×÷]/.test(text), '图卡不应直接写算式：' + text);
  assert(!/第\s*\d+\s*[行列]|\(\s*\d+\s*[,，]\s*\d+\s*\)/.test(text),
    '图卡不应出现行列坐标：' + text);
  assert(!/假设|反证|分类|枚举|情况/.test(text),
    '直接图卡不应出现反证、分类或枚举：' + text);
}

function validateView(ctx, target, proof, checked, info, fixture) {
  const rendered = ZeroFillView.render(proof, checked.trace);
  const traceSteps = checked.trace.steps;
  assert.equal(rendered.items.length, 3, '应生成三张事实图卡');
  assert.deepEqual(rendered.items.map(item => item.op), [
    ColorDifference.OP_BALANCE,
    ColorDifference.OP_UPPER_BOUND,
    'count.remainder',
  ]);
  assert.deepEqual(rendered.items.map(item => item.role),
    ['balance', 'upper-bound', 'zero-fill'],
  '每张卡必须对应初为颜色相同、次为上限、末为填满');
  assert.deepEqual(rendered.items.map(item => item.scope),
    ['root', 'root', 'root']);
  for (let index = 0; index < traceSteps.length; index++) {
    assert.deepEqual(rendered.items[index].before,
      Array.from(traceSteps[index].before),
    '每张卡必须使用该步实际 before，不能套用最终状态');
    assert.deepEqual(rendered.items[index].after,
      Array.from(traceSteps[index].after),
    '每张卡 after 必须对应本次重放结论');
    assert.deepEqual(Array.from(rendered.cards[index].after),
      rendered.items[index].after,
    '图上状态必须与本次重放 after 一致');
  }
  assert.deepEqual(rendered.items[0].before, rendered.items[0].after,
    '第一张颜色相同卡只发表命题，不改变盘面');
  assert.deepEqual(rendered.items[1].before, rendered.items[1].after,
    '第二张上限卡只发表命题，不改变盘面');
  assert.equal(rendered.cards.length, 3);
  const titles = rendered.cards.map(card => plain(card.title));
  assert.deepEqual(titles, fixture.expectedTitles,
    '标题应直接写本步事实');
  for (const title of titles) {
    assert(!/[？?]/.test(title), '标题应是事实而非问句');
    assert(!/计数|扣减|方法/.test(title), '标题不能写做法');
  }
  const text = plain(rendered.text);
  assertReadableText(text);
  assert(text.includes('线索 ①'), '零线索应使用公共编号 ①');
  assert(rendered.html.includes('wr wr-orange'), '负色组应染成橙区');
  if (info.balance.positive.length > 1)
    assert(rendered.html.includes('wr wr-blue'), '多格正色组应染成蓝区');

  const card1 = rendered.cards[0], card2 = rendered.cards[1];
  const card3 = rendered.cards[2];
  assert.deepEqual(card1.opts.clueBadges.get(ctx.clues[0].cell), '①',
    '第一张图必须给授权线索标号 ①');
  for (const cell of info.balance.negative)
    assert(card1.opts.regionColors.has(cell),
      '第一张图的负色组必须着色');
  for (const cell of info.balance.positive)
    if (info.balance.positive.length > 1)
      assert(card1.opts.regionColors.has(cell),
        '第一张图的多格正色组必须着色');
  for (const cell of info.fill.bound.cells)
    assert.equal(card3.opts.regionColors.get(cell), 'blue',
      '最后一张图的剩余组必须染成蓝区');
  for (const cell of info.balance.negative)
    assert.equal(card3.opts.regionColors.get(cell), 'orange',
      '最后一张图的扣除组必须保留橙区');
  assert.equal(card3.opts.letters.get(target.cell), 'A',
    '最后一张图必须把目标标为 A');
  if (!info.balance.positive.includes(target.cell) &&
      !info.balance.negative.includes(target.cell)) {
    assert(!card1.opts.letters.has(target.cell),
      '第一张图没有引用目标时，不能提前给目标标字母');
    assert(!card2.opts.letters.has(target.cell),
      '第二张图没有引用目标时，不能提前给目标标字母');
  }
  if (info.balance.positive.length === 1) {
    const source = info.balance.positive[0];
    assert.equal(card1.opts.letters.get(source), 'B',
      '目标预留 A 后，第一张图的单格正组应为 B');
    assert.equal(card2.opts.letters.get(source), 'B',
      '同一单格正组跨卡保持 B');
  }
  const sharedLetters = new Map();
  for (const card of rendered.cards) {
    for (const [cell, letter] of card.opts.letters) {
      if (sharedLetters.has(cell))
        assert.equal(letter, sharedLetters.get(cell),
          '同一格跨卡必须保持同一字母');
      sharedLetters.set(cell, letter);
    }
  }
  assert.equal(card3.after[target.cell], 1, '最后一张图应把目标定格为雷');
  for (const cell of info.fill.bound.cells)
    assert.equal(card3.after[cell], 1, '最后一张图应显示剩余组全为雷');

  const copyTrace = () => traceSteps.map(entry => ({
    ...entry,
    before: Array.from(entry.before),
    after: Array.from(entry.after),
  }));
  const badScope = copyTrace();
  badScope[2].scope = 'other';
  assert.throws(() => ZeroFillView.render(proof, badScope), /scope/,
    '非当前 scope 的步骤不能进入图卡序列');
  const badBefore = copyTrace();
  badBefore[1].before[target.cell] = 1;
  assert.throws(() => ZeroFillView.render(proof, badBefore), /before/,
    '早卡不能使用与自身重放不一致的 before');
  const badRole = copyTrace();
  [badRole[0], badRole[1]] = [badRole[1], badRole[0]];
  assert.throws(() => ZeroFillView.render(proof, badRole), /角色/,
    '步骤角色顺序不符时不能生成图卡');

  // Exercise the public default presentation, not just the view adapter.
  const publicText = Prover.renderProofText(proof);
  assert(publicText.includes(rendered.text),
    '公共 Text 应逐字包含三张卡的实际推导');
  assert.deepEqual([...publicText.matchAll(/第 (\d+) 步：/g)]
    .map(match => Number(match[1])), [1, 2, 3],
  '公共 Text 必须恰好呈现三步');
  const html = Prover.renderProofHtml(proof);
  const numbers = [...html.matchAll(/data-proof-number="(\d+)"/g)]
    .map(match => Number(match[1]));
  assert.deepEqual(numbers, [1, 2, 3], '公共 HTML 必须恰好呈现三张卡');
  const publicTitles = [...html.matchAll(/data-proof-title="([^"]*)"/g)]
    .map(match => match[1]);
  assert.deepEqual(publicTitles, fixture.expectedTitles,
    '公共 HTML 必须选择同一组三步事实标题');
  const scopes = [...html.matchAll(/data-proof-scope="([^"]*)"/g)]
    .map(match => match[1]);
  assert.deepEqual(scopes, ['root', 'root', 'root'],
    '公共 HTML 三张卡必须使用实际 root scope');
  for (let index = 0; index < rendered.items.length; index++) {
    const body = rendered.items[index].html
      .slice(rendered.items[index].html.indexOf('>') + 1);
    assert(html.includes(body),
      '公共 HTML 第 ' + (index + 1) + ' 张卡应使用同一步的图与正文');
  }
  assert(html.includes('wr wr-orange') && html.includes('wr wr-blue'),
    '公共 HTML 保留实际蓝、橙组染色');
  assert(/class="pbadge c(?: [^"]*)?">①<\/span>/.test(html),
    '公共 HTML 保留授权线索编号 ①');
  return rendered;
}

function snapshotAfterUpper(ctx, proof, target) {
  let state = State.createState(ctx, Array.from(ctx.facts), {
    scope: 'root',
    version: 2,
  });
  for (const step of proof.root.steps.slice(0, 2)) {
    const effect = Certificate.inspectOperator(ctx, state, step);
    assert(effect, '前两步应被公共检查器接受');
    state = State.commitChecked(state, effect);
    assert(state, '前两步应能提交到证明状态');
  }
  return State.snapshot(state);
}

function validateDiscoveryAndDeletion(ctx, target, proof, info) {
  const snapshot = snapshotAfterUpper(ctx, proof, target);
  const proposals = [...ZeroFill.propose(ctx, snapshot, target)];
  assert(proposals.length > 0, '上限发布后，同一发现器应自然产出填满余数');
  const found = proposals[0].steps[0];
  assert.equal(found.rule.type, 'remainder');
  assert(sameCells(found.bound.cells, info.fill.bound.cells));
  assert.deepEqual(found.rule.from, info.fill.rule.from);

  const noUpper = {
    ...snapshot,
    facts: snapshot.facts.filter(fact =>
      !(fact.kind === 'prop' && fact.content?.theory === 'count' &&
        fact.content.body?.side === 'max')),
  };
  assert.equal([...ZeroFill.propose(ctx, noUpper, target)].length, 0,
    '删除已推出的颜色组上限后，不能形成填满余数');

  const loweredTotal = {
    ...ctx,
    total: ctx.total - 1,
    evidence: ctx.evidence.map(entry => entry.kind === 'total'
      ? { ...entry, value: entry.value - 1 } : { ...entry }),
  };
  assert.equal([...ZeroFill.propose(loweredTotal, snapshot, target)].length, 0,
    '总雷数少一颗后，剩余位置不再恰好占满');
  const searchLowered = search(loweredTotal, target);
  assert.equal(searchLowered.ok, false,
    '改小总雷数后，同一生产搜索不能证明目标为雷');

  const noClue = search({
    ...ctx,
    target: { ...target },
    clues: [],
    evidence: ctx.evidence.filter(entry => entry.kind !== 'clue'),
  }, target);
  assert.equal(noClue.ok, false,
    '删除零线索后，同一生产搜索不能证明目标为雷');
}

let multipleGroupsChecked = false;
function validateMultipleUpperGroups() {
  if (multipleGroupsChecked) return;
  const N = 4;
  const rows = ['....', '....', '????', '????'];
  const facts = Array.from(Core.parseRows(N, rows));
  const target = { cell: 0, value: 1 };
  const ctx = {
    N,
    n: N * N,
    rows,
    facts,
    clues: [],
    adj: Core.buildAdj(N),
    target,
    version: 2,
    total: 6,
    cancellation: true,
    coloring: 'checker',
  };
  let state = State.createState(ctx, facts, { scope: 'root', version: 2 });
  state = State.forkState(state, [
    { kind: 'count', cells: [1, 2], side: 'max', value: 1 },
    { kind: 'count', cells: [3, 4], side: 'max', value: 1 },
  ], { scope: 'root' });
  assert(state, '双上限组测试状态应可建立');
  const proposals = [...ZeroFill.propose(ctx, State.snapshot(state), target)];
  assert(proposals.length > 0, '发现器必须组合多个互不重叠的上限组');
  const step = proposals[0].steps[0];
  assert.equal(step.rule.from.length, 3, '整体加两个上限组应共同进入余数');
  assert.deepEqual(step.bound.cells, [0, 5, 6, 7],
    '两个上限组之外的剩余格都应被填满');
  assert.equal(step.bound.value, 4);
  assert(Certificate.inspectOperator(ctx, state, step),
    '公共检查器应接受双上限组的余数证书');
  multipleGroupsChecked = true;
}

function validatePromotion(ctx, info, fixture) {
  if (fixture.promotionCheck !== true) return;
  assert.deepEqual({
    N: ctx.N,
    unknown: unknownCells(ctx).length,
    flags: flagCells(ctx).length,
    total: ctx.total,
    target: ctx.target.cell,
    positive: info.balance.positive.length,
    negative: info.balance.negative.length,
    upper: info.upper.value,
    outside: info.fill.bound.cells.length,
  }, fixture.expectedConditions,
  '推广盘必须实际改变棋盘、证据与两组规模');
  assert.notDeepEqual(info.balance.positive,
    [7], '推广盘的正色组大小和位置应不同于原盘');
  assert.notDeepEqual(info.balance.negative,
    [6, 8, 18], '推广盘的负色组大小和位置应不同于原盘');
}

function find(ctxArg, initial, targetArg, fixture = {}) {
  const target = { ...(targetArg || ctxArg.target) };
  const ctx = {
    ...ctxArg,
    N: ctxArg.N,
    n: ctxArg.n,
    rows: ctxArg.rows.slice(),
    facts: Array.from(ctxArg.facts),
    clues: (ctxArg.clues || []).map(clue => ({ ...clue })),
    adj: ctxArg.adj,
    target,
    version: 2,
    cancellation: ctxArg.cancellation === true,
    coloring: ctxArg.coloring || 'checker',
  };
  checkFixture(ctx, fixture);
  assert(Array.isArray(initial) && initial.length === ctx.n,
    '初始状态应与盘面等长');
  const result = search(ctx, target);
  assert.equal(result.ok, true,
    '默认 P.proveHint 未找到证明：' + result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2, '默认入口必须选择 v2 证书');
  assert.equal(proof.mode, 'direct', '默认入口必须选择直接证明');
  assert(proof.root?.direct, '应找到无假设直接证明');
  assert.deepEqual(proof.rows, ctx.rows, '默认入口不得改变原盘');
  assert.deepEqual(proof.facts, ctx.facts, '默认入口使用原盘初始已知事实');
  assert.deepEqual(proof.clues, ctx.clues, '默认入口只使用 evidence 授权线索');
  assert.equal(proof.total, ctx.total);
  assert.deepEqual(proof.target, target);
  const checked = Prover.verifyProof(proof);
  assert.equal(checked.ok, true,
    '公共校验器拒绝证书：' + checked.errors.join('；'));
  const info = validateProof(ctx, target, proof, checked);
  validateDiscoveryAndDeletion(ctx, target, proof, info);
  validateMultipleUpperGroups();
  validatePromotion(ctx, info, fixture);
  validateView(ctx, target, proof, checked, info, fixture);
  return proof.root;
}

function main(names) {
  const selected = names.length ? names : [
    'n6-11257-r17-original',
    'n6-11257-r17-promoted',
  ];
  for (const name of selected) {
    const sample = require('./' + name);
    const ctx = context(sample.board);
    find(ctx, ctx.facts, ctx.target, sample.fixture || {});
    console.log('PASS ' + name +
      ' · 默认 P.proveHint · 公共重放、三卡 HTML/Text 与删前提通过');
  }
}

module.exports = {
  context,
  inputFor,
  search,
  find,
  validateProof,
  validateView,
  run: main,
};

if (require.main === module) main(process.argv.slice(2));
