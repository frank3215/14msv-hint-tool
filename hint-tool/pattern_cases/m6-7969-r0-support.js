'use strict';

/*
 * Shared acceptance for the two-clue [M] side-comparison atom.
 *
 * General proposition:
 * For two authorized [M] clues, cancel every common unknown neighbour
 * cell-by-cell.  Suppose each clue has at most one exclusive ordinary
 * (weight-1) unknown neighbour.  The parities of the two remaining readings
 * fix the parity of the exclusive ordinary cells.  If that parity is even and
 * the higher-reading clue must score exactly the full weight of its exclusive
 * coloured (weight-2) cells above the lower-reading clue, then all of the
 * higher side's exclusive coloured cells are mines and all of the lower side's
 * exclusive coloured cells are safe.  Board size, clue positions and readings,
 * common-group size, and both coloured-group sizes are variable.
 *
 * Production search uses default P.proveHint and public HTML/text rendering.
 * No registry extension, proof selection or hand-filled certificate is used. The
 * catalogue check below verifies that only the two authorized clue readings
 * and board-known facts are read.
 */

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const E = require('../engine');
const Core = require('../proof_core');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Prover = require('../proof_search');
const Render = require('../proof_render');
const ProofView = require('../proof_view');
const State = require('../proof_state');
const Side = require('../proof_weighted_side_comparison');
const View = require('../proof_weighted_side_comparison_view');

const sorted = cells => [...cells].sort((a, b) => a - b);
const plain = value => String(value).replace(/<[^>]*>/g, '');
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

const registry = Composition.registry;
const runtime = Certificate;

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows, false), '盘面编码无效');
  assert(Core.validTarget(board.target, N * N), '目标格无效');
  const facts = Array.from(Core.parseRows(N, board.rows, false));
  const clues = structuredClone(board.clues || []);
  const evidence = structuredClone(board.evidence || clues.map(clue => ({ kind: 'clue', ...clue })));
  assert.equal(facts[board.target.cell], -1, '目标格必须是未定格');
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues, true, false, false, false, false), null,
    '两条线索读数必须与盘面一致');
  return {
    N, n: N * N, version: 2, rows: board.rows.slice(), facts,
    clues, evidence, multi: true, liar: false, wall: false, cancellation: false,
    p: false, e: false, snake: false, total: null,
    adj: Core.buildAdj(N), target: { ...board.target },
  };
}

function search(ctx, initial, target) {
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(ctx.N, ctx.rows, false)),
    '默认搜索必须从原盘出发，不注入前置推导');
  const result = Prover.proveHint({
    N: ctx.N, rows: ctx.rows.slice(), multi: true,
    evidence: structuredClone(ctx.evidence), target: { ...target },
  });
  return { ...result, status: result.ok ? 'proved' : 'open',
    node: result.proof?.root };
}

function searchAndVerify(ctx, initial, target, withoutParity = false) {
  const generated = search(ctx, initial, target);
  assert.equal(generated.status, 'proved', '默认 P.proveHint 未找到目标证明：' + generated.error);
  assert(generated.node?.direct, '生产搜索必须返回直接证明');
  const proof = generated.proof;
  assert.equal(proof.version, 2, '默认搜索必须采用 v2 原子证明');
  assert.deepEqual(proof.clues, ctx.clues, '默认搜索只能使用最小提示的两条授权线索');
  assert.equal(proof.total, null, '默认搜索不得读取或注入全盘总雷数');
  const checked = runtime.verifyProof(structuredClone(proof));
  assert(checked.ok, '公共 Certificate 回放失败：' + checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0, '直接证明不得引入目标假设');
  assert(checked.trace.steps.every(entry => !entry.children.length),
    '直接证明不得包含分类或分支');
  const expectedOps = withoutParity ? [Side.OP_FILL] : [Side.OP_PARITY, Side.OP_FILL];
  assert.equal(checked.trace.steps.length, expectedOps.length, '证书步数必须符合当前普通格前提');
  const used = Certificate.directGoalSteps(checked.trace, target);
  assert.deepEqual(used.map(entry => entry.step.op), expectedOps,
    '目标依赖链必须使用当前前提所需的原子关系');
  const parity = withoutParity ? null : used[0], fill = used.at(-1);
  assert.equal(fill.step.premises.length, withoutParity ? 0 : 1,
    '只有独有普通格存在时，fill 才需要引用普通格关系');
  if (parity) {
    assert.equal(parity.step.premises.length, 0, '普通格奇偶关系只由授权线索和盘面事实推出');
    assert.deepEqual(fill.premises[0].prop, parity.step.claims[0].prop,
      '第二步引用的中间事实必须与第一步结论完全相同');
    assert(same(fill.step.args.clues, parity.step.args.clues),
      '两步必须在同一对授权线索上比较');
  }
  assert.equal(fill.step.claims.length, 1);
  assert.deepEqual(fill.step.claims[0].prop,
    { theory: 'bool', body: { cell: target.cell, val: target.value } });
  const publicHtml = Render.renderProofHtml(proof), publicText = Render.renderProofText(proof);
  assert.equal((publicHtml.match(/pweighted-side-fill/g) || []).length, 1,
    '默认公共 HTML 必须渲染一个 M fill 卡');
  assert.equal((publicHtml.match(/pweighted-side-parity/g) || []).length, withoutParity ? 0 : 1,
    '默认公共 HTML 必须渲染当前依赖链所需的 M parity 卡');
  assert.match(publicText, /为空/);
  assert(!/未知算子|不能解释|weighted-balance/.test(publicHtml + publicText),
    '默认公共渲染必须采用可读 M 卡而不是算式或回退说明');
  return { ctx, generated, proof, checked, used, parity, fill, publicHtml, publicText };
}

// Same production entry as check_pattern: no clue pair, cells or conclusions
// are supplied by the fixture.
function find(ctx, initial, target) {
  return searchAndVerify(ctx, initial, target).generated.node;
}

// Independent bounded oracle for tests only.  It enumerates boolean mine
// placements in the union of the authorized clues' unknown neighbours; the
// proof cards never call this function.
function localModels(ctx) {
  const cells = sorted(new Set(ctx.clues.flatMap(clue =>
    ctx.adj[clue.cell].filter(cell => ctx.facts[cell] === -1))));
  const models = [];
  for (let mask = 0; mask < 2 ** cells.length; mask++) {
    const st = Array.from(ctx.facts);
    cells.forEach((cell, index) => { st[cell] = mask & (1 << index) ? 1 : 0; });
    const valid = ctx.clues.every(clue => {
      let score = 0;
      for (const cell of ctx.adj[clue.cell]) {
        if (st[cell] !== 1) continue;
        score += E.mineWeight(Math.floor(cell / ctx.N), cell % ctx.N, true);
      }
      return score === clue.value;
    });
    if (valid) models.push({ mines: cells.filter((_, index) => mask & (1 << index)), st });
  }
  return { cells, models };
}

function stateAfterFirst(ctx, node) {
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const effect = runtime.inspectOperator(ctx, state, node.steps[0]);
  assert(effect, '待测第二步之前，第一步必须仍然成立');
  state = State.commitChecked(state, effect);
  assert(state, '第一步公共提交失败');
  return state;
}

function rejectChangedReading(ctx, node, clueIndex, value, row, rowText) {
  const changed = structuredClone(ctx);
  changed.clues[clueIndex].value = value;
  changed.evidence.find(item => item.kind === 'clue' &&
    item.cell === changed.clues[clueIndex].cell).value = value;
  changed.rows[row] = rowText;
  const state1 = stateAfterFirst(changed, node);
  assert.equal(runtime.inspectOperator(changed, state1, node.steps[1]), null,
    '改变关键读数后，第一步仍成立，最后 fill 必须被公共校验器拒绝');
  const result = search(changed, changed.facts, changed.target);
  assert.notEqual(result.status, 'proved',
    '改变关键读数后，同一生产入口不得继续推出原目标');
}

function checkRejections(found, { clueIndex, changedValue, row, rowText }) {
  const { ctx, generated, proof, checked } = found;
  const node = generated.node;
  const state1 = stateAfterFirst(ctx, node);
  const fillStep = structuredClone(node.steps[1]);
  assert(runtime.inspectOperator(ctx, state1, fillStep),
    '原前提下，第二步必须仍被公共校验器接受');

  const noPremise = structuredClone(fillStep);
  noPremise.premises = [];
  assert.equal(runtime.inspectOperator(ctx, state1, noPremise), null,
    '移除普通格奇偶关系后，第二步必须被拒绝');

  const wrongClaim = structuredClone(fillStep);
  wrongClaim.claims[0].prop.body.val = 1 - ctx.target.value;
  assert.equal(runtime.inspectOperator(ctx, state1, wrongClaim), null,
    '把目标雷空写反后，第二步必须被拒绝');

  const before = Array.from(ctx.facts);
  const parityBody = node.steps[0].claims[0].prop.body;
  const wrongFact = {
    kind: 'prop', scope: 'root', id: 1,
    content: { theory: Side.THEORY, body: { cells: parityBody.cells.slice(), value: 1 } },
  };
  const wrongSnapshot = { st: before, facts: [wrongFact], scope: 'root', version: 2 };
  const wrongPremise = {
    ref: { kind: 'prop', scope: 'root', id: 1 },
    prop: wrongFact.content,
  };
  assert.equal(!!Side.checkFill(ctx, wrongSnapshot, {
    step: node.steps[1], claims: node.steps[1].claims, premises: [wrongPremise],
  }), false, '把中间普通格事实改成奇数值时，第二步必须被拒绝');

  assert.equal(runtime.inspectOperator({ ...ctx, multi: false },
    State.createState({ ...ctx, multi: false }, ctx.facts, { scope: 'root', version: 2 }),
    node.steps[0]), null, '去掉 [M] 规则后，M 普通格奇偶算子必须拒绝');
  assert.equal(View.render({ ...proof, multi: false }, checked.trace), null,
    '去掉 [M] 规则后，图卡检查器必须拒绝');

  const missingEvidence = {
    ...proof,
    evidence: ctx.evidence.filter(item =>
      !(item.kind === 'clue' && item.cell === ctx.clues[clueIndex].cell)),
  };
  assert.equal(View.render(missingEvidence, checked.trace), null,
    '缺少一条授权线索时，图卡的证据边界必须拒绝');
  assert.equal(Side.checkParity({ ...ctx, evidence: missingEvidence.evidence },
    { st: Array.from(ctx.facts), facts: [], scope: 'root' }, {
      step: node.steps[0], claims: node.steps[0].claims, premises: [],
    }), false, '缺少一条授权线索时，算子检查器必须拒绝');

  const wrongRow = structuredClone(ctx);
  wrongRow.rows[row] = rowText;
  const state0 = State.createState(wrongRow, wrongRow.facts, { scope: 'root', version: 2 });
  assert.equal(runtime.inspectOperator(wrongRow, state0, node.steps[0]), null,
    '盘面数字与证据读数不一致时，第一步必须被拒绝');

  rejectChangedReading(ctx, node, clueIndex, changedValue, row, rowText);
}

function assertCards(found, expected) {
  const { ctx, proof, checked } = found;
  const rendered = View.render(proof, checked.trace);
  assert(rendered, '图卡模块必须识别公共回放记录');
  assert.equal(rendered.cards.length, 2, '两步关系各生成一张卡');
  View.assertPlain(rendered, proof);
  assert(!/[=+÷×−≤≥]/u.test(rendered.text), '卡面不得出现算式符号：' + rendered.text);
  assert(!/名额|容量|额度|份雷|配额|空位|雷位|反证|反设|假设|分类|枚举|矛盾/.test(rendered.text),
    '卡面必须使用朴实的雷、空直接说明：' + rendered.text);

  const [first, second] = rendered.cards;
  assert.equal(plain(first.title), '蓝区同为空或同为雷');
  assert.equal(plain(second.title), 'A为空');
  assert.equal(second.opts.letters.get(ctx.target.cell), 'A', '最终目标必须显示为 A');
  assert.equal(first.opts.letters.has(ctx.target.cell), false, '未引用目标的第一张卡不能给目标上字母');
  assert.equal((plain(first.text).match(/所以蓝区同为空或同为雷/g) || []).length, 1,
    '首卡只需陈述一次最终的普通格关系');
  assert(!/因此蓝区同为空或同为雷/.test(plain(first.text)), '首卡不能重复最终结论');
  assert.deepEqual([...second.opts.newCells], [ctx.target.cell], '最终卡只写入目标结论');
  assert.equal(second.after[ctx.target.cell], 0);
  assert.deepEqual(second.after, Array.from(checked.trace.after));

  for (const card of rendered.cards) {
    assert.equal(plain(card.title).includes('?') || plain(card.title).includes('？'), false,
      '标题必须直接写事实');
    assert.deepEqual([...card.opts.clueBadges.keys()].sort((a, b) => a - b),
      ctx.clues.map(clue => clue.cell).sort((a, b) => a - b),
      '两张卡都要给两条授权线索标序号');
    for (const group of card.references.groups.filter(cells => cells.length > 1))
      assert(group.every(cell => card.opts.regionColors.has(cell)),
        '多格比较组必须整组染色');
  }

  for (const group of expected.firstGroups) {
    const cells = group.cells.length === 1 ? group.cells : sorted(group.cells);
    if (cells.length > 1)
      assert(cells.every(cell => first.opts.regionColors.get(cell) === group.color),
        '第一张卡的组颜色不符：' + JSON.stringify(group));
  }
  for (const group of expected.secondGroups) {
    const cells = sorted(group.cells);
    if (cells.length > 1)
      assert(cells.every(cell => second.opts.regionColors.get(cell) === group.color),
        '第二张卡的组颜色不符：' + JSON.stringify(group));
  }
  for (const cell of expected.firstSingles)
    assert(first.opts.letters.has(cell), '单格普通比较格必须有字母：' + cell);
  for (const cell of expected.secondSingles)
    assert(second.opts.letters.has(cell), '单格推理格必须有字母：' + cell);
  for (const cls of expected.htmlClasses)
    assert(rendered.html.includes(cls), '图卡缺少区域样式：' + cls);
  assert.match(rendered.text, /线索 ①/);
  assert.match(rendered.text, /线索 ②/);
  assert.match(rendered.text, /染色格里的雷在线索中计 2，普通格里的雷计 1/);
  assert.match(plain(second.text), /多计/);
  assert.match(plain(second.text), /正好是两条线索多出的读数/);
  assert(!/低侧再有|还得再补|给不出来/.test(plain(second.text)),
    '第二张卡必须直接陈述上下界，不能反推低侧有雷');
  assert(rendered.html.includes('proof-wiki.html#m-weighted-side-comparison'),
    '图卡必须直接链接对应 M Wiki 条目');
  // Only two existing entries: exercise the parent's per-step hook with one
  // writer, including fill's premise from outside the submitted entry.
  const writer = ProofView.createProofWriter(proof);
  const singles = checked.trace.steps.map((entry, index) =>
    View.render(proof, [entry], { writer, number: index + 3 }));
  assert(singles.every(item => item?.writer === writer),
    '较长证明的逐步 hook 必须复用传入 writer 并读取已回放的前置事实');
  assert.deepEqual(singles.map(item => item.cards[0].number), [3, 4]);
  assert(!/undefined|NaN|\u0001|\u0002/.test(rendered.html + rendered.text));

  // Independent tampering: public presentation must reject an invalid replay.
  const badValue = structuredClone(checked.trace);
  badValue.steps[0].step.claims[0].prop.body.value = 1;
  assert.equal(View.render(proof, badValue), null, '图卡必须拒绝被改写的普通格奇偶关系');
  const noLink = structuredClone(checked.trace);
  noLink.steps[1].step.premises = [];
  assert.equal(View.render(proof, noLink), null, '图卡必须拒绝断开前置关系的第二步');
  return rendered;
}

function checkCatalog(found) {
  const { ctx, proof, checked } = found;
  let otherReads = 0;
  const extraCell = ctx.facts.findIndex((value, cell) =>
    value === 0 && !ctx.clues.some(clue => clue.cell === cell));
  assert.notEqual(extraCell, -1, '样例需要有未授权的已知安全格');
  const third = {
    kind: 'clue', cell: extraCell,
    get value() { otherReads++; throw new Error('不得读取第三条线索的读数'); },
  };
  const total = {
    kind: 'total',
    get value() { otherReads++; throw new Error('不得读取总雷数'); },
  };
  const catalog = {
    ...ctx,
    clues: [...ctx.clues, third],
    evidence: [...ctx.evidence, third, total],
    total: 999,
  };
  const enlarged = {
    ...proof,
    clues: catalog.clues,
    evidence: catalog.evidence,
    total: catalog.total,
  };
  const original = View.render(proof, checked.trace);
  const shown = View.render(enlarged, checked.trace);
  assert(shown, '扩大证据目录不能改变选中两条线索的图卡');
  assert.equal(shown.text, original.text, '正文只能解释选中的两条线索');
  assert.equal(otherReads, 0, '搜索、校验和渲染不得读取第三线索或总雷数');
  assert.equal(ctx.evidence.some(item => item.kind === 'total'), false, '最小证据不含总雷数');
  assert.equal(proof.total, null, '证书不注入总雷数');
  assert.equal(ctx.facts[extraCell], 0, '其他数字格只作为盘面已知安全格');
}

function checkWeightSemantics(found) {
  const { ctx, used } = found;
  const parityCells = used[0].step.claims[0].prop.body.cells;
  const coloured = used[1].step.args.clues
    .flatMap(cell => ctx.adj[cell])
    .find(cell => ctx.facts[cell] === -1 &&
      E.mineWeight(Math.floor(cell / ctx.N), cell % ctx.N, true) === 2);
  const ordinary = used[1].step.args.clues
    .flatMap(cell => ctx.adj[cell])
    .find(cell => ctx.facts[cell] === -1 &&
      E.mineWeight(Math.floor(cell / ctx.N), cell % ctx.N, true) === 1);
  assert.notEqual(coloured, undefined);
  assert.notEqual(ordinary, undefined);
  assert.equal(E.mineWeight(Math.floor(coloured / ctx.N), coloured % ctx.N, true), 2);
  assert.equal(E.mineWeight(Math.floor(ordinary / ctx.N), ordinary % ctx.N, true), 1);
  const st = Array(ctx.N * ctx.N).fill(0);
  st[parityCells[0]] = 1;
  st[parityCells[1]] = 1;
  assert.equal(Side.theory.holds({ cells: parityCells, value: 0 }, { st }, ctx), true,
    '普通格奇偶事实按实际雷数计数；两颗雷就是偶数');
  assert.equal(Side.theory.normalize({ cells: [coloured], value: 1 }, { st }, ctx), null,
    '读数为 2 的染色格不能塞进普通雷奇偶组');
}

function inspectCase(board, expected) {
  const ctx = context(board);
  const found = searchAndVerify(ctx, ctx.facts, ctx.target);
  const local = localModels(ctx);
  assert(local.models.length > 0, '原证据应有合法局部模型');
  assert(local.models.every(model => model.st[ctx.target.cell] === 0),
    '独立枚举中目标必须全为空');
  assert.equal(found.parity.step.claims[0].prop.body.value, 0);
  assert(same(found.parity.step.claims[0].prop.body.cells, expected.ordinaryExclusive));
  assert.equal(found.fill.premises[0].prop.body.cells.join(','),
    expected.ordinaryExclusive.join(','));
  const parityAnalysis = Side.analyzeParity(ctx, { st: ctx.facts }, ctx.clues[0].cell, ctx.clues[1].cell);
  assert(parityAnalysis, '推广检查应命中同一普通格奇偶关系');
  assert.deepEqual(parityAnalysis.commonOrdinary, expected.commonOrdinary);
  assert.deepEqual(parityAnalysis.exclusiveOrdinary, expected.ordinaryExclusive);
  const analysis = Side.analyzeFill(ctx, { st: ctx.facts }, ctx.clues[0].cell, ctx.clues[1].cell);
  assert(analysis, '推广检查应命中同一侧面补满关系');
  assert.deepEqual(analysis.common, expected.common);
  assert.deepEqual(analysis.parityCells, expected.ordinaryExclusive);
  assert.deepEqual(analysis.highColoured, expected.highColoured);
  assert.deepEqual(analysis.lowColoured, expected.lowColoured);
  assert.equal(analysis.gap, expected.gap);
  checkWeightSemantics(found);
  checkCatalog(found);
  const rendered = assertCards(found, expected.cards);
  checkRejections(found, expected.reject);
  return { ...found, analysis, local, rendered };
}

function run() {
  const original = inspectCase({
    rows: ['......', '......', '.24...', '...5..', '......', '.....?'],
    multi: true,
    clues: [{ cell: 13, value: 2 }, { cell: 14, value: 4 }],
    evidence: [
      { kind: 'clue', cell: 13, value: 2 },
      { kind: 'clue', cell: 14, value: 4 },
    ],
    target: { cell: 6, value: 0 },
  }, {
    common: [7, 8, 19, 20],
    commonOrdinary: [7, 19],
    ordinaryExclusive: [9, 12],
    highColoured: [15],
    lowColoured: [6, 18],
    gap: 2,
    cards: {
      firstGroups: [
        { cells: [7, 19], color: 'shared' },
        { cells: [9, 12], color: 'blue' },
      ],
      secondGroups: [
        { cells: [7, 8, 19, 20], color: 'shared' },
        { cells: [9, 12], color: 'blue' },
        { cells: [6, 18], color: 'orange' },
      ],
      firstSingles: [9, 12],
      secondSingles: [15],
      htmlClasses: ['wr-shared', 'wr-blue', 'wr-orange', 'pbadge'],
    },
    reject: { clueIndex: 1, changedValue: 6, row: 2, rowText: '.26...' },
  });

  const promoted = inspectCase({
    rows: ['..6.2..', '.......', '.......', '.......', '.......', '.......', '......?'],
    multi: true,
    clues: [{ cell: 2, value: 6 }, { cell: 4, value: 2 }],
    evidence: [
      { kind: 'clue', cell: 2, value: 6 },
      { kind: 'clue', cell: 4, value: 2 },
    ],
    target: { cell: 5, value: 0 },
  }, {
    common: [3, 10],
    commonOrdinary: [10],
    ordinaryExclusive: [8, 12],
    highColoured: [1, 9],
    lowColoured: [5, 11],
    gap: 4,
    cards: {
      firstGroups: [
        { cells: [8, 12], color: 'blue' },
      ],
      secondGroups: [
        { cells: [3, 10], color: 'shared' },
        { cells: [8, 12], color: 'blue' },
        { cells: [1, 9], color: 'violet' },
        { cells: [5, 11], color: 'orange' },
      ],
      firstSingles: [8, 10, 12],
      secondSingles: [],
      htmlClasses: ['wr-shared', 'wr-blue', 'wr-violet', 'wr-orange', 'pbadge'],
    },
    reject: { clueIndex: 0, changedValue: 8, row: 0, rowText: '..8.2..' },
  });

  const boundaries = checkBoundaryConditions();
  checkWiki(original);
  return { original, promoted, boundaries };
}

// Two short checks of already accepted premises, with no extra enumeration:
// remove all ordinary unknown neighbours, then leave exactly one exclusive
// ordinary cell whose even parity must be replayed as a boolean safe result.
function checkBoundaryConditions() {
  const base = {
    rows: ['......', '.?.?..', '?24...', '.?.5..', '......', '.....?'],
    clues: [{ cell: 13, value: 2 }, { cell: 14, value: 4 }],
    target: { cell: 6, value: 0 },
  };
  const noOrdinary = context(base);
  const noOrdinaryFound = searchAndVerify(noOrdinary, noOrdinary.facts, noOrdinary.target, true);
  const noOrdinaryBasis = Side.analyzeFill(noOrdinary, { st: noOrdinary.facts }, 13, 14);
  assert.deepEqual(noOrdinaryBasis.parityCells, [], '第一种边界必须没有独有普通未知格');
  assert(noOrdinary.clues.every(clue => noOrdinary.adj[clue.cell].every(cell =>
    noOrdinary.facts[cell] !== -1 || E.mineWeight(Math.floor(cell / 6), cell % 6, true) === 2)),
  '第一种边界的未知邻格全部为染色格');

  const loneBoard = structuredClone(base);
  loneBoard.rows[1] = '.?....';
  loneBoard.target = { cell: 9, value: 0 };
  const lone = context(loneBoard);
  const loneFound = searchAndVerify(lone, lone.facts, lone.target);
  assert.deepEqual(loneFound.parity.step.claims[0].prop,
    { theory: Side.THEORY, body: { cells: [9], value: 0 } },
    '唯一独有普通格的偶数雷数事实必须参与目标依赖链');
  const loneBasis = Side.analyzeFill(lone, { st: lone.facts }, 13, 14);
  assert.deepEqual(loneBasis.parityCells, [9]);
  assert(loneBasis.forced.some(item => item.cell === 9 && item.val === 0),
    '已有 fill 接受条件必须包含唯一普通格为空');
  for (const found of [noOrdinaryFound, loneFound]) {
    const rendered = View.render(found.proof, found.checked.trace);
    assert(rendered, '两种普通格边界都必须能由同一图卡入口解释');
    View.assertPlain(rendered, found.proof);
  }
  return { noOrdinary: noOrdinaryFound, loneOrdinary: loneFound };
}

// Check the two Wiki diagrams against the original authorized board and the
// same replayed theorem. This guards the example's meaning, not its layout.
function checkWiki(original) {
  const html = fs.readFileSync(path.join(__dirname, '../../docs/m-weighted-side-wiki-fragment.html'), 'utf8');
  assert.match(html, /href="#m-weighted-side-comparison"/, 'Wiki 条目必须有可见目录链接');
  assert.match(html, /id="m-weighted-side-comparison"/, 'Wiki 锚点必须与图卡一致');
  const tables = [...html.matchAll(/<table\b[^>]*data-m-example="(before|after)"[^>]*>([\s\S]*?)<\/table>/g)];
  assert.deepEqual(tables.map(match => match[1]), ['before', 'after'], 'Wiki 必须同时展示已知盘面与雷空结论');
  const expectedCells = [6, 7, 8, 9, 12, 13, 14, 15, 18, 19, 20, 21];
  for (const [phase, content] of tables.map(match => [match[1], match[2]])) {
    const cells = [...content.matchAll(/<td data-cell="(\d+)" data-state="([^"]+)" class="([^"]+)">([\s\S]*?)<\/td>/g)];
    assert.deepEqual(cells.map(match => Number(match[1])), expectedCells,
      'Wiki 小盘必须按原盘八邻位置绘制，不能挪动关键格');
    for (const [, rawCell, state, classes, label] of cells) {
      const cell = Number(rawCell), known = original.ctx.facts[cell];
      if (state === 'known-safe') {
        assert.equal(known, 0, 'Wiki 已知安全格必须来自原盘事实');
      } else if (state === 'unknown') {
        assert.equal(known, -1, 'Wiki 问号必须是原盘未定格');
      } else {
        assert.equal(phase, 'after', '推导前不能预填结论');
        assert.equal(known, -1);
        const val = state === 'derived-mine' ? 1 : state === 'derived-safe' ? 0 : null;
        assert(original.analysis.forced.some(item => item.cell === cell && item.val === val),
          'Wiki 雷空结论必须由当前两条授权线索的同一原子关系推出');
      }
      if (phase === 'before' && known === -1)
        assert.equal(classes.split(' ').includes('m-double'),
          E.mineWeight(Math.floor(cell / original.ctx.N), cell % original.ctx.N, true) === 2,
          'Wiki 染色格必须与实际 M 权重一致');
      const clue = original.ctx.clues.find(item => item.cell === cell);
      if (clue) assert(plain(label).startsWith(String(clue.value)), 'Wiki 只使用两条原始授权读数');
    }
    const derived = cells.filter(match => match[2].startsWith('derived-')).map(match => Number(match[1]));
    assert.deepEqual(derived, phase === 'after' ? [6, 15, 18] : [],
      'Wiki 同时呈现高侧为雷、低侧为空，普通格保持未定关系');
  }
}

module.exports = {
  Side, View, registry, runtime, context, search, searchAndVerify, find,
  localModels, stateAfterFirst, assertCards, checkCatalog, checkRejections, checkBoundaryConditions, checkWiki, run,
};

if (require.main === module) {
  const result = run();
  console.log('PASS m6-7969-r0 original + promoted · '
    + result.original.used.map(entry => entry.step.op).join(' → ')
    + ' · 默认 P.proveHint/公共 HTML与文本、公共回放、保留前缀拒绝、两种边界、共享 writer 与 Wiki 检查通过');
}
