'use strict';

/*
 * Live default and frozen legacy regression for:
 *   normal:S:5x5/[S]5x5-10-10650@r9
 *
 * The real no-options public provider now finds the shorter three-step chain:
 *   source -> count.conn-separator -> bool.unique-intersection
 * The fixture must keep accepting that better default search.  It also retains
 * the old connected-small-region View's full four-step guarantees by replaying
 * an archived four-step certificate that still passes the current public
 * Certificate.  No operator or search preference is disabled to retain it.
 */

const assert = require('node:assert/strict');
const P = require('../prover.js');
const Core = require('../proof_core.js');
const Certificate = require('../proof_certificate.js');
const SeparatorView = require('../proof_snake_separator_chain_view.js');
const SmallRegionView = require('../proof_connected_small_region_view.js');

const N = 5;
const ROWS = ['.F...', '..31?', '..?00', '..4??', '.....'];
const TARGET = { cell: 2, value: 1 };
const CLUE = { cell: 8, value: 1 };
const EVIDENCE = [{ kind: 'clue', cell: CLUE.cell, value: CLUE.value }, { kind: 'snake' }];
const CURRENT_OPS = ['source', 'count.conn-separator', 'bool.unique-intersection'];
const LEGACY_OPS = [
  'source',
  'bool.domino-partner-cover-safe',
  'count.connected-small-region-empty',
  'bool.unique-intersection',
];
const LEGACY_TITLES = ['蓝区恰有 1 颗雷', 'B为空', 'C为空', 'A 是雷'];
const LEGACY_CARD_MAPPING = [[0], [1], [2], [3]];
const LEGACY_FACTS = [
  -1, 1, -1, -1, -1,
  -1, -1, 0, 0, 0,
  -1, -1, 0, 0, 0,
  -1, -1, 0, 0, 0,
  -1, -1, -1, -1, -1,
];
const LEGACY_STEPS = [
  {
    kind: 'bound', id: 1,
    bound: { cells: [2, 3, 4], side: 'exact', value: 1 },
    rule: { type: 'source', from: [{ kind: 'clue', cell: 8, value: 1 }] },
  },
  {
    kind: 'operator', op: 'bool.domino-partner-cover-safe',
    premises: [{ kind: 'bound', scope: 'root', id: 1 }],
    args: {},
    claims: [{
      id: 1,
      prop: { theory: 'bool', body: { cell: 3, val: 0 } },
    }],
    children: [],
  },
  {
    kind: 'operator', op: 'count.connected-small-region-empty',
    premises: [{ kind: 'bound', scope: 'root', id: 1 }],
    args: {},
    claims: [{
      id: 2,
      prop: { theory: 'count', body: { cells: [4], side: 'max', value: 0 } },
    }],
    children: [],
  },
  {
    kind: 'operator', op: 'bool.unique-intersection',
    args: { val: 0 },
    premises: [
      { kind: 'clue', cell: 8 },
      { kind: 'prop', scope: 'root', id: 2 },
    ],
    claims: [
      { id: 3, prop: { theory: 'bool', body: { cell: 2, val: 1 } } },
      { id: 4, prop: { theory: 'bool', body: { cell: 4, val: 0 } } },
    ],
    children: [],
  },
];

function publicInput() {
  return {
    N, rows: ROWS.slice(), target: { ...TARGET },
    evidence: structuredClone(EVIDENCE), snake: true,
  };
}

// Frozen historical certificate from the reviewed four-step fixture.  Current
// public Certificate.verifyProof must still accept it without altering math.
function legacyProof() {
  return {
    version: 2,
    N,
    rows: ROWS.slice(),
    facts: LEGACY_FACTS.slice(),
    clues: [{ cell: CLUE.cell, value: CLUE.value }],
    conn: false,
    outside: false,
    quad: false,
    triple: false,
    multi: false,
    liar: false,
    wall: false,
    total: null,
    domino: false,
    snake: true,
    target: { ...TARGET },
    root: {
      scope: 'root',
      imports: [],
      assumptions: [],
      steps: structuredClone(LEGACY_STEPS),
      finish: { type: 'goal' },
      direct: true,
    },
    mode: 'direct',
  };
}

function figureStates(cardHtml) {
  const states = Array(N * N).fill(undefined);
  for (const match of cardHtml.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const row = Number(match[2]) - 1, col = Number(match[3]) - 1;
    const cell = row * N + col;
    const classes = match[1].trim().split(/\s+/);
    let value;
    if (classes.some(name => ['flag', 'mine'].includes(name))) value = 1;
    else if (classes.some(name => ['known', 'q', 'safe', 'hl'].includes(name))) value = 0;
    else if (classes.includes('blank')) value = -1;
    else assert.fail('公共 HTML 含未知格子样式：' + match[1]);
    assert.equal(states[cell], undefined, '公共 HTML 重复画出同一格');
    states[cell] = value;
  }
  assert(states.every(value => value !== undefined), '公共 HTML 没有画全盘面');
  return states;
}

function assertMinimalEvidence(proof, trace) {
  assert.equal(proof.snake, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, [CLUE]);
  for (const name of ['conn', 'domino', 'outside', 'quad', 'triple', 'multi',
    'liar', 'wall', 'cross', 'e', 'p', 'cancellation'])
    assert(!proof[name], '最小证据下不得启用 ' + name);
  assert.equal(proof.root.imports.length, 0);
  assert.equal(proof.root.assumptions.length, 0);
  for (const entry of trace.steps) {
    assert.equal(entry.step.kind === 'operator' ? entry.step.children?.length || 0 : 0, 0);
    const from = entry.step.rule?.from;
    const refs = [
      ...(entry.step.premises || []),
      ...(Array.isArray(from) ? from : from ? [from] : []),
    ];
    for (const ref of refs) {
      if (ref.kind !== 'clue') continue;
      assert.equal(ref.cell, CLUE.cell);
      assert(ref.value === undefined || ref.value === CLUE.value);
    }
  }
}

function assertCurrentDefault(proof, trace) {
  const ops = trace.steps.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, CURRENT_OPS, '无 options 默认搜索必须采用更短的三步链');
  assert.deepEqual(trace.steps.map(entry => entry.index), [0, 1, 2]);
  assert.deepEqual(Certificate.directGoalSteps(trace, TARGET).map(entry => entry.index),
    [0, 1, 2], '默认三步链每步都必须进入目标依赖链');
  assert.deepEqual(trace.steps[1].step.claims[0].prop.body,
    { cells: [TARGET.cell], side: 'min', value: 1 });
  assert.equal(trace.steps[2].step.op, 'bool.unique-intersection');
  assert.deepEqual(trace.steps[2].before
    .flatMap((value, cell) => value !== trace.steps[2].after[cell] ? [cell] : []),
  [TARGET.cell, 3, 4]);
  assert.equal(trace.steps.at(-1).after[TARGET.cell], TARGET.value);
  assert.equal(trace.steps.at(-1).after[3], 0);
  assert.equal(trace.steps.at(-1).after[4], 0);
  assertMinimalEvidence(proof, trace);

  const rendered = SeparatorView.renderChain(
    structuredClone(proof), structuredClone(trace));
  assert(rendered, '严格分隔链 View 必须接受默认三步唯一交集收尾');
  assert.equal(rendered.cards.length, 1, '默认三步证法必须合成一张结论卡');
  assert.deepEqual(rendered.recordIndices, [0, 1, 2]);
  assert.equal(rendered.analysis.chain, 'source-separator-unique');
  assert.deepEqual(Array.from(rendered.cards[0].opts.newCells), [2, 3, 4]);
  assert.deepEqual(rendered.cards[0].references.groups, [[3, 4]]);
  assert.deepEqual(rendered.cards[0].references.singles.slice().sort((a, b) => a - b),
    [1, 2]);
  assert.equal(rendered.cards[0].opts.letters.get(TARGET.cell), 'A');
  assert.deepEqual(rendered.cards[0].opts.clueBadges.get(CLUE.cell), '①');
  assert.deepEqual(Array.from(rendered.colors), [[3, 'blue'], [4, 'blue']]);
  assert(rendered.text.includes('同一条线索') &&
    rendered.text.includes('这一颗雷就在A上') &&
    rendered.text.includes('蓝区全为空'),
  '唯一交集正文必须说明同一线索已在 A 上有雷，所以蓝区全为空');
  assert.equal(SmallRegionView.render(structuredClone(proof), structuredClone(trace)),
    null, '当前三步默认证明不再含 connected-small-region');

  const text = P.renderProofText(structuredClone(proof));
  const html = P.renderProofHtml(structuredClone(proof));
  assert.equal(typeof text, 'string');
  assert.equal(typeof html, 'string');
  assert(html.length > 0);
  assert(!/尚未支持|undefined|NaN/.test(text + html));
  const lines = text.split('\n');
  assert.equal(lines[0], '定理：目标必为雷。');
  assert.equal(lines.at(-1), '综上，目标必为雷。');
  const cardLines = lines.slice(1, -1);
  assert.equal(cardLines.length, 1, '公共文本必须把默认三步链呈现为一张卡');
  assert(cardLines[0].includes('第 1 步：A是雷。'));
  assert(cardLines[0].includes('同一条线索') &&
    cardLines[0].includes('蓝区全为空'),
  '公共文本必须解释唯一交集推出的全部安全格');
  const cardsHtml = html.split(/(?=<div data-proof-scope=)/).slice(1);
  assert.equal(cardsHtml.length, 1, '公共 HTML 必须把默认三步链呈现为一张卡');
  assert.deepEqual([...html.matchAll(/data-proof-title="([^"]*)"/g)]
    .map(match => match[1]), ['A是雷']);
  assert(html.includes('wr-blue'), '公共 HTML 必须给 source 剩余格染蓝区');
  const finalStates = figureStates(cardsHtml.at(-1));
  assert.equal(finalStates[TARGET.cell], 1, '公共 HTML 最终盘面必须把目标标成雷');
  assert.equal(finalStates[3], 0, '唯一交集最终盘面必须把格 3 标成安全');
  assert.equal(finalStates[4], 0, '唯一交集最终盘面必须把格 4 标成安全');
}

// Retain every original small-region View guarantee on the frozen old proof.
function assertLegacySmallRegion() {
  const proof = legacyProof();
  const checked = Certificate.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, checked.errors.join('；'));
  const trace = checked.trace;
  const ops = trace.steps.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, LEGACY_OPS, '冻结旧证书的步骤链不得被改写');
  assert.deepEqual(Certificate.directGoalSteps(trace, TARGET).map(entry => entry.index),
    [0, 1, 2, 3]);
  assert.equal(trace.steps.at(-1).after[TARGET.cell], TARGET.value);
  assertMinimalEvidence(proof, trace);

  // The legacy View independently verifies the proof and exact complete trace.
  const rendered = SmallRegionView.render(structuredClone(proof), structuredClone(trace));
  assert(rendered, '完整链 small-region View 必须接受已校验的旧 trace');
  assert.equal(rendered.cards.length, 4, '旧小区域链应继续呈现四张卡');
  assert.deepEqual(rendered.cards.map(card => card.recordIndices), LEGACY_CARD_MAPPING,
    '四张卡必须依次覆盖四步且每步恰一次');
  assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices).slice().sort((a, b) => a - b),
    [0, 1, 2, 3], 'recordIndices 必须覆盖整条旧 trace');
  for (const card of rendered.cards) {
    const lastIndex = card.recordIndices.at(-1);
    assert.deepEqual(Array.from(card.after), Array.from(trace.steps[lastIndex].after),
      '旧小区域 View 图卡的盘面必须停在最后归属步骤之后');
  }
  const badTrace = structuredClone(trace);
  badTrace.steps[2].index = 99;
  assert.throws(() => SmallRegionView.render(structuredClone(proof), badTrace),
    /完整 trace 不一致/, '旧 View 不得信任与公共重放不符的 trace');
  const lateSafe = structuredClone(trace);
  const lateCell = lateSafe.steps.at(-1).after.findIndex(value => value === -1);
  assert(lateCell >= 0, '旧盘面应保留未定格供严格时序拒绝测试');
  lateSafe.steps.at(-1).after[lateCell] = 0;
  assert.throws(() => SmallRegionView.render(structuredClone(proof), lateSafe),
    /完整 trace 不一致/, '旧 View 不得接受 supplied trace 末尾补出安全格');
  assert.throws(() => SmallRegionView.analyze(structuredClone(proof), lateSafe),
    /完整 trace 不一致/, '旧 analyze 也必须核对完整 trace');
  const lateMine = structuredClone(trace);
  lateMine.steps.at(-1).after[lateCell] = 1;
  assert.throws(() => SmallRegionView.render(structuredClone(proof), lateMine),
    /完整 trace 不一致/, '旧 View 不得接受 supplied trace 末尾补出雷格');
  const badProof = structuredClone(proof);
  badProof.root.steps[2].claims[0].prop.body.value = 1;
  assert.throws(() => SmallRegionView.render(badProof, structuredClone(trace)),
    /Certificate\.verifyProof 失败/, '旧 View 必须独立拒绝未通过公共重放的证明');

  // Both public renderers must still consume that same frozen four-step proof.
  const text = P.renderProofText(structuredClone(proof));
  const html = P.renderProofHtml(structuredClone(proof));
  assert.equal(typeof text, 'string');
  assert.equal(typeof html, 'string');
  assert(html.length > 0);
  assert(!/尚未支持|undefined|NaN/.test(text + html));
  const lines = text.split('\n');
  assert.equal(lines[0], '定理：目标必为雷。');
  assert.equal(lines.at(-1), '综上，目标必为雷。');
  const cardLines = lines.slice(1, -1);
  assert.equal(cardLines.length, 4, '旧公共文本必须保留全部四张卡');
  assert.deepEqual(cardLines.map(line => line.match(/^第 \d+ 步：([^。]+)。/)?.[1]),
    LEGACY_TITLES);
  assert(cardLines[0].includes('由线索 ①'));
  assert(cardLines[1].includes('[S]') && cardLines[1].includes('由结论 1'));
  assert(cardLines[2].includes('放不下这么多雷') && cardLines[2].includes('C中没有雷'));
  assert(cardLines[3].includes('由结论 3') && cardLines[3].includes('A是雷'));

  const cardsHtml = html.split(/(?=<div data-proof-scope=)/).slice(1);
  assert.equal(cardsHtml.length, 4, '旧公共 HTML 必须保留全部四张卡');
  assert.deepEqual([...html.matchAll(/data-proof-title="([^"]*)"/g)].map(match => match[1]),
    LEGACY_TITLES);
  assert(html.includes('data-proof-ref="3"'), '旧末卡必须可跳转到区域结论');
  for (let index = 0; index < cardsHtml.length; index++) {
    const lastIndex = rendered.cards[index].recordIndices.at(-1);
    assert.deepEqual(figureStates(cardsHtml[index]), Array.from(trace.steps[lastIndex].after),
      `旧第 ${index + 1} 张公共 HTML 图的盘面时序不符`);
  }
  assert.equal(figureStates(cardsHtml[2])[4], -1,
    '旧零上界中间结论尚未执行填格，C 不得提前标成安全');
  assert.equal(figureStates(cardsHtml[2])[2], -1,
    '旧唯一交集收尾前目标格不得提前标成雷');
  assert.equal(figureStates(cardsHtml[3])[2], 1);
  assert.equal(figureStates(cardsHtml[3])[4], 0);
}

let cached = null;
let legacyChecked = false;
function find(ctx, initial, target) {
  if (cached) return cached.proof.root;
  const input = publicInput();
  assert.deepEqual(ctx.rows, input.rows);
  assert.deepEqual(ctx.clues, [CLUE]);
  assert.deepEqual(ctx.target, input.target);
  assert.deepEqual(ctx.evidence, input.evidence);
  assert.equal(ctx.snake, true);
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(N, ROWS)));

  const supplied = structuredClone(input);
  const found = P.proveHint(supplied);
  assert.equal(found.ok, true, '无选项公共入口失败：' + found.error);
  assert.deepEqual(supplied, input, '公共入口不得扩张最小证据或修改输入');
  const proof = found.proof;
  const checked = Certificate.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, checked.errors.join('；'));
  assertCurrentDefault(proof, checked.trace);
  if (!legacyChecked) {
    assertLegacySmallRegion();
    legacyChecked = true;
  }

  cached = found;
  return found.proof.root;
}

module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-10650@r9',
  board: {
    rows: ROWS.slice(), snake: true, clues: [CLUE],
    evidence: structuredClone(EVIDENCE), target: { ...TARGET },
  },
  find,
  uses: CURRENT_OPS,
  maxSteps: 3,
};
