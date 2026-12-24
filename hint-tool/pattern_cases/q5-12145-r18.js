'use strict';

const assert = require('node:assert/strict');
const P = require('../prover');
const Core = require('../proof_core');
const Cert = require('../proof_certificate');
const View = require('../proof_view');

const board = {
  rows: ['F312F', 'F?F3?', '.F?3F', '.?3F?', '.?F3F'],
  quad: true,
  total: 10,
  clues: [],
  target: { cell: 10, value: 0 },
};

function request() {
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence: [{ kind: 'quad' }, { kind: 'total', value: board.total }],
  };
}

function renderWithCards(proof) {
  const original = View.createProofWriter;
  const cards = [];
  View.createProofWriter = ctx => {
    const writer = original(ctx);
    const card = writer.card;
    writer.card = spec => {
      const rendered = card(spec);
      cards.push(rendered);
      return rendered;
    };
    return writer;
  };
  let html;
  let text;
  try {
    html = P.renderProofHtml(proof);
    text = P.renderProofText(proof);
  } finally {
    View.createProofWriter = original;
  }
  return { html, text, cards };
}

function cardData(card) {
  return {
    title: card.title,
    text: card.text,
    letters: [...card.opts.letters],
    regions: [...card.opts.regionColors],
    clues: [...card.opts.clueBadges],
    newCells: [...card.opts.newCells],
  };
}

function assertNoForbiddenProofLanguage(text) {
  // “2×2”是方块形状名称，不算算式。
  assert(!/反证|反设|假设|分类|枚举|矛盾|名额|容量|[=+÷≤≥]/.test(text),
    '直证正文不应出现反证、分类或算式措辞：' + text);
}

function assertWriterReadsSameProofChain(proof, used) {
  const rendered = renderWithCards(proof);
  assert(!/undefined|NaN/.test(rendered.html + rendered.text));
  assert.equal(rendered.cards.length % 2, 0, 'HTML 与文本各读取一遍同一证明');

  const perRender = rendered.cards.length / 2;
  assert.equal(perRender, used.length, '图卡数量必须来自实际目标依赖链');
  for (let i = 0; i < perRender; i++) {
    assert.deepEqual(cardData(rendered.cards[i]), cardData(rendered.cards[i + perRender]),
      'HTML 与文本必须从公共 writer 读到同一卡数据');
  }

  const cards = rendered.cards.slice(0, perRender).map(cardData);
  assert.deepEqual(cards.map(card => card.letters.concat(card.regions, card.clues)),
    [
      [[15, 'blue'], [20, 'blue'], [16, 'orange'], [21, 'orange']],
      [[10, 'A'], [15, 'blue'], [20, 'blue']],
    ]);
  assert.deepEqual(cards.map(card => card.clues), [[], []]);
  assert.deepEqual(cards.map(card => card.newCells), [[], [10]]);
  assert.match(cards[0].title, /蓝区.*至少有 1 颗雷/);
  assert.equal(cards[1].title, '绿框 <b>A</b>为空');

  assertNoForbiddenProofLanguage(rendered.text);
  assert.match(rendered.text, /蓝区至少有 1 颗雷/);
  assert.match(rendered.text, /因此绿框 A为空/);
  assert.match(rendered.html, /wr-blue/);
  assert.match(rendered.html, /wr-orange/);
  return rendered;
}

// 标准 check_pattern 入口：原题精确证据进入默认生产搜索，结果再由公共
// 校验器与公共 proofwriter 读取。
function find(ctx, st, target) {
  const input = {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: [{ kind: 'quad' }, { kind: 'total', value: ctx.total }],
  };
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert.deepEqual(proof.root.assumptions, []);
  assert.deepEqual(proof.clues, [], '精确证据不含数字线索，不得读取数字');
  assert.deepEqual(proof.facts, Array.from(st));

  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => !entry.children.length));

  const used = Cert.directGoalSteps(checked.trace, target);
  assert.deepEqual(used.map(entry => entry.step.rule?.type || entry.step.op),
    ['source', 'bool.unique-intersection']);
  assert.deepEqual(used[0].step.rule.from, [{ kind: 'quad', top: 15 }]);
  assert.deepEqual(used[0].step.bound, { cells: [15, 20], side: 'min', value: 1 });
  assert.deepEqual(used[1].step.premises, [
    { kind: 'total' },
    { kind: 'bound', scope: 'root', id: used[0].step.id },
  ]);
  assert.deepEqual(used[1].step.claims.map(claim => claim.prop.body), [{ cell: 10, val: 0 }]);

  assertWriterReadsSameProofChain(proof, used);
  return proof.root;
}

function context() {
  const facts = Array.from(Core.parseRows(board.rows.length, board.rows));
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    facts,
    clues: [],
    quad: true,
    total: board.total,
    target: { ...board.target },
  };
}

function checkNegative() {
  const base = request();
  for (const evidence of [
    [{ kind: 'quad' }],
    [{ kind: 'total', value: board.total }],
  ]) {
    const result = P.proveHint({ ...base, evidence });
    assert.equal(result.ok, false, '删去任何一项证据后，当前默认入口都不应推出目标为空');
  }
}

function run() {
  const ctx = context();
  find(ctx, ctx.facts, ctx.target);
  checkNegative();
  console.log(
    'PASS q5-12145-r18 · 默认入口直证 source → bool.unique-intersection；' +
    '公共重放与 HTML/文本同源 writer 卡片通过；删去 quad 或 total 均不能推出'
  );
}

if (require.main === module) run();

module.exports = {
  source: {
    path: '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/244e0c7bbf45f76c.json',
    target: '10=0',
    evidence: ['quad', 'total=10'],
  },
  board,
  request,
  find,
  uses: ['source', 'bool.unique-intersection'],
  renderWithCards,
  checkNegative,
  run,
  // 修复前发现，保留作历史描述；当前验收不再依赖六次预算或手工拼链。
  historicalFindings: [
    '默认统一搜索曾同时跑 direct/refute，努力值同为 1 时保留反证。',
    'maxDepth=1 的分类结构曾耗尽 500,000 工作量。',
    '正向非默认入口曾能自行得到 source → bool.unique-intersection。',
    '先落总雷数来源后，现有生成器曾给出 source → source → remainder。',
    '普通偏好、atomicOnly 与 avoidCases 的旧探测已归档，不再作为当前硬断言。',
  ],
};
