'use strict';

const assert = require('node:assert/strict');
const Cert = require('../proof_certificate');
const Cases = require('../proof_cases');
const Composition = require('../proof_composition');
const State = require('../proof_state');
const PartnerCover = require('../proof_domino_partner_cover');
const PartnerCoverView = require('../proof_domino_partner_cover_view');

const OP = PartnerCover.OPERATOR;
const registry = Composition.registry.operators[OP]
  ? Composition.registry
  : Composition.createRegistry({ operators: PartnerCover.operators });
const runtime = Cert.createRuntime(registry);
const services = {
  registry,
  inspectOperator: runtime.inspectOperator,
  generateOperators: runtime.generateOperators,
  createConflictHandle: runtime.createConflictHandle,
  replayNode: runtime.replayNode,
  createReplayHandle: runtime.createReplayHandle,
  inspectOverlapCases: runtime.inspectOverlapCases,
};
const SEARCH = {
  ms: 15000,
  work: 2000000,
  checks: 60000,
  maxDepth: 1,
  avoidRefutation: true,
};
const BOARD = {
  rows: ['1..?', '...?', '..1?', '????'],
  domino: true,
  clues: [
    { cell: 0, value: 1 },
    { cell: 10, value: 1 },
  ],
  target: { cell: 5, value: 0 },
};

const plain = html => String(html).replace(/<[^>]*>/g, '');

function assertCoverCard(proof, entry) {
  const references = [];
  const rendered = PartnerCoverView.renderStep(proof, entry, {
    number: 2,
    reference: ref => {
      references.push(ref);
      return `<button type="button" class="proof-ref" data-proof-ref="${ref.id}">` +
        `前置计数结论 ${ref.id}</button>`;
    },
  });
  assert(rendered, '公共 writer 未生成推广盘搭档覆盖卡');
  assert.deepEqual(references, [
    { kind: 'bound', scope: 'root', id: 1 },
    { kind: 'bound', scope: 'root', id: 2 },
  ], 'reference 回调必须逐条引用实际前置计数结论');
  assert.equal(plain(rendered.card.title), 'A为空');
  assert.deepEqual(rendered.card.references.clues, [], '覆盖卡不能再读取原始数字线索');

  const letters = rendered.card.opts.letters;
  assert.equal(letters.get(5), 'A');
  assert.equal(letters.get(1), 'B');
  assert.equal(letters.get(4), 'C');
  assert.equal(letters.get(6), 'D');
  assert.equal(letters.get(9), 'E');
  const colors = rendered.card.opts.regionColors;
  assert.equal(colors.get(1), colors.get(4), '左侧至多一雷组应使用同一种组色');
  assert.equal(colors.get(6), colors.get(9), '右侧至多一雷组应使用同一种组色');
  assert.notEqual(colors.get(1), undefined);
  assert.notEqual(colors.get(1), colors.get(6), '两条不同来源组应使用不同颜色');

  const shown = String(rendered.html + '\n' + rendered.text);
  const plainText = plain(shown);
  assert.match(plainText, /由前置计数结论 1，蓝区、绿框 A的未定格中至多有一颗雷/);
  assert.match(plainText, /由前置计数结论 2，橙区、绿框 A的未定格中至多有一颗雷/);
  assert.match(plainText, /A上下左右仍未定的邻格只有B、C、D、E。这些就是全部可能与A配成雷对的格/);
  assert.match(plainText, /每颗雷必须有搭档，这些格都不能与A配成雷对，所以A为空/);
  assert(!/正交邻格/.test(plainText), '卡面使用上下左右的普通方位说法');
  assert(!/假设|反设|反证|矛盾|分类|枚举|若|如果|名额|容量|空位|雷位|联立|总雷|坐标|cell|[=+−]/.test(plainText),
    '覆盖卡必须使用朴实的雷、空语言并直接推出结论');
  assert(!/线索\s*[①②③-⑳]/.test(plainText), '覆盖卡不能引用原始数字线索编号');
}

function find(ctx, initial, target) {
  const generated = Cases.generateProof(
    ctx,
    Array.from(initial),
    target,
    SEARCH,
    services,
  );
  assert.equal(generated.status, 'proved', '生产 Cases.generateProof 未找到直接证明');
  assert(generated.node?.direct, '生产搜索必须返回直接证明');
  const root = runtime.pruneDirect(ctx, generated.node);
  const proof = {
    version: 2,
    mode: 'direct',
    N: ctx.N,
    rows: ctx.rows.slice(),
    facts: Array.from(initial),
    clues: ctx.clues.map(({ cell, value }) => ({ cell, value })),
    domino: true,
    total: null,
    target: { ...target },
    root,
  };
  const checked = runtime.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, '公共证书回放失败：' + checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0, '直接证明不得引入目标假设');
  assert(checked.trace.steps.every(entry => entry.children.length === 0), '直接证明不得分类讨论');

  const used = Cert.directGoalSteps(checked.trace, target);
  const ops = used.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, ['source', 'source', OP],
    '目标依赖链必须由两条计数来源和新的多米诺覆盖原子组成');

  const sources = used.slice(0, 2).map(entry => entry.step);
  const expectedBounds = [
    { cells: [1, 4, 5], side: 'exact', value: 1 },
    { cells: [5, 6, 9], side: 'exact', value: 1 },
  ];
  assert(sources.every(step => expectedBounds.some(bound =>
    JSON.stringify(bound) === JSON.stringify(step.bound))),
  '两条来源必须分别建立两侧搭档组的恰一雷事实');
  assert(sources.some(step => step.rule?.from?.[0]?.cell === 0));
  assert(sources.some(step => step.rule?.from?.[0]?.cell === 10));

  const cover = used[2];
  assert.deepEqual(JSON.parse(JSON.stringify(cover.step.claims)), [{
    id: cover.step.claims[0].id,
    prop: { theory: 'bool', body: { cell: 5, val: 0 } },
  }]);
  assert.equal(cover.step.premises.length, 2, '四个搭档候选由两条关键计数事实分别覆盖');
  const premiseFacts = cover.premises.map(premise => premise.fact);
  for (const bound of expectedBounds) {
    assert(premiseFacts.some(fact => JSON.stringify(fact) === JSON.stringify(bound)),
      '覆盖步骤必须实际引用关键计数事实 ' + JSON.stringify(bound.cells));
  }

  // Reuse the actual produced prefix; do not hand-fill a replacement chain.
  const prefix = used.filter(entry => entry.index < cover.index).map(entry => entry.step);
  let state = State.createState(ctx, Array.from(initial), { scope: 'root', version: 2 });
  for (const step of prefix) {
    const effect = runtime.inspectOperator(ctx, state, step);
    assert(effect, '已生成证明的前置计数步骤应可回放');
    state = State.commitChecked(state, effect);
  }
  assert.equal(runtime.inspectOperator({ ...ctx, domino: false }, state, cover.step), null,
    '移除 [D] 后新原子必须被拒绝');
  for (let i = 0; i < cover.step.premises.length; i++) {
    const narrowed = structuredClone(cover.step);
    narrowed.premises.splice(i, 1);
    assert.equal(runtime.inspectOperator(ctx, state, narrowed), null,
      '去掉第 ' + (i + 1) + ' 条关键计数前提后新原子必须被拒绝');
  }
  assertCoverCard(proof, cover);
  return root;
}

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: '4×4 推广盘：target=5 空，唯一证据为 clue 0=1、clue 10=1 与 [D]，无总雷数',
  },
  board: BOARD,
  find,
  uses: ['source', OP],
  maxSteps: 3,
  reject: {
    op: OP,
    change: board => { board.domino = false; },
  },
};
