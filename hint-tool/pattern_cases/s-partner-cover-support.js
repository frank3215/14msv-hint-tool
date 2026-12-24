'use strict';

const assert = require('node:assert/strict');
const Cert = require('../proof_certificate');
const Cases = require('../proof_cases');
const Composition = require('../proof_composition');
const Core = require('../proof_core');
const State = require('../proof_state');
const ProofSearch = require('../proof_search');
const PartnerCover = require('../proof_domino_partner_cover');
const PartnerCoverView = require('../proof_domino_partner_cover_view');

const OP = PartnerCover.OPERATOR;
const runtime = Cert.createRuntime(Composition.registry);
const SEARCH = Object.freeze({
  ms: 5000,
  work: 800000,
  checks: 30000,
  maxDepth: 0,
  avoidRefutation: true,
});
const plain = html => String(html).replace(/<[^>]*>/g, '');
const opOf = entry => entry.step.op || entry.step.rule?.type;
const normalizeFact = fact => ({
  cells: fact.cells.slice().sort((a, b) => a - b),
  side: fact.side,
  value: fact.value,
});
const factKey = fact => JSON.stringify(normalizeFact(fact));
const sameFactSet = (actual, expected) => {
  const left = actual.map(factKey).sort();
  const right = expected.map(factKey).sort();
  assert.deepEqual(left, right, '计数前提集合与预期不符');
};

assert(Composition.registry.operators[OP],
  '默认 composition registry 必须登记搭档覆盖算子');

function contextFor(board, ctx, initial, target) {
  const N = board.rows.length;
  assert.equal(ctx.N, N, '样例尺寸与生产 search context 不符');
  assert.deepEqual(ctx.rows, board.rows, '样例行与生产 search context 不符');
  assert.deepEqual(ctx.clues, board.clues, '样例线索与生产 search context 不符');
  assert.deepEqual(ctx.target, target, '样例目标与生产 search context 不符');
  assert.equal(ctx.snake, board.snake === true, '样例必须使用声明的 [S] 规则');
  assert.equal(ctx.domino === true, board.domino === true,
    'S 样例的 [D] 规则状态必须与盘面一致');
  assert.deepEqual(Array.from(initial), ctx.facts, '样例初始已知格与生产 context 不符');
  assert.equal(ctx.facts[target.cell], Core.UNK, '目标格必须未定');
  assert.equal(Core.clueEvidenceError(N, board.rows, ctx.facts, ctx.clues,
    ctx.multi === true, ctx.liar === true, ctx.wall === true,
    ctx.cancellation === true, ctx.cross === true), null,
  '授权线索必须与盘面数字一致');
}

function assertProof(proof, expected, label) {
  const checked = Cert.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, `${label}公共回放失败：${checked.errors.join('；')}`);
  assert.equal(checked.trace.assumptions.length, 0,
    `${label}直接证明不得引入目标假设`);
  assert(checked.trace.steps.every(entry => entry.children.length === 0),
    `${label}直接证明不得分类讨论`);

  const used = Cert.directGoalSteps(checked.trace, proof.target);
  const ops = used.map(opOf);
  assert.deepEqual(ops, expected.ops, `${label}目标依赖链不符合预期`);
  assert.deepEqual(used.at(-1).step.claims.map(claim => claim.prop.body),
    [{ cell: proof.target.cell, val: Core.SAFE }],
    `${label}最后一步必须直接推出目标为空`);

  const cover = used.find(entry => opOf(entry) === OP);
  assert(cover, `${label}目标依赖链缺少同一搭档覆盖算子`);
  assert.equal(cover.step.premises.length, expected.coverFacts.length,
    `${label}覆盖步骤引用的事实数量不符`);
  sameFactSet(cover.premises.map(item => item.fact), expected.coverFacts);
  assert.deepEqual(cover.step.premises, cover.premises.map(item => item.ref),
    `${label}步骤引用与已解析前提不一致`);
  assert((cover.reads || []).every(read => cover.before[read.cell] !== Core.UNK),
    `${label}覆盖步骤只能读取已确定格`);

  const sourceClues = used.filter(entry => opOf(entry) === 'source')
    .map(entry => entry.step.rule?.from?.[0]?.cell).sort((a, b) => a - b);
  assert.deepEqual(sourceClues, expected.clueCells.slice().sort((a, b) => a - b),
    `${label}必须实际使用全部授权线索`);

  if (expected.remainder) {
    const remainder = used.find(entry => opOf(entry) === 'remainder');
    assert(remainder, `${label}缺少推导计数步骤`);
    assert.equal(factKey(remainder.step.bound), factKey(expected.remainder.fact),
      `${label}推导计数结论不符`);
    sameFactSet(remainder.premises.map(item => item.fact),
      expected.remainder.from);
  }

  assert.equal(proof.snake, true, `${label}必须记录 [S] 规则`);
  assert(proof.domino !== true, `${label}不得借用 [D] 规则`);
  assert(proof.total == null, `${label}不得读取总雷数`);
  return { checked, used, cover };
}

function proverInput(board) {
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    snake: true,
    evidence: [
      ...board.clues.map(clue => ({ kind: 'clue', cell: clue.cell, value: clue.value })),
      { kind: 'snake' },
    ],
  };
}

function assertReadableCard(proof, checked, cover, expected) {
  const references = [];
  const rendered = PartnerCoverView.renderStep(proof, cover, {
    number: cover.index + 1,
    reference: ref => {
      references.push(ref);
      return `前置计数结论 ${ref.id}`;
    },
  });
  assert(rendered, '公共 writer 未生成 S 搭档覆盖卡');
  assert.deepEqual(references, cover.premises.map(item => item.ref),
    'reference 回调必须逐条引用实际前置计数前提');
  assert.equal(plain(rendered.card.title), 'A为空');
  assert.deepEqual(rendered.card.references.clues, [],
    '覆盖卡只引用已推出的计数结论，不重新读取数字线索');
  assert.deepEqual(Array.from(rendered.card.after), cover.after,
    '图卡推得的雷空状态与重放结果不符');

  const info = rendered.analysis;
  const letters = rendered.card.opts.letters;
  assert.equal(letters.get(info.target), 'A');
  for (const partner of info.partners)
    assert(letters.has(partner), '每个未知正交邻格都必须有单独字母');
  assert.deepEqual(info.partners, expected.partners,
    '目标上下左右仍未定的邻格与预期不符');
  for (const partner of info.partners)
    assert(rendered.card.opts.regionColors.has(partner),
      '参与覆盖的未知邻格必须处于着色计数区');

  const shown = String(rendered.html + '\n' + rendered.text);
  const text = plain(shown);
  assert.match(text, /\[S\] 每颗雷的上下左右必须紧挨着另一颗雷/);
  assert.match(text, /至多有一颗雷/);
  assert.match(text, /上下左右仍未定的邻格只有/);
  assert.match(text,
    /每颗雷的上下左右必须紧挨着另一颗雷，这些格都不能和A同时有雷，所以A为空/,
  'S 卡必须用朴实语言从雷邻结论直接推出目标为空');
  assert(!/正交邻格/.test(text), '卡面应写上下左右');
  assert(!/undefined|NaN|\u0001|\u0002/.test(shown),
    'writer 输出不能含占位符或未定义值');
  assert(!/假设|反设|反证|矛盾|分类|枚举|若|如果|名额|容量|空位|雷位|联立|总雷|坐标|cell|[=+−]/.test(text),
    '卡面必须直接、朴实，只使用雷、空和相邻关系');
  assert(!/线索\s*[①②③-⑳]/.test(text),
    '覆盖卡不能再引用原始数字线索编号');
}

function assertPremiseRejections(ctx, initial, checked, used, cover) {
  assert.equal(ctx.snake, true);
  assert.equal(ctx.domino, false);
  const prefix = used.filter(item => item.index < cover.index).map(item => item.step);
  const replayPrefix = testCtx => {
    let state = State.createState(testCtx, Array.from(initial), { scope: 'root', version: 2 });
    for (const step of prefix) {
      const effect = runtime.inspectOperator(testCtx, state, step);
      assert(effect, '覆盖步骤之前的生产步骤必须可重放');
      state = State.commitChecked(state, effect);
      assert(state);
    }
    return state;
  };
  const state = replayPrefix(ctx);
  assert(runtime.inspectOperator(ctx, state, cover.step),
    '未删前提时同一覆盖步骤应被接受');

  for (let i = 0; i < cover.step.premises.length; i++) {
    const narrowed = JSON.parse(JSON.stringify(cover.step));
    narrowed.premises.splice(i, 1);
    assert.equal(runtime.inspectOperator(ctx, state, narrowed), null,
      `去掉第 ${i + 1} 条关键计数前提后，覆盖算子必须拒绝`);
  }

  const noRule = { ...ctx, snake: false, domino: false };
  assert.equal(runtime.inspectOperator(noRule, replayPrefix(noRule), cover.step),
    null, '既无 [S] 也无 [D] 时覆盖算子必须拒绝');
  const domino = { ...ctx, snake: false, domino: true };
  assert(runtime.inspectOperator(domino, replayPrefix(domino), cover.step),
    '同一覆盖前提在 [D] 下仍成立，不能把切换到 [D] 当作拒绝测试');
}

function find(board, expected, ctx, initial, target) {
  contextFor(board, ctx, initial, target);
  const generated = Cases.generateProof(
    ctx,
    Array.from(initial),
    target,
    SEARCH,
    runtime,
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
    snake: true,
    total: null,
    target: { ...target },
    root,
  };

  const result = assertProof(proof, expected, 'Cases.generateProof ');
  assertReadableCard(proof, result.checked, result.cover, expected);
  assertPremiseRejections(ctx, initial, result.checked, result.used, result.cover);

  const publicResult = ProofSearch.proveHint(proverInput(board));
  assert.equal(publicResult.ok, true,
    `默认 proveHint 未通过：${publicResult.error || '未知错误'}`);
  assertProof(publicResult.proof, expected, '默认 proveHint ');

  return root;
}

module.exports = {
  OP,
  find,
};
