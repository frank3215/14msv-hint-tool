'use strict';

const assert = require('node:assert/strict');
const Cert = require('../proof_certificate');
const Cases = require('../proof_cases');
const Composition = require('../proof_composition');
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
const ORIGINAL = [
  '......',
  '.3....',
  '......',
  '?2?2..',
  '222...',
  'FF2..1',
];
const CLUES = [
  { cell: 7, value: 3 },
  { cell: 19, value: 2 },
];
const TARGET = { cell: 0, value: 0 };
const BLUE = [0, 1, 2, 6, 8];
const ORANGE = [12, 13, 14];

const plain = html => String(html).replace(/<[^>]*>/g, '');

function assertReadableCards(proof, checked) {
  const cover = Cert.directGoalSteps(checked.trace, TARGET)
    .find(entry => (entry.step.op || entry.step.rule?.type) === OP);
  assert(cover, '目标依赖链缺少多米诺搭档覆盖原子');
  assert((cover.reads || []).every(read => proof.facts[read.cell] !== -1),
    '新原子读取链只能汇报已知雷或已知空格');

  const references = [];
  const rendered = PartnerCoverView.renderStep(proof, cover, {
    number: 2,
    reference: ref => {
      references.push(ref);
      return '<button type="button" class="proof-ref" data-proof-ref="1">前置计数结论</button>';
    },
  });
  assert(rendered, '公共 writer 未生成搭档覆盖结论卡');
  assert.deepEqual(references, [{ kind: 'bound', scope: 'root', id: 3 }],
    'reference 回调必须引用实际前置计数结论，不能由视图硬编码编号');
  assert.equal(plain(rendered.card.title), 'A为空');
  assert.deepEqual(rendered.card.references.clues, [],
    '第二张卡使用已推出的蓝区结论，不再读取数字线索');

  const secondColors = rendered.card.opts.regionColors;
  assert(BLUE.every(cell => secondColors.get(cell) === 'blue'), '第二张卡保留蓝区着色');
  const letters = rendered.card.opts.letters;
  assert.equal(letters.get(0), 'A');
  assert.equal(letters.get(1), 'B');
  assert.equal(letters.get(6), 'C');

  const shownText = String(rendered.html + '\n' + rendered.text);
  const plainText = plain(shownText);
  assert.match(shownText, /wr-blue/);
  assert.match(plainText, /由前置计数结论，蓝区的未定格中至多有一颗雷/);
  assert.match(plainText, /A上下左右仍未定的邻格只有B、C。这些就是全部可能与A配成雷对的格/);
  assert.match(plainText, /每颗雷必须有搭档，这些格都不能与A配成雷对，所以A为空/,
    '第二张卡必须直接写出搭档候选封住后目标为空');
  assert(!/正交邻格/.test(plainText), '卡面使用上下左右的普通方位说法');
  assert(!/undefined|NaN|\u0001|\u0002/.test(shownText), 'writer 输出不能含占位符或未定义值');
  assert(!/假设|反设|反证|矛盾|分类|枚举|若|如果|名额|容量|空位|雷位|联立|总雷|坐标|cell|[=+−]/.test(plainText),
    '卡面必须正向、朴实，且不出现算式或未授权事实');
  assert(!/线索\s*[①②③-⑳]/.test(plainText),
    '第二张卡不能再引用原始数字线索编号');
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
  assert.equal(proof.total, null, '不得读取总雷数');
  assert.deepEqual(proof.clues, CLUES, '只能读取本轮两条授权线索');
  assert.deepEqual(proof.facts, Array.from(initial));

  const checked = runtime.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, '公共证书回放失败：' + checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0, '直接证明不得引入目标假设');
  assert(checked.trace.steps.every(entry => entry.children.length === 0), '直接证明不得分类讨论');

  const used = Cert.directGoalSteps(checked.trace, target);
  const ops = used.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, ['source', 'source', 'remainder', OP],
    '目标依赖链必须由既有计数三步和新的多米诺覆盖原子组成');

  assert.deepEqual(used[0].step.bound, {
    cells: [0, 1, 2, 6, 8, 12, 13, 14], side: 'exact', value: 3,
  });
  assert.deepEqual(used[0].step.rule.from, [{ kind: 'clue', cell: 7, value: 3 }]);
  assert.deepEqual(used[1].step.bound, {
    cells: ORANGE, side: 'exact', value: 2,
  });
  assert.deepEqual(used[1].step.rule.from, [{ kind: 'clue', cell: 19, value: 2 }]);
  assert.deepEqual(used[2].step.bound, {
    cells: BLUE, side: 'exact', value: 1,
  });
  assert.deepEqual(used[3].step.premises, [{ kind: 'bound', scope: 'root', id: 3 }]);
  assert.deepEqual(used[3].premises.map(({ ref, fact }) => ({ ref, fact })), [{
    ref: { kind: 'bound', scope: 'root', id: 3 },
    fact: { cells: BLUE, side: 'exact', value: 1 },
  }]);
  assert.deepEqual(
    used[3].step.claims.map(({ prop }) => prop),
    [{ theory: 'bool', body: { cell: 0, val: 0 } }],
  );

  assertReadableCards(proof, checked);
  return root;
}

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: 'c5988ac3d1599978.json：target=0 空，最小证据只有 clue 7=3、clue 19=2 与 [D]',
  },
  board: {
    rows: ORIGINAL,
    domino: true,
    clues: CLUES,
    target: TARGET,
  },
  find,
  uses: ['source', 'remainder', OP],
  maxSteps: 4,
  reject: {
    op: OP,
    change: board => { board.domino = false; },
  },
};
