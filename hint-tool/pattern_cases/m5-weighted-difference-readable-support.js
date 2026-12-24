'use strict';
const assert = require('node:assert/strict');
const P = require('../prover');
const View = require('../proof_view');
const Difference = require('../proof_weighted_difference_view');

function request(board, target = board.target) {
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    multi: true,
    target: { ...target },
    evidence: board.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
  };
}

function findProduction(board, target = board.target) {
  const input = request(board, target);
  const result = P.proveHint(input, { alternatives: true });
  assert(result.ok, result.error);
  const replay = P.verifyProof(result.proof);
  assert(replay.ok, replay.errors.join('；'));
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.total, null, '不能注入总雷数');
  assert.deepEqual(result.proof.clues, board.clues);
  assert.equal(result.proof.root.steps.length, 1);
  const step = result.proof.root.steps[0];
  assert.equal(step.kind, 'weighted-count');
  assert.equal(step.rule.type, 'weighted-balance');
  assert(Number.isInteger(step.rule.minus), '必须由两条线索作差');
  assert.deepEqual(step.rule.subtract, [], '不得读取此前计数');
  return { input, result, proof: result.proof, step };
}

function renderChecked(found) {
  const original = View.createProofWriter, cards = [], specs = [];
  View.createProofWriter = ctx => {
    const writer = original(ctx), make = writer.card;
    writer.card = spec => {
      const card = make(spec);
      cards.push(card);
      specs.push(spec);
      return card;
    };
    return writer;
  };
  let shown;
  try {
    shown = Difference.render(found.proof, found.proof.facts, found.step, { number: 1 });
  } finally {
    View.createProofWriter = original;
  }
  assert(shown, '可读卡未生成');
  assert.equal(cards.length, 1, '一张证明卡只能经一次公共 writer 生成');
  assert.equal(cards[0], shown.card);
  assert.equal(specs.length, 1);
  assert.deepEqual(specs[0].conclusions, found.proof.root.steps[0].conclusions.map(({ cell, val }) => ({ cell, val })));
  assert.match(shown.html, /pweighted-difference/);
  assert.match(shown.html, /wr-shared/);
  assert(!/undefined|NaN|\u0001|\u0002/.test(shown.html + shown.text),
    '图卡不得留下未解析引用或无效数值');

  const fresh = original(found.proof);
  assert.equal(shown.html, fresh.html(found.proof, [shown.card]), 'HTML 必须直接使用同一图卡');
  assert.equal(shown.text, fresh.text([shown.card]), '文本必须直接使用同一图卡');
  return { shown, card: cards[0] };
}

function assertPlain(text) {
  assert(!/名额|容量|算式|联立|假设|反设|若|分类|枚举|undefined|NaN|\u0001|\u0002/.test(text),
    '卡面不得退回名额、容量、算式或条件表达：' + text);
  assert(!/[=+×÷≤≥]/.test(text), '卡面不得出现算式符号：' + text);
}

function assertNotGeneralWeighted() {
  const capacity = {
    N: 5,
    rows: ['.....', '1....', '.....', '.....', '.....'],
    multi: true,
    target: { cell: 1, value: 0 },
    evidence: [{ kind: 'clue', cell: 5, value: 1 }],
  };
  const capacityResult = P.proveHint(capacity, { alternatives: true });
  assert(capacityResult.ok, capacityResult.error);
  assert(P.verifyProof(capacityResult.proof).ok);
  assert.equal(capacityResult.proof.root.steps[0].rule.type, 'weighted-balance');
  assert.equal(Difference.inspect(capacityResult.proof, capacityResult.proof.facts,
    capacityResult.proof.root.steps[0]), null, '单线索容量不能混入双线索比较');

  const parity = {
    N: 3,
    rows: ['..?', '?1?', '???'],
    multi: true,
    target: { cell: 0, value: 1 },
    evidence: [{ kind: 'clue', cell: 4, value: 1 }],
  };
  const parityResult = P.proveHint(parity, { alternatives: true });
  assert(parityResult.ok, parityResult.error);
  assert(P.verifyProof(parityResult.proof).ok);
  assert.equal(Difference.inspect(parityResult.proof, parityResult.proof.facts,
    parityResult.proof.root.steps[0]), null, '奇偶性结论不能混入直接比较');
}

function assertCatalogIsolation(found) {
  const { proof, step } = found;
  const selected = [step.rule.clue, step.rule.minus];
  const cell = proof.facts.findIndex((value, cell) => value === 0 && !selected.includes(cell));
  assert(cell >= 0, '目录测试需要第三个已知安全格');
  let otherReads = 0;
  const third = {
    kind: 'clue',
    cell,
    get value() {
      otherReads++;
      throw new Error('不得读取第三条线索读数');
    },
  };
  const total = {
    kind: 'total',
    get value() {
      otherReads++;
      throw new Error('不得读取无关总量');
    },
  };
  const evidence = [
    ...proof.clues.map(clue => ({ kind: 'clue', ...clue })),
    third,
    { kind: 'multi' },
    total,
  ];
  const catalog = { ...proof, clues: [...proof.clues, third], evidence, total: 999 };
  const expected = Difference.inspect(proof, proof.facts, step);
  assert(expected);
  assert.deepEqual(Difference.inspect(catalog, proof.facts, step), expected,
    '扩大的授权目录不得改变选中两条线索的推导');
  const shown = Difference.render(catalog, proof.facts, step);
  assert(shown, '含额外线索、规则、总量的目录仍应生成可读卡');
  const original = Difference.render(proof, proof.facts, step);
  assert.equal(shown.text, original.text, '正文只解释证书选中的两条线索');
  assert.deepEqual(shown.card.references.clues, original.card.references.clues);
  assert(!shown.card.references.clues.includes(cell));
  assert.match(shown.html, /pweighted-difference/);
  assertPlain(shown.text);
  assert.equal(otherReads, 0, 'inspect 和 render 都不得读取无关 getter');

  for (const source of selected) {
    const missing = {
      ...catalog,
      evidence: evidence.filter(item => item.kind !== 'clue' || item.cell !== source),
    };
    assert.equal(Difference.inspect(missing, proof.facts, step), null,
      '选中的两条线索必须都在 explicit evidence 中');
    assert.equal(Difference.render(missing, proof.facts, step), null);
  }
  const wrong = {
    ...catalog,
    evidence: evidence.map(item => item.kind === 'clue' && item.cell === selected[0]
      ? { kind: 'clue', cell: item.cell, value: -1 } : item),
  };
  assert.equal(Difference.inspect(wrong, proof.facts, step), null,
    '选中线索的授权读数必须匹配');
  assert.equal(otherReads, 0);
}

function assertRejectsMutations(found, sharedCell) {
  const before = found.proof.facts.slice();
  const base = found.step;

  const withSubtract = structuredClone(base);
  withSubtract.rule.subtract = [1];
  assert.equal(Difference.inspect(found.proof, before, withSubtract), null,
    '读取此前计数时必须保持原展示');

  const withoutMinus = structuredClone(base);
  delete withoutMinus.rule.minus;
  assert.equal(Difference.inspect(found.proof, before, withoutMinus), null,
    '单线索不能使用双线索比较卡');

  const shared = structuredClone(base);
  shared.count = { cells: [sharedCell], value: before[sharedCell] === 1 ? 1 : 0 };
  shared.conclusions = [{ cell: sharedCell, val: shared.count.value }];
  assert.equal(Difference.inspect(found.proof, before, shared), null,
    '共同格既不能直接宣布为雷也不能直接宣布为空');

  const wrong = structuredClone(base);
  wrong.conclusions = [{ cell: wrong.count.cells[0], val: 1 - wrong.conclusions[0].val }];
  wrong.count = { cells: [wrong.count.cells[0]], value: wrong.conclusions[0].val };
  assert.equal(Difference.inspect(found.proof, before, wrong), null,
    '错误赋值必须被拒绝');

  const prefilled = before.slice();
  prefilled[base.conclusions[0].cell] = base.conclusions[0].val;
  assert.equal(Difference.inspect(found.proof, prefilled, base), null,
    '声明结论本身必须在 before 中仍未定');
}

module.exports = {
  Difference,
  P,
  View,
  request,
  findProduction,
  renderChecked,
  assertPlain,
  assertNotGeneralWeighted,
  assertCatalogIsolation,
  assertRejectsMutations,
};
