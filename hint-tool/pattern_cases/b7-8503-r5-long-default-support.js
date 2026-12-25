'use strict';

const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Engine = require('../engine');
const P = require('../prover');
const Audit = require('../scan_proof_audit');
const RelayView = require('../proof_count_relay_view');

const TARGET = Object.freeze({ cell: 28, value: 0 });
const CASES = Object.freeze({
  original: Object.freeze({
    name: 'original',
    rows: Object.freeze([
      '.......',
      '.......',
      '.......',
      '.......',
      '.......',
      '2.5.4FF',
      '...1.F3',
    ]),
    evidence: Object.freeze([
      Object.freeze({ kind: 'clue', cell: 35, value: 2 }),
      Object.freeze({ kind: 'clue', cell: 37, value: 5 }),
      Object.freeze({ kind: 'clue', cell: 45, value: 1 }),
    ]),
    target: TARGET,
    expected: Object.freeze({
      titles: Object.freeze(['紫区至多 1 颗雷', '橙区至少 2 颗雷', 'A为空']),
      upperCells: Object.freeze([38, 44]),
      capacityCells: Object.freeze([30, 31]),
      lowerCells: Object.freeze([29, 36, 43]),
      restCells: Object.freeze([28, 42]),
      omittedMineModelCounts: Object.freeze([11, 12, 3]),
    }),
  }),
  promoted: Object.freeze({
    name: 'promoted',
    rows: Object.freeze([
      '.......',
      '.......',
      '.......',
      '.......',
      '..?....',
      '1?3.4FF',
      '...1.F3',
    ]),
    evidence: Object.freeze([
      Object.freeze({ kind: 'clue', cell: 35, value: 1 }),
      Object.freeze({ kind: 'clue', cell: 37, value: 3 }),
      Object.freeze({ kind: 'clue', cell: 45, value: 1 }),
    ]),
    target: TARGET,
    expected: Object.freeze({
      titles: Object.freeze(['紫区至多 1 颗雷', '橙区至少 1 颗雷', 'A为空']),
      upperCells: Object.freeze([38, 44]),
      capacityCells: Object.freeze([31]),
      lowerCells: Object.freeze([29, 43]),
      restCells: Object.freeze([28, 42]),
      omittedMineModelCounts: Object.freeze([7, 3, 1]),
    }),
  }),
});

const CHANGED_CLUE_READING_FLAGS = Object.freeze([
  'multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e',
]);
// These rules constrain the whole board or a whole connected region. They do
// not change the ordinary eight-neighbor meaning of a numeric clue.
const GLOBAL_RULE_FLAGS = Object.freeze([
  'conn', 'outside', 'quad', 'triple', 'domino', 'snake', 'balance',
]);

const evidenceCopy = evidence => evidence.map(item => ({ ...item }));
const plain = value => String(value).replace(/<[^>]*>/g, '');

function board(spec = CASES.original) {
  return {
    rows: spec.rows.slice(),
    clues: evidenceCopy(spec.evidence),
    target: { ...spec.target },
  };
}

function promotedBoard() {
  return board(CASES.promoted);
}

function publicInput(spec = CASES.original) {
  return {
    N: spec.rows.length,
    rows: spec.rows.slice(),
    evidence: evidenceCopy(spec.evidence),
    target: { ...spec.target },
  };
}

function promotedInput() {
  return publicInput(CASES.promoted);
}

// Independent complete-board check for the ordinary clue constraints only.
// Unknown cells outside the target/clue neighborhoods can safely be set empty;
// every assignment to the remaining relevant variables is enumerated.
function evidenceModels(spec, evidence, targetValue) {
  const N = spec.rows.length;
  const fixed = Array.from(Core.parseRows(N, spec.rows, false));
  const adj = Core.buildAdj(N);
  const relevant = new Set([spec.target.cell]);
  for (const item of evidence) {
    assert.equal(item.kind, 'clue');
    for (const cell of adj[item.cell])
      if (fixed[cell] === Core.UNK) relevant.add(cell);
  }
  const variables = [...relevant].filter(cell => fixed[cell] === Core.UNK).sort((a, b) => a - b);
  const base = fixed.map(value => value === Core.UNK ? Core.SAFE : value);
  let count = 0, witness = null;
  for (let mask = 0; mask < 2 ** variables.length; mask++) {
    const model = base.slice();
    for (let index = 0; index < variables.length; index++)
      if (Math.floor(mask / 2 ** index) % 2) model[variables[index]] = Core.MINE;
    if (model[spec.target.cell] !== targetValue) continue;
    if (!evidence.every(item =>
      Engine.checkConstraint({ kind: 'clue', cell: item.cell, value: item.value }, model, N)))
      continue;
    count++;
    if (!witness) witness = model;
  }
  return { count, variables, witness };
}

function assertThreeCluesNecessary(spec) {
  assert.equal(spec.evidence.length, 3, '计数接力样例必须恰用三条线索检验必要性');
  const impossible = evidenceModels(spec, spec.evidence, Core.MINE);
  assert.equal(impossible.count, 0, '三条线索全在时，目标不能为雷');
  const possibleSafe = evidenceModels(spec, spec.evidence, spec.target.value);
  assert(possibleSafe.count > 0, '三条线索与目标为空应有完整布局');

  const omissions = spec.evidence.map((omitted, index) => {
    const remaining = spec.evidence.filter((_, other) => other !== index);
    const result = evidenceModels(spec, remaining, Core.MINE);
    assert(result.count > 0, `删去线索 ${omitted.cell} 后仍应允许目标为雷`);
    assert.equal(result.witness[spec.target.cell], Core.MINE);
    for (const item of remaining) {
      assert.equal(Engine.checkConstraint(
        { kind: 'clue', cell: item.cell, value: item.value },
        result.witness,
        spec.rows.length,
      ), true);
    }
    return { omitted: omitted.cell, mineModelCount: result.count };
  });
  assert.deepEqual(
    omissions.map(item => item.mineModelCount),
    Array.from(spec.expected.omittedMineModelCounts),
  );
  return {
    allCluesTargetMineModelCount: impossible.count,
    allCluesTargetSafeModelCount: possibleSafe.count,
    omissions,
  };
}

function assertViewGuards(proof, trace) {
  const fresh = () => [structuredClone(proof), structuredClone(trace)];
  let refused = 0, globalAccepted = 0;
  const refuse = (label, mutate) => {
    const [nextProof, nextTrace] = fresh();
    mutate(nextProof, nextTrace);
    assert.equal(RelayView.render(nextProof, nextTrace), null, label);
    refused++;
  };

  refuse('缺少 trace 步骤时 View 必须拒绝', (p, t) => t.steps.pop());
  refuse('trace 状态跳变时 View 必须拒绝', (p, t) => {
    t.steps[1].before[0] = Core.SAFE;
  });
  refuse('上界线索与 bound 不符时 View 必须拒绝', (p, t) => {
    const step = structuredClone(p.root.steps[0]);
    step.rule.from[0].cell = 37;
    p.root.steps[0] = step;
    t.steps[0].step = structuredClone(step);
  });
  refuse('目标不是盘面未知格时 View 必须拒绝', (p, t) => {
    p.target = { cell: 39, value: Core.SAFE };
    t.target = { ...p.target };
  });
  refuse('目标没有被推出为空时 View 必须拒绝', (p, t) => {
    p.target = { cell: 38, value: Core.SAFE };
    t.target = { ...p.target };
  });
  refuse('反证模式不能投影为直接接力', p => {
    p.mode = 'refutation';
  });
  refuse('缺少 bound trace 事实时 View 必须拒绝', (p, t) => {
    t.steps[3].facts = [];
  });

  for (const flag of CHANGED_CLUE_READING_FLAGS) {
    refuse(`必须拒绝 proof.${flag} 的非普通线索读法`, p => {
      p[flag] = true;
    });
    refuse(`必须拒绝 clue.${flag} 的非普通线索读法`, p => {
      p.clues[0][flag] = true;
    });
  }

  for (const flag of GLOBAL_RULE_FLAGS) {
    const [nextProof, nextTrace] = fresh();
    nextProof[flag] = true;
    assert(RelayView.render(nextProof, nextTrace),
      `全盘规则 ${flag} 不改变普通八邻读数，不应被拒绝`);
    globalAccepted++;
  }
  const [withTotal, totalTrace] = fresh();
  withTotal.total = 7;
  assert(RelayView.render(withTotal, totalTrace), '总雷数不改变普通八邻读数');
  globalAccepted++;

  return { refused, globalAccepted };
}

function assertCardColors(view, spec) {
  const expected = new Map();
  const assign = (cells, color) => {
    if (cells.length < 2) return;
    for (const cell of cells) expected.set(cell, color);
  };
  assign(spec.expected.upperCells, 'violet');
  assign(spec.expected.capacityCells, 'blue');
  assign(spec.expected.lowerCells, 'orange');
  assign(spec.expected.restCells, 'mint');

  const expectedOnCard = [
    [...spec.expected.upperCells].filter(cell => expected.has(cell)),
    [
      ...spec.expected.upperCells,
      ...spec.expected.capacityCells,
      ...spec.expected.lowerCells,
    ].filter(cell => expected.has(cell)),
    [
      ...spec.expected.lowerCells,
      ...spec.expected.restCells,
    ].filter(cell => expected.has(cell)),
  ];
  for (let index = 0; index < view.cards.length; index++) {
    const actual = view.cards[index].opts.regionColors;
    const cells = expectedOnCard[index];
    assert.equal(actual.size, cells.length, `第 ${index + 1} 张卡的颜色格数不符`);
    for (const cell of cells)
      assert.equal(actual.get(cell), expected.get(cell), `格 ${cell} 的跨卡颜色漂移`);
  }
  assert.match(view.html, /wr-violet/);
  assert.match(view.html, /wr-orange/);
  assert.match(view.html, /wr-mint/);
  if (spec.expected.capacityCells.length > 1) assert.match(view.html, /wr-blue/);
}

// Search-only adapter for check_pattern. It returns the root produced by the
// public no-options finder and deliberately performs no rendering assertions.
function searchCase(spec) {
  const input = publicInput(spec);
  const result = P.proveHint(input);
  assert.equal(result.ok, true, `${spec.name}: ${result.error || '无选项公共入口未找到证明'}`);
  return { input, result, proof: result.proof };
}

function assertRenderedCase(spec) {
  const { input, result, proof } = searchCase(spec);
  assert.equal(proof.version, 1);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert.deepEqual(
    proof.clues,
    spec.evidence.map(({ cell, value }) => ({ cell, value })),
    '只能读取最小 evidence',
  );
  assert.equal(proof.total, null, '不得引入总雷数');
  const ops = proof.root.steps.map(step => step.op || step.rule?.type || step.kind);
  assert.deepEqual(ops, ['remainder', 'sum', 'remainder', 'remainder']);

  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, checked.errors.join('；'));
  const view = RelayView.render(proof, checked.trace);
  assert(view, '四步 v1 重放未被通用计数接力视图识别');
  assert.deepEqual(view.cards.map(card => plain(card.title)), Array.from(spec.expected.titles));
  assert.deepEqual(view.analysis.traceSteps, [[0], [1, 2], [3]]);
  assert.deepEqual(view.analysis.upperCells, Array.from(spec.expected.upperCells));
  assert.deepEqual(view.analysis.capacityCells, Array.from(spec.expected.capacityCells));
  assert.deepEqual(view.analysis.lowerCells, Array.from(spec.expected.lowerCells));
  assert.deepEqual(view.analysis.restCells, Array.from(spec.expected.restCells));

  const restCell = spec.expected.restCells.find(cell => cell !== spec.target.cell);
  assert.deepEqual([...view.cards[2].opts.letters], [[spec.target.cell, 'A']],
    '末卡只把目标写成 A，同组另一格不用字母');
  assert(!view.cards[2].opts.letters.has(restCell));
  if (spec.expected.capacityCells.length === 1) {
    assert.deepEqual([...view.cards[1].opts.letters],
      [[spec.expected.capacityCells[0], 'B']]);
  }
  assertCardColors(view, spec);

  const publicText = P.renderProofText(proof);
  const publicHtml = P.renderProofHtml(proof);
  assert.equal(publicText, view.text, '公共文本尚未由同一 Relay View 输出');
  assert.equal(publicHtml, view.html, '公共 HTML 尚未由同一 Relay View 输出');
  assert.doesNotMatch(plain(publicText),
    /[=＋−≤≥+]|名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|坐标|undefined|NaN/);
  assert.doesNotMatch(publicHtml, /条纹区|逐格算式/);

  const cards = Audit.measureRenderedCards(proof, { html: publicHtml });
  assert.equal(cards.renderedCardCount, 3);
  assert.equal(cards.longProof, false);
  assert.deepEqual(cards.cards.map(card => card.title), Array.from(spec.expected.titles));
  const audit = Audit.auditProof(input, result);
  assert.equal(audit.classification, 'verified-simple-candidate');
  assert.equal(audit.renderedCardCount, 3);
  assert.equal(audit.longProof, false);
  assert.deepEqual(audit.unmet, []);
  assert.equal(audit.proofText, view.text);

  const guards = assertViewGuards(proof, checked.trace);
  const necessity = assertThreeCluesNecessary(spec);
  return {
    result,
    proof,
    checked,
    text: publicText,
    html: publicHtml,
    cards,
    audit,
    view,
    guards,
    necessity,
    publicRendererLinked: true,
  };
}

function proveCase(spec = CASES.original) {
  return assertRenderedCase(spec);
}

function proveDefault() {
  return proveCase(CASES.original);
}

function provePromoted() {
  return proveCase(CASES.promoted);
}

function findFor(spec) {
  return (ctx, initial, target) => {
    assert.deepEqual(ctx.rows, Array.from(spec.rows));
    assert.deepEqual(ctx.clues, evidenceCopy(spec.evidence));
    assert.deepEqual(target, spec.target);
    assert.equal(initial[target.cell], Core.UNK);
    return searchCase(spec).proof.root;
  };
}

const find = findFor(CASES.original);
const findPromoted = findFor(CASES.promoted);

function checkRelatedDAndGuards() {
  // One related [D] entry: no-options stays a direct proof, while an explicit
  // forceRefutation request still wins over its conflicting avoid flag.
  const d12 = {
    N: 5,
    rows: ['FF3.?', '23..?', '02.4.', '??F..', '.....'],
    domino: true,
    evidence: [
      { kind: 'clue', cell: 2, value: 3 },
      { kind: 'domino' },
    ],
    target: { cell: 8, value: 1 },
  };
  const direct = P.proveHint(structuredClone(d12));
  assert.equal(direct.ok, true, direct.error);
  assert.equal(direct.proof.mode, 'direct');
  assert.equal(direct.proof.root.direct, true);
  assert.equal(P.verifyProof(structuredClone(direct.proof)).ok, true);

  const forced = P.proveHint(structuredClone(d12), {
    preferences: { forceRefutation: true, avoidRefutation: true },
  });
  assert.equal(forced.ok, true, forced.error);
  assert.equal(Boolean(forced.proof.root.direct), false);
  assert.equal(forced.proof.selection.preferences.forceRefutation, true);
  assert.equal(forced.proof.selection.preferences.avoidRefutation, false);
  assert.equal(P.verifyProof(structuredClone(forced.proof)).ok, true);

  // Removing a necessary clue must still report that the evidence cannot
  // prove the target; the implicit ranking defaults cannot manufacture proof.
  const insufficient = publicInput();
  insufficient.evidence = insufficient.evidence.filter(item => item.cell !== 37);
  const open = P.proveHint(insufficient);
  assert.equal(open.ok, false);
  return { direct, forced, insufficient: { ok: open.ok, error: open.error } };
}

function summary(checked) {
  return {
    defaultOps: checked.proof.root.steps.map(step => step.op || step.rule?.type || step.kind),
    renderedCardCount: checked.audit.renderedCardCount,
    classification: checked.audit.classification,
    unmet: checked.audit.unmet,
    necessity: checked.necessity,
    relayView: {
      cards: checked.view.cards.map(card => plain(card.title)),
      traceSteps: checked.view.analysis.traceSteps,
      groups: {
        upper: checked.view.analysis.upperCells,
        capacity: checked.view.analysis.capacityCells,
        lower: checked.view.analysis.lowerCells,
        rest: checked.view.analysis.restCells,
      },
      text: checked.text,
      guards: checked.guards,
      publicRendererLinked: checked.publicRendererLinked,
    },
  };
}

module.exports = {
  CASES,
  board,
  promotedBoard,
  publicInput,
  promotedInput,
  evidenceModels,
  assertThreeCluesNecessary,
  proveCase,
  proveDefault,
  provePromoted,
  find,
  findPromoted,
  checkRelatedDAndGuards,
};

if (require.main === module) {
  const original = proveDefault();
  const promoted = provePromoted();
  const guards = checkRelatedDAndGuards();
  console.log(JSON.stringify({
    original: summary(original),
    promoted: summary(promoted),
    relatedD: {
      noOptionsDirect: guards.direct.proof.root.direct,
      forcedRefutation: !guards.forced.proof.root.direct,
      forcedAvoidRefutation: guards.forced.proof.selection.preferences.avoidRefutation,
    },
    insufficientEvidence: guards.insufficient,
  }, null, 2));
}
