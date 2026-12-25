'use strict';
/*
 * One-command acceptance for the symmetric [N] lower-bound atom.
 *
 * Covers:
 *   - the original N input (target 17 is a mine, evidence only clue 16 = 0);
 *   - the true multi-cell promotion input (light A={6,8}, dark B={7,11},
 *     known dark flags 13/17, evidence only clue 12 = 0);
 *   - default public Prover.proveHint for both inputs finding
 *     n.color-balance -> n.difference-lower-bound -> count-fill, with the
 *     lower-bound fact really consumed by count-fill and by the goal;
 *   - old n.difference-upper-bound representatives and upper/lower symmetry;
 *   - variable group sizes, both difference directions and fixed-mine
 *     projection with no clue/source number requirement;
 *   - raw operator/checker/view guard and rejection after removing the new
 *     lower step's key difference premise (the original source stays valid).
 */
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const Core = require('./proof_core');
const State = require('./proof_state');
const Prover = require('./prover');
const Certificate = require('./proof_certificate');
const Operators = require('./proof_operators');
const Difference = require('./proof_color_difference');
const View = require('./proof_color_difference_view');
const Audit = require('./scan_proof_audit');
const Check = require('./check_pattern');

const OP_BALANCE = Difference.OP_BALANCE;
const OP_UPPER = Difference.OP_UPPER_BOUND;
const OP_LOWER = Difference.OP_LOWER_BOUND;

const plain = value => String(value).replace(/<[^>]*>/g, '');
const sorted = cells => cells.slice().sort((a, b) => a - b);
const sha256 = file => crypto.createHash('sha256').update(fs.readFileSync(file)).digest('hex');
const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
  a.length === b.length && a.every((cell, index) => cell === b[index]);
const parityOf = (N, cell) => ((Math.floor(cell / N) + cell % N) & 1) === 0 ? 'light' : 'dark';

const FIXTURES = [
  {
    name: 'original',
    file: path.join(__dirname, 'pattern_cases', 'n-difference-lower-original.json'),
    sha256: '93ecd98a2d46804fdab4d4c829ffe8aa93ffef0783f1de8b4e6ba60a133169bc',
    clueCell: 16,
    targetCell: 17,
    lowerCells: [17],
    lowerValue: 1,
    fillConclusions: [{ cell: 17, val: 1 }],
    otherGroup: [22],
    // Current zero-clue source reads light cells {12 flag, 22 unknown} and
    // dark cell {17 unknown}. Physical checker parity fixes the view colours.
    expectedColors: [[12, 'orange'], [17, 'blue'], [22, 'orange']],
    expectedLetters: [12, 17, 22],
    expectedGroups: [[17], [22]],
  },
  {
    name: 'promoted',
    file: path.join(__dirname, 'pattern_cases', 'n-difference-lower-promoted.json'),
    sha256: 'e8c79bbe2c9fa5c81ce4cf38f606c27fd78df814d1f49c13744848427d56ddd6',
    clueCell: 12,
    targetCell: 6,
    lowerCells: [6, 8],
    lowerValue: 2,
    fillConclusions: [{ cell: 6, val: 1 }, { cell: 8, val: 1 }],
    otherGroup: [7, 11],
    // Light group {6,8} is orange; dark group {7,11} plus dark flags {13,17}
    // are blue. The multi-cell group participates in the actual derivation.
    expectedColors: [[6, 'orange'], [7, 'blue'], [8, 'orange'], [11, 'blue'],
      [13, 'blue'], [17, 'blue']],
    expectedLetters: [6, 13, 17],
    expectedGroups: [[6, 8], [7, 11]],
  },
];

function contextFor(input) {
  const N = input.N;
  const rows = input.rows.slice();
  const facts = Array.from(Core.parseRows(N, rows, false));
  const clues = input.evidence.filter(item => item.kind === 'clue')
    .map(item => ({ cell: item.cell, value: item.value }));
  return {
    N, n: N * N, rows, facts, clues, adj: Core.buildAdj(N),
    cancellation: true, coloring: 'checker', target: input.target, total: null,
  };
}

function initialState(ctx) {
  return State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
}

function claimRef(step) {
  return { kind: 'prop', scope: 'root', id: step.claims[0].id };
}

function lowerCheckInputs(step, premises) {
  return { step, claims: step.claims, premises };
}

function assertReadable(card) {
  const title = plain(card.title);
  const text = plain(card.text);
  assert(!/名额|容量|份雷|计数扣减|联立|坐标|格号|反证|分类|假设|枚举|undefined|NaN|\u0001|\u0002/.test(title + text),
    '图卡含禁用术语或占位符：' + title + text);
  assert(!/[=≤≥+−×÷]/.test(title + text), '图卡不应出现算式：' + text);
  assert(!/第\s*\d+\s*[行列]|\(\s*\d+\s*[,，]\s*\d+\s*\)/.test(title + text), '图卡不应出现坐标');
  assert(!/[?？]\s*$/.test(title), '标题必须直接写结论');
  assert(!/为空/.test(title + text), '图卡不得宣布无证书claim的B/另一组为空：' + title + ' ' + text);
}

function validateFixture(fixture) {
  assert.equal(sha256(fixture.file), fixture.sha256, fixture.name + ' 输入字节必须保持原样');
  const input = JSON.parse(fs.readFileSync(fixture.file, 'utf8'));
  assert.equal(input.N, 5);
  assert.deepEqual(input.target, { cell: fixture.targetCell, value: 1 });
  assert.deepEqual(input.evidence, [{
    kind: 'clue', cell: fixture.clueCell, value: 0, cancellation: true, coloring: 'checker',
  }], fixture.name + ' 只允许最小零线索证据');
  assert.equal(input.cancellation, true);
  assert.equal(input.coloring, 'checker');
  assert.equal(input.total, undefined);
  return input;
}

function validateDefaultProduction(fixture, input) {
  const supplied = structuredClone(input);
  const result = Prover.proveHint(supplied);
  assert.equal(result.ok, true, fixture.name + ' 默认 proveHint 失败：' + (result.error || ''));
  assert.deepEqual(supplied, input, '公共入口不得修改输入');
  const proof = result.proof;
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.version, 2);
  assert.equal(proof.cancellation, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, [{ cell: fixture.clueCell, value: 0 }]);
  assert.deepEqual(proof.root.imports, []);
  assert.deepEqual(proof.root.assumptions, []);
  assert.deepEqual(proof.root.steps.map(step => step.op || step.rule?.type),
    [OP_BALANCE, OP_LOWER, 'count-fill'], fixture.name + ' 默认公共入口应自行找到短链');

  const [balance, lower, fill] = proof.root.steps;
  assert.equal(balance.op, OP_BALANCE);
  assert.deepEqual(balance.args, { clue: { cell: fixture.clueCell, value: 0 } });
  assert.equal(lower.op, OP_LOWER);
  assert.deepEqual(lower.args, {});
  assert.equal(lower.premises.length, 1);
  assert.deepEqual(lower.premises[0], claimRef(balance));
  assert.equal(lower.claims.length, 1);
  const lowerProp = lower.claims[0].prop;
  assert.equal(lowerProp.theory, 'count');
  assert.equal(lowerProp.body.side, 'min');
  assert.equal(lowerProp.body.value, fixture.lowerValue);
  assert.deepEqual(lowerProp.body.cells, fixture.lowerCells);
  assert.equal(fill.kind, 'derive');
  assert.equal(fill.rule.type, 'count-fill');
  assert.deepEqual(fill.rule.from, claimRef(lower));
  assert.deepEqual(fill.conclusions, fixture.fillConclusions);
  assert(fixture.lowerCells.length === fixture.lowerValue,
    '新链只在下界正好占满较多一组时直接全雷');

  // No extra empty claim for the other group is part of the certificate.
  const boolValues = proof.root.steps.flatMap(step =>
    (step.claims || []).filter(claim => claim.prop?.theory === 'bool')
      .map(claim => claim.prop.body.val))
    .concat(proof.root.steps.filter(step => step.kind === 'derive')
      .flatMap(step => (step.conclusions || []).map(item => item.val)));
  assert(boolValues.length > 0 && boolValues.every(val => val === 1),
    '证书只定格雷，不额外宣布另一组为空');
  for (const cell of fixture.otherGroup)
    assert(!fixture.fillConclusions.some(item => item.cell === cell),
      '另一组格不进入无证书claim的定格结论');

  const verified = Prover.verifyProof(structuredClone(proof));
  assert.equal(verified.ok, true, fixture.name + ' 公共校验失败：' + verified.errors.join('；'));
  const trace = verified.trace;
  assert.equal(trace.status, 'proved');
  assert.equal(trace.steps.length, 3);
  assert.deepEqual(trace.assumptions, []);
  assert(trace.steps.every(entry => !entry.children?.length));
  assert.deepEqual(Certificate.directGoalSteps(trace, input.target).map(entry => entry.index),
    [0, 1, 2], 'source、lower、count.fill 都真实进入目标依赖链');

  // The lower step really reads the published difference fact, and count-fill
  // really reads the lower count-min claim.
  const lowerEntry = trace.steps[1];
  assert.equal(lowerEntry.step.op, OP_LOWER);
  assert.equal(lowerEntry.premises.length, 1);
  assert.deepEqual(lowerEntry.premises[0].ref, claimRef(balance));
  assert.equal(lowerEntry.premises[0].prop.theory, Difference.THEORY);
  const fillEntry = trace.steps[2];
  assert.equal(fillEntry.premises.length, 1);
  assert.deepEqual(fillEntry.premises[0].ref, claimRef(lower));
  assert.deepEqual(fillEntry.premises[0].fact, lowerProp.body);
  assert(fillEntry.reads.some(read => read.cell === fixture.targetCell),
    'count.fill 必须真实读取下界格组里的目标格');
  assert(fillEntry.facts.length === 0);

  // Public view + audit on the default proof.
  const rendered = View.render(proof, trace);
  assert.equal(rendered.cards.length, 1, '可读卡不超过 3 张，本短链收成 1 张完整链卡');
  assert(rendered.cards.length <= 3);
  const card = rendered.cards[0];
  assert.deepEqual(card.recordIndices, [0, 1, 2]);
  assert.deepEqual(Array.from(card.before), Array.from(trace.steps[0].before));
  assert.deepEqual(Array.from(card.after), Array.from(trace.steps[2].after));
  assert.equal(card.after[fixture.targetCell], 1);
  assert.deepEqual(sorted([...card.opts.newCells]), sorted(fixture.fillConclusions.map(item => item.cell)));
  assert.deepEqual(card.references.clues, [fixture.clueCell]);
  assert.equal(card.opts.clueBadges.get(fixture.clueCell), '①');
  assert.equal(card.opts.letters.get(fixture.targetCell), 'A');
  assert(card.references.singles.includes(fixture.targetCell));
  assertReadable(card);
  assert(!/为空/.test(plain(rendered.text)), '公共文本不得额外宣布另一组为空');
  assert(card.css.includes('pcolor-difference-lower-fill'));
  assert(card.figureCaption.includes('橙色') && card.figureCaption.includes('蓝色') &&
    card.figureCaption.includes('浅色') && card.figureCaption.includes('深色'),
  '图下必须注明浅深两色与物理颜色');
  assert(/wr-token wr-orange/.test(card.text) && /wr-token wr-blue/.test(card.text),
    '正文色注必须对应图上的橙、蓝标记');
  assert(card.text.includes('proof-wiki.html#n-difference-lower-bound'),
    '下界正文必须链接到新的 N 条目');
  assert(card.text.includes('proof-wiki.html#n-zero-color'),
    '零线索前提仍链接既有 N 条目');

  // Physical parity colours, only cells read by the current zero-clue source
  // (including flags); single-cell groups keep their letters.
  const actualColors = [...card.opts.regionColors.entries()].sort((a, b) => a[0] - b[0]);
  assert.deepEqual(actualColors, fixture.expectedColors,
    fixture.name + ' 图上橙/蓝必须按 r+c 棋盘 parity 标出当前 source 读到的格（含旗）');
  for (const [cell, color] of actualColors)
    assert.equal(color, parityOf(input.N, cell) === 'light' ? 'orange' : 'blue',
      '物理颜色必须由 r+c parity 计算');
  assert.deepEqual(sorted([...card.opts.letters.keys()]), fixture.expectedLetters,
    '单格组（含已知旗）继续使用字母');
  const groupKeys = [...new Set(card.references.groups.map(group => sorted(group).join(',')))].sort()
    .map(key => key.split(',').map(Number));
  assert.deepEqual(groupKeys, fixture.expectedGroups,
    '引用格组与当前 source 的浅深格一致');
  if (fixture.expectedGroups.every(group => group.length === 1)) {
    assert(!/蓝区|橙区/.test(plain(card.title + card.text)),
      '全是单格组时继续用字母命名，不把两色格并入同一蓝区');
  } else {
    assert(/橙区/.test(plain(card.title + card.text)) && /蓝区/.test(plain(card.text)),
      '多格组用颜色区名，橙区对应浅色组、蓝区对应深色组');
  }
  assert(rendered.html.includes('wr wr-orange') && rendered.html.includes('wr wr-blue'));

  const html = Prover.renderProofHtml(proof, input);
  const text = Prover.renderProofText(proof, input);
  assert.equal(typeof html, 'string');
  assert.equal(typeof text, 'string');
  assert(html.includes('pcolor-difference-lower-fill'));
  assert(html.includes('proof-wiki.html#n-difference-lower-bound'));
  assert(html.includes('wr wr-orange') && html.includes('wr wr-blue'));
  assert(html.includes('wr-token wr-orange') && html.includes('wr-token wr-blue'));
  assert(!/为空/.test(plain(html)), '公共 HTML 不得额外宣布另一组为空');
  assert(!/为空/.test(plain(text)), '公共 Text 不得额外宣布另一组为空');
  assert(text.includes('第 1 步：'));
  assert(plain(html).includes(plain(card.title)));
  assert(plain(text).includes(plain(card.title)));

  const audit = Audit.auditProof(input, { ok: true, proof });
  assert.equal(audit.verified, true);
  assert.equal(audit.classification, 'verified-simple-candidate');
  for (const op of [OP_BALANCE, OP_LOWER, 'count-fill'])
    assert(audit.flags.includes('checked-readable-relation:' + op),
      '审计必须把 ' + op + ' 记为已检查可读关系');
  assert.equal(audit.cardMetric.renderedCardCount, 1);

  // Raw operator check + lower/upper symmetry on this real relation.
  const ctx = contextFor(input);
  let state = initialState(ctx);
  const balanceEffect = Operators.inspectOperator(ctx, state, balance);
  assert(balanceEffect, '原 source（颜色差）仍合法');
  state = State.commitChecked(state, balanceEffect);
  assert(state);
  const snapshot = State.snapshot(state);
  const premise = { ref: claimRef(balance), prop: balance.claims[0].prop };
  const lowerCheck = Difference.operators[OP_LOWER].check;
  assert(lowerCheck(ctx, snapshot, lowerCheckInputs(lower, [premise])),
    '合法下界步骤必须被接受');
  for (const [label, mutate] of [
    ['missing difference premise', item => { item.premises = []; }],
    ['wrong premise theory', item => { item.premises = [{ ...premise, prop: { theory: 'count', body: { cells: [0], side: 'exact', value: 0 } } }]; }],
    ['extra args', item => { item.step.args = { extra: 1 }; }],
    ['missing args object', item => { item.step.args = undefined; }],
    ['upper-shaped side', item => { item.step.claims[0].prop.body.side = 'max'; }],
    ['zero lower value', item => { item.step.claims[0].prop.body.value = 0; }],
    ['inflated lower value', item => { item.step.claims[0].prop.body.value = fixture.lowerValue + 1; }],
    ['other group cells', item => { item.step.claims[0].prop.body.cells = fixture.otherGroup.slice(); }],
    ['two claims', item => { item.step.claims.push(structuredClone(item.step.claims[0])); }],
    ['two premises', item => { item.premises.push(structuredClone(item.premises[0])); }],
  ]) {
    const mutated = structuredClone({ step: lower, premises: [premise] });
    mutate(mutated);
    assert.equal(!!lowerCheck(ctx, snapshot, lowerCheckInputs(mutated.step, mutated.premises)), false,
      fixture.name + ' 下界检查必须拒绝：' + label);
  }

  const relation = balance.claims[0].prop.body;
  const lowers = Difference.derivedLowerBounds(relation, snapshot.st);
  const uppers = Difference.derivedUpperBounds(relation, snapshot.st);
  assert(lowers.some(bound => bound.side === 'min' && bound.value === fixture.lowerValue &&
    sameCells(bound.cells, fixture.lowerCells)), '下界必须由已发表差值重算得到');
  assert(uppers.length === 1 && uppers[0].side === 'max' && uppers[0].value === 0 &&
    sameCells(uppers[0].cells, fixture.otherGroup),
  '旧上界仍由同一差值给出另一组至多 0 颗雷');
  const upperStep = {
    kind: 'operator', op: OP_UPPER, args: {}, premises: [claimRef(balance)],
    claims: [{ id: State.nextId(state, 'prop'),
      prop: { theory: 'count', body: uppers[0] } }], children: [],
  };
  assert(Difference.operators[OP_UPPER].check(ctx, snapshot,
    lowerCheckInputs(upperStep, [premise])), '旧 upper 接受语义必须保留');
  const upperAsMin = structuredClone(upperStep);
  upperAsMin.claims[0].prop.body = { cells: fixture.otherGroup.slice(), side: 'min', value: 0 };
  assert.equal(!!Difference.operators[OP_UPPER].check(ctx, snapshot,
    lowerCheckInputs(upperAsMin, [premise])), false, 'upper 仍只接受旧上界语义');
  const lowerAsMax = structuredClone(lower);
  lowerAsMax.claims[0].prop.body = { cells: fixture.lowerCells.slice(), side: 'max',
    value: fixture.lowerValue };
  assert.equal(!!lowerCheck(ctx, snapshot, lowerCheckInputs(lowerAsMax, [premise])), false,
    'lower 不接受上界形状');

  // Raw guard: delete the new lower step's key difference premise while the
  // original balance source remains valid. The lower step, the whole proof
  // and the view must reject it.
  const missingPremise = structuredClone(proof);
  missingPremise.root.steps[1].premises = [];
  const sourceOnly = initialState(ctx);
  const sourceEffect = Operators.inspectOperator(ctx, sourceOnly, missingPremise.root.steps[0]);
  assert(sourceEffect, '删掉下界前提后原 source 仍合法');
  const sourceAfter = State.commitChecked(sourceOnly, sourceEffect);
  assert(sourceAfter);
  assert.equal(Operators.inspectOperator(ctx, sourceAfter, missingPremise.root.steps[1]), null,
    '删掉关键差值前提下界算子必须拒绝');
  assert.equal(Prover.verifyProof(missingPremise).ok, false,
    '删掉关键差值前提后公共校验必须拒绝');
  assert.throws(() => View.renderChain(missingPremise, undefined), /颜色差图卡/,
    '删掉关键差值前提后视图必须拒绝');
  const badAudit = Audit.auditProof(input, { ok: true, proof: missingPremise });
  assert.equal(badAudit.classification, 'invalid-proof');
  assert.equal(badAudit.verified, false);

  // Other raw proof/trace mutations are rejected by the public verifier/view.
  for (const [label, mutate] of [
    ['forged lower value', item => { item.root.steps[1].claims[0].prop.body.value = fixture.lowerValue + 1; }],
    ['forged lower cells', item => { item.root.steps[1].claims[0].prop.body.cells = fixture.otherGroup.slice(); }],
    ['forged lower side', item => { item.root.steps[1].claims[0].prop.body.side = 'max'; }],
    ['extra lower args', item => { item.root.steps[1].args = { extra: 1 }; }],
    ['removed lower step', item => { item.root.steps.splice(1, 1); }],
  ]) {
    const mutated = structuredClone(proof);
    mutate(mutated);
    assert.equal(Prover.verifyProof(mutated).ok, false,
      fixture.name + ' 公共校验必须拒绝：' + label);
    assert.throws(() => View.renderChain(mutated, undefined), /颜色差图卡/,
      fixture.name + ' 视图必须拒绝：' + label);
  }
  // Raw shape guard in the view: extra root/step fields are rejected even
  // when the public logical replay tolerates unknown properties.
  for (const [label, mutate] of [
    ['extra root field', item => { item.root.extra = true; }],
    ['extra lower step field', item => { item.root.steps[1].extra = true; }],
    ['extra lower claim field', item => { item.root.steps[1].claims[0].extra = true; }],
  ]) {
    const mutated = structuredClone(proof);
    mutate(mutated);
    assert.throws(() => View.renderChain(mutated, undefined), /颜色差图卡/,
      fixture.name + ' 视图 rawguard 必须拒绝：' + label);
  }
  const badTrace = structuredClone(trace);
  badTrace.steps[1].extra = true;
  assert.throws(() => View.renderChain(proof, badTrace), /颜色差图卡/,
    '视图必须拒绝被改动的 trace');
  const shortTrace = structuredClone(trace);
  shortTrace.steps.pop();
  assert.throws(() => View.renderChain(proof, shortTrace), /颜色差图卡/,
    '视图必须拒绝缺步 trace');

  return { input, proof, trace, card, html, text, audit };
}

function validateLowerMath() {
  const N = 5, n = N * N, st = Array(n).fill(-1);
  const body = (positive, negative, side, value) => ({ positive, negative, side, value });
  const lower = (positive, negative, side, value, state = st) =>
    Difference.derivedLowerBounds(body(positive, negative, side, value), state);

  // Variable groups and both difference directions, plus exact/min/max sides.
  assert.deepEqual(lower([0, 1, 2], [3], 'exact', 2),
    [{ cells: [0, 1, 2], side: 'min', value: 2 }]);
  assert.deepEqual(lower([0], [1, 2, 3], 'exact', -1),
    [{ cells: [1, 2, 3], side: 'min', value: 1 }]);
  assert.deepEqual(lower([0, 1], [2, 3], 'exact', 0), []);
  assert.deepEqual(lower([0, 1], [2, 3], 'min', 1),
    [{ cells: [0, 1], side: 'min', value: 1 }]);
  assert.deepEqual(lower([0, 1], [2, 3], 'max', -1),
    [{ cells: [2, 3], side: 'min', value: 1 }]);
  assert.deepEqual(lower([0, 1, 2], [3, 4], 'min', 3),
    [{ cells: [0, 1, 2], side: 'min', value: 3 }]);
  assert.deepEqual(lower([0], [1, 2, 3], 'max', 2), []);

  // Fixed mines are projected out of the bound cells.
  const fixedPositive = st.slice();
  fixedPositive[0] = 1;
  assert.deepEqual(lower([0, 1], [2], 'exact', 2, fixedPositive),
    [{ cells: [1], side: 'min', value: 1 }]);
  const fixedNegative = st.slice();
  fixedNegative[2] = 1;
  assert.deepEqual(lower([0, 1], [2, 3], 'exact', 1, fixedNegative),
    [{ cells: [0, 1], side: 'min', value: 2 }]);

  // Generation reads any scoped difference fact, with no clue/source number
  // and no fixed coordinates; it proposes ordinary count-min facts only.
  const fact = (id, b) => ({ kind: 'prop', scope: 'root', id,
    content: { theory: Difference.THEORY, body: b } });
  const generate = (facts, state = st) =>
    [...Difference.operators[OP_LOWER].generate({ N }, {
      scope: 'root', st: state.slice(), facts,
    })];
  const proposals = generate([fact(7, body([10, 20, 24], [3], 'exact', 2))]);
  assert.equal(proposals.length, 1);
  const step = proposals[0].steps[0];
  assert.equal(step.op, OP_LOWER);
  assert.deepEqual(step.args, {});
  assert.deepEqual(step.premises, [{ kind: 'prop', scope: 'root', id: 7 }]);
  assert.deepEqual(step.claims[0].prop, {
    theory: 'count', body: { cells: [10, 20, 24], side: 'min', value: 2 },
  });
  const negative = generate([fact(9, body([0], [1, 4, 6], 'exact', -1))]);
  assert.equal(negative.length, 1);
  assert.deepEqual(negative[0].steps[0].claims[0].prop.body,
    { cells: [1, 4, 6], side: 'min', value: 1 });
  const fillable = generate([fact(2, body([4, 8], [5], 'min', 2))]);
  assert.equal(fillable.length, 1);
  assert.deepEqual(fillable[0].steps[0].claims[0].prop.body,
    { cells: [4, 8], side: 'min', value: 2 });
  assert.deepEqual(generate([fact(7, body([10, 20, 24], [3], 'exact', 2)),
    { kind: 'bound', scope: 'root', id: 8,
      content: { cells: [10, 20, 24], side: 'min', value: 2 } }]), [],
  '已发表的同一 count-min 界不得重复提案');
  assert.deepEqual(generate([fact(7, body([0, 1], [2, 3], 'exact', 0))]), [],
    '零差值不产生正下界');

  // Old upper representative: same formulas still give the old max bound.
  assert.deepEqual(Difference.derivedUpperBounds(body([4, 14], [9, 13], 'exact', 1), st),
    [{ cells: [9, 13], side: 'max', value: 1 }]);
  assert.deepEqual(Difference.derivedLowerBounds(body([4, 14], [9, 13], 'exact', 1), st),
    [{ cells: [4, 14], side: 'min', value: 1 }]);
}

function validateOldUpperRepresentatives() {
  for (const name of ['n-color-difference', 'n-color-difference-general']) {
    const result = Check.checkPattern(require('./pattern_cases/' + name));
    assert(result.ops.includes(OP_UPPER), name + ' 旧上界代表应继续使用 upper');
    assert(!result.ops.includes(OP_LOWER), name + ' 旧上界代表不应被改成 lower');
    assert.equal(result.negative, OP_BALANCE);
  }
}

function validateBLowerCompatibility() {
  // The shared color-difference lower generator also reaches a real [B] board
  // whose line difference fills the target. The existing B source-chain view
  // must still explain and render the shorter chain, with no public failure.
  const board = require('./pattern_cases/b-known-line-original').board;
  const input = {
    N: board.rows.length, rows: board.rows.slice(), target: { ...board.target },
    evidence: structuredClone(board.evidence), balance: true,
  };
  const result = Prover.proveHint(structuredClone(input));
  assert.equal(result.ok, true, '[B] known-line 默认 proveHint 失败：' + (result.error || ''));
  assert.deepEqual(result.proof.root.steps.map(step => step.op || step.rule?.type),
    ['b.line-difference', OP_LOWER, 'count-fill']);
  const checked = Prover.verifyProof(structuredClone(result.proof));
  assert.equal(checked.ok, true);
  const html = Prover.renderProofHtml(structuredClone(result.proof), input);
  const text = Prover.renderProofText(structuredClone(result.proof), input);
  assert(html.includes('proof-wiki.html#n-difference-lower-bound'));
  assert(html.includes('pbalance-source-chain'));
  assert(text.includes('比另一组多几颗雷，就至少有几颗雷'));
  const audit = Audit.auditProof(input, { ok: true, proof: result.proof });
  assert.equal(audit.classification, 'verified-simple-candidate');
  assert(audit.flags.includes('checked-readable-relation:' + OP_LOWER));
}

function validateWiki() {
  const html = fs.readFileSync(path.join(__dirname, 'proof-wiki.html'), 'utf8');
  assert(html.includes('href="#n-difference-lower-bound"'), 'Wiki 可见目录缺少新 N 条目链接');
  assert(html.includes('id="n-difference-lower-bound"'), 'Wiki 缺少新 N 条目锚点');
  const start = html.indexOf('<article id="n-difference-lower-bound"');
  assert(start >= 0);
  const end = html.indexOf('</article>', start);
  const article = html.slice(start, end);
  assert(article.includes('比另一组多几颗雷，就至少有几颗雷'));
  assert((article.match(/<div class="n-lb-board"/g) || []).length >= 3,
    'Wiki 条目应含关键小图（两个方向与多格情形）');
  assert(!/指南|操作建议|点击/.test(article), 'Wiki 条目只解释证明，不写操作指南');
}

function main() {
  validateLowerMath();
  const results = [];
  for (const fixture of FIXTURES) {
    const input = validateFixture(fixture);
    results.push({ fixture, ...validateDefaultProduction(fixture, input) });
  }
  validateOldUpperRepresentatives();
  validateBLowerCompatibility();
  validateWiki();
  for (const item of results) {
    const { fixture, proof, trace, card, audit } = item;
    console.log(`PASS ${fixture.name} · ${proof.root.steps.map(step => step.op || step.rule?.type).join(' → ')} · ` +
      `${trace.steps.length} 步 → ${View.render(proof, trace).cards.length} 张卡 · ` +
      `lower ${JSON.stringify(fixture.lowerCells)} min ${fixture.lowerValue} · ` +
      `audit ${audit.classification} · colours ${fixture.expectedColors.length} cells`);
  }
  console.log('PASS variable groups / both difference signs / min-max-exact / fixed mines / no clue-source requirement');
  console.log('PASS old upper representatives (n-color-difference, n-color-difference-general) and upper/lower symmetry');
  console.log('PASS shared [B] compatibility · b-known-line-original now uses line→lower→count-fill and still renders/audits');
  console.log('PASS rawguard · removing lower difference premise rejects while source stays valid; ' +
    'forged claims/args/root/trace and extra fields rejected');
  console.log('PASS N wiki entry · TOC/anchor/three small diagrams/proof/no guide; public cards link it');
}

if (require.main === module) main();
module.exports = { main, validateLowerMath, validateWiki };
