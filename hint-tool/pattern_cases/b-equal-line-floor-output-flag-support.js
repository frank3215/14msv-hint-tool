'use strict';

/*
 * Acceptance for the flagged output-row case of b.equal-line-floor.
 *
 * The fixture is discovered only through the production no-options
 * Prover.proveHint entry. Its certificate is then replayed by the public
 * verifier, rendered by the strict view, and audited by scan_proof_audit.
 * The assertions below also keep the strict-trace rejection and verify the
 * final card's three required quantities: whole-line lower bound, existing
 * flags, and the lower bound remaining on unknown cells.
 */
const assert = require('node:assert/strict');
const { performance } = require('node:perf_hooks');
const Prover = require('../prover.js');
const Certificate = require('../proof_certificate.js');
const Audit = require('../scan_proof_audit.js');
const Floor = require('../proof_balance_equal_line_floor.js');
const Writer = require('../proof_view.js');
const View = require('../proof_balance_equal_line_floor_view.js');

const strip = value => String(value).replace(/<[^>]*>/g, '');
const BANNED = /ceil|平均|算式|若|矛盾|容量|名额|份雷|计数扣减|联立|反证|分类|假设|坐标|undefined|NaN/iu;
const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
  a.length === b.length && a.every((cell, index) => cell === b[index]);

function publicInput(ctx, target) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: [
      ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      ...(ctx.balance ? [{ kind: 'balance' }] : []),
    ],
  };
}

function directOps(trace, target) {
  return Certificate.directGoalSteps(trace, target).map(entry => entry.step.op);
}

function checkTraceEvidence(fixture, proof, checked) {
  const evidence = new Map(fixture.board.evidence
    .filter(item => item.kind === 'clue')
    .map(item => [item.cell + ':' + item.value, { cell: item.cell, value: item.value }]));
  const usedClues = new Map();
  for (const entry of checked.trace.steps) {
    assert.equal(entry.children.length, 0, '证明不能包含未声明的分支');
    for (const premise of entry.step.premises || []) {
      if (premise.kind !== 'clue') continue;
      const key = premise.cell + ':' + premise.value;
      assert(evidence.has(key), fixture.id + ': 使用了未授权线索 ' + key);
      usedClues.set(key, evidence.get(key));
    }
    if (entry.step.op === 'count.source') {
      assert.equal(entry.step.premises.length, 1);
      const premise = entry.step.premises[0];
      assert.equal(premise.kind, 'clue');
      const key = premise.cell + ':' + premise.value;
      assert(evidence.has(key), fixture.id + ': count.source 来源不在 evidence');
      usedClues.set(key, evidence.get(key));
    }
  }
  assert.deepEqual([...usedClues.values()].sort((a, b) => a.cell - b.cell),
    fixture.board.clues.slice().sort((a, b) => a.cell - b.cell),
    fixture.id + ': 实际使用的线索必须与授权 evidence 完全一致');
  assert.deepEqual(proof.clues, fixture.board.clues);
  assert.equal(proof.total, null);
  assert.equal(proof.balance, true);
}

function checkAnalysis(fixture, proof, trace) {
  const replay = View.readReplay(proof, trace);
  assert(replay, fixture.id + ': 完整公共 trace 应被严格读取');
  const analysis = View.analyze(proof, trace);
  assert(analysis, fixture.id + ': 应识别带旗输出整线的 equal-line-floor 结构');

  const expected = fixture.expect;
  const floor = analysis.floor;
  assert.equal(floor.floor, expected.floor.floor);
  assert.equal(floor.cover.length, expected.floor.cover.indexes.length);
  assert.deepEqual(floor.cover.map(line => line.index), expected.floor.cover.indexes);
  assert.deepEqual(floor.cells, expected.floor.groupCells);
  assert.equal(floor.lower, expected.floor.lower);
  assert.equal(floor.claim.value, expected.floor.claimValue);
  assert.deepEqual(floor.unknown, expected.floor.unknownCells);
  assert.deepEqual(floor.flagCells, expected.floor.flagCells);
  assert.equal(floor.flags, expected.floor.flags);
  assert.equal(floor.flagCells.includes(5), true);
  assert.equal(floor.cells.includes(5), false, '下限格组 D 不包含输出行新旗格 5');

  assert.equal(analysis.partTree.kind, 'source');
  assert.deepEqual(analysis.partTree.clue, expected.part.clue);
  assert(sameCells(analysis.partTree.cells, expected.part.cells));
  assert.equal(analysis.partTree.value, expected.part.value);
  assert.deepEqual(analysis.remainder, expected.remainderCells);
  assert.equal(analysis.floor.claim.value - analysis.partTree.value,
    expected.remainderValue);
  return analysis;
}

function checkRendered(fixture, proof, trace, analysis) {
  const shown = View.render(proof, trace);
  assert(shown, fixture.id + ': 公共 writer 必须渲染带旗三卡');
  assert.equal(shown.cards.length, 3, fixture.id + ': 应保留三张连贯图卡');
  const [premise, floor, final] = shown.cards;
  assert.equal(strip(premise.title), '这组格恰有 9 颗雷');
  assert.equal(strip(floor.title), '每条线至少 3 颗雷');
  assert.equal(strip(final.title), 'A是雷');
  assert.equal(final.after[fixture.board.target.cell], 1);

  const finalText = strip(final.text);
  assert(finalText.includes('至少 3 颗雷'), '末卡必须说明整行至少几雷');
  assert(finalText.includes('已有 1 面旗'), '末卡必须说明已有几面旗');
  assert(finalText.includes('未知格至少还要放 2 颗雷'), '末卡必须说明未知格还要几雷');
  assert(finalText.includes('余下的 1 颗雷只能在'), '末卡必须把扣旗后的余量接到目标');

  // The writer must keep the flag, unknown part group, clue, and target
  // readable through its own single-cell letters, colors, and clue badges.
  assert.equal(final.opts.letters.get(fixture.board.target.cell), 'A');
  assert.equal(final.references.singles.includes(5), true, '输出行的旗应使用单格字母');
  assert.equal(final.opts.letters.has(5), true, '输出行的旗格应显示字母');
  assert.notEqual(final.opts.letters.get(5), 'A');
  assert.deepEqual(final.references.groups, [fixture.expect.part.cells]);
  assert.equal(final.opts.regionColors.has(6), true);
  assert.equal(final.opts.regionColors.has(7), true);
  assert.deepEqual(final.references.clues, [fixture.expect.part.clue.cell]);
  assert.equal(final.opts.clueBadges.has(fixture.expect.part.clue.cell), true);
  assert.equal(floor.opts.boardLines.length, fixture.expect.floor.cover.indexes.length + 1);
  assert.equal(floor.opts.boardLines.at(-1).color, '#22c55e');
  assert.equal(analysis.floor.flags, 1);

  for (const card of shown.cards) {
    const body = strip(card.title) + strip(card.text);
    assert.equal(BANNED.test(body), false,
      fixture.id + ': 卡片含禁用措辞：' + body);
    assert.equal(/[?？]\s*$/.test(strip(card.title)), false,
      fixture.id + ': 标题必须直接写结论');
  }
  assert.equal(BANNED.test(strip(shown.text)), false);
  assert.equal(typeof shown.html, 'string');
  assert(shown.html.includes('data-cover-lines="4"'));
  return shown;
}

function rejectStrictTrace(proof, trace) {
  assert.equal(View.render(proof, trace.steps), null,
    '步骤数组不是完整成功 trace，必须拒绝');

  const open = structuredClone(trace);
  open.status = 'open';
  assert.equal(View.render(proof, open), null, '未完成 trace 必须拒绝');

  const badProof = structuredClone(proof);
  const badTrace = structuredClone(trace);
  const floorIndex = badTrace.steps.findIndex(entry =>
    entry.step.op === Floor.OPERATOR);
  assert(floorIndex >= 0);
  badProof.root.steps[floorIndex].args.cover.pop();
  badTrace.steps[floorIndex].step.args.cover.pop();
  assert.equal(View.render(badProof, badTrace), null,
    '删去一条覆盖线后不得仍由视图解释');

  const extraProof = structuredClone(proof);
  const extraTrace = structuredClone(trace);
  const source = extraProof.root.steps.find(step => step.op === 'count.source');
  const sourceTrace = extraTrace.steps.find(entry =>
    entry.step.op === 'count.source');
  const nextId = 1 + Math.max(...extraTrace.steps.flatMap(entry =>
    entry.facts.map(fact => fact.id)));
  const prop = structuredClone(source.claims[0].prop);
  const extraStep = {
    kind: 'operator',
    op: 'count.source',
    args: {},
    premises: structuredClone(source.premises),
    claims: [{ id: nextId, prop }],
    children: [],
  };
  const before = extraTrace.steps.at(-1).after.slice();
  const extraEntry = {
    ...structuredClone(sourceTrace),
    index: extraTrace.steps.length,
    before,
    after: before.slice(),
    step: structuredClone(extraStep),
    facts: [{
      kind: 'prop', scope: 'root', id: nextId, content: structuredClone(prop),
    }],
  };
  extraProof.root.steps.push(extraStep);
  extraTrace.steps.push(extraEntry);
  assert.equal(View.render(extraProof, extraTrace), null,
    '目标依赖之外的多余步骤必须使严格视图返回 null');
}

function rejectWrongNarrative(proof, trace) {
  const cases = [
    ['至少 3 颗雷', '至少 4 颗雷'],
    ['已有 1 面旗', '已有 2 面旗'],
    ['未知格至少还要放 2 颗雷', '未知格至少还要放 1 颗雷'],
  ];
  for (const [original, changed] of cases) {
    const real = Writer.createProofWriter(proof);
    const writer = {
      ...real,
      card(options) {
        const card = real.card(options);
        if (options.number === 3) {
          assert(card.text.includes(original), '测试前应存在待篡改的叙述数值：' + original);
          card.text = card.text.replace(original, changed);
        }
        return card;
      },
    };
    assert.equal(View.render(proof, trace, { writer }), null,
      '末卡叙述数值与重放事实不符时必须拒绝：' + changed);
  }
}

function find(fixture, ctx, initial, target) {
  assert.deepEqual(initial, ctx.facts);
  assert.deepEqual(target, ctx.target);
  assert.equal(ctx.facts[5], 1, '格 5 必须是盘面已知雷');
  assert.equal(ctx.facts[ctx.target.cell], -1, '目标格必须仍然未知');

  const input = publicInput(ctx, target);
  assert.deepEqual(input.evidence, fixture.board.evidence,
    fixture.id + ': 推广盘必须保持原 evidence 不变');
  const started = performance.now();
  const result = Prover.proveHint(input);
  const ms = Math.round(performance.now() - started);
  assert.equal(result.ok, true,
    fixture.id + ': 无 options 的默认 Prover.proveHint 未找到证明：' +
    (result.error || '未知错误'));
  assert(result.proof && result.proof.mode === 'direct',
    fixture.id + ': 默认入口必须返回直接证明');
  assert.equal(result.proof.verified, true, fixture.id + ': P.proveHint 必须返回已校验证书');
  assert(result.proof.root?.direct === true && result.proof.root?.scope === 'root',
    fixture.id + ': 默认证明必须是根作用域的完整直接证书');
  assert(result.proof.root.steps.length <= fixture.maxSteps,
    fixture.id + ': 证明超过声明步数');
  assert.deepEqual(result.proof.root.steps.map(step => step.op), fixture.expectedOps,
    fixture.id + ': 默认证明必须自行找到预期的含 b.equal-line-floor 路线');

  const proof = structuredClone(result.proof);
  const checked = Prover.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, fixture.id + ': 公共 verifyProof 失败：' +
    (checked.errors || []).join('；'));
  assert.equal(checked.trace.after[target.cell], target.value);
  assert.equal(checked.trace.assumptions.length, 0);
  assert.deepEqual(directOps(checked.trace, target), fixture.expectedOps,
    fixture.id + ': 目标实际依赖链必须包含 b.equal-line-floor');
  checkTraceEvidence(fixture, proof, checked);

  const audit = Audit.auditProof(input, result);
  assert.equal(audit.classification, 'verified-simple-candidate',
    fixture.id + ': 公共 audit 未归类为已核验简单证书：' + audit.reason);
  for (const flag of [
    'formal-verified',
    'evidence-boundary-verified',
    'checked-readable-relation:' + Floor.OPERATOR,
    'simple-direct-candidate',
  ]) assert(audit.flags.includes(flag), fixture.id + ': audit 缺少标记 ' + flag);
  assert.equal(audit.renderedCardCount, 3, fixture.id + ': audit 应实际渲染三卡');

  const analysis = checkAnalysis(fixture, proof, checked.trace);
  const shown = checkRendered(fixture, proof, checked.trace, analysis);
  rejectStrictTrace(proof, checked.trace);
  rejectWrongNarrative(proof, checked.trace);

  console.log(`PASS ${fixture.id}: no-options P.proveHint ${ms} ms / ` +
    `${result.proof.root.steps.length} steps / verify + render + audit / ` +
    `whole=${analysis.floor.floor}, flags=${analysis.floor.flags}, ` +
    `unknown>=${analysis.floor.claim.value}, part=${analysis.partTree.value}`);
  return structuredClone(result.proof.root);
}

function main() {
  const { checkPattern } = require('../check_pattern.js');
  const fixture = require('./b-equal-line-floor-output-flag.js');
  const checked = checkPattern(fixture);
  console.log(`PASS b-equal-line-floor-output-flag · ` +
    checked.ops.join(' → ') + ` · ${checked.ms} ms`);
}

module.exports = { find, publicInput };

if (require.main === module) main();
