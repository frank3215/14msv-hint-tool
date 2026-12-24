'use strict';

/*
 * Acceptance support for ordinary clue-overlap-unit proofs.
 *
 * Both cases enter the unmodified public Prover.proveHint API without
 * options. The view receives only the verified replay trace and reconstructs
 * all sets and counts from the authorized clues and the current before state.
 */
const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Prover = require('../prover');
const Certificate = require('../proof_certificate');
const View = require('../proof_clue_overlap_unit_view');
const Audit = require('../scan_proof_audit');

const OP = 'clue-overlap-unit';
const BANNED_TEXT =
  /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|绿框|=|≤|≥|\+|−|undefined|NaN|\u0001|\u0002/;
const plain = value => String(value).replace(/<[^>]*>/g, '');

function publicInput(board) {
  const rows = board.rows.slice();
  const N = rows.length;
  assert(Core.validRows(N, rows, false), '样例盘面编码无效');
  assert(!Object.prototype.hasOwnProperty.call(board, 'total'),
    '普通计数样例不得注入全盘总雷数');
  const rawEvidence = board.evidence ||
    (board.clues || []).map(clue => ({ kind: 'clue', ...clue }));
  const evidence = rawEvidence.map(item => {
    assert.equal(item.kind, 'clue', '最小证据只能包含授权线索');
    return { kind: 'clue', cell: item.cell, value: item.value };
  });
  assert(Array.isArray(board.clues) && board.clues.length === evidence.length,
    '授权线索表必须与最小证据一致');
  for (const clue of board.clues)
    assert(evidence.some(item => item.cell === clue.cell && item.value === clue.value),
      '最小证据漏掉授权线索');
  return {
    N,
    rows,
    target: { ...board.target },
    evidence,
  };
}

function find(ctx, initial, target) {
  const board = {
    rows: ctx.rows,
    clues: ctx.clues,
    evidence: ctx.evidence || ctx.clues.map(clue => ({ kind: 'clue', ...clue })),
    target: { ...target },
  };
  const result = Prover.proveHint(publicInput(board));
  assert(result.ok, '默认 P.proveHint 未找到证明：' + result.error);
  assert(result.proof?.root?.direct === true, '默认搜索必须得到直接证明');
  return result.proof.root;
}

function assertCardText(card, fixture) {
  const title = plain(card.title);
  const whole = plain(card.title + ' ' + card.text);
  assert.equal(title, fixture.expect.cardTitle, '标题必须直接写出目标字母或排空区域');
  assert(!BANNED_TEXT.test(whole), '图卡只能使用朴实的雷空语言：' + whole);
  assert(!/(?:\(\s*\d+\s*[,，]\s*\d+\s*\)|第\s*\d+\s*[行列])/.test(whole),
    '图卡正文不得出现坐标：' + whole);
  assert(whole.includes('线索 '), '图卡正文必须使用线索编号');
  assert(!/绿框/.test(title), '标题不能把目标字母替换成绿框');
}

function assertStrictReplay(proof, entry) {
  const wrongNeed = structuredClone(entry);
  wrongNeed.step.rule.need += 1;
  assert.throws(() => View.render(proof, [wrongNeed]), /规则记录|不满足/,
    '篡改 need 后视图必须拒绝');

  const missingConclusion = structuredClone(entry);
  missingConclusion.step.conclusions.pop();
  assert.throws(() => View.render(proof, [missingConclusion]), /重放结论/,
    '删除重放结论后视图必须拒绝');

  const wrongAfter = structuredClone(entry);
  const removed = wrongAfter.step.conclusions[0].cell;
  wrongAfter.after[removed] = Core.UNK;
  assert.throws(() => View.render(proof, [wrongAfter]), /重放 after/,
    '伪造 after 后视图必须拒绝');

}

function verifyCase(name, fixture) {
  const board = fixture.board;
  const input = publicInput(board);
  const generated = Prover.proveHint(input);
  assert(generated.ok, `${name}: 默认 P.proveHint 失败：${generated.error}`);
  const proof = generated.proof;
  assert.equal(proof.version, 1, `${name}: 当前普通计数默认证明应为 v1`);
  assert.equal(proof.mode, 'direct', `${name}: 必须为直接证明`);
  assert.equal(proof.total, null, `${name}: 证明不得读取全盘总雷数`);
  assert.deepEqual(proof.clues, board.clues, `${name}: 证明只能读取两条最小授权线索`);
  assert.deepEqual(proof.target, board.target, `${name}: 目标格不符`);

  const checked = Prover.verifyProof(structuredClone(proof));
  assert(checked.ok, `${name}: 公共校验失败：${checked.errors.join('；')}`);
  const trace = checked.trace;
  assert.equal(trace.assumptions.length, 0, `${name}: 直接证明不得引入目标假设`);
  assert(trace.steps.every(entry => !(entry.children || []).length),
    `${name}: 不得包含分支`);
  assert.equal(trace.steps.length, 1, `${name}: 当前最小提示应给出一条普通计数重放步骤`);
  const entry = trace.steps[0];
  assert.equal(entry.step.kind, 'derive');
  assert.equal(entry.step.rule?.type, OP);
  assert.equal(entry.premises.length, 0, `${name}: 不能注入其他步骤结论`);

  const used = Certificate.directGoalSteps(trace, board.target);
  assert.deepEqual(used.map(item => item.step.rule?.type), [OP],
    `${name}: 目标依赖链必须实际经过 clue-overlap-unit`);

  const rendered = View.render(proof, trace.steps);
  assert(rendered, `${name}: 独立视图未识别重放步骤`);
  assert.equal(Prover.renderProofText(proof), rendered.text,
    `${name}: 公共文本入口必须实际使用已审核视图`);
  assert.equal(Prover.renderProofHtml(proof), rendered.html,
    `${name}: 公共图卡入口必须实际使用已审核视图`);
  const audit = Audit.auditProof(input, generated);
  assert.equal(audit.classification, 'verified-simple-candidate',
    `${name}: 严格证据与读者侧审计失败：${audit.reason}`);
  assert.equal(audit.renderedCardCount, 1,
    `${name}: 必须按实际图卡计为一张`);
  assert(rendered.cards.length >= 1 && rendered.cards.length <= 2,
    `${name}: 视图应给出一至两张卡`);
  assert.equal(rendered.cards.length, 1, `${name}: 单步应折叠为一张结论卡`);
  const info = rendered.analyses[0];
  const expected = fixture.expect;
  assert.deepEqual(info.source, { cell: expected.source, value: expected.sourceValue });
  assert.deepEqual(info.clue, { cell: expected.clue, value: expected.clueValue });
  assert.equal(info.need, expected.need);
  assert.equal(info.m, expected.targetKnown.length);
  assert.deepEqual(info.sourceExclusive, expected.sourceExclusive);
  assert.deepEqual(info.shared, expected.shared);
  assert.deepEqual(info.exclusive, expected.exclusive);
  assert.deepEqual(info.sourceKnown, expected.sourceKnown);
  assert.deepEqual(info.targetKnown, expected.targetKnown);
  assert.equal(info.sourceRemaining, expected.sourceRemaining);
  assert.equal(info.targetRemaining, expected.targetRemaining);

  const card = rendered.cards[0];
  assert.deepEqual(Array.from(card.before), Array.from(entry.before),
    `${name}: 图卡必须使用当前重放 before`);
  assert.deepEqual(Array.from(card.after), Array.from(entry.after),
    `${name}: 图卡后的盘面必须与重放 after 一致`);
  for (const cell of expected.exclusive)
    assert.equal(card.after[cell], Core.SAFE, `${name}: 目标独有格没有排空`);
  assert(rendered.text.includes('线索 '), `${name}: 文本缺少线索编号`);
  assert(rendered.html.includes('pclue-overlap-unit'), `${name}: HTML 没有使用独立视图卡`);
  assertCardText(card, fixture);
  assert(rendered.cards.every(item => plain(item.title) !== '绿框 必为空'),
    `${name}: 标题仍以绿框代替具体结论`);
  assertStrictReplay(proof, entry);

  return {
    name,
    cards: rendered.cards.length,
    title: plain(card.title),
    text: rendered.text,
    ops: used.map(item => item.step.rule?.type),
  };
}

function assertPromotedDemandParticipates(fixture) {
  const changed = structuredClone(fixture.board);
  const targetClue = changed.clues.find(clue => clue.cell === fixture.expect.clue);
  assert(targetClue && targetClue.value === 3);
  changed.rows[2] = '?F54F?';
  targetClue.value = 4;
  const evidence = changed.evidence.find(item => item.cell === targetClue.cell);
  assert(evidence);
  evidence.value = 4;
  const result = Prover.proveHint(publicInput(changed));
  assert.equal(result.ok, false,
    '推广盘的余量从2改成3后，默认搜索不应再推出同一目标为空');
  return { changedReading: 4, ok: result.ok, reason: result.error };
}

function main() {
  const original = require('./b5-7172-r3');
  const promoted = require('./b5-7172-r3-promoted');
  const first = verifyCase('b5-7172-r3', original);
  const second = verifyCase('b5-7172-r3-promoted', promoted);
  const negative = assertPromotedDemandParticipates(promoted);
  console.log('PASS ' + first.name + ' · ' + first.title + ' · 默认 P.proveHint + 公共重放');
  console.log('PASS ' + second.name + ' · ' + second.title + ' · 默认 P.proveHint + 公共重放');
  console.log('PASS demand-change · 目标读数 3→4 后默认搜索不成立：' + negative.reason);
  return { first, second, negative };
}

module.exports = {
  OP,
  publicInput,
  find,
  verifyCase,
  assertPromotedDemandParticipates,
  main,
};

if (require.main === module) main();
