'use strict';

/*
 * D1 partner-existence default entry.
 *
 * Original input (SHA256 1cc292810753b4fde8302028faa99d89ced9b6bbaeb9d015df344b7b16e8ca26):
 * target 53 safe, evidence only [D]. Known flag 60 has a single viable partner 61,
 * which is adjacent to target 53; the partner mine is paired with 60, so 53 is safe.
 *
 * True two-candidate promotion on a 3x3 board:
 * rows ['..?', '.F?', '???'], target 0 safe, flag 4, viable partner group {1, 3}.
 * Both candidates are undetermined and both are adjacent to target 0.
 *
 * Both boards enter the real no-options P.proveHint default entry and are
 * replayed by the public verifyProof / renderProofText / renderProofHtml.
 */
const assert = require('node:assert/strict');
const P = require('../prover');
const Core = require('../proof_core');
const Rules = require('../proof_rules');

const BOARD = {
  rows: [
    '?2.???..',
    '1.F?2??.',
    '2.4FF2?.',
    '?F?24F?.',
    '..??4F?.',
    '..2FF?..',
    '..23?...',
    '..1?F...',
  ],
  clues: [],
  domino: true,
  target: { cell: 53, value: 0 },
};

const ORIGINAL_INPUT = {
  N: 8,
  rows: BOARD.rows.slice(),
  target: { ...BOARD.target },
  evidence: [{ kind: 'domino' }],
  domino: true,
};

const PROMOTED_INPUT = {
  N: 3,
  rows: ['..?', '.F?', '???'],
  target: { cell: 0, value: 0 },
  evidence: [{ kind: 'domino' }],
  domino: true,
};

const BANNED = /若|如果|假如|假设|假定|反证|反设|分类|枚举|矛盾|违反|不可能|名额|容量|联立|可行解|undefined|NaN|\u0001|\u0002/;

const plainText = value => String(value)
  .replace(/<br\s*\/?>/gi, '\n')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<')
  .replace(/&gt;/g, '>')
  .replace(/&amp;/g, '&')
  .replace(/\s+/g, '');

function badgesFromHtml(html, N) {
  const out = new Map();
  const re = /<div class="pc[^"]*" style="grid-row:(\d+);grid-column:(\d+)[^"]*">([\s\S]*?)<\/div>/g;
  let match;
  while ((match = re.exec(html))) {
    const badge = /<span class="pbadge">([^<]+)<\/span>/.exec(match[3]);
    if (!badge) continue;
    const cell = (Number(match[1]) - 1) * N + (Number(match[2]) - 1);
    out.set(cell, badge[1]);
  }
  return out;
}

function blueCellsFromHtml(html, N) {
  const out = [];
  const re = /<div class="pc ([^"]*wr-blue[^"]*)" style="grid-row:(\d+);grid-column:(\d+)/g;
  let match;
  while ((match = re.exec(html))) {
    out.push((Number(match[2]) - 1) * N + (Number(match[3]) - 1));
  }
  return out.sort((a, b) => a - b);
}

function defaultProof(input, label) {
  const result = P.proveHint(structuredClone(input));
  assert.equal(result.ok, true, label + '：默认 P.proveHint 未出证：' + (result.error || ''));
  const proof = result.proof;
  assert.equal(proof.mode, 'direct', label + '：必须是直接证明');
  assert.equal(proof.root.direct, true, label + '：根节点必须是直接证明');
  assert.equal(proof.root.steps.length, 1, label + '：默认入口应一步得到目标');
  const step = proof.root.steps[0];
  assert.equal(step.kind, 'derive');
  assert.equal(step.rule.type, 'domino-reverse-shared-partner-safe');
  const verified = P.verifyProof(structuredClone(proof));
  assert.equal(verified.ok, true, label + '：公共 verifyProof 失败：' + verified.errors.join('；'));
  assert.equal(verified.trace.steps.length, 1);
  assert.equal(verified.trace.assumptions.length, 0);
  assert.equal(verified.trace.steps[0].children.length, 0);
  const text = P.renderProofText(structuredClone(proof), structuredClone(input));
  const html = P.renderProofHtml(structuredClone(proof), structuredClone(input));
  assert.equal(typeof text, 'string');
  assert.equal(typeof html, 'string');
  assert(!BANNED.test(text), label + '：公共 Text 含有条件、反证或分类措辞');
  const cardStart = html.indexOf('data-proof-number="1"');
  assert(cardStart >= 0, label + '：公共 Html 缺少第 1 张证明卡');
  assert(!BANNED.test(plainText(html.slice(cardStart))),
    label + '：公共 Html 证明卡含有条件、反证或分类措辞');
  return { result, proof, step, verified, text, html };
}

function find(_ctx, _st, goal) {
  const original = defaultProof(ORIGINAL_INPUT, '原盘');
  const rule = original.step.rule;
  assert.equal(rule.target, 53);
  assert.equal(rule.mine, 60);
  assert.deepEqual(rule.group, [61]);
  assert.deepEqual(rule.candidates, [61]);
  assert.deepEqual(rule.blocked, []);
  assert.deepEqual(original.step.conclusions, [{ cell: 53, val: 0 }]);
  const badges = badgesFromHtml(original.html, ORIGINAL_INPUT.N);
  assert.equal(badges.get(53), 'A', '原盘目标格 53 必须是 A');
  assert.equal(badges.get(61), 'B', '原盘搭档格 61 必须是 B');
  assert.equal(badges.get(60), 'C', '原盘已知旗 60 必须是 C');
  const originalText = plainText(original.text);
  assert(originalText.includes('B是C唯一还能当搭档的未定格'), '原盘正文应把 B 写成 C 的唯一搭档格');
  assert(originalText.includes('所以B必为雷，并与C配成一对'), '原盘正文应直接写出 B 与 C 配对');
  assert(originalText.includes('所以绿框A必为空'), '原盘正文应直接推出 A 为空');

  const promoted = defaultProof(PROMOTED_INPUT, '3x3 两候选推广');
  const pRule = promoted.step.rule;
  assert.equal(pRule.target, 0);
  assert.equal(pRule.mine, 4);
  assert.deepEqual(pRule.group, [1, 3], '推广盘必须由生产入口自行找到两候选组 {1,3}');
  assert.deepEqual(pRule.candidates, [1, 3]);
  assert.deepEqual(pRule.blocked, []);
  assert.deepEqual(promoted.step.conclusions, [{ cell: 0, val: 0 }]);
  const facts = Array.from(Core.parseRows(PROMOTED_INPUT.N, PROMOTED_INPUT.rows));
  assert.equal(facts[4], 1, '推广盘 M=4 是已知旗');
  assert.equal(facts[1], -1);
  assert.equal(facts[3], -1);
  assert.deepEqual(blueCellsFromHtml(promoted.html, PROMOTED_INPUT.N), [1, 3],
    '推广盘两候选 1、3 必须共同落在蓝区');
  const promotedBadges = badgesFromHtml(promoted.html, PROMOTED_INPUT.N);
  assert.equal(promotedBadges.get(0), 'A', '推广盘目标格 0 必须是 A');
  assert.equal(promotedBadges.get(4), 'B', '推广盘已知旗 4 标为 B');
  assert.equal(promotedBadges.size, 2, '推广盘蓝区两候选不单独占字母');
  const promotedText = plainText(promoted.text);
  assert(promotedText.includes('蓝区中的每一格都挨着绿框A'));
  assert(promotedText.includes('它的搭档雷必在蓝区中'));
  assert(promotedText.includes('所以绿框A不能再是雷，必为空'));

  // 关键前提移除：去掉推广盘的旗 4，原反向共享搭档步骤必须被公共校验拒绝。
  const ctx = {
    N: PROMOTED_INPUT.N,
    n: PROMOTED_INPUT.N * PROMOTED_INPUT.N,
    rows: PROMOTED_INPUT.rows.slice(),
    clues: [],
    conn: false,
    adj: Core.buildAdj(PROMOTED_INPUT.N),
    domino: true,
    target: { ...PROMOTED_INPUT.target },
  };
  const withoutFlag = Array.from(Core.parseRows(PROMOTED_INPUT.N, ['..?', '...', '???']));
  assert(Rules.verifyDerive(ctx, promoted.step, withoutFlag, new Map()) !== null,
    '去掉旗 4 后反向共享搭档步骤必须被拒绝');

  assert.equal(goal.cell, 53);
  assert.equal(goal.value, 0);
  return structuredClone(original.proof.root);
}

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: 'D1 原盘 target 53 空（仅 [D]）与 3×3 两候选推广 target 0 空；默认 proveHint 自行出证并公共重放',
  },
  board: BOARD,
  find,
  uses: ['domino-reverse-shared-partner-safe'],
  maxSteps: 1,
  reject: {
    op: 'domino-reverse-shared-partner-safe',
    change: b => { b.rows[7] = '..1?....'; },
  },
};
