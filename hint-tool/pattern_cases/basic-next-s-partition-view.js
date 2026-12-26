'use strict';

// One representative [S] partition input: the default production finder must
// generate the 8-step certificate by itself; the public writer composes the
// block bounds and the saturated partition into two readable cards.
const assert = require('node:assert/strict');
const P = require('../prover.js');
const Core = require('../proof_core.js');
const Certificate = require('../proof_certificate.js');
const Algebra = require('../proof_algebra_view.js');

const Input = {
  N: 6,
  rows: ['.FF.??', 'F..F4.', 'F??F?.', 'F22FFF', '1??23?', '??00?0'],
  target: { cell: 11, value: 1 },
  evidence: [{ kind: 'snake' }, { kind: 'total', value: 14 }],
  snake: true,
  total: 14,
};
const strip = text => String(text).replace(/<[^>]*>/g, '');

function states(html, N) {
  const result = Array(N * N).fill(undefined);
  for (const match of html.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const cell = (Number(match[2]) - 1) * N + Number(match[3]) - 1;
    const classes = match[1].split(/\s+/);
    const value = classes.some(name => ['mine', 'flag'].includes(name)) ? 1
      : classes.some(name => ['known', 'q', 'safe', 'hl'].includes(name)) ? 0
        : classes.includes('blank') ? -1 : undefined;
    assert.notEqual(value, undefined, '未知的公共棋盘样式：' + match[1]);
    assert.equal(result[cell], undefined, '同卡不能重复画同一格');
    result[cell] = value;
  }
  assert(result.every(value => value !== undefined), '公共 HTML 必须画全盘');
  return result;
}

function checkHtml(html, cards, trace, N) {
  const parts = html.split(/(?=<div data-proof-scope=)/)
    .filter(part => /^<div data-proof-scope=/.test(part));
  assert.equal(parts.length, cards.length, '公开 HTML 实际卡数必须一致');
  parts.forEach((part, index) => assert.deepEqual(states(part, N),
    trace.steps[cards[index].recordIndices.at(-1)].after,
    '每卡整盘必须对应最后覆盖原子步骤的 after'));
}

function main() {
  const supplied = structuredClone(Input);
  const result = P.proveHint(supplied);
  assert(result.ok, result.error);
  assert.deepEqual(supplied, Input, '默认生产入口不得改写原盘或最小 evidence');
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.snake, true);
  assert.equal(proof.total, 14);
  assert.deepEqual(proof.clues, [], '不得加入任何数字线索');
  assert.deepEqual(proof.target, { cell: 11, value: 1 });
  for (const name of ['conn', 'multi', 'liar', 'wall', 'cancellation', 'cross',
    'p', 'e', 'balance', 'domino', 'outside', 'quad', 'triple'])
    assert(!proof[name], '不得扩大规则证据：' + name);
  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, checked.errors.join('；'));
  const trace = checked.trace;
  assert.equal(trace.status, 'proved');
  assert.equal(trace.steps.length, 8);
  assert.equal(trace.assumptions.length, 0);
  assert(trace.steps.every(entry => !entry.children.length));
  assert.deepEqual(Certificate.directGoalSteps(trace, proof.target).map(entry => entry.index),
    [0, 1, 2, 3, 4, 5, 6, 7], '全部 8 步都应在目标依赖链上');
  assert.deepEqual(trace.steps.map(entry => entry.step.op || entry.step.rule?.type),
    ['count.snake-block-max3', 'count.snake-block-max3', 'source', 'reduce-known',
      'reduce-known', 'source', 'partition-tight', 'count-fill']);

  const unified = Algebra.unifiedProofCards(proof, structuredClone(Input));
  assert.equal(unified.cards.length, 2, 'S 分区证法应输出两张卡');
  assert.deepEqual(unified.cards.map(card => card.recordIndices),
    [[0, 1, 3, 4], [2, 5, 6, 7]], '两张卡必须按逻辑顺序覆盖全部实际 trace 步骤');
  const [first, second] = unified.cards;
  assert.equal(strip(first.title), '蓝区、紫区各至少有一格空');
  assert.equal(strip(second.title), '橙区全是雷');
  assert.deepEqual([...first.opts.letters], []);
  assert.deepEqual([...second.opts.letters], [[11, 'A']]);
  assert.equal(first.opts.letters.size + second.opts.letters.size, 1,
    '整篇只给目标标字母 A');
  assert.deepEqual(first.opts.quadTops, [0, 2], '两个 2×2 方块都要画出外框');
  for (const cell of [0, 7]) {
    assert.equal(first.opts.regionColors.get(cell), 'blue');
    assert.equal(second.opts.regionColors.get(cell), 'blue');
  }
  for (const cell of [3, 8]) {
    assert.equal(first.opts.regionColors.get(cell), 'violet');
    assert.equal(second.opts.regionColors.get(cell), 'violet');
  }
  for (const cell of [11, 17]) assert.equal(second.opts.regionColors.get(cell), 'orange');

  const initial = Array.from(Core.parseRows(Input.N, Input.rows));
  const final = initial.slice();
  final[11] = 1;
  final[17] = 1;
  assert.deepEqual(Array.from(first.after), initial, '第一卡不得提前填雷');
  assert.deepEqual(Array.from(second.after), final, '第二卡只填橙区两格');
  const plainFirst = strip(first.title) + '\n' + strip(first.text);
  const plainSecond = strip(second.title) + '\n' + strip(second.text);
  const plainBoth = plainFirst + '\n' + plainSecond;
  assert(!/名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|雷位|占去|上界|undefined|NaN|[=＋−≤≥+]/.test(plainBoth),
    '卡面不使用名额味术语、算式或后台结论');
  assert(!/若四格全是雷|端点|分叉/.test(plainFirst),
    '第一卡不复制端点/分叉长论证，也不写“若四格全是雷”假设');
  assert(first.text.includes('proof-wiki.html#s-block-three') &&
    first.text.includes('任意 2×2 至多三颗雷'), '第一卡必须链接 2×2 性质 Wiki 条目');
  assert(plainFirst.includes('不能闭圈') && plainFirst.includes('四条边围成一圈') &&
    plainFirst.includes('四格中至少有一格空'), '第一卡用一句话说明 2×2 至少留一空');
  assert(plainFirst.includes('两面旗') && plainFirst.includes('旗不是空'));
  assert(plainFirst.includes('蓝区、紫区各至少有一格空'));
  assert(strip(first.text).length <= 220 && strip(second.text).length <= 200,
    '两卡正文长度分别不超过约 220 / 200 字符');
  assert(plainSecond.includes('六个未知格') && plainSecond.includes('四颗雷') &&
    plainSecond.includes('两格空'), '第二卡用未知格、剩余雷数与允许空格说明');
  assert(plainSecond.includes('蓝区、紫区各至少留一格空'));
  assert(plainSecond.includes('橙区全是雷') && plainSecond.includes('绿框 A是雷'));
  assert(!plainSecond.includes('即使全是雷') && !plainSecond.includes('至多 2 颗雷'),
    '第二卡不重复容量全放雷/两组总数加法');

  const text = P.renderProofText(structuredClone(proof));
  const html = P.renderProofHtml(structuredClone(proof));
  assert.equal(text, P.renderProofText(structuredClone(proof), structuredClone(Input)));
  assert.equal(html, P.renderProofHtml(structuredClone(proof), structuredClone(Input)));
  const textLines = text.split('\n');
  assert.equal(textLines.length, 4);
  assert(textLines[1].startsWith('第 1 步：蓝区、紫区各至少有一格空。'));
  assert(textLines[2].startsWith('第 2 步：橙区全是雷。'));
  assert(!text.includes('尚未支持') && !text.includes('2 − 1'));
  assert.equal((html.match(/data-proof-number=/g) || []).length, 2);
  assert.equal((html.match(/class="pquadbox"/g) || []).length, 2);
  assert.equal((html.match(/<span class="pbadge">A<\/span>/g) || []).length, 1);
  assert(html.includes('href="proof-wiki.html#s-block-three"'));
  assert(!html.includes('wr-details'));
  checkHtml(html, unified.cards, trace, Input.N);
  return { proof, checked, unified, text, html };
}

module.exports = {
  main,
  board: {
    rows: Input.rows, snake: true, total: 14, clues: [],
    evidence: Input.evidence, target: Input.target,
  },
  uses: ['count.snake-block-max3', 'source', 'reduce-known', 'partition-tight', 'count-fill'],
  find: () => main().proof.root,
};

if (require.main === module) {
  const result = main();
  console.log('PASS S partition view · 8 primitive steps -> 2 public Writer cards · ' +
    JSON.stringify(result.unified.cards.map(card => card.recordIndices)) +
    ' · 公共 verifyProof/renderProofText/renderProofHtml');
}
