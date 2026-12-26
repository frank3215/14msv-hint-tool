'use strict';
// Targeted acceptance for the current readable [B] and [L] source-chain
// cards. Every case uses the unmodified default Prover.proveHint(input)
// entry, the public certificate verifier and the public Text/Html renderers.
const assert = require('node:assert/strict');
const P = require('./prover.js');
const Certificate = require('./proof_certificate.js');
const BalanceView = require('./proof_balance_source_chain_view.js');
const LiarView = require('./proof_liar_source_chain_view.js');
const liarFixtures = require('./pattern_cases/l5-direct-readable-cases.js');

const strip = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ').trim();
const norm = value => strip(value).replace(/\s+/g, '');
const rawOp = step => step.kind === 'operator' ? step.op : step.rule?.type;
const BANNED = /名额|容量|枚举|联立|反证|分类|假设|undefined|NaN|绿框\s+[A-Z]/;
const ARITHMETIC = /\d\s*[+\-−=≤≥]\s*\d/;

const B_ORIGINAL = {
  N: 5,
  rows: ['??F3F', 'F3F??', '2?4FF', '?F4F3', 'F...?'],
  target: { cell: 21, value: 1 },
  evidence: [{ kind: 'balance' }],
  balance: true,
};

// Existing changed-condition promotion: both compared lines contain unknown
// cells and the shared unknown cell cancels before the target is left alone.
const B_PROMOTED = {
  N: 5,
  rows: ['?F??F', '?..F?', '.?.??', '?.??F', 'F??.?'],
  target: { cell: 12, value: 1 },
  evidence: [{ kind: 'balance' }],
  balance: true,
};

const L_ORIGINAL = {
  N: 3,
  rows: ['FFF', 'F9.', 'FFF'],
  target: { cell: 5, value: 1 },
  evidence: [{ kind: 'clue', cell: 4, value: 9 }],
  liar: true,
};

function proveDefault(input, label) {
  const before = JSON.stringify(input);
  const found = P.proveHint(structuredClone(input));
  assert.equal(found.ok, true, label + ': 默认生产入口未找到证明：' + found.error);
  assert.equal(JSON.stringify(input), before, label + ': 默认入口改动了输入或证据');
  const proof = found.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert.deepEqual(proof.root.imports, []);
  assert.deepEqual(proof.root.assumptions, []);
  assert.equal(proof.root.finish.type, 'goal');
  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, label + ': ' + (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert.deepEqual(trace.assumptions, []);
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(Certificate.directGoalSteps(trace, proof.target).map(e => e.index),
    trace.steps.map((_, index) => index), label + ': 全部步骤必须进入目标证明');
  for (const entry of trace.steps) {
    assert(!entry.premises.some(premise => premise.ref.kind === 'total'),
      label + ': 不得引用总雷数');
    for (const premise of entry.premises.filter(p => p.ref.kind === 'clue')) {
      assert(input.evidence.some(item => item.kind === 'clue' &&
        item.cell === premise.ref.cell &&
        (premise.ref.value === undefined || item.value === premise.ref.value)),
      label + ': 引用了最小 evidence 之外的线索');
    }
  }
  return { proof, trace };
}

function checkPublicRender(proof, input, view, label, theorem) {
  const proofBefore = JSON.stringify(proof);
  const text = P.renderProofText(structuredClone(proof), structuredClone(input));
  const html = P.renderProofHtml(structuredClone(proof), structuredClone(input));
  assert.equal(JSON.stringify(proof), proofBefore, label + ': 公共渲染改动了证明');
  const expectedText = `定理：${theorem}\n${view.text}\n综上，${theorem}`;
  assert.equal(norm(text), norm(expectedText), label + ': 公共 Text 必须与图卡文本一致');
  assert.equal(strip(text).includes('undefined'), false);
  assert.equal(strip(html).includes('undefined'), false);
  assert.equal((html.match(/data-proof-number="/g) || []).length, view.cards.length,
    label + ': 公共 Html 卡数必须与图卡一致');
  const plainHtml = norm(html);
  assert(plainHtml.includes(norm(`定理：${theorem}`)), label + ': 公共 Html 缺少定理');
  assert(plainHtml.includes(norm(`综上，${theorem}`)), label + ': 公共 Html 缺少总结');
  for (const card of view.cards) {
    assert(plainHtml.includes(norm(card.title)), label + ': 公共 Html 缺少卡标题');
    assert(plainHtml.includes(norm(card.text)), label + ': 公共 Html 缺少卡正文');
  }
  assert(!BANNED.test(strip(text + html)), label + ': 含禁用措辞');
  assert(!ARITHMETIC.test(strip(text + html)), label + ': 不应要求读者做算式');
  return { text, html };
}

function checkBOriginal() {
  const input = structuredClone(B_ORIGINAL);
  const { proof, trace } = proveDefault(input, 'B原例');
  assert.equal(proof.balance, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, []);
  assert.deepEqual(proof.target, input.target);
  const ops = trace.steps.map(entry => rawOp(entry.step));
  assert.deepEqual(ops, ['b.line-difference', 'n.difference-lower-bound', 'count-fill']);
  assert(trace.steps.every(entry => !entry.premises.some(p => p.ref.kind === 'clue')),
    'B原例没有授权数字线索，不得引用任何线索');
  const view = BalanceView.render(proof, trace);
  assert(view && view.cards.length === 1);
  assert.equal(view.analysis.pattern, 'line-lower-fill');
  assert.deepEqual(view.cards[0].recordIndices, [0, 1, 2]);
  assert.equal(strip(view.cards[0].title), 'A是雷');
  assert.deepEqual([...view.cards[0].opts.letters.entries()], [[21, 'A']]);
  assert.equal(view.cards[0].opts.boardLines.length, 2);
  const plain = strip(view.text);
  for (const snippet of [
    '[B]要求每行、每列都有同样多的雷',
    '两线的共同格同时算在两边，先一起撇开',
    '去掉共同格后，绿线已有 1 面旗，紫线已有 2 面旗',
    '紫线已经没有未定格，绿线只剩A未定',
    '两线雷数相同，所以A是雷',
  ]) assert(plain.includes(snippet), 'B原例缺少：' + snippet);
  for (const snippet of ['这多出的', '至少有 1 颗雷', '比另一组多几颗雷'])
    assert(!plain.includes(snippet), 'B原例不应重复下界句：' + snippet);
  assert(!/因此|前面的比较已经确定/.test(plain));
  const rendered = checkPublicRender(proof, input, view, 'B原例', '目标必为雷。');
  assert(rendered.text.includes('所以A是雷'));
  return { proof, trace, view, rendered };
}

function checkBPromoted() {
  const input = structuredClone(B_PROMOTED);
  const { proof, trace } = proveDefault(input, 'B推广');
  assert.equal(proof.balance, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, []);
  assert.deepEqual(proof.target, input.target);
  const ops = trace.steps.map(entry => rawOp(entry.step));
  assert.deepEqual(ops, ['b.line-difference', 'group-parity.combine',
    'group-parity.tight', 'count.fill']);
  assert(trace.steps.every(entry => !entry.premises.some(p => p.ref.kind === 'clue')),
    'B推广没有授权数字线索，不得引用任何线索');
  const view = BalanceView.render(proof, trace);
  assert(view && view.cards.length === 1);
  assert.equal(view.analysis.pattern, 'line-parity-fill');
  assert.deepEqual(view.cards[0].recordIndices, [0, 1, 2, 3]);
  assert.equal(strip(view.cards[0].title), 'A是雷');
  assert.deepEqual([...view.cards[0].opts.letters.entries()], [[12, 'A'], [10, 'B']]);
  const plain = strip(view.text);
  for (const snippet of [
    '两线共同的未知格B同时算在两边，先一起抵消',
    '去掉共同格后，绿线没有旗，紫线已有 1 面旗',
    '紫线已经没有未定格，绿线只剩A未定',
    '两线雷数相同，所以A是雷',
  ]) assert(plain.includes(snippet), 'B推广缺少：' + snippet);
  assert(!plain.includes('这多出的'));
  const rendered = checkPublicRender(proof, input, view, 'B推广', '目标必为雷。');
  assert(rendered.text.includes('所以A是雷'));
  return { proof, trace, view, rendered };
}

function checkLOriginal() {
  const input = structuredClone(L_ORIGINAL);
  const { proof, trace } = proveDefault(input, 'L原例');
  assert.equal(proof.liar, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, [{ cell: 4, value: 9 }]);
  assert.deepEqual(proof.target, input.target);
  const ops = trace.steps.map(entry => rawOp(entry.step));
  assert.deepEqual(ops, ['l.count-source', 'count-fill']);
  assert.deepEqual(trace.steps[0].step.args.clue, { cell: 4, value: 9 });
  assert(trace.steps.every(entry => entry.premises.every(p => p.ref.kind !== 'total')));
  const view = LiarView.render(proof, trace);
  assert(view && view.cards.length === 1);
  assert.deepEqual(view.cards[0].recordIndices, [0, 1]);
  assert.equal(strip(view.cards[0].title), 'A是雷');
  assert.deepEqual([...view.cards[0].opts.letters.entries()], [[5, 'A']]);
  const plain = strip(view.text);
  for (const snippet of [
    '按 [L]，线索 ①显示 9，实际相邻雷数与读数相差一。',
    '线索周围共有 8 格：7 面旗、1 个未知格。',
    '周围最多能放 8 颗雷，实际雷数不超过 8 颗，又与读数 9 相差一，所以周围实际有 8 颗雷。',
    '其中 7 面旗已经是雷，扣除这 7 颗雷后，剩下的 1 颗雷只能放在唯一的未知格里，也就是A是雷。',
  ]) assert(plain.includes(snippet), 'L原例缺少：' + snippet);
  for (const snippet of ['其余 0 格', '剩下 1 颗雷都在 1 个未知格里'])
    assert(!plain.includes(snippet), 'L原例不应出现别扭措辞：' + snippet);
  const rendered = checkPublicRender(proof, input, view, 'L原例', '目标必为雷。');
  assert(rendered.text.includes('所以A是雷') || rendered.text.includes('也就是A是雷'));
  return { proof, trace, view, rendered };
}

function checkLMinMaxDirections() {
  assert(Array.isArray(liarFixtures) && liarFixtures.length >= 1);
  let minSeen = false, maxSeen = false;
  for (const fixture of liarFixtures) {
    const input = structuredClone(fixture.input);
    const { proof, trace } = proveDefault(input, fixture.id);
    assert.equal(proof.liar, true);
    assert.equal(proof.total, null);
    assert.deepEqual(proof.target, input.target);
    assert.equal(proof.target.value, fixture.expect.targetValue);
    assert.deepEqual(trace.steps.map(entry => rawOp(entry.step)), fixture.expect.chain);
    assert.deepEqual(proof.clues, input.evidence.filter(e => e.kind === 'clue')
      .map(({ cell, value }) => ({ cell, value })));
    const view = LiarView.render(proof, trace);
    assert(view && view.cards.length === fixture.expect.cards);
    const plain = strip(view.text);
    if (fixture.promotion === null) {
      assert(plain.includes('周围雷数不能为负，又与读数 0 相差一，所以周围实际有 1 颗雷。'),
        'L代表方向 min 必须由非负下界直接推出实际雷数');
      assert(plain.includes('周围没有旗，4 个未知格里恰有 1 颗雷'),
        'L代表方向 min 必须写清剩余未知格');
      assert(plain.includes('周围最多能放 4 颗雷，实际雷数不超过 4 颗，又与读数 4 相差一，所以周围实际有 3 颗雷。'),
        'L代表方向 max 必须由上界直接推出实际雷数');
      assert(plain.includes('周围没有旗，4 个未知格里恰有 3 颗雷'),
        'L代表方向 max 必须写清剩余未知格');
      minSeen = true;
      maxSeen = true;
    }
    checkPublicRender(proof, input, view, fixture.id, '目标必为空。');
  }
  assert(minSeen && maxSeen, '缺少 L min/max 代表方向断言');
}

function main() {
  const results = [
    ['B original', checkBOriginal()],
    ['B promoted', checkBPromoted()],
    ['L original 3x3', checkLOriginal()],
  ];
  checkLMinMaxDirections();
  for (const [label, result] of results)
    console.log(`PASS ${label}: ops=${result.trace.steps.map(e => rawOp(e.step)).join(' → ')}` +
      ` · cards=${result.view.cards.length} · pattern=${result.view.analysis.pattern || '-'}`);
  console.log(`PASS L min/max directions: ${liarFixtures.length} fixtures`);
}

module.exports = { main, checkBOriginal, checkBPromoted, checkLOriginal, checkLMinMaxDirections };
if (require.main === module) main();
