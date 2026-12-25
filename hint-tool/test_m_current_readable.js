'use strict';

// One-command narrow check: guard regression + readable M family for the two
// current frozen representatives and the portable derived-count+flag promotion.
require('./test_m_weighted_group_bounds_view_rawguard.js');

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Prover = require('./prover.js');
const Certificate = require('./proof_certificate.js');
const View = require('./proof_weighted_group_bounds_view.js');
const UniqueView = require('./proof_unique_intersection_chain_view.js');
const Audit = require('./scan_proof_audit.js');
const Support = require('./pattern_cases/m-weighted-group-bounds-support.js');
const Reps = require('./pattern_cases/m-current-reps.js');
const Promotion = require('./pattern_cases/m-current-readable-promotion.js');

const clone = value => structuredClone(value);

function cellHtml(html, N, cell) {
  const row = Math.floor(cell / N) + 1, col = cell % N + 1;
  const pattern = new RegExp(
    `<div class="([^"]*)" style="grid-row:${row};grid-column:${col}(?:;[^"]*)?"[^>]*>([\\s\\S]*?)<\\/div>`);
  const match = pattern.exec(html);
  assert(match, `格 ${cell} 未出现在图中`);
  return { classes: match[1], inner: match[2] };
}

function expectViewRejects(proof, trace, input, label) {
  assert.throws(
    () => View.render(clone(proof), clone(trace), { input: clone(input) }),
    label + ' 应被 View 拒绝',
  );
}

function checkProductionCase(name, fixture, expected) {
  const input = clone(fixture.proverInput);
  const result = Prover.proveHint(clone(input));
  assert.equal(result.ok, true, name + ' 生产入口应成功：' + result.error);
  assert.equal(result.proof.mode, 'direct', name + ' 应直接证明');
  const checked = Prover.verifyProof(clone(result.proof));
  assert.equal(checked.ok, true, name + ' 公共 Certificate 重放');
  const trace = Certificate.verifyProof(clone(result.proof)).trace;
  assert.doesNotThrow(() => UniqueView.validateClaimsContainers(
    result.proof, { directChain: true }),
  name + ' 共享 claims guard');
  const steps = result.proof.root.steps.map(step =>
    step.op || step.rule?.type);
  assert.deepEqual(steps, expected.steps, name + ' 步骤链');
  if (steps.includes('bool.unique-intersection')) {
    assert.doesNotThrow(() => UniqueView.validateChain(
      clone(result.proof), clone(trace), { input: clone(input) }),
    name + ' Unique 共享链 guard');
  }
  const inspected = View.inspect(clone(result.proof), clone(trace), {
    input: clone(input),
  });
  assert(Array.isArray(inspected.records) && inspected.records.length,
    name + ' inspect records');
  const rendered = View.render(clone(result.proof), clone(trace), {
    input: clone(input),
  });
  assert.equal(rendered.cards.length, expected.cards, name + ' 卡数');
  assert.deepEqual(rendered.chain, expected.chain, name + ' 记录链');
  const N = input.N;
  let heavyCells = 0;
  for (let row = 0; row < N; row++)
    for (let col = 0; col < N; col++)
      if ((row + col) % 2 === 1) heavyCells++;
  const cardHtmls = rendered.cards.map(card =>
    rendered.writer.html(clone(result.proof), [card]));
  const cardHtmlJoined = cardHtmls.join('');
  assert.equal((cardHtmlJoined.match(/data-weight-badge="2"/g) || []).length,
    expected.cards * heavyCells, name + ' 每卡只标重格');
  assert.equal((cardHtmlJoined.match(/data-weight-legend="1"/g) || []).length,
    1, name + ' 重格图例只在首卡');
  for (const [index, cardHtml] of cardHtmls.entries()) {
    assert.equal((cardHtml.match(/data-weight-legend="1"/g) || []).length,
      index === 0 ? 1 : 0, `${name} 第 ${index + 1} 卡图例位置`);
    for (let cell = 0; cell < N * N; cell++) {
      const row = Math.floor(cell / N), col = cell % N;
      const heavy = (row + col) % 2 === 1;
      const markup = cellHtml(cardHtml, N, cell);
      assert.equal(/\bweight-two\b/.test(markup.classes), heavy,
        `${name} 第 ${index + 1} 卡格 ${cell} 重格底纹`);
      assert.equal(markup.inner.includes('pweight-badge'), heavy,
        `${name} 第 ${index + 1} 卡格 ${cell} ×2 角标`);
    }
  }
  const text = Prover.renderProofText(clone(result.proof), clone(input));
  const html = Prover.renderProofHtml(clone(result.proof), clone(input));
  assert(text.length > 0 && html.length > 0, name + ' 公共 Text/HTML');
  assert.equal((html.match(/data-weight-badge="2"/g) || []).length,
    expected.cards * heavyCells, name + ' 公共 HTML 重格角标');
  assert.equal((html.match(/data-weight-legend="1"/g) || []).length,
    1, name + ' 公共 HTML 重格图例');
  for (const pattern of expected.textPatterns || [])
    assert.match(text, pattern, name + ' 公共 Text');
  const firstText = rendered.cards[0].text.replace(/<[^>]*>/g, '');
  for (const pattern of [
    /\[M\]/u, /普通格的一颗雷计一次/u, /重格的一颗雷计两次/u,
    /像棋盘格一样交替分布/u, /“×2”的角标/u,
  ]) assert.match(firstText, pattern, name + ' 首卡 M 读法/重格分布/×2 图例');
  assert.doesNotMatch(firstText, /角标也保留/u,
    name + ' 首卡不再保留实现说明句');
  assert.doesNotMatch(text, /已证事实和未覆盖格|占去/u,
    name + ' 不得用抽象占去说法');
  assert.doesNotMatch(text, /绿框/u, name + ' 不得出现绿框称呼');
  for (const [index, card] of rendered.cards.entries()) {
    const caption = String(card.figureCaption || '').replace(/<[^>]*>/g, '');
    assert(!/绿框/u.test(card.title + card.text + caption),
      `${name} 第 ${index + 1} 卡不得出现绿框称呼`);
    assert(caption.includes('×2') && caption.length <= 40 &&
      !/线索|读数|所以|扣去|已证|整组/u.test(caption),
    `${name} 第 ${index + 1} 卡图注只保留必要 ×2 说明：${caption}`);
  }
  const audit = Audit.auditProof(clone(input), {
    ok: true, proof: clone(result.proof),
  });
  assert.equal(audit.classification, 'verified-simple-candidate',
    name + ' Audit 分类');
  // Input binding mismatch checks (source/shape mismatch only).
  const wrongTarget = clone(input);
  wrongTarget.target.value = 1 - input.target.value;
  expectViewRejects(result.proof, trace, wrongTarget, name + ' 错误 target');
  const extraClue = clone(input);
  extraClue.evidence.push({ kind: 'clue', cell: 24, value: 0 });
  expectViewRejects(result.proof, trace, extraClue, name + ' 额外线索');
  const extraTotal = clone(input);
  extraTotal.total = 0;
  expectViewRejects(result.proof, trace, extraTotal, name + ' 未使用 total');
  const changedRows = clone(input);
  changedRows.rows[0] = changedRows.rows[0].replace('.', '?');
  expectViewRejects(result.proof, trace, changedRows, name + ' 盘面不一致');
  console.log(
    `PASS readable ${name} · ${steps.join(' → ')} · ` +
    `cards ${rendered.cards.length} · Text ${text.length} · HTML ${html.length} · ` +
    `Audit ${audit.classification}`,
  );
  return { input, result, trace, rendered, text, html, cardHtmls };
}

function checkOldLegalAndBoundaries() {
  const saved = JSON.parse(fs.readFileSync(path.join(
    __dirname, 'pattern_cases', 'm-uniform-group-saved.json',
  ), 'utf8'));
  const crypto = require('node:crypto');
  const sha = value => crypto.createHash('sha256').update(value).digest('hex');
  const expected = {
    original: { cards: 2, htmlLen: 5603, textLen: 385,
      htmlSha: 'a30db983d3f4a1045ea69c3be249473ad3c3066e44277f3a305857900a2e2d17',
      textSha: 'ad9fff46a89ef4572e057316698fe91781081b3ca0e7ccc7418fa63fa262f295' },
    k2: { cards: 3, htmlLen: 12835, textLen: 601,
      htmlSha: '5153c1afdb6ec69d7c8f726ec8df9d4a562862c90fd693b27d43dc58520ab13f',
      textSha: '64ebb379823a18348e51f5f88f5d59d50ff78a3a7709c8cef42893d17a51e45d' },
    'strong-k2': { cards: 4, htmlLen: 17226, textLen: 744,
      htmlSha: '2b1570f7d5d31d3095fc74a6427c335c6c388c508b71129eb2d0e2e3f0d9e870',
      textSha: '4448cb24e44fd476c9d2e7d70a9f53846e46f30dea4028f5d7d51a155e850659' },
  };
  for (const entry of saved.entries) {
    const trace = Certificate.verifyProof(clone(entry.proof)).trace;
    const rendered = View.render(clone(entry.proof), clone(trace));
    const want = expected[entry.name];
    assert.equal(rendered.cards.length, want.cards,
      entry.name + ' 旧卡数');
    const publicHtml = Prover.renderProofHtml(
      clone(entry.proof), clone(entry.input));
    const publicText = Prover.renderProofText(
      clone(entry.proof), clone(entry.input));
    assert.equal(publicHtml.length, want.htmlLen, entry.name + ' 旧 HTML 长度');
    assert.equal(sha(publicHtml), want.htmlSha, entry.name + ' 旧 HTML 不变');
    assert.equal(publicText.length, want.textLen, entry.name + ' 旧 Text 长度');
    assert.equal(sha(publicText), want.textSha, entry.name + ' 旧 Text 不变');
    assert(!publicHtml.includes('data-weight-badge') &&
      !publicHtml.includes('data-weight-legend'),
    entry.name + ' 旧合法例不得启用 ×2 角标');
  }
  const unsupported = Support.buildUnsupportedGroupProof();
  const unsupportedTrace = Certificate.verifyProof(clone(unsupported)).trace;
  assert.throws(() => View.render(clone(unsupported), clone(unsupportedTrace)),
    /收束步骤只接受/);
  const extraSource = Support.buildExtraSourceProof();
  const extraTrace = Certificate.verifyProof(clone(extraSource)).trace;
  assert.throws(() => View.render(clone(extraSource), clone(extraTrace)),
    /完整链含有未进入目标证明的步骤/);
  const defaultOriginal = Support.defaultProof(Support.ORIGINAL_BOARD);
  const originalTrace = Certificate.verifyProof(
    clone(defaultOriginal.proof)).trace;
  assert.equal(View.render(clone(defaultOriginal.proof), clone(originalTrace))
    .cards.length, 2);
  console.log('PASS old-boundaries · saved legal3 exact HTML/Text unchanged; ' +
    'unsupported/extra-source still rejected');
}

const r0 = checkProductionCase('r0', Reps[0], {
  steps: ['weighted.group-bounds', 'count-fill'],
  cards: 1,
  chain: ['empty-heavy+fill'],
  textPatterns: [/读数只剩 1/u, /每颗雷计两次的格子/u, /A 为空/u],
});
{
  const a = cellHtml(r0.cardHtmls[0], 5, 1);
  assert.match(a.classes, /\bsafe\b/);
  assert.match(a.classes, /\bweight-two\b/);
  assert(a.inner.includes('空') && a.inner.includes('pbadge') &&
    a.inner.includes('pweight-badge') && a.inner.includes('×2'),
  'r0 目标 A 推出为空后仍保留字母、空和重格 ×2');
  assert.match(r0.text, /A 是重格，也就是每颗雷计两次的格子/u);
  assert.match(r0.text, /读数只剩 1/u);
  assert.match(r0.text, /所以 A 为空/u);
  assert.match(r0.text, /A为空/u);
  assert.doesNotMatch(r0.text, /不足 2|不是 2|绿框/u);
}
const r5 = checkProductionCase('r5', Reps[1], {
  steps: ['weighted.group-bounds', 'weighted.group-bounds', 'bool.unique-intersection'],
  cards: 3,
  chain: ['light-source', 'light-upper', 'unique-intersection'],
  textPatterns: [/旗 B 是重格/u, /计两次/u, /余下读数是 2/u, /至多有一颗雷/u, /A是雷/u],
});
{
  const b = cellHtml(r5.cardHtmls[0], 5, 7);
  assert.match(b.classes, /\bflag\b/);
  assert.match(b.classes, /\bweight-two\b/);
  assert(b.inner.includes('⚑') && b.inner.includes('B') &&
    b.inner.includes('pweight-badge'), 'r5 旗 B 仍可见并标出重格 ×2');
  for (const cell of [0, 2, 6]) {
    const ordinary = cellHtml(r5.cardHtmls[0], 5, cell);
    assert.doesNotMatch(ordinary.classes, /\bweight-two\b/);
    assert(!ordinary.inner.includes('pweight-badge'), `r5 普通格 ${cell} 不标 ×2`);
  }
  assert(cellHtml(r5.cardHtmls[1], 5, 7).inner.includes('pweight-badge'),
    'r5 第二卡仍保留 B 的 ×2 角标');
  assert(!cellHtml(r5.cardHtmls[1], 5, 0).inner.includes('pweight-badge'),
    'r5 第二卡蓝区仍是普通格');
  assert(cellHtml(r5.cardHtmls[2], 5, 7).inner.includes('pweight-badge') &&
    !cellHtml(r5.cardHtmls[2], 5, 2).inner.includes('pweight-badge'),
  'r5 第三卡重格/普通格角标保持');
  assert(cellHtml(r5.cardHtmls[0], 5, 2).inner.includes('!'),
    'r5 首卡目标 A 仍保持未定 !');
  assert.match(r5.text, /旗 B 是重格/u);
  assert.match(r5.text, /蓝区、A是普通格/u);
  assert.match(r5.text, /扣去旗 B 后/u);
  assert.match(r5.text, /蓝区是普通格/u);
  assert.match(r5.text, /第 1 张图卡已推出整组蓝区、A共 3 格恰有两颗雷/u);
  assert.match(r5.text, /第 2 张图卡已推出其中蓝区共 2 格至多有一颗雷/u);
  assert.match(r5.text, /整组唯一的空格在公共格蓝区里/u);
  assert.match(r5.text, /A 不能为空/u);
  assert.match(r5.text, /因此 A 是雷/u);
  assert.doesNotMatch(r5.text, /绿框|即使还有别的雷|读数就会超过/u);
}
const promotion = checkProductionCase('promotion', Promotion, {
  steps: ['weighted.group-bounds', 'weighted.group-bounds', 'count-fill'],
  cards: 2,
  chain: ['light-source', 'light-source+fill'],
  textPatterns: [/旗 B 是重格/u, /计两次/u, /第 1 张图卡已推出/u, /A为空/u, /A 没有雷/u],
});
{
  const b = cellHtml(promotion.cardHtmls[0], 5, 5);
  assert.match(b.classes, /\bflag\b/);
  assert.match(b.classes, /\bweight-two\b/);
  assert(b.inner.includes('⚑') && b.inner.includes('B') &&
    b.inner.includes('pweight-badge'), '推广旗 B 仍可见并标出重格 ×2');
  for (const cell of [0, 2, 10]) {
    const ordinary = cellHtml(promotion.cardHtmls[0], 5, cell);
    assert.doesNotMatch(ordinary.classes, /\bweight-two\b/);
    assert(!ordinary.inner.includes('pweight-badge'),
      `推广首卡普通格 ${cell} 不标 ×2`);
  }
  const firstTarget = cellHtml(promotion.cardHtmls[0], 5, 10);
  assert(firstTarget.inner.includes('A') && firstTarget.inner.includes('!') &&
    !firstTarget.inner.includes('空') && !firstTarget.inner.includes('雷'),
  '推广首卡已交代目标 A 是普通格，且仍保持未定 !');
  assert(cellHtml(promotion.cardHtmls[1], 5, 5).inner.includes('pweight-badge'),
    '推广第二卡仍保留 B 的 ×2 角标');
  for (const cell of [0, 2, 10, 12]) {
    const ordinary = cellHtml(promotion.cardHtmls[1], 5, cell);
    assert.doesNotMatch(ordinary.classes, /\bweight-two\b/);
    assert(!ordinary.inner.includes('pweight-badge'),
      `推广第二卡普通格 ${cell} 不标 ×2`);
  }
  assert(cellHtml(promotion.cardHtmls[1], 5, 10).inner.includes('空') &&
    cellHtml(promotion.cardHtmls[1], 5, 12).inner.includes('C'),
  '推广第二卡保留 A 空与 C 未定');
  assert.match(promotion.text, /旗 B 是重格/u);
  assert.match(promotion.text, /蓝区、A是普通格/u);
  assert.match(promotion.text, /蓝区、C、A是普通格/u);
  assert.match(promotion.text, /蓝区的一颗雷已经满足剩下的读数/u);
  assert.match(promotion.text, /所以 A 没有雷/u);
  assert.match(promotion.text, /这条线索还看到蓝区、C，里面每颗雷也只计一次/u);
  assert.doesNotMatch(promotion.text, /C 仍是未定格|仍是未定格/u,
    '推广不得保留误导未定句');
  assert.doesNotMatch(promotion.text,
    /绿框|读数就会超过|超过 3|每颗雷还会再计一次/u);
  assert.doesNotMatch(promotion.text, /C\s*(?:为空|是雷|没有雷|全为空|全是雷)/u,
    '推广不得额外发布证书未推出的 C 结论');
  const cCell = cellHtml(promotion.cardHtmls[1], 5, 12);
  assert(!/\b(?:safe|mine|new)\b/.test(cCell.classes) &&
    !cCell.inner.includes('空') && !cCell.inner.includes('雷'),
  '推广图上 C 不得新增安全/雷状态');
  assert.equal(promotion.trace.after[12], -1,
    '推广完整 trace 中 C 保持未定');
  for (const step of promotion.result.proof.root.steps) {
    assert(!(step.conclusions || []).some(item => item.cell === 12),
      '推广证书不得新增 C 结论');
    assert(!(step.claims || []).some(claim => claim.prop?.body?.cell === 12),
      '推广证书 claims 不得新增 C');
  }
  const crypto = require('node:crypto');
  const hash = value => crypto.createHash('sha256').update(value).digest('hex');
  const stableProof = clone(promotion.result.proof);
  delete stableProof.stats;
  assert.equal(hash(JSON.stringify(stableProof)),
    'c0518cc5a73d78adef2dc76f14e9f05448ca94726d357e9cdde6e9e1cd25b792',
  '推广完整公共 proof（除运行统计）必须与上一轮一致');
  assert.equal(hash(JSON.stringify(promotion.input)),
    'eac964a37a8c45da1ecee6de8e5040e3add7c7e8305cf8c4d558b6406b80f10d',
  '推广完整公共 input 必须与上一轮一致');
}
checkOldLegalAndBoundaries();
const first = promotion.result.proof.root.steps[0];
const second = promotion.result.proof.root.steps[1];
assert(second.premises.some(ref => ref.kind === 'prop' && ref.id === first.claims[0].id),
  '推广必须实际读取第一步计数结论');
assert(promotion.trace.steps[1].reads.some(read => read.cell === 5 && read.val === 1),
  '推广必须实际读取已知旗');
console.log('PASS promotion reads both the derived count and the known flag');

module.exports = Object.freeze({ checkProductionCase, checkOldLegalAndBoundaries });
