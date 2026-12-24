'use strict';
// Acceptance for the four reader-facing [L] count cards.
// The proof is found by the real production entry; this file only validates
// the rendered cards against independently collected replay facts.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Base = require('./l-group-parity-support.js');
const View = require('../proof_liar_count_view.js');

const stable = value => JSON.stringify(value);
const keyOf = ref => stable({
  kind: ref.kind || 'prop', scope: ref.scope, id: ref.id,
});
const bodyOf = prop => prop?.body || null;

function publishedMap(trace) {
  const map = new Map();
  for (const [index, entry] of trace.steps.entries()) {
    assert(entry.step?.kind === 'operator', 'replay 中只能有原子算子步骤');
    assert(Array.isArray(entry.facts), 'replay 步骤缺少事实表');
    for (const claim of entry.step.claims || []) {
      const ref = { kind: 'prop', scope: entry.scope, id: claim.id };
      const fact = entry.facts.find(item => item.kind === 'prop' &&
        item.scope === entry.scope && item.id === claim.id);
      assert(fact, `结论 ${claim.id} 未在 replay 中发表`);
      assert.equal(stable(fact.content), stable(claim.prop), 'replay 发表内容与 claim 不一致');
      const key = keyOf(ref);
      assert(!map.has(key), '同一条事实不能重复发表');
      map.set(key, { ref, prop: structuredClone(claim.prop), index, entry });
    }
    for (const premise of entry.step.premises || []) {
      if ((premise.kind || 'prop') !== 'prop') continue;
      const rec = map.get(keyOf(premise));
      assert(rec && rec.index < index, '步骤前提必须来自更早发表的事实');
    }
  }
  return map;
}

function stripHtml(value) {
  return String(value).replace(/<[^>]*>/g, '');
}

function cardReferenceNumbers(markup) {
  return Array.from(String(markup).matchAll(
    /<button\b[^>]*\bclass="proof-ref"[^>]*\bdata-proof-ref="(\d+)"[^>]*>/g),
  match => Number(match[1]));
}

function proofNumbers(html) {
  return Array.from(String(html).matchAll(/\bdata-proof-number="(\d+)"/g),
    match => Number(match[1]));
}

function validate(name, found) {
  const result = View.render(found.proof, found.verified.trace);
  assert(result, name + ' 未被生产入口识别为可读 L 卡');
  assert.equal(result.cards.length, 4, name + ' 必须恰有 4 张实际卡');
  const published = publishedMap(found.verified.trace);
  const plan = result.analysis;
  const target = found.proof.target.cell;
  const proofClues = new Set(found.proof.clues.map(clue => clue.cell));
  const usedClues = new Set();

  for (const [position, card] of result.cards.entries()) {
    assert.equal(card.number, position + 1);
    assert(card.proof && card.proof.number === card.number, '卡面缺少与编号一致的 replay 引用');
    assert.equal(card.opts.letters.get(target), 'A', '目标必须在每张卡中保持字母 A');
    assert(card.proof.clues.every(cell => proofClues.has(cell)), '卡面引用了证据之外的线索');
    for (const cell of card.references.clues) {
      assert(proofClues.has(cell), '公共 writer 引用了证据之外的线索');
      usedClues.add(cell);
    }
    const conclusions = card.proof.conclusions.map(ref => {
      const record = published.get(keyOf(ref));
      assert(record, '卡面结论没有对应 replay 已发表事实');
      return record;
    });
    assert(conclusions.length > 0 && card.proof.premises.length > 0,
      '每张卡都必须至少引用一条已发表结论和前提');
    const firstConclusion = Math.min(...conclusions.map(record => record.index));
    for (const ref of card.proof.premises) {
      const record = published.get(keyOf(ref));
      assert(record, '卡面前提没有对应 replay 已发表事实');
      assert(record.index < firstConclusion, '卡面引用的事实必须在结论之前已经发表');
    }
    for (const record of conclusions) {
      for (const premise of record.entry.step.premises || []) {
        if ((premise.kind || 'prop') !== 'prop') continue;
        const source = published.get(keyOf(premise));
        assert(source && source.index < record.index, '真实步骤前提必须先于该结论发表');
      }
    }
    assert(!/名额|容量|份雷|联立后必然/.test(stripHtml(card.title) + stripHtml(card.text)),
      '卡面使用了抽象或禁止的措辞');
    assert(!/[?？]\s*$/.test(stripHtml(card.title)), '标题必须写结论');
  }

  const anchor = plan.anchor, comparison = plan.comparison;
  const card1Fact = published.get(keyOf(result.cards[0].proof.conclusions[0]));
  assert.equal(bodyOf(card1Fact.prop).side, 'exact');
  assert.equal(bodyOf(card1Fact.prop).value, 1);
  assert.deepEqual(bodyOf(card1Fact.prop).cells, anchor.cells);

  const card2Facts = result.cards[1].proof.conclusions.map(ref => published.get(keyOf(ref)));
  const difference = card2Facts.find(record => record.prop.theory === 'color-difference');
  assert(difference && difference.prop.body.side === 'exact' && difference.prop.body.value === 0,
    '第二张卡必须引用已发表的同雷数比较');
  const diffSides = [difference.prop.body.positive, difference.prop.body.negative];
  assert(diffSides.some(cells => stable(cells) === stable(comparison.C)) &&
    diffSides.some(cells => stable(cells) === stable([comparison.y])),
  '同雷数比较的两侧与卡面格组不一致');
  for (const cell of comparison.C) {
    assert(card2Facts.some(record => record.prop.theory === 'implication' &&
      record.prop.body.when?.cell === cell && record.prop.body.when?.val === 1 &&
      record.prop.body.then?.cell === comparison.y && record.prop.body.then?.val === 1),
    '第二张卡缺少从 C 中某格带出 y 的已发表蕴含');
  }

  const card3Fact = published.get(keyOf(result.cards[2].proof.conclusions[0]));
  assert(bodyOf(card3Fact.prop).value >= 1, '第三张卡必须引用余区至少一雷');
  assert.deepEqual(bodyOf(card3Fact.prop).cells, plan.remainder.cells);

  const card4Fact = published.get(keyOf(result.cards[3].proof.conclusions[0]));
  assert.equal(card4Fact.prop.theory, 'bool');
  assert.deepEqual(card4Fact.prop.body, { cell: target, val: 0 });

  const cardEntries = [
    plan.anchor.exact.entry,
    plan.comparison.difference.entry,
    plan.remainder.result.entry,
    plan.finish.result.entry,
  ];
  for (const [position, card] of result.cards.entries()) {
    const entry = cardEntries[position];
    const before = Array.from(entry.before), after = Array.from(entry.after);
    const changes = after.flatMap((val, cell) =>
      val !== before[cell] ? [cell] : []).sort((a, b) => a - b);
    assert.deepEqual(Array.from(card.before), before,
      `第 ${position + 1} 张卡没有使用对应结论步骤前的盘面`);
    assert.deepEqual(Array.from(card.after), after,
      `第 ${position + 1} 张卡推得的盘面与对应结论步骤不一致`);
    assert.equal(card.scope, entry.scope, `第 ${position + 1} 张卡 scope 未取自对应步骤`);
    assert.equal(card.role, 'derive', `第 ${position + 1} 张卡 role 必须为 derive`);
    assert.equal(card.proof.scope, entry.scope, `第 ${position + 1} 张卡证明记录 scope 不一致`);
    assert.equal(card.proof.role, 'derive', `第 ${position + 1} 张卡证明记录 role 不一致`);
    assert.deepEqual([...card.opts.newCells].sort((a, b) => a - b), changes,
      `第 ${position + 1} 张卡实际写入的结论格与对应步骤不一致`);
  }

  const expectedClues = new Set([
    anchor.baseClue.cell, anchor.evenClue.cell, plan.remainder.sourceClue.cell,
  ]);
  assert.deepEqual([...usedClues].sort((a, b) => a - b),
    [...expectedClues].sort((a, b) => a - b), '卡面只能引用这三条授权线索');

  assert(result.cards[0].opts.regionColors.get(anchor.H[0]) === View.COLORS.exact,
    '蓝区颜色没有保留');
  assert(result.cards[0].opts.regionColors.get(comparison.C[0]) === View.COLORS.shared,
    '橙区颜色没有保留');
  if (plan.remainder.cells.length > 1) {
    assert(result.cards[2].opts.regionColors.get(plan.remainder.cells[0]) === View.COLORS.remainder,
      '余区颜色不正确');
  }
  if (plan.remainder.extra.length > 1) {
    assert(result.cards[2].opts.regionColors.get(plan.remainder.extra[0]) === View.COLORS.extra,
      '额外格组颜色不正确');
  }

  const titles = result.cards.map(card => stripHtml(card.title));
  assert(titles[0].includes('恰有一颗雷'), '第一张卡标题必须是 H+B 恰一雷');
  assert(titles[1].includes('雷数相同'), '第二张卡标题必须是两组同雷数');
  assert(titles[2].includes('至少有一颗雷'), '第三张卡标题必须是余区至少一雷');
  assert(titles[3].endsWith('为空'), '第四张卡标题必须是目标为空');

  const card1Text = stripHtml(result.cards[0].text);
  assert(card1Text.includes('显示 0；按规则，它周围恰有 1 颗雷。'),
    '[L] 显示 0 时没有直接写出周围恰有 1 颗雷');
  assert(card1Text.includes('显示 1；按规则，它周围雷数是偶数。'),
    '[L] 显示 1 时没有直接写出周围雷数是偶数');
  assert(!/得到负数|再少 1 颗|实际只能比显示值少 1 颗或多 1 颗，所以它周围会有 0 或 2 颗雷/
    .test(card1Text), '[L] 显示 0/1 仍写成了排除或列分支过程');
  assert(card1Text.includes('共同的雷一样多，去掉后两边的奇偶变化也相同'),
    '奇偶比较没有说明去掉共同区后两边的奇偶变化相同');
  assert(card1Text.includes('剩下的蓝区与B仍然一奇一偶，合起来是奇数颗雷'),
    '奇偶比较没有写出剩下的蓝区与 B 一奇一偶');
  assert(result.cards[0].text.includes(
    '<a class="proof-wiki-link" href="proof-wiki.html#l-parity-comparison"'),
  '第一张卡没有链接到 l-parity-comparison');
  assert(result.cards[0].text.includes(
    '>独有的两侧仍然一奇一偶</a>'),
  '第一张卡的 Wiki 链接文字不是通用条目结论');

  const finalCard = result.cards[3];
  const citedCards = cardReferenceNumbers(finalCard.text);
  const expectedEarlier = result.cards.slice(0, 3).map(card => card.number);
  const citedUnique = [...new Set(citedCards)].sort((a, b) => a - b);
  assert.equal(citedCards.length, expectedEarlier.length,
    '第四张卡必须逐条引用前面的实际卡');
  assert.deepEqual(citedUnique, expectedEarlier.slice().sort((a, b) => a - b),
    '第四张卡引用没有对应前面三张实际卡');
  assert(citedCards.every(number => number < finalCard.number),
    '卡面引用必须指向更早的实际卡');
  assert.deepEqual([...finalCard.proof.cardReferences].sort((a, b) => a - b), citedUnique,
    '第四张卡记录的引用编号与卡面按钮不一致');
  const renderedNumbers = new Set(proofNumbers(result.html));
  for (const number of [...expectedEarlier, finalCard.number]) {
    assert(renderedNumbers.has(number),
      `卡面缺少对应的 data-proof-number="${number}" 跳转目标`);
  }

  const shifted = View.render(found.proof, found.verified.trace, { number: 5 });
  const shiftedCited = [...new Set(cardReferenceNumbers(shifted.cards[3].text))]
    .sort((a, b) => a - b);
  const shiftedEarlier = shifted.cards.slice(0, 3).map(card => card.number)
    .sort((a, b) => a - b);
  assert.deepEqual(shiftedCited, shiftedEarlier,
    '第四张卡引用必须随实际卡编号变化，不能写死步骤编号');

  const usedCells = new Set(result.cards.flatMap(card =>
    card.references.groups.flat().concat(card.references.singles)));
  let probeCell = result.cards[0].before.findIndex((value, cell) =>
    value === -1 && !usedCells.has(cell));
  if (probeCell < 0)
    probeCell = result.cards[0].before.findIndex(value => value === -1);
  assert(probeCell >= 0, '缺少可用于检查中途定格的未定位置');
  const intermediateTrace = structuredClone(found.verified.trace);
  const futureStart = plan.comparison.difference.index;
  const entryScope = plan.comparison.difference.entry.scope;
  for (let index = futureStart; index < intermediateTrace.steps.length; index++) {
    const entry = intermediateTrace.steps[index];
    if (entry.scope !== entryScope) continue;
    entry.before = Array.from(entry.before);
    entry.after = Array.from(entry.after);
    entry.before[probeCell] = 0;
    entry.after[probeCell] = 0;
  }
  const intermediate = View.render(found.proof, intermediateTrace);
  assert(intermediate, name + ' 在中途定格其它格后不再渲染四卡');
  assert.equal(intermediate.analysis.before[probeCell], 0,
    '中途状态测试没有把后续已定格格带入最终前状态');
  assert.equal(intermediate.cards[0].before[probeCell], -1,
    '第一张卡画出了对应结论之后才确定的格子');
  for (const card of intermediate.cards.slice(1)) {
    assert.equal(card.before[probeCell], 0,
      `第 ${card.number} 张卡没有保留其对应步骤前已经确定的格子`);
  }

  assert(result.html.includes('pliar-count-anchor') &&
    result.html.includes('pliar-count-compare') &&
    result.html.includes('pliar-count-remainder') &&
    result.html.includes('pliar-count-finish'), '公共 writer HTML 没有输出四张卡');
  assert(!/[\u0001\u0002]/.test(result.html), '公共 writer 仍有未解析的引用占位符');
  return { titles, text: result.text, usedClues: [...usedClues] };
}

function main(names) {
  const list = names.length ? names : ['l-group-parity-original', 'l-count-difference-promoted'];
  const source = fs.readFileSync(path.resolve(__dirname, '../proof_liar_count_view.js'), 'utf8');
  for (const forbidden of ['l-group-parity-original', 'l-count-difference-promoted']) {
    assert(!source.includes(forbidden), '图卡实现不能按样例名分流');
  }
  for (const forbidden of ['data-proof-ref="1"', 'data-proof-ref="2"', 'data-proof-ref="3"']) {
    assert(!source.includes(forbidden), '卡间引用不能写死结论编号');
  }
  assert(source.includes("api.wiki('l-parity-comparison','独有的两侧仍然一奇一偶')"),
    '第一张卡必须通过公共 writer 的 api.wiki 链接通用证明');
  for (const name of list) {
    const board = require(path.resolve(__dirname, name + '.js')).board;
    const found = Base.findFull(board);
    const checked = validate(name, found);
    console.log(`PASS ${name} · ${found.found.node.steps.length}步实际证书 → 4张公共writer卡 · ` +
      `结论与前提均已发表 · 目标A/格组着色 · ${checked.titles.join(' / ')}`);
    console.log(checked.text.replace(/\n/g, ' | '));
  }
}

if (require.main === module) main(process.argv.slice(2));

module.exports = { validate, publishedMap };
