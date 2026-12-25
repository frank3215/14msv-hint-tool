'use strict';
// Narrow acceptance for the direct [L] source/remainder/unique-intersection chain.
// Portable fixtures only: no absolute DATA path, no stored proof, production entry
// P.proveHint finds its own certificate and the public checker replays it.
const assert = require('node:assert/strict');
const P = require('../prover.js');
const C = require('../proof_certificate.js');
const V = require('../proof_liar_source_chain_view.js');
const fixtures = require('./l5-direct-readable-cases.js');

const strip = text => String(text).replace(/<[^>]*>/g, '');
const norm = text => strip(text).replace(/\s+/g, '');
const sorted = cells => [...cells].sort((a, b) => a - b);
const sameCells = (a, b) => JSON.stringify(sorted(a)) === JSON.stringify(sorted(b));
const colorName = { blue: '蓝区', orange: '橙区', violet: '紫区' };

function figure(html, N) {
  const values = Array(N * N).fill(undefined);
  const classes = Array(N * N).fill('');
  for (const match of html.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)">([\s\S]*?)<\/div>/g)) {
    const cell = (Number(match[2]) - 1) * N + Number(match[3]) - 1;
    assert.equal(values[cell], undefined, '每卡每格只画一次');
    const tokens = match[1].split(/\s+/);
    const value = tokens.some(c => ['flag', 'mine'].includes(c)) ? 1
      : tokens.some(c => ['known', 'q', 'hl', 'safe'].includes(c)) ? 0
        : tokens.includes('blank') ? -1 : undefined;
    assert.notEqual(value, undefined, '盘面格类型无法识别');
    values[cell] = value;
    classes[cell] = match[1];
  }
  assert(values.every(v => v !== undefined), '每卡必须画出整盘');
  return { values, classes };
}

function htmlCardParts(html) {
  return html.split(/(?=<div data-proof-(?:scope|number)=)/)
    .filter(part => /^<div data-proof-(?:scope|number)=/.test(part));
}

function countFactCovered(title, text, fact) {
  const plain = strip(title + text);
  if (fact.cells.length && fact.side !== 'min' && fact.value === 0)
    return fact.cells.length === 1 ? /为空/.test(plain) : /全为空/.test(plain);
  if (fact.cells.length && fact.side !== 'max' && fact.value === fact.cells.length)
    return fact.cells.length === 1 ? /是雷/.test(plain) : /全是雷/.test(plain);
  if (fact.side === 'exact') return plain.includes(`恰有 ${fact.value} 颗雷`);
  if (fact.side === 'min') return plain.includes(`至少有 ${fact.value} 颗雷`) ||
    fact.value === 0 && /也可以一颗都没有/.test(plain);
  return plain.includes(`至多有 ${fact.value} 颗雷`);
}

function checkCase(fixture) {
  const input = structuredClone(fixture.input), beforeInput = structuredClone(input);
  const found = P.proveHint(input);
  assert.equal(found.ok, true, fixture.id + ': ' + found.error);
  assert.deepEqual(input, beforeInput, '生产入口不得修改输入或扩充证据');
  const proof = found.proof;
  assert.deepEqual(proof.clues, input.evidence.filter(e => e.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value })), '只允许最小 evidence 中的线索');
  assert.equal(proof.liar, true);
  assert.equal(proof.total, null);
  assert(input.evidence.every(e => e.kind === 'clue'));
  for (const rule of ['multi', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'balance', 'conn', 'domino', 'outside', 'quad', 'triple'])
    assert(!proof[rule], '不得使用额外规则：' + rule);
  assert.deepEqual(proof.target, input.target);
  assert.equal(proof.target.value, fixture.expect.targetValue);
  const checked = C.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert.deepEqual(trace.steps.map(e => e.step.op || e.step.rule?.type), fixture.expect.chain);
  assert(trace.steps.every(e => !(e.step.claims || []).some(c =>
    c.prop?.theory === 'implication') && e.step.op !== 'bool.cover'));
  assert.deepEqual(proof.root.steps.map(s => s.op || s.rule?.type), fixture.expect.chain);

  const shown = V.render(proof, trace);
  assert(shown && shown.cards.length === fixture.expect.cards);
  assert.deepEqual(shown.cards.map(c => c.recordIndices), [[0], [1], [2], [3]]);
  assert.deepEqual(shown.cards.flatMap(c => c.recordIndices), [0, 1, 2, 3]);
  assert.deepEqual(shown.items.flatMap(i => i.records.map(r => r.index)), [0, 1, 2, 3]);

  // Roles are derived from the chain itself, never from fixed coordinates.
  const records = shown.analysis.records;
  const uniqueRec = records.find(r => r.unique);
  const remRec = records.find(r => r.remainder);
  assert(uniqueRec && remRec);
  const raw = uniqueRec.parents.map(p => p.fact);
  assert.equal(raw.length, 2);
  const whole = sorted(raw[0].cells);
  const other = sorted(raw[1].cells);
  const common = sorted(uniqueRec.unique.common);
  const diff = other.filter(c => !common.includes(c));
  const wholeoutside = whole.filter(c => !common.includes(c));
  const target = proof.target.cell;
  assert(sameCells(records[0].info.cells, whole), '第一张来源卡必须是 whole 组');
  assert(sameCells(records[1].info.cells, other), '第二张来源卡必须是 other 组');
  assert(sameCells(remRec.remainder.shared, common));
  assert(sameCells(remRec.remainder.result.cells, diff));
  assert.deepEqual([remRec.remainder.result.side, remRec.remainder.result.value], ['min', 2]);
  assert.equal(diff.length, 2);
  assert(wholeoutside.includes(target), '目标格必须在 wholeoutside 中');
  assert.equal(records[2].changes.length, 2);
  assert(records[2].changes.every(c => diff.includes(c.cell) && c.val === 1));
  assert(records[3].changes.every(c => wholeoutside.includes(c.cell) && c.val === 0));
  assert(uniqueRec.unique.v === 1 && uniqueRec.unique.common.length >= 1);
  assert.deepEqual(shown.analysis.layout.roles.common, common);
  assert.deepEqual(shown.analysis.layout.roles.diff, diff);
  assert.deepEqual(shown.analysis.layout.roles.wholeoutside, wholeoutside);
  assert.deepEqual(shown.analysis.layout.roles.whole, whole);
  assert.deepEqual(shown.analysis.layout.roles.other, other);

  const roleColor = new Map();
  for (const c of common) roleColor.set(c, 'blue');
  for (const c of diff) roleColor.set(c, 'orange');
  if (wholeoutside.length > 1) for (const c of wholeoutside) roleColor.set(c, 'violet');

  const cardByRecord = new Map();
  shown.cards.forEach(card => card.recordIndices.forEach(i => cardByRecord.set(i, card)));
  const globalColor = new Map(), globalLetter = new Map();
  const colorTable = [];
  let promotionSeen = false;
  let repMinSeen = false, repMaxSeen = false;
  for (const card of shown.cards) {
    const traceEntry = trace.steps[card.recordIndices.at(-1)];
    const first = trace.steps[card.recordIndices[0]];
    assert.deepEqual(card.before, first.before, 'before 必须是真实步骤前盘面');
    assert.deepEqual(card.after, traceEntry.after, 'after 必须是真实步骤后盘面');
    // Card conclusions are exactly the last record's real changes.
    const last = records[card.recordIndices.at(-1)];
    const applied = card.after.flatMap((v, c) => v !== card.before[c] ? [{ cell: c, val: v }] : []);
    assert.deepEqual(applied, last.changes, '卡片只提前应用本卡最后一步真实结论');
    const plain = strip(card.title + card.text);
    assert(!plain.includes('按本图配色'), '不得再用按本图配色兜底');
    assert(!/名额|容量|枚举|联立|反证|分类|undefined|NaN|绿框|[+−≤≥]/.test(plain));
    assert(!/至少有\s*0\s*颗雷/.test(plain));
    const sentences = strip(card.text).split('。').map(s => s.trim()).filter(Boolean);
    assert.equal(new Set(sentences).size, sentences.length, '同卡不得重复拼接同一句');
    assert(card.references.clues.every(cell => proof.clues.some(c => c.cell === cell)));
    assert(card.references.singles.every(c => card.before[c] === -1),
      '字母只命名当前未知格，已知旗与已知空格保持盘面事实');
    assert(card.references.groups.every(cells => cells.length > 1),
      '单格必须用字母，不能当色区');

    // Fixed cross-card colour map and target A priority.
    for (const [cell, color] of card.opts.regionColors) {
      assert(roleColor.has(cell), `卡${card.number} 出现了角色之外的色区格 ${cell}`);
      assert.equal(color, roleColor.get(cell), `卡${card.number} 格 ${cell} 颜色漂移`);
      if (globalColor.has(cell)) assert.equal(globalColor.get(cell), color,
        `格 ${cell} 跨卡换色`);
      globalColor.set(cell, color);
    }
    for (const [cell, letter] of card.opts.letters) {
      assert.equal(cell, target, '直接链中只允许目标单格用字母 A');
      assert.equal(letter, 'A', '目标格必须优先命名为 A');
      if (globalLetter.has(cell)) assert.equal(globalLetter.get(cell), 'A');
      globalLetter.set(cell, letter);
    }
    if (card.opts.letters.has(target)) assert.equal(card.opts.letters.get(target), 'A');
    if (card.opts.regionColors.has(target))
      assert.equal(card.opts.letters.get(target), 'A', '目标在色区中仍须保留单格 A');
    // When a role appears on a card, its whole range keeps the same colour.
    for (const [role, cells, expected] of [
      ['common', common, 'blue'], ['diff', diff, 'orange'],
      ...(wholeoutside.length > 1 ? [['wholeoutside', wholeoutside, 'violet']] : []),
    ]) {
      const colored = cells.filter(c => card.opts.regionColors.has(c));
      if (!colored.length) continue;
      assert.equal(colored.length, cells.length,
        `卡${card.number} 的 ${role} 只染了一部分`);
      assert(colored.every(c => card.opts.regionColors.get(c) === expected));
    }
    const colorSummary = {};
    for (const [cell, color] of card.opts.regionColors)
      colorSummary[colorName[color] || color] = (colorSummary[colorName[color] || color] || []).concat(cell);
    for (const key of Object.keys(colorSummary)) colorSummary[key] = sorted(colorSummary[key]);
    colorTable.push({ card: card.number, title: strip(card.title),
      colors: colorSummary, letters: [...card.opts.letters].map(([c, l]) => [c, l]) });

    // Source cards: visible +/-1, explicit flag subtraction, every published fact.
    for (const r of records.filter(r => card.recordIndices.includes(r.index) && r.op === V.OP)) {
      const info = r.info, flags = info.flags.length, unknown = info.cells.length;
      const allowed = info.allowed, remaining = info.remaining;
      assert(plain.includes(`${flags} 面旗`), '来源卡必须显式写旗数');
      assert(plain.includes(`${unknown} 个未知格`), '来源卡必须显式写未知格数');
      const d = r.clue.value, max = flags + unknown;
      assert(plain.includes(`显示 ${d}，实际相邻雷数与读数相差一。`),
        '规则背景必须写读数与“相差一”');
      assert(!/少一颗|多一颗|符合 \[L\]|不符合盘面|实际相邻雷数比读数少一或多一/.test(plain),
        '不得再逐候选写少一颗/多一颗并讨论符合/不符合');
      if (allowed.length === 1) {
        const actual = allowed[0];
        const direct = actual < d
          ? `周围最多能放 ${max} 颗雷，实际雷数不超过 ${max} 颗，又与读数 ${d} 相差一，所以周围实际有 ${actual} 颗雷。`
          : flags > 0
            ? `周围已有 ${flags} 面旗，实际雷数至少有 ${flags} 颗，又与读数 ${d} 相差一，所以周围实际有 ${actual} 颗雷。`
            : `周围雷数不能为负，又与读数 ${d} 相差一，所以周围实际有 ${actual} 颗雷。`;
        assert(plain.includes(direct),
          `来源卡必须从实际上下界直接推出实际有 ${actual} 颗雷`);
        assert(plain.includes(`实际有 ${allowed[0]} 颗雷`));
        if (flags > 0) {
          assert(plain.includes(`扣除这 ${flags} 颗雷后`), '有旗时必须显式扣旗');
          if (remaining[0] === 0) assert(plain.includes('没有雷'));
          else if (remaining[0] === unknown) assert(plain.includes('全是雷') || plain.includes('是雷'));
          else assert(plain.includes(`还有 ${remaining[0]} 颗雷`));
        } else {
          if (allowed[0] === 0) assert(plain.includes('没有雷'));
          else if (allowed[0] === unknown) assert(plain.includes('全是雷') || plain.includes('是雷'));
          else assert(plain.includes(`恰有 ${allowed[0]} 颗雷`));
        }
      } else {
        assert.equal(allowed.length, 2);
        const [low, high] = allowed, [rLow, rHigh] = remaining;
        const direct = flags > 0
          ? `周围已有 ${flags} 面旗，最多能放 ${max} 颗雷，实际雷数至少有 ${flags} 颗、至多有 ${max} 颗，又与读数 ${d} 相差一，所以周围实际有 ${low} 颗或 ${high} 颗雷。`
          : `周围最多能放 ${max} 颗雷，实际雷数不超过 ${max} 颗，又与读数 ${d} 相差一，所以周围实际有 ${low} 颗或 ${high} 颗雷。`;
        assert(plain.includes(direct),
          `来源卡必须从实际上下界直接推出实际有 ${low} 颗或 ${high} 颗雷`);
        assert(plain.includes(`实际有 ${low} 颗或 ${high} 颗雷`));
        if (flags > 0) assert(plain.includes(`扣除这 ${flags} 颗雷后`));
        assert(plain.includes(`${rLow} 颗或 ${rHigh} 颗雷`));
        if (rLow > 0) {
          assert(plain.includes(`至少有 ${rLow} 颗雷`), '两个读数必须写出下界');
          assert(plain.includes(`至多有 ${rHigh} 颗雷`), '两个读数必须写出上界');
        } else assert(plain.includes(`至多有 ${rHigh} 颗雷`));
      }
      // Representative original L: non-negative min derives 1, max=4 derives 3.
      if (fixture.promotion === null && flags === 0 && unknown === 4 && allowed.length === 1) {
        if (d === 0 && allowed[0] === 1) {
          assert(plain.includes('周围雷数不能为负，又与读数 0 相差一，所以周围实际有 1 颗雷。'),
            '代表例线索 ① 必须由非负下界直接推出实际有 1 颗雷');
          assert(plain.includes('周围没有旗，4 个未知格里恰有 1 颗雷'),
            '代表例线索 ① 必须写清 4 个未知格恰有 1 颗雷');
          repMinSeen = true;
        } else if (d === 4 && allowed[0] === 3) {
          assert(plain.includes('周围最多能放 4 颗雷，实际雷数不超过 4 颗，又与读数 4 相差一，所以周围实际有 3 颗雷。'),
            '代表例线索 ② 必须由上界 max=4 直接推出实际有 3 颗雷');
          assert(plain.includes('周围没有旗，4 个未知格里恰有 3 颗雷'),
            '代表例线索 ② 必须写清 4 个未知格恰有 3 颗雷');
          repMaxSeen = true;
        }
      }
      for (const fact of r.counts) {
        const exact = r.counts.some(f => f.side === 'exact' &&
          f.value === fact.value && sameCells(f.cells, fact.cells));
        assert(countFactCovered(card.title, card.text,
          exact && fact.side !== 'exact' ? { ...fact, side: 'exact' } : fact),
          `卡${card.number} 未覆盖来源发布事实 ${JSON.stringify(fact)}`);
      }
      if (fixture.promotion === 'flag-subtraction' &&
          flags === 1 && unknown === 3 && allowed.length === 1 &&
          allowed[0] === 2 && remaining[0] === 1) {
        assert(plain.includes('实际有 2 颗雷'));
        assert(plain.includes('1 面旗'));
        assert(plain.includes('扣除这 1 颗雷后'));
        assert(plain.includes('3 个未知格里还有 1 颗雷'));
        assert(strip(card.title).includes('恰有 1 颗雷'));
        promotionSeen = true;
      }
      if (fixture.promotion === 'two-readings' &&
          flags === 1 && unknown === 5 && allowed.length === 2 &&
          allowed[0] === 4 && allowed[1] === 6 &&
          remaining[0] === 3 && remaining[1] === 5) {
        assert(plain.includes('实际有 4 颗或 6 颗雷'));
        assert(plain.includes('1 面旗'));
        assert(plain.includes('扣除这 1 颗雷后'));
        assert(plain.includes('5 个未知格里可以有 3 颗或 5 颗雷'));
        assert(plain.includes('至少有 3 颗雷'));
        assert(plain.includes('至多有 5 颗雷'));
        const counts = r.counts.map(f => `${f.side}:${f.value}`);
        assert(counts.includes('min:3') && counts.includes('max:5'));
        assert(strip(card.title).includes('至少有 3 颗雷'));
        assert(strip(card.title).includes('至多有 5 颗雷'));
        promotionSeen = true;
      }
    }

    // Remainder card: common <=1, other needs 3, exclusive 2 cells all mines.
    if (card.recordIndices.includes(2)) {
      assert.equal(card.recordIndices.length, 1);
      const plainCard = strip(card.title + card.text);
      assert(plainCard.includes('两格全是雷'));
      assert(plainCard.includes('共同部分'));
      assert(plainCard.includes('至多有 1 颗雷'));
      assert(plainCard.includes('至少需要 3 颗雷'));
      assert(plainCard.includes('独有的'));
      assert(plainCard.includes('正好只有 2 格'));
      assert(plainCard.includes('这 2 格全是雷'));
      assert(!/联立/.test(plainCard));
      assert(!/全为空|为空/.test(plainCard), '余量卡不得提前画入最后卡的空结论');
      assert.equal(card.opts.regionColors.get(diff[0]), 'orange');
      assert.equal(card.opts.regionColors.get(diff[1]), 'orange');
      assert.equal(card.opts.regionColors.get(common[0]), 'blue');
    }

    // Unique last card: exclusive two mines => common still >=1, whole exact1 => rest empty.
    if (card.recordIndices.includes(3)) {
      assert.equal(card.recordIndices.length, 1);
      const plainCard = strip(card.title + card.text);
      assert(/全为空|为空/.test(strip(card.title)));
      assert(plainCard.includes('两格已经是雷'));
      assert(plainCard.includes('已经占了 2 颗'));
      assert(plainCard.includes('仍至少有 1 颗雷'));
      assert(plainCard.includes('只有 1 颗雷'));
      assert(/全为空|为空/.test(plainCard));
      for (const claim of trace.steps[3].step.claims) {
        const cell = claim.prop.body.cell;
        assert(wholeoutside.includes(cell), '唯一交集结论格必须在 wholeoutside');
        assert.equal(claim.prop.body.val, 0);
      }
      assert(trace.steps[3].before.filter((v, c) => diff.includes(c) && v === 1).length === 2);
    }
  }
  if (fixture.promotion)
    assert(promotionSeen, fixture.id + ' 缺少预期的条件推广卡');
  if (fixture.promotion === null)
    assert(repMinSeen && repMaxSeen, fixture.id + ' 缺少代表例 min/max 直接推导断言');

  // HTML/Text from V and from the public entry.
  const parts = htmlCardParts(shown.html);
  assert.equal(parts.length, 4);
  parts.forEach((part, i) => {
    const card = shown.cards[i];
    const parsed = figure(part, proof.N);
    assert.deepEqual(parsed.values, trace.steps[card.recordIndices.at(-1)].after);
    for (const [cell, color] of card.opts.regionColors)
      assert(parsed.classes[cell].split(/\s+/).includes('wr-' + color),
        `卡${card.number} 图盘缺少 ${color} 色区`);
  });
  assert.equal(V.html(proof, trace), shown.html);
  assert.equal(V.text(proof, trace), shown.text);
  const publicText = P.renderProofText(structuredClone(proof), structuredClone(input));
  assert.equal(publicText,
    `定理：目标必为空。\n${shown.text}\n综上，目标必为空。`);
  const publicHtml = P.renderProofHtml(structuredClone(proof), structuredClone(input));
  assert.equal((publicHtml.match(/data-proof-number="/g) || []).length, 4);
  const publicParts = htmlCardParts(publicHtml);
  assert.equal(publicParts.length, 4);
  publicParts.forEach((part, i) => {
    const card = shown.cards[i];
    assert.deepEqual(figure(part, proof.N).values,
      trace.steps[card.recordIndices.at(-1)].after);
    assert(strip(part).includes(strip(card.title)));
  });
  assert(!strip(publicText).includes('按本图配色'));
  assert(!strip(publicHtml).includes('按本图配色'));
  assert.equal(globalLetter.get(target), 'A');
  for (const c of common) assert.equal(globalColor.get(c), 'blue');
  for (const c of diff) assert.equal(globalColor.get(c), 'orange');
  if (wholeoutside.length > 1) for (const c of wholeoutside) assert.equal(globalColor.get(c), 'violet');

  // Guards preserved: supplied raw trace and proof claims are still replayed/rejected.
  const badTrace = structuredClone(trace);
  badTrace.steps[0].facts[0].content.body.value += 1;
  assert.throws(() => V.render(proof, badTrace), /完整 trace 不一致/);
  const badTrace2 = structuredClone(trace);
  badTrace2.steps[2].before[diff[0]] = 0;
  assert.throws(() => V.render(proof, badTrace2), /完整 trace 不一致/);
  const badProof = structuredClone(proof);
  badProof.root.steps[0].claims[0].prop.body.value += 1;
  assert.throws(() => V.render(badProof, trace), /Certificate\.verifyProof 失败|原 proof/);
  // Public certificate still rejects tampered operator claims.
  const badCheck = C.verifyProof(structuredClone(badProof));
  assert.equal(badCheck.ok, false);

  return {
    id: fixture.id,
    promotion: fixture.promotion,
    chain: trace.steps.map(e => e.step.op || e.step.rule?.type),
    cards: shown.cards.length,
    roles: { whole, other, common, diff, wholeoutside, target },
    colorTable,
    text: publicText,
    trace,
    proof,
    shown,
    html: publicHtml,
    shownHtml: shown.html,
    shownText: shown.text,
  };
}

function main() {
  assert.equal(fixtures.length, 3);
  const results = fixtures.map(checkCase);
  for (const r of results) {
    console.log(`PASS ${r.id} · cards=${r.cards} · ${r.chain.join(' > ')}`);
    for (const card of r.colorTable)
      console.log(`  card${card.card} ${card.title} · colors=${JSON.stringify(card.colors)} · letters=${JSON.stringify(card.letters)}`);
  }
  return results;
}

module.exports = { main, checkCase };
if (require.main === module) main();
