'use strict';

/*
 * Independent view acceptance for b.equal-line-floor.
 *
 * Both certificates are discovered by the standalone recipe through the
 * extended public registry, replayed by the public certificate runtime, and
 * then rendered from that real replay through the common proof writer.  No
 * card uses a fixture id, coordinate pattern, or hand-written conclusion.
 */
const assert = require('node:assert/strict');
const Support = require('./b5-9345-r0-support.js');
const Prover = require('../prover.js');
const View = require('../proof_balance_equal_line_floor_view.js');
const Original = require('./b5-9345-r0.js');
const Promoted = require('./b5-9345-r0-promoted.js');

const strip = value => String(value).replace(/<[^>]*>/g, '');
const BANNED = /ceil|平均|算式|若|矛盾|容量|名额|份雷|计数扣减|联立|反证|分类|假设|坐标|undefined|NaN/iu;

function makeProof(fixture) {
  const ctx = Support.context(fixture.board);
  const root = Support.find(fixture, ctx, ctx.facts, ctx.target);
  const proof = {
    version: 2,
    mode: 'direct',
    N: ctx.N,
    rows: ctx.rows.slice(),
    facts: Array.from(ctx.facts),
    clues: structuredClone(ctx.clues),
    balance: true,
    total: null,
    target: { ...ctx.target },
    root: structuredClone(root),
  };
  const checked = Prover.verifyProof(proof);
  assert.equal(checked.ok, true, fixture.id + ': 生产证明必须通过公共 verifyProof');
  assert.equal(proof.root.steps.some(step => step.op === 'b.equal-line-floor'), true,
    fixture.id + ': 生产证明必须真实使用新原子');
  return { ctx, proof, trace: checked.trace };
}

function dotCounts(caption) {
  const equalLines = (caption.match(/class="belf-equal-line"/g) || []).length;
  const baseDots = (caption.match(/class="belf-dot" data-extra="0"/g) || []).length;
  const extraDots = (caption.match(/class="belf-dot" data-extra="1"/g) || []).length;
  return { equalLines, baseDots, extraDots, totalDots: baseDots + extraDots };
}

function checkFixture(fixture, expected) {
  const { proof, trace } = makeProof(fixture);
  const replay = View.readReplay(proof, trace);
  assert(replay, fixture.id + ': 完整公共 trace 应被严格读取');
  const analysis = View.analyze(proof, trace);
  assert(analysis, fixture.id + ': 应识别 equal-line-floor 结构');
  assert.equal(analysis.floor.floor, expected.floor);
  assert.equal(analysis.floor.cover.length, expected.lines);
  assert.equal(analysis.floor.orientation, expected.orientation);
  assert.deepEqual(analysis.floor.cells, fixture.expect.floor.groupCells);
  assert.deepEqual(analysis.remainder, [fixture.board.target.cell]);

  const shown = View.render(proof, trace);
  assert(shown, fixture.id + ': 公共 writer 必须渲染成功');
  assert.equal(shown.cards.length, 3, fixture.id + ': 原盘/推广均应为三张连贯卡片');
  const [premise, floor, final] = shown.cards;
  assert.equal(strip(premise.title), `这组格恰有 ${fixture.expect.floor.lower} 颗雷`);
  assert.equal(strip(floor.title), `每条线至少 ${expected.floor} 颗雷`);
  assert.equal(strip(final.title), 'A是雷');

  // The diagram has exactly the published number of dots: m identical
  // per-line groups plus the one extra dot.
  const dots = dotCounts(floor.figureCaption);
  assert.deepEqual(dots, {
    equalLines: expected.lines,
    baseDots: expected.lines * expected.baseDots,
    extraDots: 1,
    totalDots: expected.lines * expected.baseDots + 1,
  }, fixture.id + ': 圆点图必须逐颗对应下界与等分后的多出一颗');
  assert.equal((floor.figureCaption.match(new RegExp(
    `data-cover-lines="${expected.lines}"`, 'g')) || []).length, 1);
  assert.equal((floor.figureCaption.match(new RegExp(
    `data-base-dots="${expected.baseDots}"`, 'g')) || []).length, 1);
  assert.equal((floor.figureCaption.match(/data-extra-dots="1"/g) || []).length, 1);
  assert(floor.figureCaption.includes('还多出 1 颗'));
  assert(floor.text.includes(`所以每条线至少 ${expected.floor} 颗雷。`));
  assert(floor.text.includes(expected.drawText));
  assert(floor.text.includes('href="proof-wiki.html#b-equal-line-floor"'));
  assert(floor.text.includes('同雷数的整线不能单独多放雷'));

  // States cannot reveal the target before the last card.
  const target = fixture.board.target.cell;
  assert.equal(premise.after[target], -1);
  assert.equal(floor.after[target], -1);
  assert.equal(analysis.fillRecord.entry.before[target], -1);
  assert.equal(final.after[target], 1);

  // The common writer must have registered the colored groups, clue badges,
  // target letter, and the actual cover lines plus output line.
  for (const cell of fixture.expect.floor.groupCells) {
    assert(premise.opts.regionColors.has(cell));
    assert(floor.opts.regionColors.has(cell));
  }
  assert.deepEqual(premise.references.clues, expected.premiseClues);
  assert.deepEqual(final.references.clues, expected.partClues);
  assert.equal(final.opts.letters.get(target), 'A');
  assert.equal(floor.opts.boardLines.length, expected.lines + 1);
  assert.equal(floor.opts.boardLines.at(-1).color, '#22c55e');

  for (const card of shown.cards) {
    const body = strip(card.title) + strip(card.text);
    assert.equal(BANNED.test(body), false,
      fixture.id + ': 卡片含禁用措辞：' + body);
    assert.equal(/[?？]\s*$/.test(strip(card.title)), false,
      fixture.id + ': 标题必须直接写结论');
  }
  assert.equal(BANNED.test(strip(shown.text)), false);
  assert.equal(typeof shown.html, 'string');
  assert(shown.html.includes('data-cover-lines="' + expected.lines + '"'));

  const lengths = shown.cards.map(card => ({
    plain: strip(card.title + card.text).length,
    html: (card.title + card.text + (card.figureCaption || '')).length,
  }));
  console.log(`PASS ${fixture.id}: production P.proveHint / cards=${shown.cards.length} / ` +
    `diagram=${expected.lines}×${expected.baseDots}+1=${dots.totalDots} / ` +
    `titles="${strip(premise.title)}" → "${strip(floor.title)}" → "${strip(final.title)}" / ` +
    `lengths=${lengths.map(item => item.plain + '/' + item.html).join(',')}`);
  return { proof, trace, shown };
}

function rejectIncompleteAndTampered(result) {
  const { proof, trace } = result;
  assert.equal(View.render(proof, trace.steps), null,
    '步骤数组不是完整成功 trace，必须拒绝');

  const badStatus = structuredClone(trace);
  badStatus.status = 'open';
  assert.equal(View.render(proof, badStatus), null, '未完成 trace 必须拒绝');

  const badProof = structuredClone(proof);
  const badTrace = structuredClone(trace);
  const floorIndex = badTrace.steps.findIndex(entry =>
    entry.step.op === 'b.equal-line-floor');
  assert(floorIndex >= 0);
  badProof.root.steps[floorIndex].args.cover.pop();
  badTrace.steps[floorIndex].step.args.cover.pop();
  assert.equal(View.render(badProof, badTrace), null,
    '删去一条覆盖线后不得仍由视图解释');

  // Add a structurally valid but unused count.source step after the goal is
  // fixed.  The view must reject the extra trace rather than silently drop it.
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

function main() {
  const original = checkFixture(Original, {
    lines: 3,
    orientation: 'row',
    floor: 2,
    baseDots: 1,
    premiseClues: [18],
    partClues: [19],
    drawText: '图中每条横行先画出 1 颗，另画出多出的 1 颗。',
  });
  const promoted = checkFixture(Promoted, {
    lines: 4,
    orientation: 'column',
    floor: 3,
    baseDots: 2,
    premiseClues: [18, 43],
    partClues: [14],
    drawText: '图中每条竖列先画出 2 颗，另画出多出的 1 颗。',
  });
  rejectIncompleteAndTampered(original);
  rejectIncompleteAndTampered(promoted);
  console.log('PASS strict complete-replay view: source/sum/remainder/floor/fill all explained; ' +
    'incomplete, tampered-cover, and unused-step traces return null');
  console.log('PASS common proof writer: group colors, clue badges, target letter, line boxes, and dot diagrams verified');
  return { original, promoted };
}

if (require.main === module) main();

module.exports = { main, checkFixture, dotCounts };
