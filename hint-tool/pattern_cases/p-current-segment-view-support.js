'use strict';

/*
 * Narrow portable acceptance for the refined derived-count [P] segment view.
 *
 * Both positive fixtures enter the real default Prover.proveHint without
 * options, are replayed by the public certificate verifier, and then rendered
 * through the public Algebra hook with the actual input. The derived path
 * must reject a missing or tampered input. Legacy [P] chains keep their
 * existing compatibility boundary.
 */
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const Prover = require('../prover.js');
const Core = require('../proof_core.js');
const Certificate = require('../proof_certificate.js');
const P = require('../proof_p_segment_groups.js');
const View = require('../proof_p_segment_groups_view.js');
const Legacy = require('./p-segment-groups-view-support.js');
const Original = require('./p-current-segment-view-original.js');
const Promoted = require('./p-current-segment-view-promoted.js');

const clone = value => structuredClone(value);
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const stripHtml = value => String(value == null ? '' : value)
  .replace(/<[^>]*>/g, '');
const BANNED =
  /段分配|预算|名额|容量|坐标|算式|计数扣减|联立|反证|分类|假设|矛盾|份雷|枚举|undefined|NaN|\u0001|\u0002/iu;
const GROUP_ATOMS = [
  ['source', 'remainder'],
  ['p.segment-groups-exact', 'bool.p-empty-segment-safe'],
  ['count-fill'],
];
const RECORD_INDICES = [[0, 1], [2, 3], [4]];
const REFERENCES = [[], [1], [1, 2]];
const CASES = [
  {
    fixture: Original,
    name: 'original',
    clue: { cell: 19, value: 1 },
    total: 10,
    segments: [[24], [18, 13]],
    values: [0, 1],
    conclusions: [[13, 1], [18, 1], [22, 1]],
    titles: [
      '橙区至少有 1 颗雷',
      '橙区恰有一组雷，B为空',
      '金区全是雷',
    ],
    cardColors: [
      [[13, 'orange'], [18, 'orange'], [22, 'mint'], [24, 'mint']],
      [[13, 'orange'], [18, 'orange']],
      [[13, 'gold'], [18, 'gold'], [22, 'gold']],
    ],
    cardLetters: [
      [],
      [[24, 'B']],
      [[24, 'B']],
    ],
  },
  {
    fixture: Promoted,
    name: 'promoted',
    clue: { cell: 4, value: 2 },
    total: 4,
    segments: [[0], [2, 5, 8], [6]],
    values: [1, 1, 0],
    conclusions: [[2, 1], [5, 1], [8, 1]],
    titles: [
      '紫区至少有 1 颗雷',
      'B所在段、橙区各恰有一组雷，C为空',
      '金区全是雷',
    ],
    cardColors: [
      [[2, 'violet'], [5, 'violet'], [6, 'mint'], [8, 'mint']],
      [[2, 'orange'], [5, 'orange'], [8, 'orange']],
      [[2, 'gold'], [5, 'gold'], [8, 'gold']],
    ],
    cardLetters: [
      [],
      [[0, 'B'], [2, 'A'], [5, 'D'], [6, 'C']],
      [[6, 'C']],
    ],
  },
];

function sortedEntries(map) {
  return [...map].sort((a, b) => a[0] - b[0]);
}

function htmlParts(html, expected) {
  const parts = html.split(/(?=<div\b[^>]*\bdata-proof-number=)/)
    .filter(part => /^<div\b[^>]*\bdata-proof-number=/.test(part));
  assert.equal(parts.length, expected, '公共 HTML 的图卡数量必须一致');
  return parts;
}

function figureStates(part, N) {
  const values = new Map();
  for (const match of part.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const cell = (Number(match[2]) - 1) * N + Number(match[3]) - 1;
    const classes = match[1].split(/\s+/);
    const value = classes.includes('mine') || classes.includes('flag') ? 1
      : classes.includes('safe') || classes.includes('q') ||
        classes.includes('known') || classes.includes('hl') ? 0
        : classes.includes('blank') ? -1 : undefined;
    assert.notEqual(value, undefined, '未知的公共棋盘样式：' + match[1]);
    assert.equal(values.has(cell), false, '同一图卡不能重复画同一格');
    values.set(cell, value);
  }
  assert.equal(values.size, N * N, '公共 HTML 必须画全盘');
  return Array.from({ length: N * N }, (_, cell) => values.get(cell));
}

function externalPremises(entries) {
  const owned = new Set();
  for (const entry of entries)
    for (const fact of entry.facts)
      owned.add(JSON.stringify([fact.kind, fact.scope, fact.id]));
  const output = [], seen = new Set();
  for (const entry of entries) {
    for (const ref of entry.refs) {
      if (!ref || !['prop', 'bound'].includes(ref.kind)) continue;
      const key = JSON.stringify([ref.kind, ref.scope, ref.id]);
      if (owned.has(key) || seen.has(key)) continue;
      seen.add(key);
      output.push({ kind: ref.kind, scope: ref.scope, id: ref.id });
    }
  }
  return output;
}

function changedCells(entry) {
  const output = [];
  for (let cell = 0; cell < entry.after.length; cell++)
    if (entry.after[cell] !== entry.before[cell])
      output.push({ cell, val: entry.after[cell] });
  return output;
}

function rejects(proof, trace, input, label) {
  assert.equal(View.readReplay(proof, trace), null, label + ': readReplay');
  assert.equal(View.analyze(proof, trace), null, label + ': analyze');
  assert.equal(View.render(proof, trace, { input }), null, label + ': render');
  assert.equal(View.html(proof, trace, { input }), '', label + ': html');
  assert.equal(View.text(proof, trace, { input }), '', label + ': text');
}

function buildPublicDocument(proof, input, title) {
  const root = path.resolve(__dirname, '..');
  const indexHtml = fs.readFileSync(path.join(root, 'index.html'), 'utf8');
  const styles = [...indexHtml.matchAll(/<style>([\s\S]*?)<\/style>/g)]
    .map(match => match[1]);
  assert(styles.length >= 1, '真实 index.html 缺少 CSS');
  const linked = ['review.css', 'theme.css', 'paper.css'].map(name => {
    const file = path.join(root, name);
    return fs.existsSync(file)
      ? `/* ${name} */\n` + fs.readFileSync(file, 'utf8') : '';
  }).filter(Boolean);
  const fragment = Prover.renderProofHtml(clone(proof), clone(input));
  assert(fragment.includes('class="phtml"') &&
    (fragment.match(/p-segment-groups-card/g) || []).length === 3,
  '公共 HTML 必须来自真实 P.render 入口并含三卡');
  return '<!DOCTYPE html>\n<html lang="zh-CN" data-theme="dark">\n' +
    '<head>\n<meta charset="utf-8">\n' +
    '<meta name="viewport" content="width=device-width, initial-scale=1">\n' +
    `<title>${title}</title>\n<style>\n${styles.join('\n')}\n</style>\n` +
    `<style>\n${linked.join('\n')}\n</style>\n</head>\n<body>\n` +
    `<main class="wrap"><div class="proof-output">\n${fragment}\n` +
    '</div></main>\n</body>\n</html>\n';
}

function checkFixture(meta) {
  const { fixture, name, clue, total, segments, values, conclusions } = meta;
  const input = fixture.input;
  const inputBefore = clone(input);
  assert.deepEqual(Object.keys(input).sort(),
    ['N', 'evidence', 'p', 'rows', 'target', 'total']);
  assert.equal(input.p, true);
  assert.equal(input.total, total);
  assert.deepEqual(input.evidence, [
    { kind: 'clue', cell: clue.cell, value: clue.value, p: true },
    { kind: 'total', value: total },
  ], name + ': 最小 evidence 不得扩大或重排');
  assert.equal(sha256(JSON.stringify(input)), fixture.inputSha256,
    name + ': portfolio input hash 不符');

  const result = Prover.proveHint(clone(input));
  assert.equal(result.ok, true, name + ': 默认生产入口失败：' + (result.error || ''));
  assert.deepEqual(input, inputBefore, name + ': 生产入口不得改写 input');
  const proof = result.proof, proofBefore = clone(proof);
  assert.equal(proof.version, 2, name + ': 必须返回 v2 证明');
  assert.equal(proof.mode, 'direct', name + ': 必须返回直接证明');
  assert.equal(proof.p, true, name + ': 必须处于 [P] 模式');
  assert.equal(proof.total, total, name + ': total 必须等于原始 evidence 的 total');
  assert.deepEqual(proof.clues, [{ cell: clue.cell, value: clue.value }],
    name + ': proof clues 必须只含原始最小线索证据');
  assert.deepEqual(proof.rows, input.rows);
  assert.deepEqual(proof.target, fixture.expectedTarget);
  assert.deepEqual(proof.facts, Array.from(Core.parseRows(input.N, input.rows)));

  const ops = proof.root.steps.map(step => step.op || step.rule?.type);
  assert.deepEqual(ops, fixture.expectedOps, name + ': 默认生产证书链不符');
  assert.deepEqual(ops, GROUP_ATOMS.flat());
  const checked = Certificate.verifyProof(clone(proof));
  assert.equal(checked.ok, true, name + ': 公共证书重放失败：' +
    (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert.equal(trace.status, 'proved');
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(trace.assumptions, []);
  assert(trace.children === undefined || trace.children.length === 0);
  assert.deepEqual(trace.steps.map(entry =>
    entry.step.op || entry.step.rule?.type), GROUP_ATOMS.flat());
  for (const entry of trace.steps) {
    assert.equal(entry.scope, 'root');
    assert.equal(entry.version, 2);
    assert.equal(entry.trust, 'atomic');
    assert.equal(entry.children.length, 0);
  }
  assert.equal(trace.steps[0].provider, 'count');
  assert.equal(trace.steps[1].provider, 'count');
  assert.equal(trace.steps[0].variant, 'source');
  assert.equal(trace.steps[1].variant, 'remainder');
  assert.equal(trace.steps[2].provider, 'composition');
  assert.equal(trace.steps[3].provider, 'composition');
  assert.equal(trace.steps[4].provider, 'count');
  assert.equal(trace.steps[4].variant, 'count-fill');

  const replay = View.readReplay(proof, trace);
  assert(replay, name + ': 完整公共 trace 应被严格读取');
  assert.equal(replay.scope, 'root');
  assert.equal(replay.entries.length, 5);
  assert.equal(replay.N, input.N);
  assert.deepEqual(replay.initial, Array.from(Core.parseRows(input.N, input.rows)));

  const analysis = View.analyze(proof, trace);
  assert(analysis, name + ': 应识别完整的派生计数 P 链');
  assert.equal(analysis.derivedPrefix, true);
  assert.deepEqual(analysis.clue, clue);
  assert.deepEqual(analysis.prefix.map(item => item.ruleType),
    ['source', 'remainder']);
  assert.deepEqual(analysis.suffix.map(item => item.ruleType), ['count-fill']);
  assert.deepEqual(analysis.segments.map(segment => segment.cells), segments,
    name + ': 已知空格切开的环段不符');
  assert.deepEqual(analysis.segments.map(segment => segment.value), values,
    name + ': 每段连续雷组数不符');
  assert.deepEqual(analysis.segments.map(segment => segment.occupied),
    values.map(value => value === 1));
  assert.equal(analysis.consumerOp, P.OP_EMPTY);
  assert.deepEqual(analysis.conclusions.map(item => [item.cell, item.val]),
    conclusions, name + ': 目标结论不符');
  const derivedSegments = analysis.segments.filter(segment =>
    segment.basis?.kind === 'derived');
  assert(derivedSegments.length >= 1, name + ': 必须使用 derived count 输入');
  for (const segment of derivedSegments) {
    assert.equal(segment.basis.producerIndex, 1,
      name + ': derived count 必须来自 remainder 步骤');
    assert.equal(segment.basis.remaining, 1);
    assert(segment.basis.cells.every(cell => segment.cells.includes(cell)),
      name + ': derived bound 必须完全落在目标段内');
  }
  const rawTotalBound = analysis.prefix[0].bound;
  assert.equal(analysis.prefix[0].ruleType, 'source');
  assert.equal(analysis.prefix[1].ruleType, 'remainder');
  assert.equal(analysis.segments.some(segment =>
    rawTotalBound.cells.every(cell => segment.cells.includes(cell))), false,
  name + ': 原始 total bound 横跨多段，必须靠 remainder 才能给单段定组');

  assert.deepEqual([...View.OPS], [
    P.OP_MINE_SOURCE, P.OP_SEGMENTS, P.OP_EMPTY, P.OP_FILL,
  ]);
  for (const op of View.OPS) assert.equal(View.handles(op), true);
  for (const op of ['count.source', 'count-fill', 'count.remainder',
    'unknown.operator']) assert.equal(View.handles(op), false);

  // Derived path requires the actual input; the legacy path stays compatible.
  assert.equal(View.render(proof, trace), null,
    name + ': 缺少 input 的派生路径必须拒绝');
  assert.equal(View.render(proof, trace, {}), null,
    name + ': 空 options 的派生路径必须拒绝');
  assert.equal(View.html(proof, trace), '',
    name + ': 缺少 input 时 html 必须为空');
  assert.equal(View.text(proof, trace), '',
    name + ': 缺少 input 时 text 必须为空');

  const shown = View.render(proof, trace, { input });
  assert(shown, name + ': 真实 input 下 View 渲染失败');
  assert.equal(shown.inputBound, true, name + ': 必须标记 inputBound');
  assert.equal(shown.analysis.inputBound, true,
    name + ': analysis 必须标记 inputBound');
  assert.deepEqual(shown.recordIndices, RECORD_INDICES);
  assert.equal(shown.cards.length, 3);
  assert(shown.cards.length <= 10, name + ': 图卡数应控制在 10 张以内');
  assert.deepEqual(shown.items.map(item =>
    item.entries.map(entry => entry.index)), RECORD_INDICES);

  const htmlPartList = htmlParts(shown.html, shown.cards.length);
  for (let index = 0; index < shown.cards.length; index++) {
    const card = shown.cards[index];
    const groupEntries = RECORD_INDICES[index].map(i => trace.steps[i]);
    const firstEntry = groupEntries[0];
    const lastEntry = groupEntries[groupEntries.length - 1];
    assert.equal(card.number, index + 1);
    assert.equal(card.scope, 'root');
    assert.equal(card.role, 'derive');
    assert.equal(stripHtml(card.title).trim(), meta.titles[index],
      name + ': 第 ' + (index + 1) + ' 张标题不符');
    assert.equal(/[?？]\s*$/.test(stripHtml(card.title)), false,
      name + ': 标题必须直接写结论');
    assert.equal(BANNED.test(stripHtml(card.title) + stripHtml(card.text) +
      stripHtml(card.figureCaption)), false,
    name + ': 图卡含禁用措辞：' + stripHtml(card.title + card.text));
    assert.deepEqual(card.before, firstEntry.before);
    assert.deepEqual(card.after, lastEntry.after);
    assert.deepEqual(shown.before[index], firstEntry.before);
    assert.deepEqual(shown.after[index], lastEntry.after);
    assert.deepEqual(card.recordIndices, RECORD_INDICES[index]);
    assert.equal(card.proof.number, index + 1);
    assert.equal(card.proof.scope, 'root');
    assert.equal(card.proof.role, 'derive');
    assert.deepEqual(card.proof.atoms, GROUP_ATOMS[index]);
    assert.deepEqual(card.proof.recordIndices, RECORD_INDICES[index]);
    assert.deepEqual(card.proof.conclusions,
      groupEntries.flatMap(entry => entry.facts.map(fact => ({
        kind: fact.kind, scope: fact.scope, id: fact.id,
      }))));
    assert.deepEqual(card.proof.assignments,
      groupEntries.flatMap(changedCells));
    assert.deepEqual(card.proof.premises, externalPremises(groupEntries));
    assert.deepEqual(card.proof.cardReferences, REFERENCES[index]);
    assert.deepEqual(sortedEntries(card.opts.regionColors),
      meta.cardColors[index], name + ': 第 ' + (index + 1) + ' 张色区不符');
    assert.deepEqual(sortedEntries(card.opts.letters),
      meta.cardLetters[index], name + ': 第 ' + (index + 1) + ' 张字母不符');
    assert.deepEqual(sortedEntries(card.opts.clueBadges),
      index === 1 ? [[clue.cell, '①']] : [],
      name + ': 线索圈号位置不符');
    for (const cell of card.opts.clueBadges.keys())
      assert.equal(cell, clue.cell, name + ': 不得引用证据外线索');
    assert.deepEqual(figureStates(htmlPartList[index], input.N), card.after,
      name + ': 第 ' + (index + 1) + ' 张 HTML 盘面必须等于该卡 after');
    for (const match of stripHtml(card.text).matchAll(/由第 (\d+) 张图卡/g)) {
      const number = Number(match[1]);
      assert(number >= 1 && number < card.number,
        name + ': 图卡正文只能引用更早的已有图卡：' + match[0]);
    }
  }
  assert.deepEqual(shown.cards.flatMap(card => card.proof.conclusions),
    trace.steps.flatMap(entry => entry.facts.map(fact => ({
      kind: fact.kind, scope: fact.scope, id: fact.id,
    }))), name + ': 所有发布事实必须按序覆盖一次');
  assert.deepEqual(shown.cards.flatMap(card => card.proof.assignments),
    trace.steps.flatMap(changedCells),
    name + ': 所有雷空结论必须按序覆盖一次');
  assert.equal(shown.cards[0].before[input.target.cell], Core.UNK);
  assert.equal(shown.cards[0].after[input.target.cell], Core.UNK,
    name + ': 第 1 卡不得提前确定目标');
  assert.equal(shown.cards[1].after[input.target.cell], Core.UNK,
    name + ': 第 2 卡不得提前确定目标');
  assert.equal(shown.cards.at(-1).after[input.target.cell],
    input.target.value, name + ': 最后一张必须推出目标');
  assert.deepEqual(shown.cards.at(-1).after, trace.after);

  const firstText = stripHtml(shown.cards[0].text);
  assert(firstText.includes(`全盘共有 ${total} 颗雷`));
  assert(firstText.includes('面旗'));
  assert(firstText.includes('恰有 3 颗雷'));
  assert(firstText.includes('至多放 2 颗雷'));
  assert.equal((firstText.match(/至少还有 1 颗雷/g) || []).length, 1,
    name + ': 合卡正文不得重复收束同一结论');
  assert.equal(firstText.includes('由第 1 张图卡'), false,
    name + ': 第 1 卡不得引用自身');
  const secondText = stripHtml(shown.cards[1].text);
  const proposition =
    '在 [P] 中，已知空格和盘外位置把线索的八邻环切成若干条分离段，' +
    '每个切口两侧的雷组互不相连，所以整圈的连续雷组数就是各段连续雷组数相加的结果。';
  assert(secondText.startsWith(proposition),
    name + ': 段组卡必须先写一句通用命题');
  const CN = ['零', '一', '两', '三', '四'];
  assert(secondText.includes(`线索 ①的读数是${CN[clue.value]}组连续雷`));
  assert(secondText.includes(`${segments.length} 条分离段`));
  assert(secondText.includes('没有连续雷组，也就没有任何雷'));
  assert(secondText.includes('恰有一组连续雷'));
  assert.equal(secondText.includes('线索 线索'), false,
    name + ': 不得重复“线索”');
  if (name === 'promoted') {
    assert(secondText.includes('第 1 张图卡中紫区标出的 2 格'));
    assert(secondText.includes('本卡标为 A、D，都仍未定'));
    assert(secondText.includes('全在这段里'));
    assert(secondText.includes('B是雷，并且单独成段'));
    assert(secondText.includes('C没有连续雷组，也就没有任何雷，所以C为空'));
    assert.equal(secondText.includes('其中紫区'), false,
      name + ': 第 2 卡不得把上一卡紫区说成本卡色区');
    assert.equal(Object.values(Object.fromEntries(
      sortedEntries(shown.cards[1].opts.regionColors))).includes('violet'), false,
    name + ': 第 2 卡不得出现紫区色块');
    for (const cell of [2, 5, 8]) {
      assert.equal(shown.cards[1].after[cell], Core.UNK,
        name + ': 橙区三格在第 2 卡必须仍未定');
      assert.equal(shown.cards[1].opts.regionColors.get(cell), 'orange',
        name + ': 整三格段必须保持橙色');
    }
    assert.equal(shown.cards[1].opts.letters.get(2), 'A');
    assert.equal(shown.cards[1].opts.letters.get(5), 'D');
  } else {
    assert(secondText.includes('由第 1 张图卡，这段里至少有 1 颗雷'));
    assert(secondText.includes('所以橙区恰有一组连续雷'));
    assert(secondText.includes('B没有连续雷组，也就没有任何雷，所以B为空'));
  }
  assert.equal(secondText.includes('由第 2 张图卡'), false,
    name + ': 第 2 卡不得引用自身');
  assert.equal(secondText.includes('第 3 张图卡'), false,
    name + ': 第 2 卡不得引用未来卡');
  const thirdText = stripHtml(shown.cards[2].text);
  assert(thirdText.includes('由第 1 张图卡，那 4 格恰有 3 颗雷'));
  assert(thirdText.includes(
    `由第 2 张图卡，${name === 'promoted' ? 'C' : 'B'}已经为空`));
  assert(thirdText.includes('这里用的是雷的颗数，不是 [P] 的连续雷组数'));
  assert(thirdText.includes('剩下的 3 个未知格正好要放下 3 颗雷'));
  assert(thirdText.includes('全是雷'));
  assert.equal(thirdText.includes('由第 3 张图卡'), false,
    name + ': 第 3 卡不得引用自身');
  assert.equal(/(?:第 4|第 5) 张图卡/.test(thirdText), false,
    name + ': 不得引用不存在的图卡');
  assert.equal((shown.html.match(/p-segment-groups-card/g) || []).length >= 3,
    true);
  assert.equal(BANNED.test(stripHtml(shown.html)), false);
  assert.equal(BANNED.test(shown.text), false);

  const publicText = Prover.renderProofText(clone(proof), clone(input));
  const publicHtml = Prover.renderProofHtml(clone(proof), clone(input));
  assert.equal(publicText.includes('尚未支持'), false,
    name + ': 公共 Text 不得再报尚未支持');
  assert.equal(publicHtml.includes('尚未支持'), false,
    name + ': 公共 Html 不得再报尚未支持');
  assert(publicText.includes(shown.text),
    name + ': 公共 Text 必须包含完整 View 文本');
  assert.equal(publicText.includes('第 4 步'), false,
    name + ': 公共 Text 应为三卡');
  assert.equal(publicText.includes('第 3 步'), true);
  assert.equal(BANNED.test(stripHtml(publicHtml)), false);
  const publicParts = htmlParts(publicHtml, shown.cards.length);
  for (let index = 0; index < shown.cards.length; index++)
    assert.deepEqual(figureStates(publicParts[index], input.N),
      shown.cards[index].after,
      name + ': 公共 HTML 第 ' + (index + 1) + ' 张盘面不符');
  const documentHtml = buildPublicDocument(proof, input,
    fixture.id + ' · 公共 [P] 三卡');
  assert(documentHtml.includes('charset="utf-8"'));
  assert(documentHtml.includes('<style>') && documentHtml.includes('.phtml'));
  assert(documentHtml.includes('.wr-violet'));
  assert(documentHtml.includes('p-segment-groups-card'));
  assert(documentHtml.includes(publicHtml));
  assert.equal(/\u0001|\u0002/.test(documentHtml), false);
  assert.deepEqual(proof, proofBefore, name + ': 渲染不得改写 proof');

  // Missing or tampered input must be rejected on the derived path.
  assert.equal(View.render(proof, trace, { input: null }), null);
  assert.equal(View.render(proof, trace, { input: clone(input).evidence }), null);
  assert.throws(() => Prover.renderProofText(clone(proof)),
    /尚未支持|p\.segment-groups-exact/,
    name + ': 公共入口缺少 input 时必须拒绝派生路径');
  const badInputs = [
    ['额外 clue 证据', (() => {
      const value = clone(input);
      value.evidence.push({ kind: 'clue', cell: 0, value: 0, p: true });
      return value;
    })()],
    ['删除 clue 证据', (() => {
      const value = clone(input);
      value.evidence = value.evidence.filter(item => item.kind !== 'clue');
      return value;
    })()],
    ['total 不一致', { ...clone(input), total: total + 1 }],
    ['删除 total 证据', (() => {
      const value = clone(input);
      value.evidence = value.evidence.filter(item => item.kind !== 'total');
      value.total = null;
      return value;
    })()],
    ['额外 input 字段', { ...clone(input), extra: true }],
    ['改动 target', { ...clone(input), target: { cell: 0, value: 0 } }],
    ['改动 rows', { ...clone(input), rows: input.rows.map((row, index) =>
      index === 0 ? row.replace('F', '?') : row) }],
    ['改动 clue 值', (() => {
      const value = clone(input);
      value.evidence[0].value += 1;
      return value;
    })()],
  ];
  for (const [label, badInput] of badInputs) {
    assert.equal(View.render(proof, trace, { input: badInput }), null,
      name + ': 篡改 input 应被拒绝：' + label);
    assert.throws(() => Prover.renderProofText(clone(proof), badInput),
      /尚未支持|p\.segment-groups-exact/,
      name + ': 公共入口篡改 input 应拒绝：' + label);
  }

  // Production minimal evidence: removing either original evidence item makes
  // the same default entry fail, so no extra clue or total was added.
  for (const kind of ['clue', 'total']) {
    const reduced = clone(input);
    reduced.evidence = reduced.evidence.filter(item => item.kind !== kind);
    if (kind === 'total') delete reduced.total;
    const failed = Prover.proveHint(reduced);
    assert.equal(failed.ok, false,
      name + ': 去掉 ' + kind + ' 证据后默认入口不应再成功');
  }

  return { fixture, proof, trace, replay, analysis, shown,
    publicText, publicHtml, documentHtml, input };
}

function rejectDerivedTampering(result) {
  const { fixture, proof, trace, input } = result;
  const failures = [
    ['截断 trace', value => { value.steps.pop(); }],
    ['错误 step scope', value => { value.steps[0].scope = 'root/unit'; }],
    ['删一条 read', value => { value.steps[0].reads.pop(); }],
    ['改一步 after', value => {
      value.steps[2].after[0] = value.steps[2].after[0] === Core.UNK
        ? Core.SAFE : Core.UNK;
    }],
    ['改 count-fill 结论', value => {
      value.steps[4].step.conclusions[0].val =
        value.steps[4].step.conclusions[0].val === Core.MINE
          ? Core.SAFE : Core.MINE;
    }],
    ['改 bound facts', value => { value.steps[1].facts[0].content.value = 2; }],
    ['改 remainder ref', value => { value.steps[1].refs[0].id = 9; }],
    ['改 P premise', value => { value.steps[2].premises[0].fact.value = 2; }],
    ['附加重复步骤', value => { value.steps.push(clone(value.steps[4])); }],
  ];
  for (const [label, mutate] of failures) {
    const bad = clone(trace);
    mutate(bad);
    rejects(proof, bad, input, fixture.id + ' ' + label);
  }
  const proofFailures = [
    ['改 total', value => { value.total += 1; }],
    ['删 total', value => { value.total = null; }],
    ['改不支持 bound rule', value => { value.root.steps[0].rule.type = 'project'; }],
    ['改不支持 derive rule', value => { value.root.steps[4].rule.type = 'clue-unit'; }],
    ['删中间步骤', value => { value.root.steps.splice(1, 1); }],
    ['改 P 段组 claim', value => {
      const claims = value.root.steps[2].claims;
      const target = claims.find(claim =>
        claim.prop.body.value === 1 && claim.prop.body.cells.length > 1) ||
        claims.at(-1);
      target.prop.body.value = target.prop.body.value === 1 ? 0 : 1;
    }],
    ['改 P 排空 claim', value => {
      value.root.steps[3].claims[0].prop.body.val = 1;
    }],
  ];
  for (const [label, mutate] of proofFailures) {
    const bad = clone(proof);
    mutate(bad);
    rejects(bad, trace, input, fixture.id + ' ' + label);
  }

  // A valid extra unused bound accepted by Certificate must still be refused:
  // directGoalSteps covers five steps while the supplied trace has six.
  const extra = clone(proof);
  const steps = extra.root.steps;
  const extraStep = {
    kind: 'bound',
    id: 2,
    bound: { cells: [fixture.input.target.cell], side: 'max', value: 1 },
    rule: { type: 'source', from: [{ kind: 'capacity', cells: [fixture.input.target.cell] }] },
  };
  const remainder = steps[1];
  steps.splice(1, 0, extraStep);
  remainder.id = 3;
  steps[3].premises[0].id = 3;
  const checked = Certificate.verifyProof(clone(extra));
  assert.equal(checked.ok, true,
    fixture.id + ': 附加未使用合法 bound 的证书应仍被公共校验器接受：' +
    (checked.errors || []).join('；'));
  assert.equal(checked.trace.steps.length, 6);
  assert.equal(Certificate.directGoalSteps(checked.trace, extra.target).length, 5);
  rejects(extra, checked.trace, input, fixture.id + ' 额外未使用 bound');
}

function checkLegacyPreserved() {
  const results = new Map();
  for (const fixture of Legacy.FIXTURES)
    results.set(fixture.name, Legacy.checkFixture(fixture));
  const original = results.get('r7 original');
  Legacy.rejectBadTraces(original);
  Legacy.rejectExtraAndUnsupported(original);
  Legacy.checkZeroCopyRegression();
  Legacy.checkStandaloneModule();
  console.log('PASS legacy [P] legal cases, P0 zero copy, strict rejects and UMD preserved');
}

function checkWiki(results) {
  const wikiPath = path.resolve(__dirname, '../proof-wiki.html');
  assert.equal(fs.existsSync(wikiPath), true, '缺少实际 proof-wiki.html');
  const wiki = fs.readFileSync(wikiPath, 'utf8');
  assert(wiki.includes('href="#p-segment-group-budget"'));
  assert(wiki.includes('id="p-segment-group-budget"'));
  assert(wiki.includes('href="#p-segment-group-between-flags"'));
  assert(wiki.includes('id="p-segment-group-between-flags"'));
  assert(wiki.includes('被雷占用的分离段各恰有一组雷'));
  assert(wiki.includes('同一段恰有一组雷时两雷之间全为雷'));
  for (const result of results) {
    assert(result.shown.html.includes('proof-wiki.html#p-segment-group-budget'));
    assert(result.publicHtml.includes('proof-wiki.html#p-segment-group-budget'));
  }
  console.log('PASS existing Wiki entry proof-wiki.html: visible TOC, ' +
    'both P anchors, view and public links');
  const snapshotFragment = path.resolve(__dirname,
    '../../docs/p-segment-groups-wiki-fragment.html');
  let snapshotStatus = 'SKIP', auxiliaryStatus = 'SKIP';
  if (fs.existsSync(snapshotFragment)) {
    Legacy.checkWikiFragment(snapshotFragment);
    snapshotStatus = 'PASS';
    console.log('PASS snapshot Wiki fragment via existing checkWikiFragment');
  } else {
    console.log('SKIP snapshot Wiki fragment: docs/p-segment-groups-wiki-fragment.html ' +
      'absent; snapshot fragment acceptance incomplete');
  }
  const mainFragment =
    '/home/cgf/文档/GitHub/14msv-hint-tool-proof-scan/docs/p-segment-groups-wiki-fragment.html';
  if (snapshotStatus !== 'PASS' && fs.existsSync(mainFragment)) {
    Legacy.checkWikiFragment(mainFragment);
    auxiliaryStatus = 'PASS';
    console.log('PASS auxiliary existing main-repo Wiki fragment via existing ' +
      'checkWikiFragment (not the snapshot fragment)');
  } else if (snapshotStatus !== 'PASS') {
    console.log('SKIP auxiliary main-repo Wiki fragment absent');
  }
  return { snapshotStatus, auxiliaryStatus };
}

function main() {
  assert.equal(sha256(JSON.stringify(Original.input)), Original.inputSha256);
  assert.equal(sha256(JSON.stringify(Promoted.input)), Promoted.inputSha256);
  const results = CASES.map(meta => {
    const result = checkFixture(meta);
    console.log(`PASS ${meta.name}: default P.proveHint → complete replay → ` +
      `${result.shown.cards.length} Writer cards [${result.shown.cards.map(card =>
        stripHtml(card.title)).join(' → ')}]`);
    return result;
  });
  for (const result of results) rejectDerivedTampering(result);
  checkLegacyPreserved();
  const wiki = checkWiki(results);
  console.log('PASS core derived-count [P] segment view: 3 cards for both fixtures, ' +
    'forced real input binding, minimal evidence, derived remainder, ' +
    'full trace/claim/assignment coverage, public Text/HTML and tamper rejection');
  if (wiki.snapshotStatus !== 'PASS') {
    console.log('RESULT: core PASS; snapshot Wiki fragment SKIP ' +
      '(auxiliary main-repo fragment ' + wiki.auxiliaryStatus + '); ' +
      'not all acceptance items PASS');
  } else {
    console.log('RESULT: core PASS; snapshot Wiki fragment PASS');
  }
  return results;
}

if (require.main === module) main();

module.exports = {
  Original,
  Promoted,
  CASES,
  checkFixture,
  rejectDerivedTampering,
  checkLegacyPreserved,
  checkWiki,
  buildPublicDocument,
  main,
};
