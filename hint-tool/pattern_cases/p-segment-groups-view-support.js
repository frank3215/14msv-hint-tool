'use strict';

/*
 * Independent acceptance for the [P] segment-group view.
 *
 * The four fixture certificates are found through the real default
 * Prover.proveHint entry without options, replayed by the public certificate
 * verifier, then read and rendered from the complete no-assumption trace.
 * A separate P-zero copy regression uses the production registry generators
 * only to exercise the renderer when default search keeps its native
 * zero-safe proof; it is not a new default-search or math-generalization case.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { isDeepStrictEqual } = require('node:util');
const Prover = require('../prover.js');
const Certificate = require('../proof_certificate.js');
const Composition = require('../proof_composition.js');
const Core = require('../proof_core.js');
const P = require('../proof_p_segment_groups.js');
const View = require('../proof_p_segment_groups_view.js');

const stripHtml = value => String(value == null ? '' : value)
  .replace(/<[^>]*>/g, '');
const BANNED =
  /段分配|预算|名额|容量|坐标|算式|份雷|计数扣减|联立|反证|分类|假设|矛盾|undefined|NaN/iu;
const CN = Object.freeze({ 1: '一', 2: '两' });
const REGION_NAMES = Object.freeze({
  blue: '蓝区', orange: '橙区', violet: '紫区', mint: '青区',
  rose: '粉区', gold: '金区', indigo: '靛区', lime: '绿区',
});

const R5_ORIGINAL = {
  N: 5,
  rows: ['...11', '1.2..', '.2.2F', '...F3', '1..?F'],
  target: { cell: 2, value: 0 },
  evidence: [
    { kind: 'clue', cell: 3, value: 1, p: true },
    { kind: 'clue', cell: 4, value: 1, p: true },
  ],
  p: true,
};
const R5_PROMOTED = {
  N: 3,
  rows: ['?F.', '.2.', '?F?'],
  target: { cell: 3, value: 0 },
  evidence: [{ kind: 'clue', cell: 4, value: 2, p: true }],
  p: true,
};
const R7_ORIGINAL = {
  N: 5,
  rows: ['..211', '1.2F.', '.2.2F', '...F3', '1..?F'],
  target: { cell: 9, value: 1 },
  evidence: [{ kind: 'clue', cell: 13, value: 2, p: true }],
  p: true,
};
const R7_PROMOTED = {
  N: 3,
  rows: ['?F.', '.1.', '..F'],
  target: { cell: 2, value: 1 },
  evidence: [{ kind: 'clue', cell: 4, value: 1, p: true }],
  p: true,
};

const FIXTURES = Object.freeze([
  {
    name: 'r5 original',
    input: R5_ORIGINAL,
    ops: [P.OP_MINE_SOURCE, P.OP_SEGMENTS, P.OP_EMPTY],
    clue: { cell: 3, value: 1 },
    segments: [[9, 8], [2]],
    values: [1, 0],
    conclusions: [[2, 0]],
    source: true,
    cardIndices: [[0, 1, 2]],
    firstTitle: 'A为空',
    finalTitle: 'A为空',
  },
  {
    name: 'r5 promoted',
    input: R5_PROMOTED,
    ops: [P.OP_SEGMENTS, P.OP_EMPTY],
    clue: { cell: 4, value: 2 },
    segments: [[1, 2, 5], [7], [3]],
    values: [1, 1, 0],
    conclusions: [[3, 0]],
    source: false,
    cardIndices: [[0, 1]],
    firstTitle: 'A为空',
    finalTitle: 'A为空',
  },
  {
    name: 'r7 original',
    input: R7_ORIGINAL,
    ops: [P.OP_SEGMENTS, P.OP_FILL],
    clue: { cell: 13, value: 2 },
    segments: [[8, 9, 14], [18, 17, 12]],
    values: [1, 1],
    conclusions: [[9, 1]],
    source: false,
    cardIndices: [[0], [1]],
    firstTitle: '蓝区、橙区各恰有一组雷',
    finalTitle: 'A是雷',
  },
  {
    name: 'r7 promoted',
    input: R7_PROMOTED,
    ops: [P.OP_SEGMENTS, P.OP_FILL],
    clue: { cell: 4, value: 1 },
    segments: [[1, 2, 5, 8, 7, 6, 3]],
    values: [1],
    conclusions: [[2, 1], [5, 1]],
    source: false,
    cardIndices: [[0], [1]],
    firstTitle: '蓝区恰有一组雷',
    finalTitle: '金区全是雷',
  },
]);

const clone = value => structuredClone(value);
const state = value => Array.from(value);
const refOf = fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id });
const refKey = ref => JSON.stringify([ref?.kind, ref?.scope, ref?.id]);

function prove(input, label) {
  // Final acceptance uses the real public default with no options/registry.
  const result = Prover.proveHint(clone(input));
  assert.equal(result.ok, true, label + ': ' + (result.error || '无证明'));
  assert.equal(result.proof?.version, 2, label + ': 必须返回 v2 证明');
  assert.equal(result.proof?.mode, 'direct', label + ': 必须返回直接证明');
  assert.equal(result.proof?.p, true, label + ': 证明必须处于 [P] 模式');
  assert.equal(result.proof?.total, null, label + ': 不得引入全盘总雷数');
  const checked = Certificate.verifyProof(clone(result.proof));
  assert.equal(checked.ok, true,
    label + ': 公共 Certificate 重放失败：' + (checked.errors || []).join('；'));
  assert.equal(checked.trace.status, 'proved', label + ': trace 必须已完成');
  assert.deepEqual(checked.trace.imports, [], label + ': 不得带 imports');
  assert.deepEqual(checked.trace.assumptions, [], label + ': 不得带 assumptions');
  assert(checked.trace.children === undefined ||
    checked.trace.children.length === 0, label + ': 不得带 children');
  return { proof: result.proof, trace: checked.trace };
}

function externalPremises(entries) {
  const owned = new Set(entries.flatMap(entry =>
    entry.facts.map(fact => refKey(refOf(fact)))));
  const output = [], seen = new Set();
  for (const entry of entries) {
    for (const ref of entry.refs) {
      const key = refKey(ref);
      if (owned.has(key) || seen.has(key)) continue;
      seen.add(key);
      output.push({ kind: ref.kind, scope: ref.scope, id: ref.id });
    }
  }
  return output;
}

function assertCardShape(card, label) {
  const plain = stripHtml(card.title);
  assert(plain, label + ': 标题不能为空');
  assert.equal(/[?？]\s*$/.test(plain), false,
    label + ': 标题必须直接写结论，不能写成问题');
  assert.equal(BANNED.test(
    stripHtml(card.title) + stripHtml(card.text) +
    stripHtml(card.figureCaption)), false,
  label + ': 图卡含禁用措辞：' + stripHtml(card.title + card.text));
  assert.equal(card.scope, 'root', label + ': 图卡必须属于 root 作用域');
  assert.equal(card.role, 'derive', label + ': 图卡必须是推导卡');
  assert.equal(typeof card.proof, 'object', label + ': 图卡缺少证明元数据');
  assert.deepEqual(card.proof.recordIndices, card.recordIndices,
    label + ': proof 与图卡记载的 recordIndices 必须一致');
}

function checkFixture(fixture) {
  const label = fixture.name;
  const { proof, trace } = prove(fixture.input, label);
  assert.deepEqual(proof.root.steps.map(step => step.op), fixture.ops,
    label + ': 默认生产证明没有使用预期原子链');
  assert.deepEqual(trace.steps.map(entry => entry.step.op), fixture.ops,
    label + ': trace 原子链与证书记载不符');
  for (const entry of trace.steps) {
    assert.equal(entry.scope, 'root', label + ': 每个重放步骤必须为 root');
    assert.equal(entry.provider, 'composition', label + ': 必须由公共组合器重放');
    assert.equal(entry.trust, 'atomic', label + ': 必须逐原子校验');
    assert.equal(entry.children.length, 0, label + ': 不得带子步骤');
  }

  for (const op of View.OPS) assert.equal(View.handles(op), true,
    label + ': 视图必须声明支持已实现原子 ' + op);

  const replay = View.readReplay(proof, trace);
  assert(replay, label + ': 完整公共 trace 应被严格读取');
  assert.equal(replay.scope, 'root');
  assert.equal(replay.entries.length, fixture.ops.length);
  assert.equal(replay.N, fixture.input.N);
  assert.deepEqual(state(replay.initial), state(Core.parseRows(
    fixture.input.N, fixture.input.rows)));

  const analysis = View.analyze(proof, trace);
  assert(analysis, label + ': 应识别完整 P 段组推导');
  assert.deepEqual(analysis.clue, fixture.clue);
  assert.equal(!!analysis.source, fixture.source,
    label + ': source 步骤识别错误');
  assert.equal(analysis.consumerOp, fixture.ops.at(-1));
  assert.deepEqual(analysis.segments.map(segment => segment.cells),
    fixture.segments, label + ': 环段切分必须按授权 P 环顺序');
  assert.deepEqual(analysis.segments.map(segment => segment.value),
    fixture.values, label + ': 每段恰一组/零组的分配不符');
  assert.equal(analysis.occupied.length,
    fixture.values.filter(value => value === 1).length);
  assert.equal(analysis.zeros.length,
    fixture.values.filter(value => value === 0).length);
  assert.deepEqual(analysis.conclusions.map(item => [item.cell, item.val]),
    fixture.conclusions, label + ': 目标结论格与值不符');
  assert.deepEqual(analysis.consumer.entry.facts.map(fact => ({
    cell: fact.content.body.cell, val: fact.content.body.val,
  })), fixture.conclusions.map(([cell, val]) => ({ cell, val })));

  const shown = View.render(proof, trace);
  assert(shown, label + ': 公共 writer 必须成功渲染完整 trace');
  assert.equal(shown.cards.length, fixture.cardIndices.length,
    label + ': 图卡数应与结论合并方式一致');
  const first = shown.cards[0], final = shown.cards.at(-1);
  const firstEntries = fixture.cardIndices[0].map(index => trace.steps[index]);
  const finalEntry = trace.steps.at(-1);

  assert.deepEqual(shown.recordIndices, fixture.cardIndices,
    label + ': 图卡必须按顺序完整且不重复覆盖每条 record');
  assert.deepEqual(shown.recordIndices.flat(), fixture.ops.map((_, index) => index),
    label + ': 不得漏掉或重复解释 trace 步骤');
  assert.deepEqual(shown.items.map(item => item.entries.map(entry => entry.index)),
    shown.recordIndices);

  for (const [index, card] of shown.cards.entries()) {
    assert.equal(card.number, index + 1);
    assertCardShape(card, label + ' card ' + (index + 1));
    assert(Array.isArray(shown.before[index]) && isDeepStrictEqual(
      state(card.before), state(shown.before[index])));
    assert(Array.isArray(shown.after[index]) && isDeepStrictEqual(
      state(card.after), state(shown.after[index])));
    assert.equal(card.proof.number, index + 1);
    assert.equal(card.proof.scope, 'root');
    assert.equal(card.proof.role, 'derive');
    assert(card.opts.clueBadges.has(analysis.clue.cell),
      label + ': 图卡必须标出 P 线索编号');
    assert(card.references.clues.includes(analysis.clue.cell),
      label + ': 图卡引用线索必须包含 P 线索');
    const entries = fixture.cardIndices[index].map(i => trace.steps[i]);
    assert.deepEqual(card.proof.atoms, entries.map(entry => entry.step.op),
      label + ': 图卡原子记录必须逐项等于覆盖步骤');
    assert.deepEqual(card.proof.conclusions,
      entries.flatMap(entry => entry.facts.map(refOf)),
      label + ': 图卡结论引用与覆盖步骤发布事实不符');
    assert.deepEqual(card.proof.premises, externalPremises(entries),
      label + ': 图卡外部前提必须逐项对应声明前提');
    assert.deepEqual(card.proof.cardReferences,
      index === 0 ? [] : [1],
      label + ': 图卡对前卡的引用记录不符');
  }

  assert.deepEqual(shown.cards.flatMap(card => card.proof.atoms), fixture.ops,
    label + ': 所有原子必须按 trace 恰好覆盖一次');
  assert.deepEqual(
    shown.cards.flatMap(card => card.proof.conclusions),
    trace.steps.flatMap(entry => entry.facts.map(refOf)),
    label + ': 所有发布事实必须恰好覆盖一次');
  assert.deepEqual(state(first.before), state(firstEntries[0].before));
  assert.deepEqual(state(first.before), state(trace.before),
    label + ': 首张卡 before 必须取最早步骤之前的状态');
  assert.deepEqual(state(final.after), state(trace.after),
    label + ': 末张卡 after 必须取最终步骤之后的状态');
  assert.equal(first.before[fixture.input.target.cell], Core.UNK,
    label + ': 目标格在首张卡之前必须尚未确定');
  assert.equal(final.after[fixture.input.target.cell], fixture.input.target.value,
    label + ': 最后一张卡必须推出目标格');
  if (shown.cards.length === 1) {
    assert.deepEqual(state(first.after), state(finalEntry.after));
    assert.equal(first.after[fixture.input.target.cell], fixture.input.target.value);
    assert.deepEqual(first.proof.premises, [],
      label + ': 单卡内部前提不应列为外部前提');
  } else {
    assert.deepEqual(state(first.after), state(analysis.allocation.after),
      label + ': 第一张卡 after 应停在段组分配之后');
    assert.deepEqual(state(final.before), state(finalEntry.before),
      label + ': 第二张卡 before 应取消费者之前');
    assert.deepEqual(state(final.after), state(finalEntry.after));
    assert.equal(first.after[fixture.input.target.cell], Core.UNK,
      label + ': 前提卡不能提前改写目标格');
    assert.equal(final.proof.premises.length, 1,
      label + ': 第二张卡必须引用第一张卡发布的中间事实');
  }

  assert.equal(stripHtml(first.title), fixture.firstTitle);
  assert.equal(stripHtml(final.title), fixture.finalTitle);
  const firstText = stripHtml(first.text);
  assert(firstText.includes('[P] 数字表示八邻环上有几组连续雷'),
    label + ': 前提卡必须说明 P 的数字含义');
  assert(firstText.includes('每一组雷至少有一颗雷'),
    label + ': 必须说明每组雷至少含一颗雷');
  assert(firstText.includes('已知空格和盘外位置会把环切开'),
    label + ': 前提卡必须说明环如何切段');
  assert(firstText.includes(
    `一共有${CN[fixture.clue.value]}组连续雷`),
  label + ': 前提卡必须按读数列出总雷组');
  for (const segment of analysis.occupied) {
    if (segment.basis.kind === 'known') {
      if (segment.cells.length === 1) {
        assert(first.opts.letters.has(segment.cells[0]),
          label + ': 单格段中的已知雷须用字母引用');
        assert(firstText.includes('是雷，并且单独成段，所以这段有一组雷'),
          label + ': 单格段的已知雷来源说明缺失');
      } else {
        assert(firstText.includes('里已经有雷，所以这段至少有一组雷'),
          label + ': 已知雷来源说明缺失');
      }
    } else {
      assert(firstText.includes('数到一组连续雷，所以它周围至少有一颗雷'),
        label + ': 来源说明必须交代线索的实际读数');
      assert(firstText.includes('未定格里至少有一颗雷'),
        label + ': 推导计数必须保证尚未确定的邻格中还有雷');
      assert(firstText.includes('这些未定格全落在'),
        label + ': 未补完整计数来源到段内的关系');
      assert(firstText.includes('所以这段至少有一组雷'),
        label + ': 必须说明有雷的段至少有一组雷');
    }
  }
  assert.equal(firstText.includes('非空邻格'), false,
    label + ': 不得用有歧义的“非空邻格”');
  if (fixture.source) {
    const sourceClue = analysis.source.entry.step.args.clue.cell;
    assert(first.opts.clueBadges.has(sourceClue),
      label + ': 合成卡必须标出第二条 P 线索编号');
    assert.equal(first.proof.atoms[0], P.OP_MINE_SOURCE);
  }
  if (fixture.clue.value === 1) {
    assert(firstText.includes('既然这一段已经保证有雷，它就已经满足全部雷组'));
    assert(firstText.includes('唯一的雷组就在这段里'));
    assert(firstText.includes('其余分离段没有雷组'));
  } else {
    assert(firstText.includes('已保证有雷的段已经分别占住一组'));
    assert(firstText.includes(`合计满足全部${CN[fixture.clue.value]}组连续雷`));
    assert(firstText.includes('各恰有一组连续雷'));
    assert(firstText.includes('其余分离段没有雷组'));
  }
  assert(first.text.includes(
    'href="proof-wiki.html#p-segment-group-budget"'),
  label + ': 前提卡必须链接到第一则 Wiki');

  const multiCellSegments = analysis.segments.filter(segment =>
    segment.cells.length > 1);
  for (const segment of multiCellSegments) {
    const colors = new Set(segment.cells.map(cell =>
      first.opts.regionColors.get(cell)));
    assert.equal(colors.size, 1,
      label + ': 同一条多格段必须使用同一色区');
    assert.equal([...colors][0], segment.color);
  }
  assert.equal(new Set(multiCellSegments.map(segment =>
    [...new Set(segment.cells.map(cell =>
      first.opts.regionColors.get(cell)))][0])).size,
  multiCellSegments.length, label + ': 不同多格段应使用不同色区');

  const cells = fixture.conclusions.map(([cell]) => cell);
  const finalText = stripHtml(final.text);
  if (cells.length === 1) {
    assert.equal(final.opts.letters.get(cells[0]), 'A',
      label + ': 单格结论必须用 A 标出目标');
    const referencedSingles = analysis.occupied.filter(segment =>
      segment.cells.length === 1).map(segment => segment.cells[0]);
    const expectedLetters = final === first
      ? [cells[0], ...referencedSingles] : [cells[0]];
    assert.deepEqual([...final.opts.letters.keys()].sort((a, b) => a - b),
      [...new Set(expectedLetters)].sort((a, b) => a - b),
      label + ': 只为正文引用的单格增加字母');
  } else {
    assert(cells.every(cell => !final.opts.letters.has(cell)),
      label + ': 多格结论应使用同一色区，不应逐格加字母');
    assert(cells.every(cell => final.opts.regionColors.has(cell)),
      label + ': 多格结论的每格都必须着色');
    const colors = new Set(cells.map(cell =>
      final.opts.regionColors.get(cell)));
    assert.equal(colors.size, 1, label + ': 多格结论必须同色');
    const color = [...colors][0];
    assert.equal(stripHtml(final.title),
      REGION_NAMES[color] + (fixture.input.target.value === Core.SAFE
        ? '全为空' : '全是雷'));
  }

  if (fixture.ops.at(-1) === P.OP_EMPTY) {
    assert(finalText.includes('所在的分离段没有雷组'));
    assert(finalText.includes('没有雷组就是这一段没有任何雷'));
    assert(finalText.includes(cells.length === 1 ? '所以A为空' : '全为空'));
    assert(final.text.includes(
      'href="proof-wiki.html#p-segment-group-budget"'));
  } else {
    assert(finalText.includes('连续段恰有一组雷'));
    assert(finalText.includes('最前和最后的已有雷之间夹着'));
    assert(finalText.includes('中间必须一格接一格全是雷'));
    assert(final.text.includes(
      'href="proof-wiki.html#p-segment-group-between-flags"'));
  }

  assert.equal(BANNED.test(stripHtml(shown.html)), false,
    label + ': 整个 HTML 不得含禁用措辞');
  assert.equal(BANNED.test(shown.text), false,
    label + ': 整段文本不得含禁用措辞');
  assert.equal((shown.html.match(/p-segment-groups-card/g) || []).length >=
    shown.cards.length, true, label + ': HTML 必须保留全部 P 图卡');
  assert.equal(shown.html, View.html(proof, trace),
    label + ': View.html 必须从完整重放稳定生成');
  assert.equal(shown.text, View.text(proof, trace),
    label + ': View.text 必须从完整重放稳定生成');

  const titles = shown.cards.length === 1
    ? `"${stripHtml(first.title)}"`
    : `"${stripHtml(first.title)}" → "${stripHtml(final.title)}"`;
  console.log(`PASS ${label}: default P.proveHint → complete replay → ` +
    `cards=[${shown.recordIndices.map(indices => indices.join('+')).join(', ')}] ` +
    `titles=${titles}`);
  return { proof, trace, replay, analysis, shown };
}

function rejects(proof, trace, label) {
  assert.equal(View.readReplay(proof, trace), null, label + ': readReplay');
  assert.equal(View.analyze(proof, trace), null, label + ': analyze');
  assert.equal(View.render(proof, trace), null, label + ': render');
  assert.equal(View.html(proof, trace), '', label + ': html');
  assert.equal(View.text(proof, trace), '', label + ': text');
}

function appendUnusedSource(result) {
  const proof = clone(result.proof);
  const id = 1 + Math.max(...result.trace.steps.flatMap(entry =>
    entry.facts.map(fact => fact.id)));
  const prop = {
    theory: 'count',
    body: { cells: [8, 9, 12, 14, 17, 18], side: 'min', value: 2 },
  };
  const step = {
    kind: 'operator',
    op: P.OP_MINE_SOURCE,
    args: { clue: { cell: 13, value: 2 } },
    premises: [],
    claims: [{ id, prop }],
    children: [],
  };
  proof.root.steps.push(step);
  const checked = Certificate.verifyProof(clone(proof));
  assert.equal(checked.ok, true,
    '附加未被目标依赖的合法 P 来源后，公共 Certificate 应仍能重放');
  assert.equal(checked.trace.steps.length, result.trace.steps.length + 1);
  assert.deepEqual(checked.trace.after, result.trace.after,
    '未被采用的来源步骤不应改写盘面');
  return { proof, trace: checked.trace };
}

function rejectBadTraces(result) {
  const { proof, trace } = result;

  rejects(proof, trace.steps, '步骤数组不是完整 trace');
  rejects(proof, trace.steps[0], '单个步骤不是完整 trace');
  rejects(proof, { ...trace, steps: trace.steps.slice(0, 1) },
    '截断 trace 属于 partial render');
  rejects(proof, { ...trace, steps: trace.steps.slice(0, -1) },
    '缺少结论步骤的 trace');

  const traceMutations = [
    ['未完成 trace', value => { value.status = 'open'; }],
    ['错误 trace scope', value => { value.scope = 'root/unit'; }],
    ['错误 step scope', value => { value.steps[0].scope = 'root/unit'; }],
    ['错误 trace version', value => { value.version = 1; }],
    ['trace 步骤带 undefined 额外字段', value => {
      value.steps[0].extra = undefined;
    }],
    ['steps 数组带额外字段', value => {
      value.steps.extra = 'unexpected';
    }],
    ['steps 数组带洞', value => {
      delete value.steps[0];
    }],
    ['trace 步骤带非枚举属性', value => {
      Object.defineProperty(value.steps[0], 'hidden', {
        value: true, enumerable: false,
      });
    }],
    ['最后 step.args 改 Date', value => {
      value.steps.at(-1).step.args = new Date(0);
    }],
    ['最后 step.args 改 Map', value => {
      value.steps.at(-1).step.args = new Map();
    }],
    ['最后 step.args 改 typed array', value => {
      value.steps.at(-1).step.args = new Uint8Array(0);
    }],
    ['非空 imports', value => { value.imports = [{}]; }],
    ['非空 assumptions', value => { value.assumptions = [{}]; }],
    ['非空 children', value => { value.children = [{}]; }],
    ['assumed 偏离初态', value => {
      value.assumed[value.assumed.indexOf(Core.UNK)] = Core.SAFE;
    }],
    ['before 偏离初态', value => {
      value.before[value.before.indexOf(Core.UNK)] = Core.SAFE;
    }],
    ['reads 缺项', value => { value.steps[0].reads.pop(); }],
    ['reads 单值被改', value => {
      const read = value.steps[1].reads[0];
      read.val = read.val === Core.UNK ? Core.SAFE : Core.UNK;
    }],
    ['declared refs 被改', value => {
      value.steps[1].refs[0].id += 10;
    }],
    ['declared premise ref 被改', value => {
      value.steps[1].premises[0].ref.id += 10;
    }],
    ['declared premise prop 被改', value => {
      value.steps[1].premises[0].prop.body.value += 1;
    }],
    ['step 声明的段组 claim 被改', value => {
      const body = value.steps[0].step.claims[0].prop.body;
      body.value = body.value === 1 ? 0 : 1;
    }],
    ['step 声明的线索参数被改', value => {
      value.steps[0].step.args.clue.value += 1;
    }],
    ['发布 fact 被改', value => {
      value.steps[1].facts[0].content.body = { cell: 0, val: Core.SAFE };
    }],
    ['after 被改', value => {
      value.steps[1].after[result.proof.target.cell] =
        result.proof.target.value === Core.MINE ? Core.SAFE : Core.MINE;
    }],
    ['trace 最终 after 被改', value => {
      value.after[result.proof.target.cell] =
        result.proof.target.value === Core.MINE ? Core.SAFE : Core.MINE;
    }],
  ];
  for (const [label, mutate] of traceMutations) {
    const bad = clone(trace);
    mutate(bad);
    rejects(proof, bad, label);
  }

  const proofMutations = [
    ['非 [P] 模式', value => { value.p = false; }],
    ['偷偷加入总雷数', value => { value.total = 1; }],
    ['启用竞争解释', value => { value.multi = true; }],
    ['错误 root scope', value => { value.root.scope = 'root/unit'; }],
    ['root 带假设', value => { value.root.assumptions = [{}]; }],
    ['root 带导入', value => { value.root.imports = [{}]; }],
    ['删除关键前提', value => { value.root.steps[1].premises = []; }],
    ['改写关键前提 ref', value => {
      value.root.steps[1].premises[0].id += 10;
    }],
    ['改写布尔结论', value => {
      value.root.steps[1].claims[0].prop.body.val =
        value.root.steps[1].claims[0].prop.body.val === Core.SAFE
          ? Core.MINE : Core.SAFE;
    }],
    ['删除断言', value => { value.root.steps[1].claims.pop(); }],
    ['乱序目标步骤', value => { value.root.steps.reverse(); }],
  ];
  for (const [label, mutate] of proofMutations) {
    const bad = clone(proof);
    mutate(bad);
    rejects(bad, trace, label);
  }

  const blankRows = clone(proof);
  blankRows.rows[0] = '?'.repeat(proof.N);
  rejects(blankRows, trace, '盘面 rows 与证据不一致');
}

function rejectExtraAndUnsupported(result) {
  const extra = appendUnusedSource(result);
  const certificateSteps = Certificate.directGoalSteps(
    extra.trace, extra.proof.target);
  assert.equal(certificateSteps.length, result.trace.steps.length,
    '附加来源不属于目标依赖链');
  rejects(extra.proof, extra.trace,
    '公共 Certificate 接受但目标不依赖的额外步骤');
  rejects(result.proof, extra.trace,
    '证书步骤数与传入 trace 不一致');

  for (const op of [
    'count.source', 'count-fill', 'count.remainder', 'count.project',
    'x.count-source', 'unknown.operator',
  ]) assert.equal(View.handles(op), false,
    '视图不得声称支持未实现的原子 ' + op);
  assert.deepEqual(Object.values(View.OPS).sort(), [
    P.OP_EMPTY, P.OP_FILL, P.OP_MINE_SOURCE, P.OP_SEGMENTS,
  ].sort(), 'View 必须只公开已实现的四个 P 原子');

  const unsupported = clone(extra);
  unsupported.proof.root.steps.at(-1).op = 'count.source';
  unsupported.proof.root.steps.at(-1).args = {};
  unsupported.trace.steps.at(-1).step.op = 'count.source';
  unsupported.trace.steps.at(-1).step.args = {};
  rejects(unsupported.proof, unsupported.trace,
    '不受支持的普通 count.source 原子');
}

function checkZeroCopyRegression() {
  const input = {
    N: 2,
    rows: ['0.', '??'],
    target: { cell: 1, value: 0 },
    evidence: [{ kind: 'clue', cell: 0, value: 0, p: true }],
    p: true,
  };
  const native = Prover.proveHint(clone(input));
  assert.equal(native.ok, true, 'P0 默认原生零格证法必须保持：' +
    (native.error || '无证明'));
  assert(native.proof.root.steps.some(step =>
    step.op === 'bool.wall2-zero-safe'),
  'P0 默认入口应仍保留原生 zero-safe 证法');
  assert.equal(native.proof.root.steps.some(step =>
    step.op === P.OP_SEGMENTS || step.op === P.OP_EMPTY), false,
  'P0 默认入口不应被改成 segment 回归链');
  const nativeChecked = Certificate.verifyProof(clone(native.proof));
  assert.equal(nativeChecked.ok, true,
    'P0 默认原生 zero-safe 证书仍须公共重放成功');
  assert.equal(nativeChecked.trace.after[input.target.cell], Core.SAFE,
    'P0 默认原生 zero-safe 结论必须仍为目标格安全');

  const N = input.N, n = N * N;
  const initial = Array.from(Core.parseRows(N, input.rows));
  const ctx = {
    ...clone(native.proof),
    N, n, facts: initial.slice(), clues: clone(native.proof.clues),
    adj: Core.buildAdj(N), p: true,
  };
  const snapshot = {
    version: 2, scope: 'root', st: initial.slice(), facts: [],
  };
  const segments = Composition.registry.operators[P.OP_SEGMENTS];
  const empty = Composition.registry.operators[P.OP_EMPTY];
  assert.equal(typeof segments?.generate, 'function',
    '生产 registry 缺少 P 段组生成器');
  assert.equal(typeof empty?.generate, 'function',
    '生产 registry 缺少 P 零段排空生成器');

  // Claims and arguments come exclusively from the production generators.
  const segmentStep = segments.generate(
    ctx, snapshot, native.proof.target).next().value;
  assert.equal(segmentStep?.op, P.OP_SEGMENTS,
    '生产段组生成器未生成 P0 步骤');
  const facts = segmentStep.claims.map(claim => ({
    kind: 'prop', scope: 'root', id: claim.id, content: clone(claim.prop),
  }));
  const emptyStep = empty.generate(
    ctx, { ...snapshot, facts }, native.proof.target).next().value;
  assert.equal(emptyStep?.op, P.OP_EMPTY,
    '生产零段排空生成器未消费 P0 段组事实');

  const proof = clone(native.proof);
  delete proof.stats;
  proof.root.steps = [clone(segmentStep), clone(emptyStep)];
  const checked = Certificate.verifyProof(clone(proof));
  assert.equal(checked.ok, true,
    'P0 renderer 回归证书必须通过公共重放：' +
    (checked.errors || []).join('；'));
  const replay = View.readReplay(proof, checked.trace);
  assert(replay, 'P0 renderer 回归必须通过完整 View 重放');
  const analysis = View.analyze(proof, checked.trace);
  assert(analysis, 'P0 renderer 回归必须被完整 View 分析');
  assert.equal(analysis.clue.value, 0, 'P0 回归线索读数应为 0');
  assert.equal(analysis.occupied.length, 0, 'P0 不应有被占用的段');
  assert.equal(analysis.zeros.length, 1, 'P0 的未知单格段应为零组');

  const shown = View.render(proof, checked.trace);
  assert(shown, 'P0 renderer 回归必须生成完整图卡');
  assert.equal(shown.cards.length, 1, 'P0 空段结论应合成一张卡');
  assert.deepEqual(shown.recordIndices, [[0, 1]],
    'P0 卡面必须覆盖段组与排空两条生成步骤');
  assert.equal(stripHtml(shown.cards[0].title), 'A为空');
  assert(shown.text.includes(
    '[P] 数字 0 表示环上没有任何连续雷组，因此各段都没有雷'),
  'P0 原生正文缺少直接零组解释');
  for (const bad of [
    '零条', '这些段各恰有一组雷', '各恰有一组连续雷',
    '合计满足全部零组', '一共零组',
  ]) assert.equal(shown.text.includes(bad), false,
    'P0 正文不得出现空集占组或枚举式措辞：' + bad);
  assert.equal(/[。；，]\s*[。；，]/.test(shown.text), false,
    'P0 正文不得出现重复标点');
  assert.equal(BANNED.test(stripHtml(shown.html)), false,
    'P0 HTML 不得含禁用措辞');
  assert.equal(shown.text, View.text(proof, checked.trace),
    'P0 正文必须由完整 View 稳定生成');

  console.log('PASS P0 zero-group copy renderer regression ' +
    '(production generators; not a new default-search or math case)');
  console.log(shown.text);
  return { native, proof, trace: checked.trace, shown, analysis };
}

function checkStandaloneModule() {
  const operatorsBefore = new Map(Object.entries(Composition.registry.operators));
  const theoriesBefore = new Map(Object.entries(Composition.registry.theories));
  const browser = {
    self: {
      HintProofCore: { UNK: Core.UNK, SAFE: Core.SAFE, MINE: Core.MINE },
      HintProofCertificate: {},
      HintProofView: { PROOF_REGION_NAMES: REGION_NAMES },
      HintProofPSegmentGroups: {
        THEORY: P.THEORY,
        OP_MINE_SOURCE: P.OP_MINE_SOURCE,
        OP_SEGMENTS: P.OP_SEGMENTS,
        OP_EMPTY: P.OP_EMPTY,
        OP_FILL: P.OP_FILL,
      },
    },
  };
  vm.runInNewContext(
    fs.readFileSync(require.resolve('../proof_p_segment_groups_view.js'), 'utf8'),
    browser);
  const exported = browser.self.HintProofPSegmentGroupsView;
  assert(exported, 'UMD 浏览器入口必须导出 HintProofPSegmentGroupsView');
  assert.equal(Object.isFrozen(exported), true,
    '浏览器导出对象必须冻结');
  assert.deepEqual(Array.from(exported.OPS), Array.from(View.OPS));
  assert.equal(exported.handles(P.OP_MINE_SOURCE), true);
  assert.equal(exported.handles(P.OP_FILL), true);
  assert.equal(exported.handles('count.source'), false);
  for (const method of ['readReplay', 'analyze', 'render', 'html', 'text'])
    assert.equal(typeof exported[method], 'function',
      '浏览器入口缺少方法 ' + method);
  assert.deepEqual(
    Object.keys(Composition.registry.operators).sort(),
    [...operatorsBefore.keys()].sort(),
    '独立 View 不能增删默认算子');
  for (const [name, operator] of operatorsBefore)
    assert.equal(Composition.registry.operators[name], operator,
      '独立 View 不能改写默认算子 ' + name);
  assert.deepEqual(
    Object.keys(Composition.registry.theories).sort(),
    [...theoriesBefore.keys()].sort(),
    '独立 View 不能增删默认理论');
  for (const [name, theory] of theoriesBefore)
    assert.equal(Composition.registry.theories[name], theory,
      '独立 View 不能改写默认理论 ' + name);
  console.log('PASS standalone UMD view: Four P atoms exposed; default registry untouched');
}

function checkWikiFragment(filePath) {
  const file = filePath || path.resolve(__dirname,
    '../../docs/p-segment-groups-wiki-fragment.html');
  assert.equal(fs.existsSync(file), true, '缺少 P Wiki fragment');
  const html = fs.readFileSync(file, 'utf8');
  assert(html.includes('href="#p-segment-group-budget"'));
  assert(html.includes('id="p-segment-group-budget"'));
  assert(html.includes('href="#p-segment-group-between-flags"'));
  assert(html.includes('id="p-segment-group-between-flags"'));
  assert.equal(/名额|容量|坐标|操作指南|份雷计数/.test(html), false,
    'Wiki 不得混入操作指南或抽象记账措辞');
  assert.equal((html.match(/class="[^"]*p-wiki-board/g) || []).length >= 4,
    true, '两则 Wiki 都应配有原生格小图');
  const first = html.slice(
    html.indexOf('<article id="p-segment-group-budget"'),
    html.indexOf('<article id="p-segment-group-between-flags"'));
  const second = html.slice(
    html.indexOf('<article id="p-segment-group-between-flags"'));
  assert.equal(/[①②]/.test(html), false,
    'Wiki 的数字读数与线索编号都应直接使用原生数字');
  assert(first.includes('<span class="pg-clue">2</span>'),
    '第一则 Wiki 的中心应直接显示数字 2');
  assert(first.includes('<span class="pg-seg-c">?</span>') &&
    first.includes('下中同一紫色段的未知格仍是问号'),
  '第一则 Wiki 的紫段下中格必须保持问号与紫色段颜色');
  assert.equal(first.includes('pg-derived-mine'), false,
    '第一则 Wiki 不得把紫段下中格画成推出的雷');
  assert.equal(/下中格[^。<]{0,30}(必须|只能)是雷/.test(first), false,
    '第一则 Wiki 不得把同一段恰有一组误写成单旗旁未知格定格');
  assert(second.includes('<span class="pg-clue">1</span>'),
    '第二则 Wiki 的中心应直接显示数字 1');
  assert(second.includes('同一组连续雷从首到尾之间没有空'),
    '第二则 Wiki 必须用同一组连续雷的定义正向推出两旗之间全雷');
  assert.equal(
    /如果右下格为空|右下格若为空|任何一格为空，都会/.test(second), false,
    '第二则 Wiki 不得用中格为空导致矛盾的反证表述');
  console.log('PASS Wiki fragment: numeric clues, unresolved purple ?, positive proof');
}

function main() {
  const results = new Map();
  for (const fixture of FIXTURES)
    results.set(fixture.name, checkFixture(fixture));
  rejectBadTraces(results.get('r7 original'));
  rejectExtraAndUnsupported(results.get('r7 original'));
  checkZeroCopyRegression();
  checkStandaloneModule();
  checkWikiFragment();
  console.log('PASS strict complete-replay view: partial/extra/unsupported and ' +
    'tampered scope/reads/premises/facts/after traces all return null');
  return results;
}

if (require.main === module) main();

module.exports = {
  FIXTURES,
  R5_ORIGINAL,
  R5_PROMOTED,
  R7_ORIGINAL,
  R7_PROMOTED,
  main,
  checkFixture,
  checkZeroCopyRegression,
  checkStandaloneModule,
  checkWikiFragment,
  rejectBadTraces,
  rejectExtraAndUnsupported,
};
