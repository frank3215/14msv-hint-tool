'use strict';

/*
 * Acceptance for the complete [B] source-chain view.
 *
 * Production discovery is always the real default Prover.proveHint(input)
 * with no options. The view must replay the whole public certificate itself,
 * match a supplied full trace field by field, map every primitive to exactly
 * one card, and reject partial, extra, imported or assumed traces.
 */
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const readline = require('node:readline');
const zlib = require('node:zlib');
const Core = require('../proof_core.js');
const P = require('../prover.js');
const Certificate = require('../proof_certificate.js');
const Source = require('../proof_balance_count_source.js');
const View = require('../proof_balance_source_chain_view.js');

const DATA = path.resolve(__dirname,
  '../../../14msv-proof-scan-data/frozen-replay-5fd42c8-cohort/runs/B-5/results.jsonl.gz');
const MANIFEST = path.join(__dirname, 'b5-render-source-cohort.json');
const BANNED = /名额|容量|枚举|联立|反证|分类|假设|坐标|矛盾|份雷|计数扣减|占满|容纳|地板|交点|非交点|绿框\s+[A-Z]|共有\s*1\s*格|只有\s*1\s*格|[A-Z](?:中|里)|因此|前面的比较已经确定|上限步骤写成|奇偶步骤|紧界步骤|条件步骤|最多只能数到|比这更多|同雷数的整线不能单独多放雷|如果每条|undefined|NaN/;
const ARITHMETIC = /\d\s*[+\-−=≤≥]\s*\d/;
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<')
  .replace(/&gt;/g, '>')
  .replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ')
  .trim();
const sorted = cells => cells.slice().sort((a, b) => a - b);
const rawOp = step => step.kind === 'operator' ? step.op :
  step.kind === 'derive' ? step.rule.type : step.rule.type;
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const lineRef = line => ({
  kind: line.kind === 'column' || line.kind === 'col' ? 'col' : 'row',
  index: line.index,
});
const lineKey = line => JSON.stringify(lineRef(line));

function assertOriginalHashes(inputText, evidenceText) {
  assert.equal(sha256(inputText),
    '9bd7c278a8c8a38e790a33aec31f4efabbc0ffb65e1971fa0c862f3c77b49c85');
  assert.equal(sha256(evidenceText),
    'd9185aae2042d8c7c9b19f98b30ac0a68768305fea76d8ded4794bfdd264059f');
}

function assertFixtureInput(fixture) {
  const board = fixture.board, input = fixture.input;
  assert.deepEqual(Object.keys(board).sort(),
    ['balance', 'clues', 'evidence', 'rows', 'target'].sort());
  assert.equal(board.balance, true);
  assert.equal(Object.hasOwn(board, 'total'), false, 'fixture 不得携带未授权总雷数');
  assert.equal(input.balance, true);
  assert.equal(input.rows.length, input.N);
  assert.deepEqual(input.rows, board.rows);
  assert.deepEqual(input.target, board.target);
  assert.deepEqual(input.evidence, board.evidence);
  assert.deepEqual(input.evidence.filter(item => item.kind === 'clue')
    .map(item => ({ cell: item.cell, value: item.value })), board.clues);
  assert(input.evidence.every(item => item.kind === 'clue' || item.kind === 'balance'));
  assert(Core.validRows(input.N, input.rows));
  const facts = Array.from(Core.parseRows(input.N, input.rows));
  assert.equal(Core.clueEvidenceError(input.N, input.rows, facts, board.clues,
    false, false, false, false, false, {}), null);
  assert(Core.validTarget(input.target, input.N * input.N));
  assert.equal(facts[input.target.cell], -1);
}

function proveDefault(input, label) {
  const before = JSON.stringify(input);
  const found = P.proveHint(structuredClone(input));
  assert.equal(found.ok, true, label + ': 默认无 options Prover 未找到证明：' + found.error);
  assert.equal(JSON.stringify(input), before, label + ': 默认搜索改动了输入');
  assert.equal(found.proof.version, 2);
  assert.equal(found.proof.mode, 'direct');
  assert.equal(found.proof.balance, true);
  assert.equal(found.proof.total, null, label + ': [B] 行差链不应偷用总雷数');
  return found.proof;
}

function figure(html, N) {
  const values = Array(N * N).fill(undefined);
  for (const match of html.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const cell = (Number(match[2]) - 1) * N + Number(match[3]) - 1;
    const classes = match[1].split(/\s+/);
    const value = classes.some(name => ['flag', 'mine'].includes(name)) ? 1
      : classes.some(name => ['known', 'q', 'hl', 'safe'].includes(name)) ? 0
        : classes.includes('blank') ? -1 : undefined;
    assert.notEqual(value, undefined, 'HTML 单元格缺少状态类');
    assert.equal(values[cell], undefined, 'HTML 同一格被画了两次');
    values[cell] = value;
  }
  assert(values.every(value => value !== undefined), '每张卡必须画出完整棋盘');
  return values;
}

function checkHtml(rendered, trace, proof) {
  const parts = rendered.html.split(/(?=<div data-proof-(?:scope|number)=)/)
    .filter(part => /^<div data-proof-(?:scope|number)=/.test(part));
  assert.equal(parts.length, rendered.cards.length);
  parts.forEach((part, index) => {
    const card = rendered.cards[index];
    assert.deepEqual(figure(part, proof.N),
      trace.steps[card.recordIndices.at(-1)].after,
      '第 ' + card.number + ' 张 HTML 必须显示该卡结论后的完整盘面');
    assert.equal((part.match(/class="pboard-line"/g) || []).length,
      card.opts.boardLines.length, 'HTML 行/列框数量必须与图卡引用一致');
  });
}

function assertCardQuality(rendered, proof, trace, label = '') {
  const prefix = label ? label + ': ' : '';
  const indices = trace.steps.map(entry => entry.index);
  assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices), indices,
    prefix + '每个 primitive 必须按 trace 顺序恰好进入一张卡');
  assert.deepEqual(rendered.items.flatMap(item => item.records.map(record => record.index)),
    indices, prefix + 'items 必须覆盖每个 primitive 恰好一次');
  let expectedStart = 0;
  for (const [index, card] of rendered.cards.entries()) {
    const cardIndices = card.recordIndices;
    assert.deepEqual(cardIndices, Array.from(
      { length: cardIndices.length }, (_, offset) => expectedStart + offset),
    prefix + '图卡 primitive 索引必须连续');
    expectedStart += cardIndices.length;
    assert.deepEqual(card.before, trace.steps[cardIndices[0]].before);
    assert.deepEqual(card.after, trace.steps[cardIndices.at(-1)].after);
    assert.equal(card.scope, 'root');
    assert.equal(card.role, 'derive');
    assert.match(card.css, /pbalance-source-chain/);
    if (index < rendered.cards.length - 1)
      assert.equal(card.after[proof.target.cell], -1, prefix + '图卡不得提前写出目标');
    const title = plain(card.title), body = plain(card.text), all = plain(rendered.text);
    assert(!BANNED.test(title + ' ' + body + ' ' + all), prefix + '含抽象或禁用措辞');
    assert(!ARITHMETIC.test(all), prefix + '不应要求读者做算式');
    assert(!/[?？]\s*$/.test(title), prefix + '标题必须直接写结论');
    assert(all.includes('[B]') || all.includes('前面的线框关系'),
      prefix + '必须交代 [B] 或前一步线框关系');
    assert.equal(card.references.boardLines.length, card.opts.boardLines.length);

    const letters = [...card.opts.letters.values()];
    assert.equal(new Set(letters).size, letters.length, prefix + '同卡字母不能重复');
    assert(!card.references.singles.some(cell => card.before[cell] === 1),
      prefix + '已知旗必须保持原生旗');
    for (const group of card.references.groups)
      if (group.length > 1)
        assert(group.every(cell => card.opts.regionColors.has(cell) ||
          card.references.singles.includes(cell)),
        prefix + '多格区域必须完整着色或由单格字母代替');
    for (const clue of card.references.clues) {
      assert(proof.clues.some(item => item.cell === clue), prefix + '引用了未授权线索');
      assert(card.opts.clueBadges.has(clue), prefix + '线索未显示序号');
    }

    const wantedLines = new Set();
    for (const primitive of cardIndices) {
      const record = rendered.analysis.records[primitive];
      if (record.op === 'line') {
        wantedLines.add(lineKey(record.step.args.a));
        wantedLines.add(lineKey(record.step.args.b));
      } else if (record.op === 'floor') {
        record.semantics.cover.forEach(line => wantedLines.add(lineKey(line)));
        wantedLines.add(lineKey(record.semantics.target));
      }
      for (const premise of record.premises)
        if (premise.ref.kind === 'clue')
          assert(card.references.clues.includes(premise.ref.cell) &&
            card.opts.clueBadges.has(premise.ref.cell),
          prefix + '真实来源线索没有在图卡中编号');
    }
    const actualLines = new Set(card.references.boardLines.map(lineKey));
    for (const line of wantedLines)
      assert(actualLines.has(line), prefix + '少画了原生整行整列框 ' + line);
    const floorCount = cardIndices.filter(index =>
      rendered.analysis.records[index].op === 'floor').length;
    if (floorCount) {
      const floorText = plain(card.text);
      assert.equal((card.text.match(/href="proof-wiki\.html#b-equal-line-floor"/g) || []).length,
        floorCount, prefix + '每条 floor 都要链接同数性质 Wiki');
      assert.match(floorText, /\[B\]要求所有横行、竖列的雷数相同/,
        prefix + 'floor 必须写出当前同数性质');
      assert.match(floorText,
        /(?:每条一雷合起来只有|每条都没有雷合起来只有|每条至多 \d+ 颗合起来至多) \d+ 颗/,
        prefix + 'floor 必须给出可数的正向标量上界');
      assert.match(floorText, /这些格已经有\s*(?:至少\s*)?\d+ 颗雷/,
        prefix + 'floor 必须把下档总雷数和已知雷数直接对照');
      assert.match(floorText, /所以每条(?:横行|竖列)至少要有 \d+ 颗雷/,
        prefix + 'floor 必须写出逐线下界');
      assert.doesNotMatch(floorText, /如果每条|最多只能数到|比这更多|同雷数的整线不能单独多放雷/,
        prefix + 'floor 不应退回条件矛盾或旧绕句');
    }
    const remainderCount = cardIndices.filter(index =>
      rendered.analysis.records[index].op === 'remainder').length;
    if (remainderCount) {
      assert.match(plain(card.text), /对照前面的总数和.*的上限/,
        prefix + 'remainder 必须把整组总数与所去子组上界对照');
      assert.match(plain(card.text), /至少要有/,
        prefix + 'remainder 必须明确写出剩余格的下界');
    }
    if (rendered.analysis.pattern === 'line-parity-fill') {
      assert.doesNotMatch(plain(card.text), /奇偶|紧界/,
        prefix + 'line 已定值时不得重复奇偶与紧界话术');
    }
    if (rendered.analysis.pattern === 'source-line-parity-compare-remainder-fill') {
      const hasParity = cardIndices.some(index =>
        rendered.analysis.records[index].op === 'parity');
      if (hasParity)
        assert.match(plain(card.text), /偶数|奇数/,
          prefix + '真正需要奇偶的多组族必须保留奇偶结论');
    }
    if (rendered.analysis.pattern === 'source-line-project-remainder-fill') {
      const project = rendered.analysis.records.find(record => record.op === 'project');
      const remainder = rendered.analysis.records.find(record => record.op === 'remainder');
      const projected = project.semantics.result.cells;
      const remaining = remainder.semantics.result.cells;
      assert(projected.every(cell => card.opts.regionColors.get(cell) === 'blue'),
        prefix + 'project 的蓝区必须在两张卡中保持同一组格');
      if (remaining.length > 1)
        assert(remaining.every(cell => card.opts.regionColors.get(cell) === 'orange'),
          prefix + 'project 剩余组的颜色必须在两张卡中稳定');
    }
  }
  assert.deepEqual(rendered.cards.at(-1).after, trace.after);
  assert.equal(rendered.cards.at(-1).after[proof.target.cell], proof.target.value);
  checkHtml(rendered, trace, proof);
}

function verifyView(proof, expectedOps, label) {
  const replay = Certificate.verifyProof(structuredClone(proof));
  assert.equal(replay.ok, true, label + ': ' + (replay.errors || []).join('；'));
  const trace = replay.trace;
  assert.deepEqual(trace.steps.map(entry => rawOp(entry.step)), expectedOps);
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(trace.assumptions, []);
  assert.equal(trace.steps.reduce((sum, entry) => sum + entry.children.length, 0), 0);
  assert.deepEqual(Certificate.directGoalSteps(trace, proof.target).map(entry => entry.index),
    trace.steps.map((_, index) => index));

  const rendered = View.render(structuredClone(proof), trace);
  assert(rendered, label + ': View 未接受完整公共重放');
  assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices),
    trace.steps.map(entry => entry.index));
  assert.equal(rendered.analysis.records.length, expectedOps.length);
  assert.deepEqual(View.inspect(proof, trace).records.map(record => record.index),
    trace.steps.map(entry => entry.index));
  assert.deepEqual(View.analyze(proof, trace).records.map(record => record.index),
    trace.steps.map(entry => entry.index));
  assert.deepEqual(View.inspectTrace(proof, trace).records.map(record => record.index),
    trace.steps.map(entry => entry.index));
  assert.equal(View.html(proof, trace), rendered.html);
  assert.equal(View.text(proof, trace), rendered.text);
  assert.equal(View.render(proof).text, rendered.text, '省略 supplied trace 仍须自行完整重放');
  assertCardQuality(rendered, proof, trace, label);
  return { replay, trace, rendered };
}

function assertOriginal(rendered, proof, trace, input) {
  assert.equal(rendered.analysis.pattern, 'line-upper-fill');
  assert.equal(rendered.cards.length, 1);
  assert.deepEqual(rendered.cards[0].recordIndices, [0, 1, 2]);
  const line = rendered.analysis.records[0];
  assert.equal(line.semantics.shared.length, 1);
  assert.deepEqual(sorted([line.semantics.flagsA, line.semantics.flagsB]), [1, 1]);
  assert.deepEqual(line.changes, []);
  assert.deepEqual(line.semantics.relation.positive, [input.target.cell]);
  assert.deepEqual(line.semantics.relation.negative, []);
  const card = rendered.cards[0];
  assert.equal(plain(card.title), 'A为空');
  assert.deepEqual(card.recordIndices, [0, 1, 2]);
  assert.deepEqual(card.references.singles, [input.target.cell]);
  assert.equal(card.opts.letters.get(input.target.cell), 'A');
  assert.deepEqual(card.before, trace.steps[0].before);
  assert.deepEqual(card.after, trace.after);
  assert.equal(card.opts.boardLines.length, 2);
  assert.match(rendered.text, /两线的共同格/);
  assert.match(rendered.text, /独有部分已有 1 颗旗/);
  assert.match(rendered.text, /两边已有的旗一样多/);
  assert.match(rendered.text, /余下未知格里的雷数也应相同/);
  assert.match(rendered.text, /所以A为空/);
  assert.doesNotMatch(rendered.text, /因此|上限步骤写成|前面的比较已经确定/);
  const flagCells = Array.from(card.before)
    .flatMap((value, cell) => value === 1 ? [cell] : []);
  assert(flagCells.length >= 4);
  assert(flagCells.every(cell => !card.references.singles.includes(cell) &&
    !card.opts.letters.has(cell)));
  const htmlFlags = (rendered.html.match(/class="pc flag"/g) || []).length;
  assert.equal(htmlFlags, flagCells.length, '图上的旗必须全部用原生旗标出');
}

function assertPromoted(rendered, proof, trace, input) {
  assert.equal(rendered.analysis.pattern, 'line-upper-fill');
  assert.equal(rendered.cards.length, 1);
  assert.deepEqual(rendered.cards[0].recordIndices, [0, 1, 2]);
  const line = rendered.analysis.records[0];
  assert.equal(line.step.args.a.kind, 'row');
  assert.equal(line.step.args.b.kind, 'row');
  assert.notEqual(line.step.args.a.index, line.step.args.b.index);
  assert.deepEqual(line.semantics.shared, [], '推广必须是两条平行线，没有交点');
  assert.deepEqual(sorted([line.semantics.flagsA, line.semantics.flagsB]), [3, 3]);
  const changes = rendered.analysis.records[2].changes;
  assert.deepEqual(changes, [
    { cell: 10, val: 0 },
    { cell: 11, val: 0 },
  ]);
  assert(changes.some(item => item.cell === input.target.cell));
  const card = rendered.cards[0];
  assert.equal(plain(card.title), '蓝区全为空');
  assert.deepEqual(card.recordIndices, [0, 1, 2]);
  assert(card.opts.boardLines.length === 2 &&
    card.opts.boardLines.every(line => line.kind === 'row'));
  assert(card.references.groups.some(group =>
    group.length === 2 && group[0] === 10 && group[1] === 11));
  assert(card.opts.regionColors.has(10) && card.opts.regionColors.has(11));
  assert(!card.opts.letters.has(10) && !card.opts.letters.has(11),
    '两格结论用区域颜色，不能逐格加字母');
  assert.match(rendered.text, /已有 3 颗旗/);
  assert.match(rendered.text, /两边已有的旗一样多/);
  assert.match(rendered.text, /所以蓝区全为空/);
  assert.doesNotMatch(rendered.text, /因此|上限步骤写成|前面的比较已经确定/);
}

function checkStrictRejections(proof, trace) {
  const rejectTrace = (mutate, detail) => {
    const bad = structuredClone(trace);
    mutate(bad);
    for (const name of ['render', 'inspect', 'analyze', 'inspectTrace', 'html', 'text'])
      assert.throws(() => View[name](structuredClone(proof), bad), /完整 trace 不一致/,
        name + ' 必须逐字段核对完整 supplied trace：' + detail);
  };
  const traceMutations = [
    ['scope', value => { value.scope = 'root/other'; }],
    ['version', value => { value.version = 1; }],
    ['status', value => { value.status = 'open'; }],
    ['target', value => { value.target.value ^= 1; }],
    ['negative zero value', value => { value.target.value = -0; }],
    ['non-writable descriptor', value => {
      Object.defineProperty(value.target, 'value', {
        value: value.target.value, writable: false, enumerable: true, configurable: true,
      });
    }],
    ['non-configurable descriptor', value => {
      Object.defineProperty(value.target, 'value', {
        value: value.target.value, writable: true, enumerable: true, configurable: false,
      });
    }],
    ['accessor descriptor', value => {
      Object.defineProperty(value.target, 'value', {
        get() { return proof.target.value; },
        set() {},
        enumerable: true,
        configurable: true,
      });
    }],
    ['reordered own keys', value => {
      value.target = { value: value.target.value, cell: value.target.cell };
    }],
    ['before', value => { value.before[proof.target.cell] ^= 1; }],
    ['assumed', value => { value.assumed[proof.target.cell] ^= 1; }],
    ['after', value => { value.after[proof.target.cell] ^= 1; }],
    ['array own undefined extra', value => { value.before.extra = undefined; }],
    ['array own non-enumerable extra', value => {
      Object.defineProperty(value.before, 'hidden', { value: 0, enumerable: false });
    }],
    ['array non-enumerable index', value => {
      Object.defineProperty(value.before, '0', { enumerable: false });
    }],
    ['array own symbol', value => { value.before[Symbol.for('b5-extra')] = 0; }],
    ['array hole', value => { delete value.before[0]; }],
    ['nested array own undefined extra', value => {
      value.steps[0].before.extra = undefined;
    }],
    ['nested array own symbol', value => {
      value.steps[0].before[Symbol.for('b5-nested-extra')] = 0;
    }],
    ['nested array hole', value => { delete value.steps[0].before[0]; }],
    ['custom prototype object', value => {
      value.finish = Object.assign(Object.create({ inherited: true }), { type: 'goal' });
    }],
    ['null prototype object', value => {
      value.finish = Object.assign(Object.create(null), { type: 'goal' });
    }],
    ['Date object', value => {
      value.finish = Object.assign(new Date(0), { type: 'goal' });
    }],
    ['Map object', value => {
      value.finish = Object.assign(new Map(), { type: 'goal' });
    }],
    ['typed array object', value => {
      value.finish = Object.assign(new Uint8Array(0), { type: 'goal' });
    }],
    ['finish', value => { value.finish = { type: 'other' }; }],
    ['imports', value => { value.imports.push({ kind: 'prop', scope: 'root', id: 999 }); }],
    ['assumptions', value => {
      value.assumptions.push({ kind: 'cell', cell: proof.target.cell, val: 1 });
    }],
    ['children', value => { value.children = [{}]; }],
    ['partial steps', value => { value.steps.pop(); }],
    ['extra step', value => { value.steps.push(structuredClone(value.steps.at(-1))); }],
    ['step order', value => { value.steps.reverse(); }],
    ['unknown field', value => { value.unreviewed = true; }],
    ['entry index', value => { value.steps[0].index = 99; }],
    ['entry scope', value => { value.steps[0].scope = 'root/other'; }],
    ['entry version', value => { value.steps[0].version = 1; }],
    ['entry before', value => { value.steps[0].before[0] ^= 1; }],
    ['entry after', value => { value.steps[0].after[0] ^= 1; }],
    ['entry reads', value => { value.steps[0].reads[0].val ^= 1; }],
    ['entry children', value => { value.steps[0].children = [{}]; }],
    ['entry facts', value => { value.steps[0].facts[0].content.body.value += 1; }],
    ['entry refs', value => { value.steps[0].refs.push({ kind: 'prop', scope: 'root', id: 99 }); }],
    ['entry premises', value => { value.steps[1].premises = []; }],
    ['entry provider', value => { value.steps[0].provider = 'other'; }],
    ['entry variant', value => { value.steps[0].variant = 'other'; }],
    ['entry trust', value => { value.steps[0].trust = 'other'; }],
    ['entry step', value => {
      const line = value.steps[0].step.args.a;
      line.index = (line.index + 1) % proof.N;
    }],
  ];
  for (const [name, mutate] of traceMutations) rejectTrace(mutate, name);

  const rejectProof = (mutate, pattern, detail) => {
    const bad = structuredClone(proof);
    mutate(bad);
    assert.throws(() => View.render(bad), pattern, detail);
  };
  const rawCanonicalMutations = [
    ['imports extra', value => { value.root.imports.extra = undefined; }],
    ['imports symbol', value => { value.root.imports[Symbol('extra')] = true; }],
    ['assumptions hidden', value => {
      Object.defineProperty(value.root.assumptions, 'hidden', { value: undefined });
    }],
    ['imports length descriptor', value => {
      Object.defineProperty(value.root.imports, 'length', { writable: false });
    }],
    ['steps extra', value => { value.root.steps.extra = undefined; }],
    ['steps symbol', value => { value.root.steps[Symbol('extra')] = true; }],
    ['imports prototype', value => { Object.setPrototypeOf(value.root.imports, null); }],
    ['steps prototype', value => { Object.setPrototypeOf(value.root.steps, null); }],
    ['root direct descriptor', value => {
      Object.defineProperty(value.root, 'direct', { writable: false });
    }],
    ['root scope accessor', value => {
      Object.defineProperty(value.root, 'scope', { get() { throw new Error('不可读取访问器'); } });
    }],
    ['root steps descriptor', value => {
      Object.defineProperty(value.root, 'steps', { configurable: false });
    }],
    ['negative zero line index', value => { value.root.steps[0].args.b.index = -0; }],
    ['steps hole', value => { delete value.root.steps[0]; }],
    ['raw cycle', value => { value.root.steps.extra = value; }],
  ];
  for (const [detail, mutate] of rawCanonicalMutations)
    rejectProof(mutate, /原 proof 的类型、原型、数组字段或属性描述符/, detail);

  rejectProof(value => {
    value.root.imports.push({ kind: 'prop', scope: 'root', id: 1 });
  }, /Certificate\.verifyProof 失败|根证明必须/, '拒绝根 imports');
  rejectProof(value => {
    value.root.assumptions.push({ kind: 'cell', cell: proof.target.cell, val: 1 });
  }, /Certificate\.verifyProof 失败|根证明必须/, '拒绝根 assumptions');
  rejectProof(value => { value.root.steps[0].children = [{}]; },
    /Certificate\.verifyProof 失败|不支持的步骤/, '拒绝分支子证明');
  rejectProof(value => { value.root.steps[0].claims[0].prop.body.value += 1; },
    /Certificate\.verifyProof 失败/, '必须自行重放完整 certificate');
  rejectProof(value => { value.root.steps.pop(); },
    /Certificate\.verifyProof 失败/, '拒绝残缺 certificate');

  const maxId = proof.root.steps.flatMap(step =>
    (step.claims || []).map(claim => claim.id))
    .concat(proof.root.steps.filter(step => Number.isInteger(step.id)).map(step => step.id))
    .reduce((max, id) => Math.max(max, id), 0);
  const existing = new Set(proof.root.steps.flatMap(step =>
    step.op === Source.OP
      ? [JSON.stringify(step.claims[0].prop.body)]
      : []));
  const lines = Array.from({ length: proof.N }, (_, index) =>
    [{ kind: 'row', index }, { kind: 'column', index }]).flat();
  let extra = null;
  for (let i = 0; i < lines.length && !extra; i++) {
    for (let j = i + 1; j < lines.length && !extra; j++) {
      const args = { a: lines[i], b: lines[j] };
      const info = Source.analyze({ N: proof.N, balance: true },
        { st: Array.from(trace.after) }, args);
      if (!info) continue;
      const body = {
        positive: info.positive.slice(), negative: info.negative.slice(),
        side: 'exact', value: info.value,
      };
      if (existing.has(JSON.stringify(body))) continue;
      extra = {
        kind: 'operator', op: Source.OP, args,
        premises: [],
        claims: [{
          id: maxId + 1,
          prop: { theory: 'color-difference', body },
        }],
        children: [],
      };
    }
  }
  assert(extra, '应能构造一条合法但与目标无关的额外线差');
  const extraProof = structuredClone(proof);
  extraProof.root.steps.push(extra);
  const extraReplay = Certificate.verifyProof(extraProof);
  assert.equal(extraReplay.ok, true,
    '额外步骤本身应能公共重放：' + (extraReplay.errors || []).join('；'));
  assert.throws(() => View.render(extraProof, extraReplay.trace), /多余步骤/,
    '完整 View 不得忽略未进入目标证明的额外步骤');

  const childTrace = structuredClone(trace);
  childTrace.children = [{}];
  assert.throws(() => View.render(proof, childTrace), /完整 trace 不一致/);
}

function find(fixture, ctx, initial, target) {
  assertFixtureInput(fixture);
  assert.deepEqual(ctx.rows, fixture.input.rows);
  assert.deepEqual(ctx.clues, fixture.board.clues);
  assert.deepEqual(ctx.target, fixture.input.target);
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(
    fixture.input.N, fixture.input.rows)));
  assert.deepEqual(target, fixture.input.target);
  const proof = proveDefault(fixture.input, fixture.id);
  const checked = verifyView(proof, fixture.expectedOps, fixture.id);
  if (fixture.id === 'normal:B:5x5/[B]5x5-10-7172@r6')
    assertOriginal(checked.rendered, proof, checked.trace, fixture.input);
  else
    assertPromoted(checked.rendered, proof, checked.trace, fixture.input);
  if (!strictCache.has(proof)) {
    checkStrictRejections(proof, checked.trace);
    strictCache.add(proof);
  }
  return proof.root;
}

const strictCache = new WeakSet();

function frozenErrorKind(record) {
  const message = (record.errors || []).join(' | ');
  if (message.includes('b.line-difference')) return 'b.line-difference';
  if (message.includes('b.equal-line-floor')) return 'b.equal-line-floor';
  if (message.includes('count.compare')) return 'count.compare';
  if (message.includes('图卡整行整列引用无效')) return 'line-reference';
  return 'unknown';
}

const sortedObject = object => Object.fromEntries(
  Object.entries(object).sort(([a], [b]) => a.localeCompare(b)));

async function buildFrozenCohort() {
  assert(fs.existsSync(DATA), '缺少 B5 冻结结果：' + DATA);
  const total = { records: 0, errors: 0, accepted: 0, rejected: 0 };
  const byPattern = {}, byCards = {}, byError = {}, byClassification = {};
  const rejectionReasons = {}, entries = [];
  let resultLine = 0;
  const stream = readline.createInterface({
    input: fs.createReadStream(DATA).pipe(zlib.createGunzip()),
  });
  for await (const line of stream) {
    if (!line.trim()) continue;
    resultLine++;
    const record = JSON.parse(line);
    total.records++;
    if (record.status !== 'error') continue;
    total.errors++;
    const proof = record.result?.proof;
    assert(proof, record.id + ': 冻结 error 记录缺少 proof');
    const input = record.input;
    assert.equal(proof.N, input.N, record.id + ': 冻结输出尺寸与原始输入不符');
    assert.deepEqual(proof.rows, input.rows, record.id + ': 冻结输出盘面与原始输入不符');
    assert.deepEqual(proof.target, input.target, record.id + ': 冻结输出目标与原始输入不符');
    assert.deepEqual(proof.clues, input.evidence
      .filter(item => item.kind === 'clue')
      .map(item => ({ cell: item.cell, value: item.value })),
    record.id + ': 冻结输出线索与原始 evidence 不符');
    const expectedTotal = input.evidence.find(item => item.kind === 'total')?.value ?? null;
    assert.equal(proof.total ?? null, expectedTotal,
      record.id + ': 冻结输出总雷数越出原始 evidence');
    const replay = Certificate.verifyProof(structuredClone(proof));
    assert.equal(replay.ok, true, record.id + ': 冻结 proof 不能公共重放');
    const kind = frozenErrorKind(record);
    assert.notEqual(kind, 'unknown', record.id + ': 未知原始渲染错误');
    byError[kind] ||= { accepted: 0, rejected: 0 };
    const classified = View.classify(proof, replay.trace);
    assert(replay.trace.steps.length === classified.chain.length);
    byClassification[classified.classification] =
      (byClassification[classified.classification] || 0) + 1;
    const entry = {
      resultLine,
      inputLine: record.line,
      id: record.id,
      proverInputSha256: record.proverInputSha256,
      originalError: kind,
      chain: classified.chain.slice(),
      status: classified.status,
      classification: classified.classification,
      cardCount: classified.cardCount,
      cards: structuredClone(classified.cards),
      reason: classified.reason,
    };
    entries.push(entry);

    if (classified.status === 'unsupported') {
      assert.equal(classified.cardCount, null);
      assert.deepEqual(classified.cards, []);
      assert(classified.chain.filter(op => op === 'count.compare').length >= 2,
        record.id + ': 未被接收的非多轮比较链');
      assert.match(classified.reason,
        /多次 count\.compare 相消网络需要额外的组关系账本，本轮保留未解|count\.compare 没有给出两个前提去掉共同格后的直接关系/);
      assert.throws(() => View.render(proof, replay.trace), error =>
        error.message === '[B] 完整来源链图卡：' + classified.reason,
      record.id + ': render 与公开分类的拒绝原因不一致');
      rejectionReasons[classified.reason] =
        (rejectionReasons[classified.reason] || 0) + 1;
      byError[kind].rejected++;
      total.rejected++;
      continue;
    }
    assert.equal(classified.status, 'accepted');
    assert.equal(classified.reason, null);
    const rendered = View.render(proof, replay.trace);
    assert(rendered, record.id + ': View 返回 null');
    assert.equal(classified.classification, rendered.analysis.pattern);
    assert.equal(classified.cardCount, rendered.cards.length,
      record.id + ': 公开分类卡数必须等于完整链实际卡数');
    assert.deepEqual(classified.cards, rendered.cards.map(card => ({
      number: card.number,
      recordIndices: card.recordIndices.slice(),
    })), record.id + ': 公开分类的卡与 primitive 对应关系不符');
    assert.equal(rendered.cards.flatMap(card => card.recordIndices).join(','),
      replay.trace.steps.map(entry => entry.index).join(','), record.id + ': primitive 覆盖不完整');
    assertCardQuality(rendered, proof, replay.trace, record.id);
    for (const item of rendered.analysis.records.filter(entry => entry.op === 'source')) {
      if (item.semantics.kind === 'clue') {
        assert(input.evidence.some(evidence => evidence.kind === 'clue' &&
          evidence.cell === item.semantics.clue.cell &&
          evidence.value === item.semantics.clue.value),
        record.id + ': 来源线索不在冻结 evidence 中');
      } else {
        assert(input.evidence.some(evidence => evidence.kind === 'total' &&
          evidence.value === proof.total),
        record.id + ': 来源总雷数不在冻结 evidence 中');
      }
    }
    if (proof.total !== null && proof.total !== undefined)
      assert(rendered.analysis.records.some(entry =>
        entry.semantics?.kind === 'total'), record.id + ': 出现未使用的总雷数');
    byPattern[classified.classification] =
      (byPattern[classified.classification] || 0) + 1;
    byCards[rendered.cards.length] = (byCards[rendered.cards.length] || 0) + 1;
    byError[kind].accepted++;
    total.accepted++;
  }
  assert.equal(total.records, 2215);
  assert.equal(total.errors, 670);
  assert.equal(Object.values(byError).reduce((sum, item) => sum + item.accepted, 0),
    total.accepted);
  assert.equal(Object.values(byError).reduce((sum, item) => sum + item.rejected, 0),
    total.rejected);
  const expectedPatterns = {
    'line-upper-fill': 409,
    'line-parity-fill': 49,
    'source-floor-fill': 29,
    'line-source-compare-upper-fill': 33,
    'source-line-compare-upper-fill': 50,
    'source-line-remainder-fill': 9,
    'source-remainder-implication-cover': 2,
    'source-line-project-remainder-fill': 8,
    'double-floor-remainder-fill': 2,
    'source-line-parity-compare-remainder-fill': 2,
    'two-lines-compare-upper-fill': 2,
  };
  assert.deepEqual(byPattern, expectedPatterns);
  assert.deepEqual(byCards, { 1: 572, 2: 23 });
  assert.deepEqual(byError, {
    'b.line-difference': { accepted: 563, rejected: 68 },
    'b.equal-line-floor': { accepted: 31, rejected: 0 },
    'count.compare': { accepted: 0, rejected: 7 },
    'line-reference': { accepted: 1, rejected: 0 },
  });
  const manifest = {
    schemaVersion: 1,
    view: 'hint-tool/proof_balance_source_chain_view.js',
    certificate: 'hint-tool/proof_certificate.js',
    source: 'DATA/frozen-replay-5fd42c8-cohort/runs/B-5/results.jsonl.gz',
    scope: 'status=error; public Certificate replay plus complete-chain View classification; no Prover re-search',
    counts: {
      records: entries.length,
      verifiedProofs: entries.length,
      accepted: total.accepted,
      unsupported: total.rejected,
      cardCounts: Object.fromEntries(Object.entries(byCards)
        .sort(([a], [b]) => Number(a) - Number(b))),
      byClassification: sortedObject(byClassification),
    },
    records: entries,
  };
  const cohort = { total, byPattern, byCards, byError, rejectionReasons };
  return { manifest, cohort };
}

async function verifyFrozenCohort() {
  const built = await buildFrozenCohort();
  assert(fs.existsSync(MANIFEST), '缺少冻结分类 JSON：' + MANIFEST);
  const frozen = JSON.parse(fs.readFileSync(MANIFEST, 'utf8'));
  assert.deepEqual(frozen, built.manifest,
    '冻结分类 JSON 与当前公共 View 对 670 条冻结 proof 的完整分类不一致');
  return { ...built.cohort, manifestPath: MANIFEST,
    manifestRecords: frozen.records.length, manifestCounts: frozen.counts };
}

module.exports = {
  assertFixtureInput,
  assertOriginalHashes,
  assertCardQuality,
  checkStrictRejections,
  buildFrozenCohort,
  find,
  MANIFEST,
  plain,
  proveDefault,
  verifyFrozenCohort,
  verifyView,
};
