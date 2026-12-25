'use strict';

// Shared read-only checks for the complete [S] four-neighbor separator View.
// Every positive case enters the real default P.proveHint with no options.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const Core = require('../proof_core');
const P = require('../prover');
const Certificate = require('../proof_certificate');
const View = require('../proof_snake_separator_chain_view');

const BANNED = /名额|容量|扣除|扣去|扣减|份雷|联名|枚举|反证|分类|假设|占满|undefined|NaN|count\.conn-separator|count-fill|x\.count-source|\u0001|\u0002/;
const ARITHMETIC = /\d\s*[+\-−=]\s*\d/;
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const clone = value => structuredClone(value);
const sorted = cells => Array.from(cells).sort((a, b) => a - b);
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<')
  .replace(/&gt;/g, '>')
  .replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ')
  .trim();
const sameCells = (a, b) => sorted(a).join(',') === sorted(b).join(',');
const hasCells = (sets, wanted) =>
  sets.filter(cells => sameCells(cells, wanted)).length === 1;

function assertFrozen(inputText, input, hashes) {
  assert.equal(JSON.stringify(input), inputText, '冻结 input 的文本未逐字保留');
  assert.equal(sha256(inputText), hashes.input, '冻结 input 哈希不符');
  assert.equal(sha256(JSON.stringify(input.evidence)), hashes.evidence,
    '最小 evidence 哈希不符');
  assert(!Object.hasOwn(input, 'total'), '冻结 input 不得增加总雷数');
  assert.equal(input.snake, true);
}

function runDefault(input) {
  const before = JSON.stringify(input);
  const result = P.proveHint(clone(input));
  assert.equal(result.ok, true, '真实默认无 options 入口失败：' + result.error);
  assert.equal(JSON.stringify(input), before, '真实默认入口不得修改冻结 input');
  assert.equal(result.proof.version, 2);
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.snake, true);
  assert.equal(result.proof.total, null);
  return result.proof;
}

function verifyView(input, proof, expected) {
  const replay = Certificate.verifyProof(clone(proof));
  assert.equal(replay.ok, true, (replay.errors || []).join('；'));
  const trace = replay.trace;
  const ops = trace.steps.map(entry =>
    entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, expected.ops, '默认证明的实际步骤链不符');
  assert.equal(trace.version, 2);
  assert.equal(trace.scope, 'root');
  assert.equal(trace.status, 'proved');
  assert.deepEqual(trace.finish, { type: 'goal' });
  assert.deepEqual(trace.target, input.target);
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(trace.assumptions, []);
  assert.equal(trace.children?.length || 0, 0);
  for (let index = 0; index < trace.steps.length; index++) {
    const entry = trace.steps[index];
    assert.equal(entry.index, index);
    assert.equal(entry.scope, 'root');
    assert.equal(entry.version, 2);
    assert.equal(entry.children?.length || 0, 0);
  }
  assert.deepEqual(
    Certificate.directGoalSteps(trace, input.target).map(entry => entry.index),
    trace.steps.map((_, index) => index),
    '每步都必须按时序恰好进入一次目标依赖链'
  );

  const initial = Array.from(Core.parseRows(input.N, input.rows));
  assert.deepEqual(trace.before, initial);
  assert.deepEqual(trace.assumed, initial);
  assert.equal(trace.after[input.target.cell], 1);

  const rendered = View.renderChain(proof, trace);
  assert(rendered, '严格 View 必须接受真实默认 source→separator→完整收尾链');
  const unique = expected.ops.at(-1) === 'bool.unique-intersection';
  assert(unique || expected.ops.at(-1) === 'count-fill');
  const completingSource = unique
    ? expected.sources.find(source => source.cells.includes(input.target.cell))
    : null;
  if (unique)
    assert(completingSource, '唯一交集样例必须有一条含目标的 source');
  const expectedConclusions = unique
    ? completingSource.cells.map(cell =>
      ({ cell, val: cell === input.target.cell ? 1 : 0 }))
    : [{ cell: input.target.cell, val: 1 }];
  assert.equal(rendered.cards.length, 1, '整条链必须合成同一张结论卡');
  assert.equal(rendered.items.length, 1);
  assert.deepEqual(rendered.recordIndices,
    trace.steps.map((_, index) => index));
  const card = rendered.cards[0];
  assert.deepEqual(card.recordIndices, rendered.recordIndices);
  assert.equal(card.scope, 'root');
  assert.equal(card.role, 'derive');
  assert.deepEqual(card.before, trace.before);
  assert.deepEqual(card.after, trace.after);
  assert.deepEqual(card.opts.newCells,
    new Set(expectedConclusions.map(item => item.cell)));
  assert.equal(card.opts.targetCell, input.target.cell);

  const analysis = rendered.analysis;
  assert.equal(analysis.chain,
    unique ? 'source-separator-unique' : 'source-separator-fill');
  assert.deepEqual(analysis.target, input.target);
  assert.deepEqual(analysis.recordIndices, rendered.recordIndices);
  assert.deepEqual(analysis.cut, [input.target.cell]);
  const finish = unique ? analysis.unique : analysis.fill;
  assert(finish && finish.kind === (unique ? 'unique' : 'fill'),
    'analysis 必须保留实际原子收尾');
  assert.deepEqual(finish.conclusions, expectedConclusions);
  assert.equal(analysis.fill, unique ? null : finish);
  assert.equal(analysis.unique, unique ? finish : null);
  if (unique) {
    assert.deepEqual(analysis.unique.source.bound.cells,
      sorted(completingSource.cells));
    assert.deepEqual(analysis.unique.clue,
      { cell: completingSource.clue, value: completingSource.count });
    assert.deepEqual(analysis.unique.whole, {
      cells: sorted(completingSource.cells), side: 'exact', value: 1,
    });
    assert.deepEqual(analysis.unique.part,
      { cells: [input.target.cell], side: 'min', value: 1 });
  }
  assert.equal(analysis.sources.length, expected.sources.length);
  for (let index = 0; index < expected.sources.length; index++) {
    const actual = analysis.sources[index];
    const wanted = expected.sources[index];
    assert.equal(actual.clue.cell, wanted.clue);
    assert.equal(actual.clue.value, wanted.count);
    assert.equal(actual.knownFlags, wanted.knownFlags);
    assert.equal(actual.bound.side, 'exact');
    assert.equal(actual.bound.value, wanted.bound);
    assert.deepEqual(actual.bound.cells, sorted(wanted.cells));
  }
  assert.equal(analysis.sides.length, 2);
  for (let index = 0; index < 2; index++) {
    assert.equal(analysis.sides[index].kind, expected.sides[index].kind);
    assert.deepEqual(analysis.sides[index].cells,
      sorted(expected.sides[index].cells));
  }
  assert.deepEqual(proof.clues, expected.clues.map(([cell, value]) =>
    ({ cell, value })), '证明只能读取冻结的最小数字线索');
  assert.deepEqual(card.references.clues.map(cell => cell).sort((a, b) => a - b),
    expected.clues.map(([cell]) => cell).sort((a, b) => a - b));

  assertChainPresentation(rendered, expected);
  return { rendered, replay, trace };
}

function assertChainPresentation(rendered, expected, label = '') {
  const prefix = label ? label + '：' : '';
  const card = rendered.cards[0];
  const title = plain(card.title);
  const body = plain(card.text);
  const fullText = plain(rendered.text) + ' ' + plain(rendered.html);
  assert.equal(title, 'A是雷', prefix + '标题必须直接写结论 A是雷');
  assert(!BANNED.test(title + ' ' + body + ' ' + rendered.text),
    prefix + '卡面含内部名、抽象术语、占位符或禁用的枚举词');
  assert(!ARITHMETIC.test(fullText),
    prefix + '卡面不应要求读者列算式做加减');
  assert(body.includes('[S]') && body.includes('所有雷'),
    prefix + '正文没有说明 [S] 的全体雷约束');
  assert(body.includes('上下左右') && body.includes('不分支') &&
    body.includes('斜角'), prefix + '正文没有说明四邻、不分叉与斜角不连');
  assert(body.includes('已知安全格') && body.includes('不能放雷') &&
    body.includes('挡开'), prefix + '正文没有说明已知安全格挡路');
  assert(body.includes('两边各有雷'),
    prefix + '正文没有交代两侧已有雷');
  assert(body.includes('每条路都必须经过A') &&
    body.includes('雷路上的格都是雷'),
    prefix + '正文没有把必经 A 与雷路直接连起来');
  assert(body.includes('s-four-neighbor-separator') === false &&
    card.text.includes('proof-wiki.html#s-four-neighbor-separator'),
    prefix + '卡面没有用 s-four-neighbor-separator Wiki 入口');
  assert(!card.text.includes('#conn-separator') &&
    !body.includes('八邻') && !/A\s*至少/.test(body),
    prefix + '卡面混入了 C 八邻读法或重复的“A至少一雷”中间卡');
  assert(!body.includes('A是雷'),
    prefix + '正文在组句后重复标题结论');
  if (expected.ops.at(-1) === 'bool.unique-intersection')
    assert(body.includes('这一颗雷就在A上') && body.includes('全为空'),
      prefix + '唯一交集正文没有交代同一线索已在 A 上有雷，因而剩余格全为空');

  const actualGroups = card.references.groups.map(sorted);
  assert.equal(actualGroups.length, expected.groups.length,
    prefix + '多格区域引用数量不符');
  for (const group of expected.groups)
    assert(hasCells(actualGroups, group),
      prefix + '缺少多格区域引用 ' + group.join(','));
  assert.deepEqual(sorted(card.references.singles),
    sorted(expected.singles), prefix + '单格引用范围不符');
  assert.deepEqual(sorted(card.opts.letters.keys()),
    sorted(expected.singles), prefix + '单格字母范围不符');
  const labels = [...card.opts.letters.values()];
  assert.equal(new Set(labels).size, labels.length,
    prefix + '同一张卡出现重复字母');
  assert.equal(card.opts.letters.get(expected.target), 'A',
    prefix + '目标格没有唯一字母 A');
  for (const group of expected.groups)
    for (const cell of group)
      assert.equal(card.opts.letters.has(cell), false,
        prefix + '多格区域不应逐格添加字母');

  const expectedBadges = new Map(expected.badges.map(([cell, value]) =>
    [cell, value]));
  assert.equal(card.opts.clueBadges.size, expectedBadges.size,
    prefix + '线索徽标数量不符');
  for (const [cell, badge] of expectedBadges)
    assert.equal(card.opts.clueBadges.get(cell), badge,
      prefix + `线索 ${cell} 的徽标不符`);
  const actualClues = sorted(card.references.clues);
  assert.deepEqual(actualClues, sorted(expectedBadges.keys()),
    prefix + '线索引用范围不符');

  const expectedColors = new Map(expected.colors);
  assert.equal(card.opts.regionColors.size, expectedColors.size,
    prefix + '区域染色格数不符');
  for (const [cell, color] of expectedColors)
    assert.equal(card.opts.regionColors.get(cell), color,
      prefix + `格 ${cell} 的区域颜色不符`);
  assert(new Set(expectedColors.values()).size <= 2,
    prefix + '多格区域颜色超过蓝/橙两种');
  for (const color of new Set(expectedColors.values()))
    assert(rendered.html.includes('wr-' + color),
      prefix + `HTML 棋盘没有 ${color} 区域染色`);
  assert.deepEqual([...rendered.colors], [...expectedColors],
    prefix + '返回的区域染色映射不符');

  const wikiIds = [...rendered.html.matchAll(
    /proof-wiki\.html#([^"']+)/g)].map(match => match[1]);
  assert.deepEqual(wikiIds, ['s-four-neighbor-separator'],
    prefix + '完整卡必须只链接四邻分隔 Wiki');
  assert(rendered.html.includes('pfig') && rendered.html.length > 1000,
    prefix + '公共 HTML 图卡没有生成');
  assert.equal(typeof rendered.text, 'string');
}

function assertPublicEntries(proof, trace) {
  const original = Certificate.verifyProof;
  let calls = 0;
  Certificate.verifyProof = function (candidate) {
    calls++;
    return original.call(Certificate, candidate);
  };
  try {
    const chain = View.renderChain(clone(proof), clone(trace));
    assert.equal(calls, 1, 'renderChain 必须自行调用 Certificate.verifyProof');
    const rendered = View.render(clone(proof), clone(trace));
    assert.equal(calls, 2, 'render 必须自行调用 Certificate.verifyProof');
    assert.equal(rendered.cards.length, 1);
    const html = View.html(clone(proof), clone(trace));
    assert.equal(calls, 3, 'html 必须自行调用 Certificate.verifyProof');
    assert.equal(html, chain.html);
    const text = View.text(clone(proof), clone(trace));
    assert.equal(calls, 4, 'text 必须自行调用 Certificate.verifyProof');
    assert.equal(text, chain.text);
  } finally {
    Certificate.verifyProof = original;
  }
}

function withAcceptedTrace(trace, action) {
  const original = Certificate.verifyProof;
  Certificate.verifyProof = () => ({
    ok: true, errors: [], trace: clone(trace),
  });
  try {
    return action();
  } finally {
    Certificate.verifyProof = original;
  }
}

let commonRejectsChecked = false;
const branchRejectsChecked = new Set();
function checkStrictRejections(proof, trace) {
  const branch = trace.steps.at(-1)?.step?.op === 'bool.unique-intersection'
    ? 'unique' : 'fill';
  if (!commonRejectsChecked) {
    commonRejectsChecked = true;

    const extraSupplied = clone(trace);
    extraSupplied.steps.push(clone(extraSupplied.steps.at(-1)));
    assert.throws(
      () => View.renderChain(clone(proof), extraSupplied),
      /完整 trace 不一致/,
      'View 必须拒绝 supplied trace 的额外步骤'
    );

    const extraField = clone(trace);
    extraField.extra = true;
    assert.throws(
      () => View.renderChain(clone(proof), extraField),
      /完整 trace 不一致/,
      'View 必须逐字段比较 supplied trace，不能忽略多余字段'
    );

    const extraArrayString = clone(trace);
    extraArrayString.steps.extra = 'hidden-array-field';
    assert.throws(
      () => View.renderChain(clone(proof), extraArrayString),
      /完整 trace 不一致/,
      'View 必须拒绝 trace 数组中额外的字符串属性'
    );

    const extraArraySymbol = clone(trace);
    extraArraySymbol.steps[Symbol('extra-array-field')] = true;
    assert.throws(
      () => View.renderChain(clone(proof), extraArraySymbol),
      /完整 trace 不一致/,
      'View 必须拒绝 trace 数组中额外的符号属性'
    );

    const extraArrayNonEnumerable = clone(trace);
    Object.defineProperty(extraArrayNonEnumerable.steps, 'hidden', {
      value: true, enumerable: false, configurable: true, writable: true,
    });
    assert.throws(
      () => View.renderChain(clone(proof), extraArrayNonEnumerable),
      /完整 trace 不一致/,
      'View 必须拒绝 trace 数组中额外的非枚举属性'
    );

    const typedTrace = clone(trace);
    typedTrace.before = Int8Array.from(typedTrace.before);
    const typedSupplied = clone(typedTrace);
    Object.defineProperty(typedSupplied.before, Symbol('extra-typed-field'), {
      value: true, enumerable: false, configurable: true, writable: true,
    });
    assert.throws(
      () => withAcceptedTrace(typedTrace,
        () => View.renderChain(clone(proof), typedSupplied)),
      /完整 trace 不一致/,
      'View 必须拒绝 typed array 上的额外自有字段'
    );

    const changedTrace = clone(trace);
    changedTrace.steps[1].facts[0].content.value = 2;
    assert.throws(
      () => View.renderChain(clone(proof), changedTrace),
      /完整 trace 不一致/,
      'View 不得信任与公共重放不同的 supplied trace'
    );

    const badCertificate = clone(proof);
    badCertificate.root.steps[0].bound.value += 1;
    assert.throws(
      () => View.renderChain(badCertificate, clone(trace)),
      /Certificate\.verifyProof 失败/,
      'View 必须自行重放整个 proof，不能只比较 supplied trace'
    );

    const extraRoot = clone(proof);
    extraRoot.root.steps.push(clone(extraRoot.root.steps.at(-1)));
    assert.throws(
      () => withAcceptedTrace(trace,
        () => View.renderChain(clone(extraRoot), clone(trace))),
      /步骤数|链型/,
      '即使证书桩误称通过，View 也不得忽略 root 额外步骤'
    );
    assert.throws(
      () => View.renderChain(clone(extraRoot), clone(trace)),
      /Certificate\.verifyProof 失败|步骤数|链型/,
      '真实公共重放也必须拒绝额外 root 步骤'
    );

    const imported = clone(proof);
    imported.root.imports.push({ kind: 'prop', scope: 'root', id: 1 });
    assert.throws(
      () => withAcceptedTrace(trace,
        () => View.renderChain(imported, clone(trace))),
      /没有导入或假设/,
      'View 必须严格拒绝 root imports'
    );

    const assumed = clone(proof);
    assumed.root.assumptions.push({ kind: 'cell', cell: 0, val: 0 });
    assert.throws(
      () => withAcceptedTrace(trace,
        () => View.renderChain(assumed, clone(trace))),
      /没有导入或假设/,
      'View 必须严格拒绝 root assumptions'
    );

    const branchedRoot = clone(proof);
    branchedRoot.root.children = [{}];
    assert.throws(
      () => withAcceptedTrace(trace,
        () => View.renderChain(branchedRoot, clone(trace))),
      /没有子节点/,
      'View 必须严格拒绝 root children'
    );

    const branchedTrace = clone(trace);
    branchedTrace.steps[0].children = [{}];
    assert.throws(
      () => withAcceptedTrace(branchedTrace,
        () => View.renderChain(clone(proof), clonedTrace(branchedTrace))),
      /不进入目标依赖链|步骤|分支/,
      'View 必须严格拒绝 trace 步骤里的子证明'
    );
  }

  function clonedTrace(value) {
    return clone(value);
  }

  if (branchRejectsChecked.has(branch)) return;
  branchRejectsChecked.add(branch);

  // These cases deliberately bypass public certificate replay only inside
  // this process, so the View's own mathematical checks must still reject
  // tampered proofs and matching traces.
  const badSourceTrace = clone(trace);
  const badSourceProof = clone(proof);
  badSourceProof.root.steps[0].bound.cells = branch === 'fill' ? [15] : [2, 3];
  badSourceTrace.steps[0].step.bound.cells =
    badSourceProof.root.steps[0].bound.cells.slice();
  assert.throws(
    () => withAcceptedTrace(badSourceTrace,
      () => View.renderChain(badSourceProof, clonedTrace(badSourceTrace))),
    /source 格组无法/,
    'View 必须独立重算 source 格组'
  );

  if (branch === 'fill') {
    const bypassTrace = clone(trace);
    const bypassProof = clone(proof);
    // Open cell 13. The authorized clue 10 and both source counts remain true,
    // but flag 9 now reaches [15,16] through 8–13–18–17 without crossing A.
    bypassProof.rows[2] = '11?..';
    bypassProof.facts[13] = Core.UNK;
    for (const state of [bypassTrace.before, bypassTrace.assumed, bypassTrace.after])
      state[13] = Core.UNK;
    for (const entry of bypassTrace.steps) {
      entry.before[13] = Core.UNK;
      entry.after[13] = Core.UNK;
    }
    bypassTrace.steps[1].reads = bypassTrace.steps[1].reads
      .filter(read => read.cell !== 13);
    assert.throws(
      () => withAcceptedTrace(bypassTrace,
        () => View.renderChain(bypassProof, clonedTrace(bypassTrace))),
      /四邻相通/,
      'View 必须独立检查四邻分隔，不能只信目标算子标签'
    );

    const badFillTrace = clone(trace);
    const badFillProof = clone(proof);
    badFillProof.root.steps[2].conclusions[0].val = Core.SAFE;
    badFillTrace.steps[2].step.conclusions[0].val = Core.SAFE;
    badFillTrace.steps[2].after[proof.target.cell] = Core.SAFE;
    badFillTrace.after[proof.target.cell] = Core.SAFE;
    assert.throws(
      () => withAcceptedTrace(badFillTrace,
        () => View.renderChain(badFillProof, clonedTrace(badFillTrace))),
      /推成雷/,
      'View 必须独立检查 count-fill 的唯一定格结论'
    );
    return;
  }

  const badArgsTrace = clone(trace);
  const badArgsProof = clone(proof);
  badArgsProof.root.steps[2].args.val = 0;
  badArgsTrace.steps[2].step.args.val = 0;
  assert.throws(
    () => withAcceptedTrace(badArgsTrace,
      () => View.renderChain(badArgsProof, clonedTrace(badArgsTrace))),
    /val=1/,
    'View 必须独立要求唯一交集只推出 val=1 的单格目标雷'
  );

  const badClueTrace = clone(trace);
  const badClueProof = clone(proof);
  badClueProof.root.steps[2].premises[0].cell = 7;
  badClueTrace.steps[2].step.premises[0].cell = 7;
  badClueTrace.steps[2].refs[0].cell = 7;
  badClueTrace.steps[2].premises[0].ref.cell = 7;
  assert.throws(
    () => withAcceptedTrace(badClueTrace,
      () => View.renderChain(badClueProof, clonedTrace(badClueTrace))),
    /原授权线索/,
    'View 必须独立核对唯一交集使用的是产生目标 source 的原授权线索'
  );

  const badExtraTrace = clone(trace);
  const badExtraProof = clone(proof);
  const safeIndex = badExtraProof.root.steps[2].claims
    .findIndex(claim => claim.prop.body.val === 0);
  badExtraProof.root.steps[2].claims[safeIndex].prop.body.cell = 0;
  badExtraTrace.steps[2].step.claims[safeIndex].prop.body.cell = 0;
  badExtraTrace.steps[2].facts[safeIndex].content.body.cell = 0;
  assert.throws(
    () => withAcceptedTrace(badExtraTrace,
      () => View.renderChain(badExtraProof, clonedTrace(badExtraTrace))),
    /缺失、额外或顺序/,
    'View 必须拒绝超出 source 剩余未知格或遗漏其中安全格的唯一交集结论'
  );

  const badAfterTrace = clone(trace);
  const outside = badAfterTrace.steps[2].before
    .findIndex((value, cell) => value === Core.UNK &&
      cell !== proof.target.cell &&
      !proof.root.steps[0].bound.cells.includes(cell));
  assert(outside >= 0, '唯一交集样例应保留 source 以外的未知格');
  badAfterTrace.steps[2].after[outside] = Core.SAFE;
  badAfterTrace.after[outside] = Core.SAFE;
  assert.throws(
    () => withAcceptedTrace(badAfterTrace,
      () => View.renderChain(clone(proof), clonedTrace(badAfterTrace))),
    /其余未知格全部写成空/,
    'View 必须独立核对唯一交集只改变该 source 全部未知格'
  );
}

let boundaryChecked = false;
function checkR9Boundary() {
  if (boundaryChecked) return;
  boundaryChecked = true;
  const input = {
    N: 5,
    rows: ['.F...', '..31?', '..?00', '..4??', '.....'],
    target: { cell: 2, value: 1 },
    evidence: [
      { kind: 'clue', cell: 8, value: 1 },
      { kind: 'snake' },
    ],
    snake: true,
  };
  const expected = {
    ops: ['source', 'count.conn-separator', 'bool.unique-intersection'],
    target: 2,
    sources: [
      { clue: 8, count: 1, knownFlags: 0, bound: 1, cells: [2, 3, 4] },
    ],
    sides: [
      { kind: 'flag', cells: [1] },
      { kind: 'source', cells: [2, 3, 4] },
    ],
    groups: [[3, 4]],
    singles: [1, 2],
    clues: [[8, 1]],
    badges: [[8, '①']],
    colors: [[3, 'blue'], [4, 'blue']],
  };
  const proof = runDefault(input);
  const { trace } = verifyView(input, proof, expected);
  checkStrictRejections(proof, trace);
  assertPublicEntries(proof, trace);
  return proof;
}

function findAndCheck(input, expected) {
  const proof = runDefault(input);
  const { trace } = verifyView(input, proof, expected);
  checkStrictRejections(proof, trace);
  assertPublicEntries(proof, trace);
  checkR9Boundary();
  return proof;
}

module.exports = {
  assertChainPresentation,
  assertFrozen,
  assertPublicEntries,
  checkR9Boundary,
  checkStrictRejections,
  findAndCheck,
  verifyView,
};
