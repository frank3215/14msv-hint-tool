'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const Prover = require('../prover');
const Core = require('../proof_core');
const View = require('../proof_view');
const ChainView = require('../proof_mine_neighbor_cover_chain_view');
const R4 = require('./s5-12508-r4');
const R5 = require('./s5-12508-r5');
const Promoted = require('./s5-12508-r4-promoted');

const OP = 'bool.domino-partner-cover-safe';
const DATA = '/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/S-5/hints.jsonl';
const BANNED = /假设|反设|反证|分类|枚举|矛盾|如果|若|名额|容量|份雷|计数扣减|联立|总雷|坐标|undefined|NaN|\u0001|\u0002|[=≤≥+−]/;
const clone = value => structuredClone(value);
const plain = value => String(value).replace(/<[^>]*>/g, '');
const opsOf = trace => trace.steps.map(entry =>
  entry.step.op || entry.step.rule?.type || '(unknown)');

function inputOf(board) {
  const evidence = board.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value }));
  for (const kind of ['snake', 'domino'])
    if (board[kind] === true) evidence.push({ kind });
  const input = {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence,
  };
  for (const kind of ['snake', 'domino'])
    if (board[kind] === true) input[kind] = true;
  return input;
}

function verified(proof, label) {
  const checked = Prover.verifyProof(clone(proof));
  assert(checked.ok, label + ' 公共重放失败：' + checked.errors.join('；'));
  return { proof: clone(proof), trace: checked.trace };
}

function found(input, label, options) {
  const result = options === undefined
    ? Prover.proveHint(clone(input))
    : Prover.proveHint(clone(input), clone(options));
  assert(result.ok, label + ' 生产搜索未找到证明：' + result.error);
  assert.equal(result.proof.version, 2, label + ' 必须返回 v2 证书');
  assert.equal(result.proof.mode, 'direct', label + ' 必须返回直接证明');
  return { ...verified(result.proof, label), result };
}

function expectSource(source, wanted) {
  assert.equal(source.style, wanted.style);
  assert.deepEqual(source.clue, wanted.clue);
  assert.deepEqual(source.cells, wanted.cells);
  assert.deepEqual(source.covers, wanted.covers);
}

function checkCard(label, run, wanted) {
  const inspected = ChainView.inspect(run.proof, run.trace);
  assert(inspected.ok, label + ' View 未通过整链检查：' + inspected.error);
  const info = inspected.info;
  const rendered = ChainView.render(run.proof, run.trace);
  assert(rendered, label + ' View 未渲染');
  assert.deepEqual(Object.keys(rendered).sort(), ['cards', 'html', 'text', 'writer'],
    label + ' 完整图卡接口必须提供共享 HTML/text 所需的 writer');
  for (const output of [Prover.renderProofText(run.proof), Prover.renderProofHtml(run.proof)])
    assert(plain(output).includes('A为空'), label + ' 共享生产渲染必须保留明确结论');
  assert.equal(rendered.cards.length, 1, label + ' 必须合并为一张结论卡');
  const card = rendered.cards[0];

  assert.deepEqual(info.recordIndices,
    [...Array(run.trace.steps.length).keys()],
    label + ' 单卡必须覆盖全部重放记录');
  assert.equal(info.recordIndices.length, run.proof.root.steps.length);
  assert.equal(info.rule, wanted.rule);
  assert.equal(info.target, wanted.target);
  assert.deepEqual(info.partners, wanted.partners);
  assert.equal(info.sources.length, wanted.sources.length);
  wanted.sources.forEach((source, index) => expectSource(info.sources[index], source));

  assert.equal(plain(card.title), 'A为空');
  assert.equal(card.opts.letters.get(wanted.target), 'A');
  const labels = new Set(['A']);
  for (const cell of wanted.partners) {
    const letter = card.opts.letters.get(cell);
    assert(letter, label + ' 候选格缺少单格字母');
    assert(!labels.has(letter), label + ' 目标与候选的单格字母重复');
    labels.add(letter);
  }
  assert.deepEqual([...labels], ['A', ...'BCDEFGHIJKLMNOPQRSTUVWXYZ'.slice(0, wanted.partners.length)]);

  assert.equal(card.opts.regionColors.has(wanted.target), false,
    label + ' 目标 A 不能进入来源组染色');
  const groupColors = [];
  for (const source of wanted.sources) {
    const colors = new Set(source.group.map(cell => card.opts.regionColors.get(cell)));
    assert.equal(colors.has(undefined), false, label + ' 来源组必须染色');
    assert.equal(colors.size, 1, label + ' 同一来源格组应使用同一颜色');
    groupColors.push([...colors][0]);
  }
  if (groupColors.length > 1)
    assert.equal(new Set(groupColors).size, groupColors.length,
      label + ' 不同来源组应使用不同颜色');
  for (const partner of wanted.partners)
    assert.notEqual(card.opts.regionColors.get(partner),
      card.opts.regionColors.get(wanted.target),
      label + ' 单格候选不能与目标 A 染成同色');

  assert.deepEqual([...card.opts.clueBadges], wanted.badges);
  assert.deepEqual(card.references.clues, wanted.badges.map(([cell]) => cell));
  assert.deepEqual(card.references.groups, wanted.sources.map(source => source.group));
  assert.deepEqual([...card.opts.newCells], [wanted.target]);
  const expectedAfter = info.initial.slice();
  expectedAfter[wanted.target] = 0;
  assert.deepEqual(Array.from(card.after), expectedAfter);

  const shown = plain(card.title + '\n' + card.text);
  assert(!BANNED.test(shown), label + ' 卡面出现禁用推理词或公式');
  assert(!/[0-9]/.test(shown), label + ' 卡面数字必须只来自线索序号');
  for (const [, badge] of wanted.badges)
    assert(shown.includes('线索 ' + badge), label + ' 缺少线索序号 ' + badge);
  assert(shown.includes('合起来至多有一颗雷'));
  assert(shown.includes('不能与A同时是雷'));
  assert(shown.includes('A为空'));
  assert((shown.match(/至多有一颗雷/g) || []).length >= wanted.sources.length + 1);
  if (wanted.rule === 'snake') {
    assert(shown.includes('按 [S]，每颗雷的上下左右至少有一格也是雷。'));
    assert(!/恰好有一个|恰有|唯一搭档/.test(shown),
      'S 规则不能误写成恰好一个正交雷邻');
  } else if (wanted.rule === 'domino') {
    assert(shown.includes('按 [D]，每颗雷恰好有一个上下左右相邻的雷搭档。'));
    assert(!shown.includes('[S]'));
  } else {
    assert(shown.includes(
      '按 [D] 与 [S] 的共同要求，每颗雷的上下左右至少有一格也是雷；' +
      '[D] 另外要求每颗雷恰好只有一个雷搭档。'));
    assert(!/\[S\][^。；]*恰好/.test(shown),
      'D+S 图卡不能把 S 误写成恰好一个');
  }

  assert(rendered.html.includes('pd-mine-neighbor-cover-chain'));
  assert(rendered.html.includes('proof-wiki.html#mine-neighbor-cover'));
  assert(rendered.text.startsWith('第 1 步：A为空。'));
  assert(!/undefined|NaN|\u0001|\u0002/.test(rendered.html + rendered.text));
  const writer = View.createProofWriter(run.proof);
  assert.equal(rendered.html, writer.html(run.proof, rendered.cards, []),
    label + ' HTML 必须由返回的同一张 card 生成');
  assert.equal(rendered.text, writer.text(rendered.cards),
    label + ' text 必须由返回的同一张 card 生成');
  return { info, rendered, card };
}

function reject(label, proof, trace, message) {
  const result = ChainView.inspect(proof, trace);
  assert.equal(result.ok, false, label + ' 不应被接受');
  if (message) assert.match(result.error, message, label + ' 拒绝原因不符');
  assert.equal(ChainView.render(proof, trace), null, label + ' render 必须返回 null');
  assert(ChainView.analyze(proof, trace) === null, label + ' analyze 必须返回 null');
  return label;
}

// 1. Frozen rows and exact proverInput.
const lines = fs.readFileSync(DATA, 'utf8').trimEnd().split(/\r?\n/);
const frozen4 = JSON.parse(lines[4]);
const frozen5 = JSON.parse(lines[5]);
const exact4 = {
  N: 5,
  rows: ['?.1..', '..1..', '11...', '.....', '.....'],
  target: { cell: 1, value: 0 },
  evidence: [
    { kind: 'clue', cell: 2, value: 1 },
    { kind: 'snake' },
  ],
  snake: true,
};
const exact5 = {
  N: 5,
  rows: ['??1..', '..1..', '11...', '.....', '.....'],
  target: { cell: 5, value: 0 },
  evidence: [
    { kind: 'clue', cell: 10, value: 1 },
    { kind: 'snake' },
  ],
  snake: true,
};
assert.equal(frozen4.id, 'normal:S:5x5/[S]5x5-10-12508@r4');
assert.equal(frozen5.id, 'normal:S:5x5/[S]5x5-10-12508@r5');
assert.deepEqual(frozen4.proverInput, exact4);
assert.deepEqual(frozen5.proverInput, exact5);
assert.equal(Object.hasOwn(frozen4.proverInput, 'total'), false);
assert.equal(Object.hasOwn(frozen5.proverInput, 'total'), false);
assert.deepEqual(inputOf(R4.board), exact4);
assert.deepEqual(inputOf(R5.board), exact5);

// 2. Default no-options production results and single-card views.
const r4 = found(exact4, 'r4');
const r5 = found(exact5, 'r5');
const promotedInput = inputOf(Promoted.board);
const promoted = found(promotedInput, '推广盘');
assert.equal(Object.hasOwn(promotedInput, 'total'), false);

for (const [label, run, expectedLength] of [
  ['r4', r4, 2], ['r5', r5, 2], ['推广盘', promoted, 3],
]) {
  assert.equal(run.proof.snake, true);
  assert.equal(run.proof.domino, false);
  assert.equal(run.proof.total, null);
  assert.equal(run.proof.root.steps.length, expectedLength);
  assert(run.result.method === '统一算子推导');
}
assert.deepEqual(opsOf(r4.trace), ['source', OP]);
assert.deepEqual(opsOf(r5.trace), ['source', OP]);
assert.deepEqual(opsOf(promoted.trace), ['source', 'source', OP]);

const r4View = checkCard('r4', r4, {
  rule: 'snake', target: 1, partners: [6],
  badges: [[2, '①']],
  sources: [{
    style: 'bound', clue: { cell: 2, value: 1 },
    cells: [1, 3, 6, 8], group: [3, 6, 8], covers: [6],
  }],
});
const r5View = checkCard('r5', r5, {
  rule: 'snake', target: 5, partners: [6],
  badges: [[10, '①']],
  sources: [{
    style: 'bound', clue: { cell: 10, value: 1 },
    cells: [5, 6, 15, 16], group: [6, 15, 16], covers: [6],
  }],
});
const promotedView = checkCard('推广盘', promoted, {
  rule: 'snake', target: 12, partners: [7, 11, 13, 17],
  badges: [[6, '①'], [18, '②']],
  sources: [
    {
      style: 'bound', clue: { cell: 6, value: 1 },
      cells: [7, 11, 12], group: [7, 11], covers: [7, 11],
    },
    {
      style: 'bound', clue: { cell: 18, value: 1 },
      cells: [12, 13, 17], group: [13, 17], covers: [13, 17],
    },
  ],
});
assert.deepEqual(promotedView.info.sources.map(source => source.covers),
  [[7, 11], [13, 17]], '两个来源必须各覆盖一侧，不允许单组覆盖全部');
assert(promotedView.info.sources.every(source =>
  source.covers.length < promotedView.info.partners.length),
  '单条来源都不足以覆盖全部正交候选');

// 3. Either single source alone is insufficient in the public production entry.
for (const [label, keep] of [
  ['仅保留左上来源', 0], ['仅保留右下来源', 1],
]) {
  const partial = clone(promotedInput);
  partial.evidence = [
    clone(promotedInput.evidence[keep]),
    { kind: 'snake' },
  ];
  const result = Prover.proveHint(partial);
  assert.equal(result.ok, false, label + ' 不应独立证明目标');
}

// 4. [D] uses the same simple-source-to-cover shape through the public atomic
// production entry. The no-options path currently prefers the older one-step
// domino-partner-cover-cap rule, which this narrow View deliberately rejects.
const dominoInput = clone(promotedInput);
delete dominoInput.snake;
dominoInput.domino = true;
dominoInput.evidence = [
  ...promotedInput.evidence.filter(item => item.kind === 'clue'),
  { kind: 'domino' },
];
const dominoDefaultResult = Prover.proveHint(clone(dominoInput));
assert(dominoDefaultResult.ok);
const dominoDefault = verified(dominoDefaultResult.proof, 'D 默认');
assert.deepEqual(opsOf(dominoDefault.trace), ['domino-partner-cover-cap']);
assert.equal(ChainView.render(dominoDefault.proof, dominoDefault.trace), null,
  '旧一步几何算子的证明不应被本窄 View 冒充整链渲染');

const dominoAtomic = found(dominoInput, 'D atomicOnly', { atomicOnly: true });
assert.equal(dominoAtomic.proof.domino, true);
assert.equal(dominoAtomic.proof.snake, undefined);
assert.equal(dominoAtomic.proof.total, null);
assert.deepEqual(opsOf(dominoAtomic.trace), ['count.source', 'count.source', OP]);
const dominoView = checkCard('D atomicOnly', dominoAtomic, {
  rule: 'domino', target: 12, partners: [7, 11, 13, 17],
  badges: [[6, '①'], [18, '②']],
  sources: [
    {
      style: 'prop', clue: { cell: 6, value: 1 },
      cells: [7, 11, 12], group: [7, 11], covers: [7, 11],
    },
    {
      style: 'prop', clue: { cell: 18, value: 1 },
      cells: [12, 13, 17], group: [13, 17], covers: [13, 17],
    },
  ],
});

// 5. Legal full-board rules and D+S coexistence must not break the same chain.
const combinedProof = clone(promoted.proof);
Object.assign(combinedProof, {
  conn: true,
  outside: true,
  quad: true,
  triple: true,
  balance: true,
  domino: true,
});
const combinedRun = verified(combinedProof, 'D+S 与全盘规则组合');
assert.equal(combinedRun.proof.snake, true);
assert.equal(combinedRun.proof.domino, true);
for (const key of ['conn', 'outside', 'quad', 'triple', 'balance'])
  assert.equal(combinedRun.proof[key], true);
const combinedView = checkCard('D+S 与全盘规则组合', combinedRun, {
  rule: 'domino+snake', target: 12, partners: [7, 11, 13, 17],
  badges: [[6, '①'], [18, '②']],
  sources: [
    {
      style: 'bound', clue: { cell: 6, value: 1 },
      cells: [7, 11, 12], group: [7, 11], covers: [7, 11],
    },
    {
      style: 'bound', clue: { cell: 18, value: 1 },
      cells: [12, 13, 17], group: [13, 17], covers: [13, 17],
    },
  ],
});

// 6. Strict whole-chain rejection support.
const rejected = [];
const r4Proof = r4.proof, r4Trace = r4.trace;

rejected.push(reject('缺少完整 trace', clone(r4Proof), undefined));
rejected.push(reject('proof 与另一盘 trace 错配', clone(r4Proof), clone(r5.trace)));
{
  const trace = clone(r4Trace);
  trace.steps = trace.steps.slice(0, 1);
  trace.after = trace.steps[0].after.slice();
  rejected.push(reject('截断 trace', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps.push({ ...clone(trace.steps[1]), index: 2 });
  rejected.push(reject('多出 trace 记录', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.scope = 'case:a';
  rejected.push(reject('篡改 trace 根 scope', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[0].scope = 'case:a';
  rejected.push(reject('篡改步骤 scope', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[0].index = 4;
  rejected.push(reject('篡改 trace 步骤序号', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[1].before[3] = 0;
  rejected.push(reject('篡改 trace before', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[1].after[3] = 0;
  rejected.push(reject('篡改 trace after', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[0].refs[0].value = 9;
  rejected.push(reject('篡改 trace refs', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[0].facts[0].id = 9;
  rejected.push(reject('篡改 trace facts', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[0].premises[0].source.known = 1;
  rejected.push(reject('篡改 source premise', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[0].reads.pop();
  rejected.push(reject('篡改 source reads', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[1].children = [{}];
  rejected.push(reject('trace 末步夹带 child', clone(r4Proof), trace));
}
{
  const trace = clone(r4Trace);
  trace.steps[1].step.claims[0].prop.body.val = 1;
  rejected.push(reject('篡改末步 claims', clone(r4Proof), trace));
}
{
  const proof = clone(r4Proof);
  proof.root.steps[1].claims[0].prop.body.val = 1;
  rejected.push(reject('proof 末步结论改成雷', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.steps[0].bound.value = 0;
  rejected.push(reject('篡改 source bound', proof, clone(r4Trace)));
}
{
  const proof = clone(promoted.proof);
  proof.root.steps[2].premises = [proof.root.steps[2].premises[0]];
  rejected.push(reject('推广盘末步漏掉一条来源', proof, clone(promoted.trace)));
}
{
  const proof = clone(promoted.proof);
  proof.root.steps[2].premises = [
    proof.root.steps[2].premises[0],
    clone(proof.root.steps[2].premises[0]),
  ];
  rejected.push(reject('推广盘末步重复前提', proof, clone(promoted.trace)));
}
{
  const proof = clone(r4Proof);
  const state = Array.from(Core.parseRows(proof.N, proof.rows));
  const { m, U } = Core.clueInfo(state, { cell: 7, value: 1 }, Core.buildAdj(proof.N));
  const extra = {
    kind: 'bound', id: 2,
    bound: { cells: U.slice().sort((a, b) => a - b), side: 'exact', value: 1 - m },
    rule: { type: 'source', from: [{ kind: 'clue', cell: 7, value: 1 }] },
  };
  proof.clues.push({ cell: 7, value: 1 });
  proof.root.steps.splice(1, 0, extra);
  const authentic = verified(proof, '额外未用 source 的公共证明');
  rejected.push(reject('公共有效但未使用的额外 source', authentic.proof,
    authentic.trace, /逐条使用全部来源/));
}
{
  const proof = clone(r4Proof);
  proof.clues.push({ cell: 7, value: 1 });
  const after = Array.from(Core.parseRows(proof.N, proof.rows));
  after[1] = 0;
  const { m, U } = Core.clueInfo(after, { cell: 7, value: 1 }, Core.buildAdj(proof.N));
  proof.root.steps.push({
    kind: 'bound', id: 2,
    bound: { cells: U.slice().sort((a, b) => a - b), side: 'exact', value: 1 - m },
    rule: { type: 'source', from: [{ kind: 'clue', cell: 7, value: 1 }] },
  });
  const authentic = verified(proof, '末步后附加有效 source 的公共证明');
  rejected.push(reject('末步后附加有效额外步骤', authentic.proof, authentic.trace));
}
{
  const proof = clone(r4Proof);
  proof.root.imports = [{ kind: 'bound', scope: 'root', id: 1 }];
  rejected.push(reject('注入 import', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.assumptions = [{ kind: 'cell', cell: 1, val: 1 }];
  rejected.push(reject('注入 assumption', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.children = [{}];
  rejected.push(reject('注入根 children', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.total = 1;
  rejected.push(reject('注入 total', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.snake = false;
  proof.domino = false;
  rejected.push(reject('关闭 S 和 D', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.version = 1;
  rejected.push(reject('V1 证明', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.mode = 'refutation';
  rejected.push(reject('反证模式', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.scope = 'case:a';
  rejected.push(reject('根 scope 不是 root', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.direct = false;
  rejected.push(reject('根 direct 标记被关闭', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.finish = { type: 'conflict', conflict: { type: 'clue-conflict' } };
  rejected.push(reject('终点不是 goal', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.steps[1].op = 'bool.domino-partner-cover-cap';
  rejected.push(reject('末步算子名不符', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.steps[1].args = { extra: true };
  rejected.push(reject('末步携带额外 args', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.root.steps[0].rule.from[0].cell = 7;
  rejected.push(reject('source 引用授权外线索', proof, clone(r4Trace)));
}
{
  const proof = clone(dominoAtomic.proof);
  proof.root.steps[0].claims[0].prop.body.value = 0;
  rejected.push(reject('篡改 count.source claim', proof, clone(dominoAtomic.trace)));
}
{
  const proof = clone(r4Proof);
  proof.facts[1] = 0;
  rejected.push(reject('篡改证明初始 facts', proof, clone(r4Trace)));
}
{
  const proof = clone(r4Proof);
  proof.clues[0].value = 2;
  rejected.push(reject('篡改授权 clue 数值', proof, clone(r4Trace)));
}
for (const key of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e']) {
  const proof = clone(r4Proof);
  proof[key] = true;
  rejected.push(reject('全局改变数字读法 ' + key, proof, clone(r4Trace)));
}
for (const key of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e']) {
  const proof = clone(r4Proof);
  proof.clues[0][key] = true;
  const checked = verified(proof, 'clue 级 ' + key + ' 公共重放');
  rejected.push(reject('clue 级读法 flag ' + key, proof, checked.trace));
}

console.log('PASS frozen r4/r5 lines 5/6：proverInput 精确一致，均无 total');
console.log('PASS default r4：v2 direct，2 步 source → ' + OP + '，1 卡，候选 [' +
  r4View.info.partners.join(',') + ']，组色 ' +
  [...new Set(r4View.card.references.groups[0].map(cell =>
    r4View.card.opts.regionColors.get(cell)))].join('/'));
console.log('PASS default r5：v2 direct，2 步 source → ' + OP + '，1 卡，候选 [' +
  r5View.info.partners.join(',') + ']，组色 ' +
  [...new Set(r5View.card.references.groups[0].map(cell =>
    r5View.card.opts.regionColors.get(cell)))].join('/'));
console.log('PASS default promotion：v2 direct，3 步 source → source → ' + OP +
  '，1 卡，候选 [' + promotedView.info.partners.join(',') + ']，组色 ' +
  [...new Set(promotedView.card.references.groups.flat().map(cell =>
    promotedView.card.opts.regionColors.get(cell)))].join('/') +
  '，任一单来源均不足以单独证明');
console.log('PASS D atomicOnly：v2 direct，3 步 count.source → count.source → ' + OP +
  '，1 卡，[D] 唯一搭档规则；默认 D 仍选旧一步 domino-partner-cover-cap，须父接线或生产选择调整');
console.log('PASS D+S 与全盘规则组合：conn/outside/quad/triple/balance 同开，1 卡，正文同时保留至少与恰好边界');
console.log('PASS view：单卡覆盖完整 trace，A 永不着色，候选字母互异，HTML/text 同源，S 写“至少”、D 写“恰好一个”、D+S 分句说明');
console.log('PASS strict rejections：' + rejected.length + ' 类，含缺失/截断/额外 trace、scope/before/after/refs/facts/premises/reads/claims 篡改、' +
  '未用额外 source、末尾额外步骤、imports/assumptions/children、total、改变数字读法的全局与 clue 级 flag、关闭 S/D、V1、反证、错误算子与 args');
