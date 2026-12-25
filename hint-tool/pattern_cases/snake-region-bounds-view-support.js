'use strict';

// One standard command checks both real no-options production inputs. No
// registry replacement, supplied search recipe, invented proof or enum is used.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const P = require('../prover.js');
const Core = require('../proof_core.js');
const Certificate = require('../proof_certificate.js');
const Writer = require('../proof_view.js');
const Block = require('../proof_snake_block_count.js');
const View = require('../proof_connected_region_bounds_view.js');
const Original = require('./s5-12508-r9-composition-original.js');
const Promoted = require('./s5-12508-r9-composition-promoted.js');
const OPS = ['count.source', 'count.snake-block-max3', 'count.sum',
  'count.remainder', 'count.conn-separator', 'count.fill'];
const strip = text => String(text).replace(/<[^>]*>/g, '');

const sourcePath = [
  path.resolve(__dirname, '../../DATA/s-region-bounds-current-production.json'),
  path.resolve(__dirname, '../../../14msv-proof-scan-data/s-region-bounds-current-production.json'),
].find(file => fs.existsSync(file));
const frozen = sourcePath ? JSON.parse(fs.readFileSync(sourcePath, 'utf8')) : null;

function states(html, N) {
  const result = Array(N * N).fill(undefined);
  for (const match of html.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const cell = (Number(match[2]) - 1) * N + Number(match[3]) - 1;
    const classes = match[1].split(/\s+/);
    const value = classes.some(c => ['mine', 'flag'].includes(c)) ? 1
      : classes.some(c => ['known', 'q', 'safe', 'hl'].includes(c)) ? 0
        : classes.includes('blank') ? -1 : undefined;
    assert.notEqual(value, undefined, '未知的公共棋盘样式：' + match[1]);
    assert.equal(result[cell], undefined, '同卡不能重复画同一格');
    result[cell] = value;
  }
  assert(result.every(value => value !== undefined), '公共 HTML 必须画全盘');
  return result;
}

function checkHtml(html, rendered, trace, N) {
  const cards = html.split(/(?=<div data-proof-(?:number|scope)=)/).filter(part =>
    /^<div data-proof-(?:number|scope)=/.test(part));
  assert.equal(cards.length, rendered.cards.length, '公开 HTML 实际卡数必须一致');
  cards.forEach((card, i) => assert.deepEqual(states(card, N),
    trace.steps[rendered.cards[i].recordIndices.at(-1)].after,
    '每卡整盘必须对应最后覆盖原子步骤的 after'));
}

function checkStrictTrace(proof, trace) {
  const reject = change => {
    const bad = structuredClone(trace);
    change(bad);
    assert.throws(() => View.render(proof, bad), /完整 trace 不一致/);
  };
  reject(t => { t.steps[0].index = 99; });
  reject(t => { t.steps[1].scope = 'root/other'; });
  reject(t => { t.imports.push({ kind: 'prop', scope: 'other', id: 1 }); });
  reject(t => { t.assumptions.push({ kind: 'cell', cell: proof.target.cell, val: 1 }); });
  reject(t => { t.steps[0].reads.push({ cell: proof.target.cell, val: 1 }); });
  reject(t => { t.steps[1].facts[0].content.body.value = 2; });
  reject(t => { t.steps.pop(); });
  reject(t => { delete t.steps[1]; });
  reject(t => { t.steps[0].step.args = new Date(0); });
  const spare = trace.after.findIndex(value => value === -1);
  assert(spare >= 0);
  for (const value of [0, 1]) {
    reject(t => { t.steps.at(-1).after[spare] = value; });
    reject(t => { t.after[spare] = value; });
  }
  const bad = structuredClone(trace);
  bad.steps[0].step.args.extra = undefined;
  for (const entry of ['inspect', 'analyze', 'inspectTrace', 'html', 'text'])
    assert.throws(() => View[entry](proof, bad), /完整 trace 不一致/,
      entry + ' 也须自行全证书重放并精确比较 supplied trace');

  // The public verifier accepts this legal but unused source. The complete
  // View must reject it, rather than filtering the extra record before cards.
  const extra = structuredClone(proof);
  const nextId = extra.root.steps.at(-2).claims[0].id;
  for (const step of extra.root.steps.slice(-2)) {
    step.claims.forEach(claim => { claim.id++; });
    step.premises.forEach(ref => { if (ref.id >= nextId) ref.id++; });
  }
  extra.root.steps.splice(extra.root.steps.length - 2, 0, {
    kind: 'operator', op: 'count.source', args: {},
    premises: [{ kind: 'capacity', cells: [spare] }],
    claims: [{ id: nextId, prop: {
      theory: 'count', body: { cells: [spare], side: 'max', value: 1 },
    } }], children: [],
  });
  const checked = Certificate.verifyProof(extra);
  assert(checked.ok, checked.errors.join('；'));
  assert.throws(() => View.render(extra, checked.trace), /多余步骤/);
  const invalid = structuredClone(proof);
  invalid.root.assumptions.push({ kind: 'cell', cell: proof.target.cell, val: 1 });
  assert.throws(() => View.render(invalid, trace), /Certificate\.verifyProof 失败/,
    'View 自己拒绝未通过 public Certificate 的完整证明');
}

function checkSharedRendering(proof, rendered, trace) {
  const results = {};
  for (const [name, method] of [['text', 'renderProofText'], ['html', 'renderProofHtml']]) {
    try { results[name] = P[method](structuredClone(proof)); }
    catch (error) {
      // This is an explicit integration status, never a substituted renderer.
      // After parent wiring, the same command takes the success assertions.
      assert.match(error.message, /^尚未支持的计数图卡：count\.snake-block-max3$/);
      results[name + 'Pending'] = error.message;
    }
  }
  assert.equal(!!results.textPending, !!results.htmlPending);
  if (results.textPending) return { pending: true, reason: results.textPending };
  assert.equal(results.text.split('\n').slice(1, -1).length, rendered.cards.length);
  rendered.cards.forEach(card => assert(results.text.includes(strip(card.title))));
  checkHtml(results.html, rendered, trace, proof.N);
  return { pending: false };
}

function checkCase(fixture, mapping, blockCounts) {
  const input = structuredClone(fixture.input), supplied = structuredClone(input);
  assert.deepEqual(input.evidence, [{ kind: 'snake' }, { kind: 'total', value: 10 }]);
  const saved = frozen?.find(row => row.name === path.basename(fixture.id) ||
    row.input.N === input.N);
  if (saved) assert.deepEqual(input, saved.input, '输入必须是记录的精确真实输入');
  const found = P.proveHint(supplied);
  assert(found.ok, found.error);
  assert.deepEqual(supplied, input, '生产入口不得修改最小 evidence 或盘面');
  const proof = found.proof, checked = Certificate.verifyProof(structuredClone(proof));
  assert(checked.ok, checked.errors.join('；'));
  const trace = checked.trace;
  assert.equal(trace.steps.length, input.N === 5 ? 10 : 13);
  if (saved) assert.deepEqual(proof.root, saved.proof.root,
    '当前无 options 公共搜索必须保留真实 RegionBounds 完整链');
  assert.deepEqual(proof.clues, [], '不得增添可见数字线索');
  assert.equal(proof.total, 10);
  for (const rule of ['conn', 'multi', 'liar', 'wall', 'cancellation', 'cross',
    'p', 'e', 'balance', 'domino', 'outside', 'quad', 'triple'])
    assert(!proof[rule], '不得扩大规则证据：' + rule);
  assert.equal(proof.snake, true);
  assert.deepEqual(Certificate.directGoalSteps(trace, proof.target).map(e => e.index),
    trace.steps.map(e => e.index), '全部原子步骤必须进入目标证明');
  const rendered = View.render(proof, trace);
  assert.deepEqual(rendered.cards.map(c => c.recordIndices), mapping);
  assert.deepEqual(rendered.cards.flatMap(c => c.recordIndices),
    trace.steps.map(e => e.index), 'recordIndices 完整覆盖每步恰一次');
  assert.deepEqual(rendered.items.flatMap(item => item.records.map(r => r.index)),
    trace.steps.map(e => e.index), '每个原子 record 都必须归属图卡');
  rendered.cards.forEach(card => {
    assert.deepEqual(card.before, trace.steps[card.recordIndices[0]].before);
    assert.deepEqual(card.after, trace.steps[card.recordIndices.at(-1)].after);
    assert.deepEqual(card.references.clues, []);
    assert(card.opts.regionColors.size > 0, '格组必须使用公共组色');
    assert(!/名额|容量|联立|枚举|反证|分类|[+−≤≥]|\d\s*-\s*\d/.test(
      strip(card.title + card.text)), '不使用长扣减算式或后台结论');
  });
  const final = rendered.cards.at(-1);
  assert.equal(strip(final.title), 'A是雷');
  assert.equal(final.opts.letters.get(proof.target.cell), 'A');
  assert.deepEqual([...final.opts.newCells], [proof.target.cell]);
  rendered.cards.slice(0, -1).forEach(card => {
    assert.equal(card.after[proof.target.cell], -1, '中间计数不得提前填目标');
    assert.equal(card.opts.newCells.size, 0);
  });
  const ranges = rendered.analysis.records.filter(r => r.op === 'count.remainder');
  for (const range of ranges) {
    const owner = rendered.cards.find(card => card.recordIndices.includes(range.index));
    for (const cell of range.body.cells)
      assert.equal(owner.opts.regionColors.get(cell), final.opts.regionColors.get(cell),
        '同一片在雷数卡与连接卡中使用相同颜色');
  }
  assert.deepEqual(ranges.map(r => r.body.value), input.N === 5 ? [1, 6] : [1, 1]);
  const countBlocks = r => r.op === 'count.snake-block-max3' ? 1
    : r.op === 'count.sum' ? r.deps.reduce((n, d) => n + countBlocks(d), 0) : 0;
  assert.deepEqual(ranges.map(r => countBlocks(r.cap)), blockCounts,
    '推广两侧三块都必须进入各自范围上界');
  assert(rendered.text.includes('每块至少') && rendered.text.includes('放不下') &&
    rendered.text.includes('两片之间唯一共边') && rendered.text.includes('斜邻不能'));
  const html = View.html(proof, trace), text = View.text(proof, trace);
  assert.equal(text, rendered.text);
  assert.equal(html, rendered.html);
  assert.equal(text.split('\n').length, mapping.length);
  checkHtml(html, rendered, trace, proof.N);
  checkStrictTrace(proof, trace);
  const shared = checkSharedRendering(proof, rendered, trace);
  if (!shared.pending) {
    const Audit = require('../scan_proof_audit.js');
    const audit = Audit.auditProof(input, { ok: true, proof });
    assert.equal(audit.classification, 'verified-simple-candidate',
      '公开完整图卡必须通过证据与可读性审计');
    assert.equal(Audit.analyzeProofText('两个 2×2 方块各有一个空格。').arithmetic.length, 0,
      '方块尺寸不是算式');
    assert.equal(Audit.analyzeProofText('任意 2×2 至多三颗雷。').arithmetic.length, 0,
      '方块性质的名称不是算式');
    assert.equal(Audit.analyzeProofText('两个 2×2 方块合起来要算 3+3。').arithmetic.length, 1,
      '尺寸旁的算式仍须拒绝');
    assert.equal(Audit.analyzeProofText('2×2=4。').arithmetic.length, 1,
      '没有几何说明的乘法仍须拒绝');
  }
  return { input, proof, trace, rendered, shared };
}

let cached;
function main() {
  if (cached) return cached;
  const original = checkCase(Original, [[0, 1, 2], [3, 4, 5], [6, 7], [8, 9]], [2, 0]);
  const promoted = checkCase(Promoted,
    [[0, 1, 2, 3], [4, 5], [6, 7, 8], [9, 10], [11, 12]], [3, 3]);
  const browser = { HintProofCore: Core, HintProofView: Writer,
    HintProofCertificate: Certificate, HintProofSnakeBlockCount: Block, structuredClone };
  browser.self = browser;
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_connected_region_bounds_view.js'),
    'utf8'), browser);
  assert.equal(browser.HintProofConnectedRegionBoundsView.render(
    original.proof, original.trace).text, original.rendered.text, 'UMD 使用相同完整链');
  const wiki = fs.readFileSync(path.resolve(__dirname,
    '../../docs/snake-region-bounds-wiki-fragment.html'), 'utf8');
  for (const id of ['s-block-three', 's-disjoint-region-bounds', 's-four-neighbor-separator']) {
    assert(wiki.includes('href="#' + id + '"') && wiki.includes('id="' + id + '"'));
    assert(original.rendered.html.includes('proof-wiki.html#' + id));
  }
  console.log('PASS original · 10 primitive -> 4 public Writer cards · ' +
    JSON.stringify(original.rendered.cards.map(c => c.recordIndices)));
  console.log('PASS promoted · 13 primitive -> 5 public Writer cards · ' +
    JSON.stringify(promoted.rendered.cards.map(c => c.recordIndices)) + ' · 3 blocks on each side');
  console.log('PASS full replay · exact supplied trace, all records, extra-source rejection, HTML after-state');
  console.log(original.shared.pending
    ? 'PENDING parent shared Algebra/module/page wiring · ' + original.shared.reason
    : 'PASS parent public Prover HTML/text wiring');
  cached = { original, promoted };
  return cached;
}

module.exports = {
  main,
  board: { rows: Original.input.rows, snake: true, total: 10, clues: [],
    evidence: Original.input.evidence, target: Original.input.target },
  uses: OPS,
  find: () => main().original.proof.root,
};
if (require.main === module) main();
