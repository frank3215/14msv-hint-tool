'use strict';

// Acceptance support for the [B] single-cell line-difference source.
// Discovery is always the unmodified default Prover.proveHint(input) with no
// options. This module supplies no registry, runtime, search or proof steps.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('../proof_core.js');
const P = require('../prover.js');
const State = require('../proof_state.js');
const Certificate = require('../proof_certificate.js');
const Source = require('../proof_balance_count_source.js');
const View = require('../proof_balance_source_chain_view.js');
const { enumerateBalanceModels } = require('./b-balance-support.js');

const PREFIX = 'dsh-b-known-line-flag-unit-refine-';
const DATA_CANDIDATES = [
  process.env.HINT_B_DATA_DIR,
  path.resolve(__dirname, '..', '..', '..'),
  path.resolve(__dirname, '..', '..', '..', '14msv-proof-scan-data'),
  '/home/cgf/文档/GitHub/14msv-proof-scan-data',
].filter(Boolean);
const DATA = DATA_CANDIDATES.find(candidate =>
  fs.existsSync(path.join(candidate, 'parent-current-representative-proofs.json'))) ||
  DATA_CANDIDATES[0];
const PUBLIC_DIR = path.join(DATA, 'dsh-b-known-line-flag-unit-refine-public');
const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|总雷数|颗旗|undefined|NaN|\u0001|\u0002/;
const ARITHMETIC = /\d\s*[+\-−=≤≥]\s*\d/;
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ').trim();
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const rawOp = step => step.kind === 'operator' ? step.op :
  step.kind === 'derive' ? step.rule?.type : step.rule?.type;
const sorted = cells => cells.slice().sort((a, b) => a - b);
const lineKey = line => line.kind + ':' + line.index;

function assertInputEvidence(board) {
  assert.equal(board.balance, true, '样例必须显式开启 [B]');
  assert.equal(Object.prototype.hasOwnProperty.call(board, 'total'), false,
    '样例不能携带未授权的总雷数证据');
  assert(Array.isArray(board.evidence), '样例缺少精确 evidence');
  const balances = board.evidence.filter(item => item?.kind === 'balance');
  assert.equal(balances.length, 1, 'evidence 中应恰有一个 balance');
  assert.deepEqual(balances[0], { kind: 'balance' });
  const clues = board.evidence.filter(item => item?.kind === 'clue')
    .map(item => ({ cell: item.cell, value: item.value }));
  assert.deepEqual(clues, board.clues || [], '样例线索必须与 evidence 完全一致');
  assert(board.evidence.every(item => item?.kind === 'clue' || item?.kind === 'balance'),
    '样例 evidence 只能包含授权线索和 balance');
  assert(Object.keys(board).every(key =>
    ['rows', 'balance', 'clues', 'evidence', 'target'].includes(key)),
  '样例 board 只能携带盘面事实与精确 evidence');
}

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows), '样例盘面编码无效');
  const facts = Array.from(Core.parseRows(N, board.rows));
  const clues = structuredClone(board.clues || []);
  assert(Core.validTarget(board.target, N * N), '样例目标无效');
  assert.equal(facts[board.target.cell], -1, '目标格必须是未知格');
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues,
    false, false, false, false, false, {}), null, '授权线索与盘面不符');
  return {
    N, n: N * N, rows: board.rows.slice(), clues, facts,
    adj: Core.buildAdj(N), balance: board.balance === true,
    total: board.total ?? null, target: { ...board.target }, version: 2,
  };
}

function inputOf(board) {
  assertInputEvidence(board);
  return {
    N: board.rows.length, rows: board.rows.slice(),
    target: { ...board.target }, evidence: structuredClone(board.evidence),
    balance: board.balance,
  };
}

function checkClaimsOnModels(prop, models) {
  for (const model of models) {
    const cells = model.cells;
    const count = list => list.reduce((sum, cell) => sum + cells[cell], 0);
    if (prop.theory === 'count') {
      const value = count(prop.body.cells);
      if (prop.body.side === 'exact') assert.equal(value, prop.body.value);
      else if (prop.body.side === 'min') assert(value >= prop.body.value);
      else assert(value <= prop.body.value);
    } else if (prop.theory === 'color-difference') {
      const value = count(prop.body.positive) - count(prop.body.negative);
      assert.equal(value, prop.body.value);
    } else if (prop.theory === 'group-parity') {
      assert.equal(count(prop.body.cells) & 1, prop.body.value);
    } else if (prop.theory === 'bool') {
      assert.equal(cells[prop.body.cell], prop.body.val);
    } else {
      assert.fail('未知证明命题理论：' + prop.theory);
    }
  }
}

function publicHtml(proof, fixture) {
  const app = fs.readFileSync(path.join(__dirname, '..', 'index.html'), 'utf8');
  const css = [...app.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style>/g)]
    .map(match => match[1]).join('\n');
  const title = String(fixture.id).replace(/[&<>"]/g, ch =>
    ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[ch]);
  return `<!doctype html>
<html lang="zh-CN" data-theme="dark">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>${title}</title>
<style>
${css}
body{padding:24px;max-width:1150px;margin:auto}.phtml{display:block}
</style>
</head>
<body>
${P.renderProofHtml(proof)}
</body>
</html>
`;
}

function writeArtifacts(fixture, found, checked, text, html, rendered) {
  fs.mkdirSync(PUBLIC_DIR, { recursive: true });
  const base = path.join(PUBLIC_DIR, fixture.artifactName);
  const publicPage = publicHtml(found.proof, fixture);
  const files = {
    input: base + '.input.json',
    proof: base + '.proof.json',
    trace: base + '.trace.json',
    text: base + '.txt',
    html: base + '.html',
    cards: base + '.cards.json',
  };
  fs.writeFileSync(files.input, JSON.stringify(inputOf(fixture.board), null, 2) + '\n');
  fs.writeFileSync(files.proof, JSON.stringify(found.proof, null, 2) + '\n');
  fs.writeFileSync(files.trace, JSON.stringify(checked.trace, null, 2) + '\n');
  fs.writeFileSync(files.text, text, 'utf8');
  fs.writeFileSync(files.html, publicPage, 'utf8');
  fs.writeFileSync(files.cards, JSON.stringify({
    pattern: rendered.analysis.pattern,
    cardCount: rendered.cards.length,
    cards: rendered.cards.map(card => ({
      number: card.number,
      title: card.title,
      text: card.text,
      recordIndices: card.recordIndices.slice(),
      letters: [...card.opts.letters.entries()],
      clueBadges: [...card.opts.clueBadges.entries()],
      regionColors: [...card.opts.regionColors.entries()],
      boardLines: card.opts.boardLines,
    })),
  }, null, 2) + '\n');
  return {
    files,
    hashes: Object.fromEntries(Object.entries(files).map(([key, file]) =>
      [key, sha256(fs.readFileSync(file))])),
  };
}

function assertRelation(fixture, board, proof, trace, expected) {
  const relation = fixture.relation;
  assert(relation, fixture.id + ': fixture 缺少 relation 结构说明');
  const lineStep = proof.root.steps.find(step => rawOp(step) === Source.OP);
  assert(lineStep, fixture.id + ': 证明缺少行差步骤');
  const args = [lineStep.args.a, lineStep.args.b];
  const targetLine = args.find(line => lineKey(line) === lineKey(relation.targetLine));
  const otherLine = args.find(line => lineKey(line) === lineKey(relation.otherLine));
  assert(targetLine && otherLine, fixture.id + ': 行差步骤不是预期的两条线');
  const cellsOf = line => Source.lineCells(expected.N, line.kind, line.index);
  const targetCells = cellsOf(targetLine), otherCells = cellsOf(otherLine);
  assert(targetCells.includes(expected.target.cell),
    fixture.id + ': 目标格不在行差的目标线上');
  const shared = targetCells.filter(cell => otherCells.includes(cell));
  const unknownOn = cells => sorted(cells.filter(cell => expected.facts[cell] === -1));
  assert.deepEqual(unknownOn(targetCells), relation.targetLineUnknowns,
    fixture.id + ': 目标线未知格与样例说明不符');
  assert.deepEqual(unknownOn(otherCells), relation.otherLineUnknowns,
    fixture.id + ': 另一条线未知格与样例说明不符');
  assert.deepEqual(unknownOn(shared), relation.sharedUnknowns,
    fixture.id + ': 两线共同未知格与样例说明不符');
  assert.equal(relation.otherLineUnknowns.length === 0, relation.sourceClosed === true,
    fixture.id + ': 整线是否已定与样例说明不符');
  if (!relation.sourceClosed)
    assert(relation.sharedUnknowns.length > 0,
      fixture.id + ': 非整线来源必须由共同未知格抵消留下目标');
  if (relation.targetLineUnknowns.length > 1)
    assert(relation.targetLineUnknowns.includes(expected.target.cell),
      fixture.id + ': 多待定格目标线必须包含目标格');
  const body = lineStep.claims[0].prop.body;
  assert.equal(body.side, 'exact');
  assert.deepEqual(body.positive, [expected.target.cell],
    fixture.id + ': 行差应只在正侧留下目标格');
  assert.deepEqual(body.negative, []);
  assert.equal(body.value, 1);
  assert.equal(proof.clues.length, board.clues.length);
  assert.equal(proof.total, null);
  assert(!trace.steps.some(entry =>
    entry.premises.some(premise => premise.ref.kind === 'total')),
  fixture.id + ': 行差链不得引用总雷数');
  if (!board.clues.length)
    assert(!trace.steps.some(entry =>
      entry.premises.some(premise => premise.ref.kind === 'clue')),
    fixture.id + ': 没有授权线索时不得引用数字线索');
}

function find(fixture, ctx, initial, target) {
  const board = fixture.board;
  assertInputEvidence(board);
  const expected = context(board);
  assert.deepEqual(ctx.rows, expected.rows);
  assert.deepEqual(ctx.evidence, board.evidence);
  assert.deepEqual(ctx.clues, expected.clues);
  assert.deepEqual(Array.from(initial), expected.facts);
  assert.deepEqual(target, expected.target);
  assert.equal(ctx.balance, true);
  assert.equal(ctx.total ?? null, null);

  const math = enumerateBalanceModels(expected.N, expected.facts, expected.clues,
    { collect: true, targetCell: expected.target.cell });
  assert(math.models.length > 0, '授权前提必须有完整 [B] 布局');
  assert(math.models.every(model => model.cells[expected.target.cell] === expected.target.value),
    '授权前提必须推出目标雷空');

  const input = inputOf(board);
  const before = JSON.stringify(input);
  const started = performance.now();
  const found = P.proveHint(structuredClone(input));
  const searchMs = Math.round(performance.now() - started);
  assert.equal(JSON.stringify(input), before, '默认搜索改动了输入');
  assert(found.ok, `${fixture.id}: 默认无 options P.proveHint 失败：${found.error}`);
  const proof = found.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.balance, true);
  assert.equal(proof.total, null, '证明不得附加总雷数');
  assert.deepEqual(proof.rows, board.rows);
  assert.deepEqual(proof.clues, board.clues);
  assert.equal(proof.root.direct, true);
  assert.deepEqual(proof.root.imports, []);
  assert.deepEqual(proof.root.assumptions, []);
  assert.equal(proof.root.finish.type, 'goal');

  const checked = P.verifyProof(proof);
  assert(checked.ok, `${fixture.id}: 公共校验失败：${(checked.errors || []).join('；')}`);
  const trace = checked.trace;
  assert.equal(trace.steps.length, fixture.expectedOps.length);
  assert.deepEqual(trace.steps.map(entry => rawOp(entry.step)), fixture.expectedOps);
  assert.equal(trace.steps.reduce((sum, entry) => sum + entry.children.length, 0), 0);
  assert(trace.steps.every((entry, index) =>
    entry.step.kind === 'operator' ||
    (entry.step.kind === 'derive' && entry.step.rule?.type === 'count-fill' &&
      index === trace.steps.length - 1)),
  fixture.id + ': 只允许算子步骤与最后一步 count-fill 派生');
  assert.deepEqual(Certificate.directGoalSteps(trace, proof.target).map(entry => entry.index),
    trace.steps.map((_, index) => index), '全部原子步骤都必须进入目标证明');
  assert.deepEqual(trace.assumptions, []);
  assert.deepEqual(trace.imports, []);
  for (const entry of trace.steps) {
    assert(!entry.premises.some(premise => premise.ref.kind === 'total'),
      fixture.id + ': 不得引用总雷数');
    for (const premise of entry.premises.filter(premise => premise.ref.kind === 'clue')) {
      const ref = premise.ref;
      assert(board.evidence.some(item => item.kind === 'clue' && item.cell === ref.cell &&
        (ref.value === undefined || item.value === ref.value)), '引用了未授权线索');
    }
    for (const claim of entry.step.claims || [])
      checkClaimsOnModels(claim.prop, math.models);
    for (const item of entry.step.conclusions || [])
      assert(math.models.every(model => model.cells[item.cell] === item.val),
        fixture.id + ': 填格结论与授权前提的全部模型不符');
  }
  assertRelation(fixture, board, proof, trace, expected);

  // Remove one key determined cell premise, replay the earlier steps, and
  // require the public checker to reject the old line step and certificate.
  const mutated = structuredClone(board);
  fixture.reject.change(mutated);
  assert.notDeepEqual(mutated, board);
  const mutatedCtx = context(mutated);
  const mutatedFacts = Array.from(Core.parseRows(mutated.rows.length, mutated.rows));
  const mutatedMath = enumerateBalanceModels(mutatedCtx.N, mutatedFacts, mutatedCtx.clues,
    { collect: true, targetCell: mutatedCtx.target.cell });
  assert(mutatedMath.models.length > 0, '拒绝样例的盘面仍应是合法的 [B] 布局');
  let state = State.createState(mutatedCtx, mutatedFacts, { scope: 'root', version: 2 });
  const lineIndex = trace.steps.findIndex(entry => rawOp(entry.step) === fixture.reject.op);
  assert(lineIndex >= 0);
  for (const entry of trace.steps.slice(0, lineIndex)) {
    const effect = Certificate.inspectOperator(mutatedCtx, state, entry.step);
    assert(effect, '反例在待测步骤之前失效');
    state = State.commitChecked(state, effect);
  }
  assert.equal(Certificate.inspectOperator(mutatedCtx, state,
    proof.root.steps[lineIndex]), null, '删除关键前提后旧步骤必须被拒绝');
  const badProof = { ...proof, rows: mutated.rows,
    facts: mutatedFacts, clues: mutated.clues };
  assert(!P.verifyProof(badProof).ok, '删除关键前提后旧证书必须被拒绝');
  assert(!P.verifyProof({ ...proof, balance: false }).ok,
    '删除 [B] 后旧证书必须被拒绝');
  if (board.clues.length) {
    assert(!P.verifyProof({ ...proof, clues: proof.clues.slice(1) }).ok,
      '删除授权线索后旧证书必须被拒绝');
  }

  const rendered = View.render(proof, trace);
  assert(rendered, `${fixture.id}: View 未接受完整公共重放`);
  const text = P.renderProofText(proof);
  const html = P.renderProofHtml(proof);
  assert(text && html);
  assert(text.includes(rendered.text), '公共 Text 应包含完整 View 文本');
  assert(html.includes(rendered.cards[0].title) && html.includes(rendered.cards[0].text),
    '公共 Html 应包含完整 View 图卡');
  const expectedPattern = fixture.expectedOps.includes('n.difference-lower-bound')
    ? 'line-lower-fill'
    : fixture.expectedOps.includes('n.difference-upper-bound')
      ? 'line-upper-fill'
      : fixture.expectedOps.includes('group-parity.combine') ? 'line-parity-fill' : null;
  assert.equal(rendered.analysis.pattern, expectedPattern,
    fixture.id + ': 完整链应使用对应的可读来源族');
  assert.equal(rendered.cards.length, fixture.cardTitles.length);
  assert.deepEqual(rendered.cards.map(card => plain(card.title)), fixture.cardTitles);
  const bRule = text.indexOf('[B]要求每行、每列都有同样多的雷');
  assert(bRule >= 0, '图卡必须交代 [B] 规则');
  const flagMatch = [...text.matchAll(/已有 \d+ 面旗|没有旗/g)];
  assert(flagMatch.length > 0, '图卡必须数已知旗');
  assert(flagMatch.every(match => match.index > bRule),
    '图卡必须先交代 [B] 规则再数已知旗');
  for (const card of rendered.cards) {
    const title = plain(card.title), body = plain(card.text);
    assert(!BANNED.test(title + ' ' + body), '图卡含禁用措辞或坏值');
    assert(!ARITHMETIC.test(title + ' ' + body), '图卡不应要求算式');
    assert(!/[?？]\s*$/.test(title), '标题必须直接写结论');
    assert.equal(card.opts.letters.get(board.target.cell), 'A');
    const extraLetters = [...card.opts.letters.entries()]
      .filter(([cell]) => cell !== board.target.cell);
    if (fixture.relation.sharedUnknowns.length === 1) {
      assert.deepEqual(extraLetters.map(([cell]) => cell), fixture.relation.sharedUnknowns);
      assert.equal(extraLetters[0][1], 'B', '共同未知格应标成 B');
      assert(plain(card.text).includes('共同的未知格B'),
        '共同未知格字母必须出现在正文并对应真实格');
    } else {
      assert.equal(extraLetters.length, 0, '无共同未知格时不应多出字母');
    }
    assert.equal(card.opts.clueBadges.size, board.clues.length,
      '授权线索必须显示对应圈号');
    assert.equal(card.opts.boardLines.length, 2, '两条比较线都应画出原生框');
    assert.equal(card.opts.boardLines[0].color, '#63d890');
    assert.equal(card.opts.boardLines[1].color, '#b69afa');
    assert(card.opts.boardLines[0].label.includes('绿框'));
    assert(card.opts.boardLines[1].label.includes('紫框'));
  }
  assert(!BANNED.test(text) && !ARITHMETIC.test(text));
  assert(!text.includes('总雷数'), '两线文字不得说成全盘总雷数');
  assert(!text.includes('颗旗'), '旗的计数单位必须用面，不能用颗');
  assert(text.includes('面旗'), '旗的计数必须写成几面旗');
  assert(text.includes('绿线') && text.includes('紫线'), '两线文字必须使用绿线/紫线');
  assert(text.indexOf('绿框') >= 0 && text.indexOf('绿框') < text.indexOf('绿线'),
    '首次须先明确介绍绿框线，再用绿线');
  assert(text.indexOf('紫框') >= 0 && text.indexOf('紫框') < text.indexOf('紫线'),
    '首次须先明确介绍紫框线，再用紫线');
  if (fixture.relation.sharedUnknowns.length) {
    assert(text.includes('共同的未知格'), '必须解释共同未知格');
    assert(text.includes('抵消'), '必须说明共同未知格抵消');
  } else {
    assert(text.includes('共同格'), '必须说明共同格同时算在两边');
    assert(text.includes('撇开'), '必须说明共同格先撇开');
  }
  assert(html.includes('border:1.5px solid #63d890') &&
    html.includes('border:1.5px solid #b69afa'), '公共 HTML 必须画出两条真实颜色线框');
  assert(!/[?？]\s*$/.test(plain(rendered.cards.at(-1).title)));
  for (const snippet of fixture.textIncludes || [])
    assert(text.includes(snippet), '公共 Text 缺少：' + snippet);
  for (const snippet of fixture.textExcludes || [])
    assert(!text.includes(snippet), '公共 Text 不应包含：' + snippet);
  const artifacts = writeArtifacts(fixture, found, checked, text, html, rendered);
  fixture.lastResult = { searchMs, mathModels: math.models.length,
    mutatedModels: mutatedMath.models.length, artifacts };
  console.log(`PASS ${fixture.id}: ${fixture.expectedOps.join(' → ')} · ` +
    `${rendered.cards.length} 卡 · ${math.models.length} 模型 · ${searchMs} ms`);
  return proof.root;
}

module.exports = {
  find, context, inputOf, assertInputEvidence, DATA, PUBLIC_DIR, PREFIX, sha256, plain,
};
