'use strict';

// Shared read-only assertions for the strict x.count-source -> count-fill
// complete View. Every case calls the real default P.proveHint with no
// optionsProver, then checks the View's independently replayed full trace.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const P = require('../prover');
const Certificate = require('../proof_certificate');
const CrossView = require('../proof_cross_count_view');

const BANNED = /名额|容量|扣除|扣去|扣减|联名|枚举|反证|分类讨论|占满|x\.count-source|count-fill|undefined|NaN/;
const ARITHMETIC = /\d\s*[+\-−=]\s*\d/;
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<')
  .replace(/&gt;/g, '>')
  .replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ')
  .trim();

const sha256 = value =>
  crypto.createHash('sha256').update(value).digest('hex');

const sortedCells = cells => Array.from(cells).sort((a, b) => a - b);
const hasGroup = (groups, cells) => {
  const wanted = sortedCells(cells);
  return groups.some(group => {
    const actual = sortedCells(group);
    return actual.length === wanted.length &&
      actual.every((cell, index) => cell === wanted[index]);
  });
};

function assertChainPresentation(rendered, info, label = '') {
  const prefix = label ? label + ': ' : '';
  const card = rendered.cards[0];
  const title = plain(card.title);
  const body = plain(card.text);
  const allText = plain(rendered.text);
  assert(!BANNED.test(`${title} ${body} ${allText}`),
    prefix + '卡面含内部名、抽象术语、占满措辞或占位符');
  assert(!ARITHMETIC.test(allText), prefix + '卡面不应要求读者按算式做加减');
  assert(allText.includes('[X]') && allText.includes('线索 ①'), prefix + '缺少 [X] 线索说明');
  assert(allText.includes('图上这些被标出的格就是这条十字线'),
    prefix + '没有明确说明标出的格共同组成整条十字线');
  assert(allText.includes('已翻开的格'), prefix + '没有说明线上已翻开的格');
  assert(allText.includes(info.flags.length ? '线上已插' : '线上没有已知旗'),
    prefix + '没有用旗数或“没有已知旗”交代旗的前提');

  assert(card.references.clues.length === 1 &&
    card.references.clues[0] === info.clue.cell, prefix + '线索引用不唯一');
  assert(card.opts.clueBadges.has(info.clue.cell), prefix + '线索没有序号徽标');
  const targetCell = info.targetCell ?? rendered.analysis.target;
  assert.equal(card.opts.targetCell, targetCell, prefix + '目标格不一致');

  const expectedGroups = [];
  const expectedSingles = [];
  if (info.cells.length > 1) expectedGroups.push(sortedCells(info.cells));
  else expectedSingles.push(info.cells[0]);
  if (info.cells.length > 1) expectedSingles.push(targetCell);
  if (info.flags.length > 1) expectedGroups.push(sortedCells(info.flags));
  else if (info.flags.length) expectedSingles.push(info.flags[0]);
  if (info.knownSafe.length > 1) expectedGroups.push(sortedCells(info.knownSafe));
  else if (info.knownSafe.length) expectedSingles.push(info.knownSafe[0]);
  expectedSingles.sort((a, b) => a - b);

  const actualGroups = card.references.groups.map(sortedCells);
  assert.equal(actualGroups.length, expectedGroups.length,
    prefix + '多格引用数量与结论、旗或安全格集合不符');
  for (const group of expectedGroups) {
    assert.equal(actualGroups.filter(cells =>
      cells.length === group.length && cells.every((cell, i) => cell === group[i])).length,
    1, prefix + '缺少数目正确的多格区域引用 ' + group.join(','));
  }
  assert.deepEqual(sortedCells(card.references.singles), expectedSingles,
    prefix + '单格引用应只含单格结论、单面旗和单格安全格');
  assert.deepEqual(sortedCells(card.opts.letters.keys()), expectedSingles,
    prefix + '不应给多格集合逐格添加字母');
  const labelValues = [...card.opts.letters.values()];
  assert.equal(new Set(labelValues).size, labelValues.length,
    prefix + '同一张卡出现重复字母');
  assert.deepEqual(sortedCells(card.opts.newCells), sortedCells(info.cells),
    prefix + '写定格与第一步结论组不符');

  const expectedColors = new Map();
  if (info.cells.length > 1)
    for (const cell of info.cells) expectedColors.set(cell, 'blue');
  if (info.flags.length > 1)
    for (const cell of info.flags) expectedColors.set(cell, 'orange');
  if (info.knownSafe.length > 1)
    for (const cell of info.knownSafe) expectedColors.set(cell, 'violet');
  const colors = new Set(expectedColors.values());
  assert(colors.size <= 3, prefix + '区域颜色超过三种');
  assert.equal(card.opts.regionColors.size, expectedColors.size,
    prefix + '区域染色格数与三类多格集合不符');
  for (const [cell, color] of expectedColors) {
    assert.equal(card.opts.regionColors.get(cell), color,
      prefix + `格 ${cell} 的区域颜色不是 ${color}`);
  }

  const marked = new Set([
    ...card.opts.clueBadges.keys(),
    ...card.opts.letters.keys(),
    ...card.opts.regionColors.keys(),
  ]);
  assert.equal(marked.size, info.all.length, prefix + '十字线标记数量不符');
  for (const cell of info.all)
    assert(marked.has(cell), prefix + `十字线格 ${cell} 没有编号、字母或区域色`);
  for (const color of colors)
    assert(rendered.html.includes('wr-' + color),
      prefix + `HTML 棋盘没有 ${color} 区域染色`);

  const safe = info.need === 0;
  if (info.cells.length === 1) {
    const cell = info.cells[0];
    assert.equal(title, safe ? 'A为空' : 'A是雷', prefix + '单格标题没有直接写结论');
    assert(!card.title.includes('绿框'), prefix + '单格标题不应重复“绿框”');
    assert(!allText.includes('绿框 A'), prefix + '单格目标不应再出现“绿框 A”');
    assert.equal(card.opts.letters.get(cell), 'A', prefix + '目标格没有唯一字母 A');
  } else {
    assert.equal(title, safe ? '蓝区全为空' : '蓝区全为雷',
      prefix + '多格标题没有直接写结论');
    assert(allText.includes('目标A也在蓝区里'),
      prefix + '多格卡没有用字母定位目标所在的蓝区');
    for (const cell of info.cells) {
      assert.equal(card.opts.regionColors.get(cell), 'blue',
        prefix + '多格结论没有统一着成蓝区');
      assert.equal(card.opts.letters.has(cell), cell === targetCell,
        prefix + '多格结论只给目标加字母');
    }
  }
  const newFill = !safe;
  if (newFill) {
    assert(body.endsWith(`所以${title}。`) &&
      body.split(title).length - 1 === 1,
    prefix + '正文应只在新正向填满句末出现一次标题结论');
  } else {
    assert(!/所以[^。]*(?:为空|是雷|全为空|全为雷)/.test(body),
      prefix + '正文不应在组句后重复标题结论');
  }
  if (info.flags.length) {
    assert(body.includes(`线上已插 ${info.flags.length} 面旗`),
      prefix + '正文应直接交代线上旗数');
    assert(body.includes(safe ? '这些旗已经是' : `线索 ①还需`),
      prefix + '正文应把已知旗与线索需要的雷直接联系起来');
  }
  if (!safe) {
      const need = info.need === 1 ? '一' : ` ${info.need} `;
      const needWord = info.flags.length ? '还需' : '需要';
      assert(body.includes(`线索 ①${needWord}${need}颗雷`),
        prefix + '正文应以已核验的剩余雷数正向填满');
      assert(body.includes(info.cells.length > 1
        ? '正好填满蓝区，所以蓝区全为雷'
        : '所以A是雷'),
      prefix + '正文应以正向填满推导收束');
      assert(!body.includes('少放一颗') && !body.includes('就达不到'),
        prefix + '目标为雷的分支应使用正向填满句');
  }
  return { card, title, body, allText };
}

function runDefault(input) {
  const original = JSON.stringify(input);
  const result = P.proveHint(structuredClone(input));
  assert.equal(result.ok, true, result.error);
  assert.equal(JSON.stringify(input), original, '默认求解不得改动冻结输入');
  assert.equal(result.proof.version, 2);
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.cross, true);
  assert.equal(result.proof.total, null);
  return result.proof;
}

function verifyView(input, proof, expected) {
  const replay = Certificate.verifyProof(structuredClone(proof));
  assert.equal(replay.ok, true, (replay.errors || []).join('；'));
  const trace = replay.trace;
  assert.deepEqual(trace.steps.map(entry =>
    entry.step.op || entry.step.rule?.type),
  ['x.count-source', 'count-fill']);
  assert.equal(trace.assumptions.length, 0);
  assert.equal(trace.steps.reduce((sum, entry) =>
    sum + (entry.children || []).length, 0), 0);

  const rendered = CrossView.renderChain(proof, trace);
  assert(rendered, '严格完整 View 必须接受已通过公共重放的 source→fill 证书');
  assert.equal(rendered.cards.length, 1, '两步必须合成同一张具体雷空卡');
  assert.deepEqual(rendered.cards[0].recordIndices, [0, 1],
    '唯一图卡必须恰好覆盖两步 trace');
  assert.equal(rendered.recordIndices.join(','), '0,1');
  assert.equal(rendered.analysis.chain, 'x.count-source-count-fill');
  assert.deepEqual(rendered.cards[0].before, trace.steps[0].before);
  assert.deepEqual(rendered.cards[0].after, trace.steps[1].after);
  assert.equal(rendered.cards[0].after[expected.target], expected.targetValue);

  const info = rendered.analysis.source;
  assert.equal(info.clue.cell, expected.clue);
  assert.equal(info.clue.value, expected.count);
  assert.equal(info.reach, expected.reach);
  assert.deepEqual(info.cells, expected.cells);
  assert.deepEqual(info.flags, expected.flags);
  assert.deepEqual(info.knownSafe, expected.knownSafe);
  assert.equal(info.need, expected.need);

  assertChainPresentation(rendered, { ...info, targetCell: expected.target });
  assert(rendered.html.includes('pfig') && rendered.html.length > 1000);
  assert.equal(typeof rendered.text, 'string');
  return { rendered, proof, trace };
}

function findAndCheck(input, expected) {
  const proof = runDefault(input);
  const checked = verifyView(input, proof, expected);
  const publicText = P.renderProofText(proof), publicHtml = P.renderProofHtml(proof);
  assert.equal((publicText.match(/^第 \d+ 步：/gm) || []).length, 1,
    '默认公开文本必须把来源与填格合为一张卡');
  assert.equal((publicHtml.match(/data-proof-title=/g) || []).length, 1,
    '默认公开 HTML 必须使用完整链卡片');
  assert(publicText.includes(plain(checked.rendered.cards[0].title)));
  const audit = require('../scan_proof_audit.js').auditProof(input, { ok: true, proof });
  assert.equal(audit.classification, 'verified-simple-candidate',
    '完整图卡必须通过公开可读性审计');
  assert.equal(audit.cardMetric.renderedCardCount, 1);
  return proof;
}

let negativesChecked = false;
function checkStrictRejections(proof, trace) {
  if (negativesChecked) return;
  negativesChecked = true;

  const withExtraTraceStep = structuredClone(trace);
  withExtraTraceStep.steps.push(structuredClone(withExtraTraceStep.steps[1]));
  assert.throws(
    () => CrossView.renderChain(structuredClone(proof), withExtraTraceStep),
    /完整 trace 不一致/,
    'View 不得先过滤数组再取两步而忽略 supplied trace 的额外步骤'
  );

  const wrongFillTrace = structuredClone(trace);
  wrongFillTrace.steps[1].step.conclusions[0].val ^= 1;
  assert.throws(
    () => CrossView.renderChain(structuredClone(proof), wrongFillTrace),
    /完整 trace 不一致/,
    'View 不得信任与公共重放不同的 supplied trace'
  );
  const extraArrayField = structuredClone(trace);
  extraArrayField.steps.annotation = 'extra';
  assert.throws(
    () => CrossView.renderChain(structuredClone(proof), extraArrayField),
    /完整 trace 不一致/,
    '完整 trace 的数组额外字段不能被忽略'
  );

  const extraRoot = structuredClone(proof);
  extraRoot.root.steps.push(structuredClone(extraRoot.root.steps[1]));
  assert.throws(
    () => CrossView.renderChain(extraRoot, structuredClone(trace)),
    /根证明必须.*两步直证/,
    'View 不得忽略根证明的额外步骤'
  );

  const imported = structuredClone(proof);
  imported.root.imports.push({ kind: 'prop', scope: 'root', id: 1 });
  assert.throws(
    () => CrossView.renderChain(imported, structuredClone(trace)),
    /根证明必须.*没有导入/,
    'View 必须拒绝根 imports'
  );

  const assumed = structuredClone(proof);
  assumed.root.assumptions.push({ kind: 'cell', cell: 0, val: 0 });
  assert.throws(
    () => CrossView.renderChain(assumed, structuredClone(trace)),
    /根证明必须.*没有导入、假设/,
    'View 必须拒绝根 assumptions'
  );

  const branched = structuredClone(proof);
  branched.root.steps[0].children = [{}];
  assert.throws(
    () => CrossView.renderChain(branched, structuredClone(trace)),
    /Certificate\.verifyProof 失败|根证明|分支|编码/,
    'View 必须拒绝 source 步骤中的子证明'
  );

  const badCertificate = structuredClone(proof);
  badCertificate.root.steps[0].claims[0].prop.body.value += 1;
  assert.throws(
    () => CrossView.renderChain(badCertificate, structuredClone(trace)),
    /Certificate\.verifyProof 失败/,
    'View 必须自行重放整个 proof，不能只比较 supplied trace'
  );
}

function assertOriginalHashes(text, evidenceText) {
  assert.equal(sha256(text),
    '2c447cb803a4eb1e6d1f523947074457e1306131d053c484d2d9b4fa705b5c4b');
  assert.equal(sha256(evidenceText),
    'c73c282bf8e3167e563ee989441ac4e63e4f6b0a9629b144e65e22020ba591f4');
}

module.exports = {
  assertChainPresentation,
  assertOriginalHashes,
  checkStrictRejections,
  findAndCheck,
  plain,
};
