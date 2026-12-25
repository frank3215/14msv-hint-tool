'use strict';

// Shared read-only checks for the strict complete unique-intersection View.
// Positive cases enter the real no-options P.proveHint entry and replay the
// complete certificate before the View is allowed to render.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const Core = require('../proof_core');
const P = require('../prover');
const Certificate = require('../proof_certificate');
const Composition = require('../proof_composition');
const View = require('../proof_unique_intersection_chain_view');
const Audit = require('../scan_proof_audit');

const OP = 'bool.unique-intersection';
const BANNED = /名额|容量|扣除|扣去|扣减|份雷|联名|枚举|反证|分类|假设|联立|计数扣减|undefined|NaN|bool\.unique-intersection|绿框|坐标|如果|若|一个雷|\u0001|\u0002/;
const ARITHMETIC = /\d\s*[+\-−=]\s*\d/;
const TRACE_FIELDS = [
  'scope', 'version', 'before', 'imports', 'assumptions', 'assumed',
  'steps', 'finish', 'status', 'target', 'after',
];
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const clone = value => structuredClone(value);
const sorted = cells => Array.from(cells).sort((a, b) => a - b);
const sameCells = (a, b) => sorted(a).join(',') === sorted(b).join(',');
let symmetryChecked = false;
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<')
  .replace(/&gt;/g, '>')
  .replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ')
  .trim();
const word = val => val === Core.MINE ? '是雷' : '为空';

function assertFrozen(inputText, input, hashes) {
  assert.equal(JSON.stringify(input), inputText, '冻结 input 的文本未逐字保留');
  assert.equal(sha256(inputText), hashes.input, '冻结 input 哈希不符');
  assert.equal(sha256(JSON.stringify(input.evidence)), hashes.evidence,
    '最小 evidence 哈希不符');
}

function runDefault(input) {
  const before = JSON.stringify(input);
  const result = P.proveHint(clone(input)); // Production entry, one argument only.
  assert.equal(result.ok, true, '真实默认无 options 入口失败：' + result.error);
  assert.equal(JSON.stringify(input), before, '真实默认入口不得修改冻结 input');
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert.deepEqual(proof.root.imports, []);
  assert.deepEqual(proof.root.assumptions, []);
  assert.equal(proof.root.steps.length, 1);
  assert.equal(proof.root.steps[0].op, OP);
  return proof;
}

function expectedAfter(input, conclusions) {
  const state = Array.from(Core.parseRows(input.N, input.rows));
  for (const item of conclusions) {
    assert.equal(state[item.cell], Core.UNK, '结论格必须是未定格');
    state[item.cell] = item.val;
  }
  return state;
}

function assertConclusions(card, conclusions, prefix) {
  const labels = card.opts.letters;
  assert.equal(labels.get(card.opts.targetCell), 'A',
    prefix + '目标格必须使用字母 A');
  const phrases = conclusions.map(item => {
    const letter = labels.get(item.cell);
    assert(letter, prefix + `结论格 ${item.cell} 没有字母`);
    return `${letter}${word(item.val)}`;
  });
  assert.equal(plain(card.title), phrases.join('，'),
    prefix + '标题必须逐一直接写出全部雷空结论');
  assert(plain(card.text).includes(`因此${phrases.join('、')}。`),
    prefix + '正文必须按根 claims 顺序公布完整结论');
  for (const phrase of phrases)
    assert.equal(plain(card.title).split(phrase).length - 1, 1,
      prefix + `标题没有恰好写入一次 ${phrase}`);
}

function assertAuditReadable(input, proof) {
  const audit = Audit.auditProof(clone(input), { ok: true, proof: clone(proof) });
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert.equal(audit.verified, true);
  assert(audit.flags.includes('checked-readable-relation:' + OP),
    'Audit 未记录完整可读 View 的检查结果：' + JSON.stringify(audit.flags));
  assert(!audit.flags.some(flag => flag.startsWith('unknown-operator')),
    'Audit 仍把已通过严格 View 的证明记为未知算子');
  return audit;
}

function verifyView(input, proof, expected) {
  const initial = Array.from(Core.parseRows(input.N, input.rows));
  const replay = Certificate.verifyProof(clone(proof));
  assert.equal(replay.ok, true, (replay.errors || []).join('；'));
  const trace = replay.trace;
  assert.deepEqual(Reflect.ownKeys(trace), TRACE_FIELDS,
    '公共重放 trace 的完整字段不符');
  assert.equal(trace.scope, 'root');
  assert.equal(trace.version, 2);
  assert.equal(trace.status, 'proved');
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(trace.assumptions, []);
  assert.deepEqual(trace.finish, { type: 'goal' });
  assert.deepEqual(trace.target, input.target);
  assert.equal(trace.steps.length, 1);
  assert.equal(trace.steps[0].step.kind, 'operator');
  assert.equal(trace.steps[0].step.op, OP);
  assert.deepEqual(trace.steps[0].step.args, { val: expected.val });
  assert.equal(trace.steps[0].provider, 'composition');
  assert.equal(trace.steps[0].variant, OP);
  assert.equal(trace.steps[0].trust, 'atomic');
  assert.deepEqual(trace.steps[0].children, []);
  assert.deepEqual(trace.before, initial);
  assert.deepEqual(trace.assumed, initial);
  assert.equal(trace.before[input.target.cell], Core.UNK);
  assert.deepEqual(trace.steps[0].premises.map(item => item.fact), expected.facts,
    '根步骤实际前提事实与样例定义不符');
  assert.deepEqual(trace.steps[0].step.claims.map(claim => claim.prop.body),
    expected.conclusions, '根步骤 claims 顺序或内容不符');
  assert.deepEqual(Certificate.directGoalSteps(trace, input.target).map(item => item.index),
    [0], '唯一步骤必须恰好进入目标依赖链一次');
  if (expected.clues)
    assert.deepEqual(proof.clues, expected.clues, '授权线索集合不符');
  if (expected.total !== undefined)
    assert.equal(proof.total, expected.total, '总雷数证据不符');

  const derived = Composition.uniqueIntersection(
    expected.facts.map(fact => clone(fact)), expected.val);
  assert.deepEqual(derived, {
    common: expected.common,
    items: expected.conclusions,
  }, '独立唯一交集定义与样例不符');
  const after = expectedAfter(input, expected.conclusions);
  assert.deepEqual(trace.steps[0].after, after);
  assert.deepEqual(trace.after, after);

  const proofText = JSON.stringify(proof), traceText = JSON.stringify(trace);
  const rendered = View.renderChain(proof, trace, { input });
  assert.equal(JSON.stringify(proof), proofText, 'View 不得修改传入 proof');
  assert.equal(JSON.stringify(trace), traceText, 'View 不得修改传入 trace');
  assert(rendered, '严格 View 必须接受真实默认唯一交集证书');
  assert.equal(rendered.analysis.inputBound, true,
    '通过实际 Audit 输入调用时，View 必须记录已经绑定输入');
  assert.equal(rendered.cards.length, 1);
  assert.equal(rendered.items.length, 1);
  assert.deepEqual(rendered.recordIndices, [0]);
  assert.deepEqual(rendered.items[0].entries.map(item => item.index), [0]);
  const card = rendered.cards[0];
  assert.deepEqual(card.recordIndices, [0]);
  assert.equal(card.scope, 'root');
  assert.equal(card.role, 'derive');
  assert.deepEqual(card.before, initial);
  assert.deepEqual(card.after, after);
  assert.deepEqual([...card.opts.newCells].sort((a, b) => a - b),
    sorted(expected.conclusions.map(item => item.cell)));
  assert.equal(card.opts.targetCell, input.target.cell);

  const title = plain(card.title), body = plain(card.text);
  const allText = `${title} ${body}`;
  assert(!BANNED.test(allText), '卡面不得出现内部名、手法、绿框或坐标：' + allText);
  assert(!ARITHMETIC.test(allText), '卡面不得出现算式：' + allText);
  assert(!allText.includes('一个雷'), prefixText(expected) + '量词应写“一颗雷”');
  assert(allText.includes('这个唯一的'), prefixText(expected) + '缺少唯一雷/空的共同格推理');
  assert(allText.includes('至少'), prefixText(expected) + '没有交代局部区域至少含有一个目标值');
  assertConclusions(card, expected.conclusions, prefixText(expected));

  const expectedGroups = expected.groups.map(cells => sorted(cells));
  const actualGroups = card.references.groups.map(cells => sorted(cells));
  assert.deepEqual(actualGroups, expectedGroups,
    prefixText(expected) + '多格区域必须逐一用 api.group 且顺序一致');
  const expectedColors = new Map(expected.colors);
  assert.equal(card.opts.regionColors.size, expectedColors.size,
    prefixText(expected) + '不重叠染色范围不符');
  for (const [cell, color] of expectedColors) {
    assert.equal(card.opts.regionColors.get(cell), color,
      prefixText(expected) + `格 ${cell} 的区域颜色不符`);
    assert.equal(card.before[cell], Core.UNK, '染色格必须仍是未知格');
  }
  const groupsByColor = new Map();
  for (const [cell, color] of card.opts.regionColors) {
    if (!groupsByColor.has(color)) groupsByColor.set(color, new Set());
    assert.equal(groupsByColor.get(color).has(cell), false,
      '同一格不能重复进入同一色区');
    groupsByColor.get(color).add(cell);
  }
  const colorSets = [...groupsByColor.values()];
  for (let i = 0; i < colorSets.length; i++)
    for (let j = i + 1; j < colorSets.length; j++)
      assert([...colorSets[i]].every(cell => !colorSets[j].has(cell)),
        '不同色区不得重叠');
  assert.deepEqual(new Map(rendered.colors), expectedColors);

  const expectedClues = expected.clues.map(clue => clue.cell);
  assert.deepEqual(sorted(card.references.clues), sorted(expectedClues),
    prefixText(expected) + '线索引用范围不符');
  for (const clue of expected.clues) {
    assert(card.opts.clueBadges.has(clue.cell),
      prefixText(expected) + `缺少线索 ${clue.cell} 的徽标`);
    assert.equal(card.opts.clueBadges.get(clue.cell).length, 1);
  }
  assert.equal(card.opts.clueBadges.size, expected.clues.length);

  const wikiIds = [...rendered.html.matchAll(/proof-wiki\.html#([^"'#]+)/g)]
    .map(match => match[1]);
  assert.deepEqual(wikiIds, ['unique-intersection'],
    '完整卡必须只链接唯一交集 Wiki 条目');
  assert(rendered.html.includes('class="pfig"') && rendered.html.length > 1000,
    '公共 HTML 图卡没有生成');
  for (const color of new Set(expectedColors.values()))
    assert(rendered.html.includes('wr-' + color),
      `HTML 棋盘缺少 ${color} 区域染色`);
  assert.equal(typeof rendered.text, 'string');
  assert(rendered.text.includes('唯一空格或唯一雷必在共同格'));
  assert(!/undefined|NaN/.test(rendered.html + rendered.text));
  return { trace, rendered };
}

function prefixText(expected) {
  return `[${expected.id}] `;
}

function assertPublicEntries(proof, trace, input) {
  const legacy = View.renderChain(clone(proof), clone(trace));
  assert.equal(legacy.analysis.inputBound, false,
    '省略 input 的两参数公共接口应保持兼容');
  const publicChecked = P.verifyProof(clone(proof));
  assert.equal(publicChecked.ok, true,
    '公共 P.verifyProof 未接受真实默认证书：' +
      (publicChecked.errors || []).join('；'));
  assert.throws(() => P.renderProofHtml(clone(proof)), /原始提示 input/);
  assert.throws(() => P.renderProofText(clone(proof)), /原始提示 input/);
  const publicHtml = P.renderProofHtml(clone(proof), clone(input));
  const publicText = P.renderProofText(clone(proof), clone(input));
  assert(publicHtml.includes('proof-wiki.html#unique-intersection'),
    '公共 HTML 写出器未采用唯一交集严格 View');
  assert(publicText.includes('唯一空格或唯一雷必在共同格'),
    '公共文本写出器未采用唯一交集严格 View');
  assert(!/undefined|NaN/.test(publicHtml + publicText),
    '公共 HTML/text 输出含占位符');
  assertAuditReadable(input, proof);

  const original = Certificate.verifyProof;
  let calls = 0;
  Certificate.verifyProof = function (candidate) {
    calls++;
    return original.call(Certificate, candidate);
  };
  const options = { input: clone(input) };
  try {
    const chain = View.renderChain(clone(proof), clone(trace), options);
    assert.equal(calls, 1, 'renderChain 必须自行调用一次 Certificate.verifyProof');
    assert.equal(chain.analysis.inputBound, true);
    const rendered = View.render(clone(proof), clone(trace), options);
    assert.equal(calls, 2, 'render 必须自行调用一次 Certificate.verifyProof');
    assert.equal(rendered.cards.length, 1);
    const html = View.html(clone(proof), clone(trace), options);
    assert.equal(calls, 3, 'html 必须自行调用一次 Certificate.verifyProof');
    assert.equal(html, chain.html);
    const text = View.text(clone(proof), clone(trace), options);
    assert.equal(calls, 4, 'text 必须自行调用一次 Certificate.verifyProof');
    assert.equal(text, chain.text);
    const inspected = View.inspect(clone(proof), clone(trace), options);
    assert.equal(calls, 5, 'inspect 必须自行调用一次 Certificate.verifyProof');
    assert.equal(inspected.conclusions.length, chain.analysis.conclusions.length);
    assert.equal(inspected.inputBound, true);
    const analyzed = View.analyze(clone(proof), clone(trace), options);
    assert.equal(calls, 6, 'analyze 必须自行调用一次 Certificate.verifyProof');
    assert.equal(analyzed.common.length, chain.analysis.common.length);
    assert.equal(View.handles(OP), true);
    assert.equal(View.handles('source'), false);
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

function targetDetermined(derived, target) {
  return !!derived && Array.isArray(derived.items) &&
    derived.items.some(item => item.cell === target.cell && item.val === target.value);
}

function checkThreeSourceMinimality(input, proof, trace, expected) {
  assert.equal(input.target.cell, 3, '三来源推广目标必须选唯一交集格 3');
  assert.equal(input.target.value, Core.SAFE, '三来源推广目标格 3 应为空');
  assert.equal(trace.steps[0].premises.length, 3,
    '三来源推广必须实际引用三条来源');
  assert.deepEqual(trace.steps[0].step.premises, [
    { kind: 'total' },
    { kind: 'clue', cell: 7 },
    { kind: 'clue', cell: 9 },
  ], '三来源推广的实际引用次序或范围不符');
  const facts = trace.steps[0].premises.map(item => item.fact);
  for (let removed = 0; removed < facts.length; removed++) {
    const remaining = facts.filter((_, index) => index !== removed);
    const derived = Composition.uniqueIntersection(
      remaining.map(fact => clone(fact)), trace.steps[0].step.args.val);
    assert(!targetDetermined(derived, input.target),
      `删去第 ${removed + 1} 条来源后目标格 ${input.target.cell} 仍被确定`);

    const weaker = clone(input);
    weaker.evidence = input.evidence.filter((_, index) => index !== removed);
    const result = P.proveHint(clone(weaker));
    assert.equal(result.ok, false,
      `删去第 ${removed + 1} 条来源后，真实无 options 入口仍能证明目标格 ${input.target.cell}`);
  }
  assert.equal(trace.steps[0].premises.every(item => item.ref &&
    (item.ref.kind === 'total' || item.ref.kind === 'clue')), true);
  assert.equal(proof.clues.length, 2);
}

function checkSixTargets(baseInput, expected) {
  for (const cell of [0, 1, 2, 4, 5]) {
    const value = cell === 3 ? Core.SAFE : Core.MINE;
    const input = clone(baseInput);
    input.target = { cell, value };
    const proof = runDefault(input);
    const replay = Certificate.verifyProof(clone(proof));
    assert.equal(replay.ok, true, (replay.errors || []).join('；'));
    const rendered = View.renderChain(proof, replay.trace, { input });
    assert(rendered && rendered.cards.length === 1,
      `真实默认入口未能渲染 9839 目标 ${cell}`);
    assert.equal(rendered.analysis.inputBound, true);
    assert.deepEqual(rendered.analysis.conclusions, expected.conclusions,
      `目标 ${cell} 的完整六格结论不符`);
    assert.deepEqual(sorted(rendered.cards[0].opts.newCells),
      sorted(expected.conclusions.map(item => item.cell)));
    assert.equal(rendered.cards[0].opts.targetCell, cell);
    assert.equal(rendered.cards[0].opts.letters.get(cell), 'A');
    assert.equal(rendered.analysis.target.value, value);
    assertConclusions(rendered.cards[0], expected.conclusions,
      `[9839 target=${cell}] `);
  }
}

function checkMineSymmetry() {
  if (symmetryChecked) return;
  const input = {
    N: 3,
    rows: ['1.?', '.??', '??.'],
    target: { cell: 8, value: Core.SAFE },
    evidence: [
      { kind: 'clue', cell: 0, value: 1 },
      { kind: 'total', value: 1 },
    ],
  };
  const expected = {
    id: 'symmetry:val=1-unique-mine',
    val: 1,
    facts: [
      { cells: [1, 3, 8], side: 'exact', value: 1 },
      { cells: [1, 3], side: 'exact', value: 1 },
    ],
    common: [1, 3],
    conclusions: [{ cell: 8, val: Core.SAFE }],
    clues: [{ cell: 0, value: 1 }],
    total: 1,
    groups: [[1, 3, 8], [1, 3]],
    colors: [[1, 'blue'], [3, 'blue']],
  };
  const proof = runDefault(input);
  const { trace } = verifyView(input, proof, expected);
  assert.equal(trace.steps[0].step.args.val, 1);
  assert.equal(plain(View.renderChain(proof, trace).cards[0].title), 'A为空');
  const mineRendered = View.renderChain(proof, trace, { input });
  const mineText = plain(mineRendered.cards[0].text);
  assert(mineText.includes('正好只剩一颗雷'),
    '唯一雷向正文必须写“正好只剩一颗雷”');
  assert(mineText.includes('至少有一颗雷'),
    '唯一雷向正文必须写“至少有一颗雷”');
  assert(!mineText.includes('一个雷'), '唯一雷向正文不得写“一个雷”');
  symmetryChecked = true;
}

function rejectAuditReadable(label, input, proof, classification) {
  const audit = Audit.auditProof(clone(input), { ok: true, proof: clone(proof) });
  assert.notEqual(audit.classification, 'verified-simple-candidate',
    `${label} 不得获得简单候选：${audit.reason}`);
  assert(!audit.flags.includes('checked-readable-relation:' + OP),
    `${label} 不得因算子名被标成已审可读`);
  if (classification === 'invalid-proof')
    assert(!audit.flags.some(flag => flag.startsWith('unknown-operator')),
      `${label} 在证据边界拒绝时不应落入 unknown-operator`);
  if (classification)
    assert.equal(audit.classification, classification, audit.reason);
  return audit;
}

function checkAuditBoundaryRejections(input, proof, trace, expected) {
  // Re-authorizing the proof for another target claim must fail against the
  // actual Audit input even when that self-consistent certificate passes C.
  const otherClaim = expected.conclusions.find(item =>
    item.cell !== input.target.cell);
  if (otherClaim) {
    const mismatchedTarget = clone(proof);
    mismatchedTarget.target = { cell: otherClaim.cell, value: otherClaim.val };
    const checked = Certificate.verifyProof(clone(mismatchedTarget));
    assert.equal(checked.ok, true,
      '改到已有结论的目标应仍过公共 Certificate：' +
        (checked.errors || []).join('；'));
    assert.throws(
      () => View.renderChain(clone(mismatchedTarget), checked.trace,
        { input: clone(input) }),
      /Audit 输入/);
    const audit = rejectAuditReadable(
      expected.id + ' 目标越过实际输入', input, mismatchedTarget, 'invalid-proof');
    assert(audit.flags.includes('evidence-boundary-failed'));
  }

  // A proof's self-reported clues must match the actual Audit evidence.
  const clueIndex = input.evidence.findIndex(item => item.kind === 'clue');
  assert(clueIndex >= 0, '冻结输入必须有授权线索');
  const narrowed = clone(input);
  narrowed.evidence.splice(clueIndex, 1);
  for (const render of [P.renderProofHtml, P.renderProofText])
    assert.throws(() => render(clone(proof), clone(narrowed)), /Audit 输入/);
  assert.throws(
    () => View.renderChain(clone(proof), clone(trace), { input: narrowed }),
    /Audit 输入/);
  const narrowedAudit = rejectAuditReadable(
    expected.id + ' 漏掉输入授权线索', narrowed, proof, 'invalid-proof');
  assert(narrowedAudit.flags.includes('evidence-boundary-failed'));

  if (expected.id === 'normal:T:7x7/[T]7x7-20-10444@r42') {
    // Pauli UNIQUE-AUDIT-001: flip total and target while C still accepts.
    const flipped = clone(proof);
    flipped.total = 19;
    flipped.target = { cell: 4, value: 0 };
    flipped.root.steps[0].args.val = 1;
    flipped.root.steps[0].claims[0].prop.body.val = 0;
    const flippedC = Certificate.verifyProof(clone(flipped));
    assert.equal(flippedC.ok, true, 'Pauli total=19 伪造应仍过公共 C');
    for (const render of [P.renderProofHtml, P.renderProofText])
      assert.throws(() => render(clone(flipped), clone(input)), /Audit 输入/);
    assert.throws(
      () => View.renderChain(clone(flipped), flippedC.trace,
        { input: clone(input) }),
      /Audit 输入/);
    const flippedAudit = rejectAuditReadable(
      'T7 total=19 伪造', input, flipped, 'invalid-proof');
    assert(flippedAudit.flags.includes('evidence-boundary-failed'));

    // Pauli UNIQUE-AUDIT-001b: a non-redundant visible clue outside the frozen
    // evidence passes C and even the inputless strict View, but not Audit input.
    const extraClue = clone(proof);
    extraClue.clues.push({ cell: 11, value: 5 });
    extraClue.root.steps[0].premises.push({ kind: 'clue', cell: 11 });
    const extraFacts = [
      { cells: [4, 5, 6], side: 'exact', value: 2 },
      { cells: [5, 6], side: 'exact', value: 1 },
      { cells: [4, 5], side: 'exact', value: 1 },
    ];
    const extraDerived = Composition.uniqueIntersection(extraFacts, 0);
    assert(extraDerived, '附加线索 11 的独立交集应成立');
    extraClue.root.steps[0].claims = extraDerived.items.map((item, index) => ({
      id: index + 1, prop: { theory: 'bool', body: { ...item } },
    }));
    const extraC = Certificate.verifyProof(clone(extraClue));
    assert.equal(extraC.ok, true, '夹带真实线索 11 的完整证书应过公共 C');
    for (const render of [P.renderProofHtml, P.renderProofText])
      assert.throws(() => render(clone(extraClue), clone(input)), /Audit 输入/);
    assert(View.renderChain(clone(extraClue), extraC.trace),
      '不含外部输入时，该自洽扩展仍应符合完整数学结构');
    assert.throws(
      () => View.renderChain(clone(extraClue), extraC.trace,
        { input: clone(input) }),
      /Audit 输入/);
    const extraAudit = rejectAuditReadable(
      'T7 证据外非冗余线索 11', input, extraClue, 'invalid-proof');
    assert(extraAudit.flags.includes('evidence-boundary-failed'));

    // Pauli redundant distinct-source part: even if evidence were widened to
    // authorize clue 12, its part adds neither intersection nor conclusions.
    const redundant = clone(proof);
    redundant.clues.push({ cell: 12, value: 2 });
    redundant.root.steps[0].premises.push({ kind: 'clue', cell: 12 });
    const redundantC = Certificate.verifyProof(clone(redundant));
    assert.equal(redundantC.ok, true, '冗余不同来源 part 应能被公共 C 重放');
    assert.throws(
      () => View.renderChain(clone(redundant), redundantC.trace),
      /没有贡献/);
    const widened = clone(input);
    widened.evidence.push({ kind: 'clue', cell: 12, value: 2 });
    assert.throws(
      () => View.renderChain(clone(redundant), redundantC.trace,
        { input: widened }),
      /没有贡献/);
    const redundantAudit = rejectAuditReadable(
      'T7 冗余 part 扩权输入', widened, redundant);
    assert.notEqual(redundantAudit.classification, 'verified-simple-candidate');
    assert.equal(redundantAudit.classification, 'unreviewed',
      'View 未完整渲染的算子仍须保持未审，不得按名称豁免');
    assert(redundantAudit.flags.includes('proof-text-render-failed'),
      '严格公共写出器必须明确拒绝冗余 part，不得回退到通用卡');
    const actualRedundantAudit = rejectAuditReadable(
      'T7 冗余 part 实际输入', input, redundant, 'invalid-proof');
    assert(actualRedundantAudit.flags.includes('evidence-boundary-failed'));
  }

  if (input.target.cell === 3 && expected.clues.length === 2) {
    // Pauli UNIQUE-AUDIT-001c: extra clue 8 in 9839 cannot be self-authorized.
    const unauthorized = clone(proof);
    unauthorized.clues.push({ cell: 8, value: 2 });
    unauthorized.root.steps[0].premises.push({ kind: 'clue', cell: 8 });
    const unauthorizedC = Certificate.verifyProof(clone(unauthorized));
    assert.equal(unauthorizedC.ok, true, '9839 夹带线索 8 应仍过公共 C');
    assert.throws(
      () => View.renderChain(clone(unauthorized), unauthorizedC.trace),
      /没有贡献/);
    assert.throws(
      () => View.renderChain(clone(unauthorized), unauthorizedC.trace,
        { input: clone(input) }),
      /没有贡献|Audit 输入/);
    const unauthorizedAudit = rejectAuditReadable(
      '9839 证据外线索 8', input, unauthorized, 'invalid-proof');
    assert(unauthorizedAudit.flags.includes('evidence-boundary-failed'));
  }
}

function checkSingletonAllCommonProse() {
  const rows = ['?.', '??'];
  const initial = Array.from(Core.parseRows(2, rows));
  const input = {
    N: 2,
    rows: rows.slice(),
    target: { cell: 1, value: Core.SAFE },
    evidence: [
      { kind: 'clue', cell: 0, value: 0 },
      { kind: 'total', value: 0 },
    ],
  };
  const proof = {
    version: 2,
    mode: 'direct',
    N: 2,
    rows: rows.slice(),
    facts: initial,
    clues: [{ cell: 0, value: 0 }],
    total: 0,
    target: { cell: 1, value: Core.SAFE },
    root: {
      scope: 'root',
      imports: [],
      assumptions: [],
      direct: true,
      steps: [{
        kind: 'operator',
        op: OP,
        args: { val: 0 },
        premises: [{ kind: 'total' }, { kind: 'clue', cell: 0 }],
        claims: [{ id: 1, prop: { theory: 'bool', body: { cell: 1, val: 0 } } }],
        children: [],
      }],
      finish: { type: 'goal' },
    },
  };
  const checked = Certificate.verifyProof(clone(proof));
  assert.equal(checked.ok, true, '单格全包含证书应能被公共 C 重放');
  const rendered = View.renderChain(clone(proof), checked.trace,
    { input: clone(input) });
  assert.equal(rendered.analysis.inputBound, true);
  const text = plain(rendered.cards[0].text);
  assert(!text.includes('都不能是'),
    'outside 为空时仍出现悬空的反值句：' + text);
  assert(text.includes('A就是唯一的空格。'),
    '共同格恰为唯一空格时必须直接收束：' + text);
  assert(!text.includes('一个雷'), '正文不得使用“一个雷”');
}

function checkStrictRejections(input, proof, trace, expected) {
  const reject = (label, action, pattern) => {
    assert.throws(action, pattern, label);
  };

  // Raw proof descriptors and exact envelope are inspected before cloning.
  let bad = clone(proof);
  delete bad.rows[1];
  reject('拒绝 raw proof 数组空洞', () => View.renderChain(bad, clone(trace)),
    /原 proof/);
  bad = clone(proof);
  bad.root.steps.extra = 'hidden';
  reject('拒绝 raw proof 数组额外字符串属性',
    () => View.renderChain(bad, clone(trace)), /原 proof/);
  bad = clone(proof);
  bad.root.steps[Symbol('hidden')] = true;
  reject('拒绝 raw proof 数组 Symbol 属性',
    () => View.renderChain(bad, clone(trace)), /原 proof/);
  bad = clone(proof);
  Object.defineProperty(bad.root.steps[0], 'hidden', {
    value: true, enumerable: false, configurable: true, writable: true,
  });
  reject('拒绝 raw proof 非枚举字段', () => View.renderChain(bad, clone(trace)),
    /原 proof/);
  bad = clone(proof);
  Object.defineProperty(bad.stats, 'nodes', {
    enumerable: true, configurable: true, get() { return 1; },
  });
  reject('拒绝 raw proof accessor', () => View.renderChain(bad, clone(trace)),
    /原 proof/);
  bad = clone(proof);
  Object.setPrototypeOf(bad.root.steps[0], {});
  reject('拒绝 raw proof 错误原型', () => View.renderChain(bad, clone(trace)),
    /原 proof/);
  bad = clone(proof);
  bad.stats.nodes = -0;
  reject('拒绝 raw proof 中的 -0', () => View.renderChain(bad, clone(trace)),
    /原 proof/);
  bad = clone(proof);
  bad.stats.when = new Date(0);
  reject('拒绝 raw proof 中的 Date', () => View.renderChain(bad, clone(trace)),
    /原 proof/);
  bad = clone(proof);
  bad.facts = Int8Array.from(bad.facts);
  reject('拒绝 raw proof 中的 typed array', () => View.renderChain(bad, clone(trace)),
    /原 proof/);
  bad = clone(proof);
  bad.hidden = true;
  reject('拒绝 raw proof 未知顶层字段', () => View.renderChain(bad, clone(trace)),
    /顶层字段/);

  // Supplied trace must be a complete, canonical, descriptor-exact object.
  let supplied = clone(trace);
  delete supplied.scope;
  reject('拒绝 supplied trace 缺字段',
    () => View.renderChain(clone(proof), supplied), /完整 trace 不一致/);
  supplied = clone(trace);
  supplied.extra = true;
  reject('拒绝 supplied trace 多字段',
    () => View.renderChain(clone(proof), supplied), /完整 trace 不一致/);
  reject('拒绝把 steps 数组冒充完整 trace',
    () => View.renderChain(clone(proof), clone(trace.steps)),
    /完整 trace 不一致/);
  supplied = clone(trace);
  supplied.steps.extra = 'hidden';
  reject('拒绝 trace 数组额外字符串属性',
    () => View.renderChain(clone(proof), supplied), /传入 trace/);
  supplied = clone(trace);
  supplied.steps[Symbol('hidden')] = true;
  reject('拒绝 trace 数组 Symbol 属性',
    () => View.renderChain(clone(proof), supplied), /传入 trace/);
  supplied = clone(trace);
  Object.defineProperty(supplied.steps[0], 'hidden', {
    value: true, enumerable: false, configurable: true, writable: true,
  });
  reject('拒绝 trace 非枚举字段',
    () => View.renderChain(clone(proof), supplied), /传入 trace/);
  supplied = clone(trace);
  Object.defineProperty(supplied, 'scope', {
    value: supplied.scope, enumerable: true, configurable: true, writable: false,
  });
  reject('拒绝 trace 属性描述符变化',
    () => View.renderChain(clone(proof), supplied), /传入 trace/);
  supplied = clone(trace);
  supplied.before = Int8Array.from(supplied.before);
  reject('拒绝 trace typed array',
    () => View.renderChain(clone(proof), supplied), /传入 trace/);
  supplied = clone(trace);
  Object.setPrototypeOf(supplied.steps[0], {});
  reject('拒绝 trace 步骤原型变化',
    () => View.renderChain(clone(proof), supplied), /传入 trace/);
  for (const [label, change] of [
    ['before', value => { value.before[input.target.cell] = 1 - input.target.value; }],
    ['assumed', value => { value.assumed[input.target.cell] = 1 - input.target.value; }],
    ['after', value => { value.after[input.target.cell] = 1 - input.target.value; }],
    ['reads', value => { value.steps[0].reads.reverse(); }],
    ['refs', value => { value.steps[0].refs.reverse(); }],
    ['facts', value => { value.steps[0].facts.pop(); }],
  ]) {
    supplied = clone(trace);
    change(supplied);
    reject(`拒绝 supplied trace 改动 ${label}`,
      () => View.renderChain(clone(proof), supplied), /完整 trace 不一致/);
  }

  // Public certificate tampering is rejected by the real verifier.
  bad = clone(proof);
  bad.root.steps[0].args.val ^= 1;
  reject('真实 Certificate 拒绝标记篡改',
    () => View.renderChain(bad, clone(trace)), /Certificate\.verifyProof 失败/);

  // Stub only the public replay verdict, so the View's own closed-root checks
  // and independent mathematics are exercised.
  bad = clone(proof);
  bad.root.steps.push(clone(bad.root.steps[0]));
  reject('桩通过时仍拒绝额外 root 步骤',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /恰有一个步骤/);
  bad = clone(proof);
  bad.root.children = [{}];
  reject('桩通过时仍拒绝 root children',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /根节点/);
  bad = clone(proof);
  bad.root.imports.push({ kind: 'prop', scope: 'root', id: 1 });
  reject('桩通过时仍拒绝 root imports',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /不得含导入或假设/);
  bad = clone(proof);
  bad.root.assumptions.push({ kind: 'cell', cell: 0, val: 0 });
  reject('桩通过时仍拒绝 root assumptions',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /不得含导入或假设/);
  bad = clone(proof);
  bad.root.steps[0].children = [{}];
  reject('桩通过时仍拒绝步骤 children',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /不得含子证明/);
  bad = clone(proof);
  bad.root.steps[0].extra = true;
  reject('桩通过时仍拒绝步骤额外字段',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /根步骤/);

  bad = clone(proof);
  let blankCell = -1;
  for (let r = 0; r < input.N && blankCell < 0; r++)
    for (let c = 0; c < input.N; c++)
      if (input.rows[r][c] === '?') {
        blankCell = r * input.N + c;
        break;
      }
  assert(blankCell >= 0, '负例盘面应保留一个可见的空白安全格');
  bad.clues.push({ cell: blankCell, value: 0 });
  reject('桩通过时仍拒绝未使用的额外授权线索',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /额外线索/);

  bad = clone(proof);
  bad.total += 1;
  reject('桩通过时仍独立重算总雷数前提',
    () => withAcceptedTrace(trace, () => View.renderChain(bad, clone(trace))),
    /前提|独立重算/);

  let forced = clone(trace);
  forced.steps[0].reads.reverse();
  reject('桩通过时仍独立重算 reads',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /读取记录/);
  forced = clone(trace);
  forced.steps[0].refs[1].cell += 1;
  reject('桩通过时仍核对 refs',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /refs/);
  forced = clone(trace);
  forced.steps[0].premises[1].fact.value += 1;
  reject('桩通过时仍独立重算前提事实',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /前提/);
  forced = clone(trace);
  forced.steps[0].facts.pop();
  reject('桩通过时仍核对发表 facts',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /facts/);
  forced = clone(trace);
  forced.steps[0].provider = 'certificate';
  reject('桩通过时仍核对原子 provider',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /完整重放记录/);
  forced = clone(trace);
  forced.assumed[input.target.cell] = 1 - input.target.value;
  reject('桩通过时仍核对 assumed 状态',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /起始或假设/);
  forced = clone(trace);
  forced.before[input.target.cell] = 1 - input.target.value;
  reject('桩通过时仍核对 before 状态',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /起始或假设/);
  forced = clone(trace);
  forced.steps[0].after[expected.conclusions[0].cell] = Core.UNK;
  forced.after[expected.conclusions[0].cell] = Core.UNK;
  reject('桩通过时仍核对完整 after 状态',
    () => withAcceptedTrace(forced, () => View.renderChain(clone(proof), clone(forced))),
    /最终盘面|只写入|不进入目标依赖链/);
  bad = clone(proof);
  forced = clone(trace);
  bad.root.steps[0].args.val ^= 1;
  forced.steps[0].step.args.val ^= 1;
  reject('桩通过时仍重算唯一交集参数',
    () => withAcceptedTrace(forced, () => View.renderChain(bad, clone(forced))),
    /独立重算/);

  // Complete claim coverage: addition, wrong value, omission and order.
  bad = clone(proof);
  forced = clone(trace);
  const first = expected.conclusions[0];
  const extraId = bad.root.steps[0].claims.length + 1;
  const extra = { id: extraId, prop: { theory: 'bool', body: { ...first } } };
  bad.root.steps[0].claims.push(clone(extra));
  forced.steps[0].step = clone(bad.root.steps[0]);
  forced.steps[0].facts.push({
    kind: 'prop', id: extraId, scope: 'root', content: clone(extra.prop),
  });
  reject('桩通过时仍拒绝额外 claim',
    () => withAcceptedTrace(forced, () => View.renderChain(bad, clone(forced))),
    /全部根 claims/);

  const nonTargetIndex = expected.conclusions.findIndex(
    item => item.cell !== input.target.cell);
  if (nonTargetIndex >= 0) {
    bad = clone(proof);
    forced = clone(trace);
    const changed = expected.conclusions[nonTargetIndex];
    const changedVal = 1 - changed.val;
    bad.root.steps[0].claims[nonTargetIndex].prop.body.val = changedVal;
    forced.steps[0].step = clone(bad.root.steps[0]);
    forced.steps[0].facts[nonTargetIndex].content.body.val = changedVal;
    forced.steps[0].after[changed.cell] = changedVal;
    forced.after[changed.cell] = changedVal;
    reject('桩通过时仍拒绝错误非目标 claim 值',
      () => withAcceptedTrace(forced, () => View.renderChain(bad, clone(forced))),
      /全部根 claims/);

    bad = clone(proof);
    bad.root.steps[0].claims.splice(nonTargetIndex, 1);
    bad.root.steps[0].claims.forEach((claim, index) => { claim.id = index + 1; });
    const real = Certificate.verifyProof(clone(bad));
    assert.equal(real.ok, true,
      '关键负例要求公共 C 接受仅缺一条非目标 claim 的子集证书');
    reject('即使公共 C 接受子集，View 仍拒绝漏掉非目标 claim',
      () => View.renderChain(bad, real.trace), /全部根 claims/);

    bad = clone(proof);
    bad.root.steps[0].claims.reverse();
    bad.root.steps[0].claims.forEach((claim, index) => { claim.id = index + 1; });
    const reordered = Certificate.verifyProof(clone(bad));
    assert.equal(reordered.ok, true,
      '关键负例要求公共 C 接受仅改变 claim 顺序的证书');
    reject('即使公共 C 接受乱序，View 仍拒绝未按根序覆盖',
      () => View.renderChain(bad, reordered.trace), /逐格、逐值、按序/);
  }
}

function findAndCheck(input, expected) {
  const proof = runDefault(input);
  const { trace } = verifyView(input, proof, expected);
  assertPublicEntries(proof, trace, input);
  checkAuditBoundaryRejections(input, proof, trace, expected);
  checkSingletonAllCommonProse();
  checkStrictRejections(input, proof, trace, expected);
  checkMineSymmetry();
  if (expected.sixTargets) checkSixTargets(input, expected);
  if (expected.threeSourceMinimality)
    checkThreeSourceMinimality(input, proof, trace, expected);
  return { proof, trace, root: proof.root };
}

module.exports = {
  assertFrozen,
  assertPublicEntries,
  checkSixTargets,
  checkStrictRejections,
  checkThreeSourceMinimality,
  findAndCheck,
  runDefault,
  verifyView,
};
