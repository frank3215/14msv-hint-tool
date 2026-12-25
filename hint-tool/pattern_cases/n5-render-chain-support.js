'use strict';

/*
 * [N] checker render-chain acceptance at baseline 5fd42c8.
 *
 * The four cases are exact inputs from n-5-errors-5fd42c8.json.  Each one is
 * solved through the real no-options Prover, independently replayed by
 * Certificate.verifyProof, and rendered by the N color-difference View.
 * No shared algebra, page, audit, writer, checker or operator is modified.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const Prover = require('../prover.js');
const Certificate = require('../proof_certificate.js');
const View = require('../proof_color_difference_view.js');

const ERROR_DATA =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/n-5-errors-5fd42c8.json';
const BALANCE = 'n.color-balance';
const UPPER = 'n.difference-upper-bound';
const LOWER = 'n.difference-lower-bound';
const COMBINE = 'group-parity.combine';
const TIGHT = 'group-parity.tight';
const FILL = 'count-fill';
const SOURCE = 'source';
const REMAINDER = 'remainder';

const CASES = [
  {
    name: 'safe-single',
    id: 'normal:N:5x5/[N][@c]5x5-10-12273@r3',
    input: {
      N: 5,
      rows: ['01...', '.....', '01...', '00...', '0....'],
      target: { cell: 21, value: 0 },
      evidence: [{
        kind: 'clue', cell: 15, value: 0, cancellation: true, coloring: 'checker',
      }],
      cancellation: true,
      coloring: 'checker',
    },
    ops: [BALANCE, UPPER, FILL],
    cards: 1,
    titles: ['A为空'],
    recordIndices: [[0, 1, 2]],
  },
  {
    name: 'safe-group',
    id: 'normal:N:5x5/[N][@c]5x5-10-10947@r0',
    input: {
      N: 5,
      rows: ['.1...', '0...?', '.0..1', '.....', '....1'],
      target: { cell: 0, value: 0 },
      evidence: [{
        kind: 'clue', cell: 5, value: 0, cancellation: true, coloring: 'checker',
      }],
      cancellation: true,
      coloring: 'checker',
    },
    ops: [BALANCE, UPPER, FILL],
    cards: 1,
    titles: ['蓝区全为空'],
    recordIndices: [[0, 1, 2]],
  },
  {
    name: 'parity-mine',
    id: 'normal:N:5x5/[N][@c]5x5-10-11144@r14',
    input: {
      N: 5,
      rows: ['FF?F.', '?03?.', 'FF000', '..1.1', '.0F2.'],
      target: { cell: 15, value: 1 },
      evidence: [{
        kind: 'clue', cell: 21, value: 0, cancellation: true, coloring: 'checker',
      }],
      cancellation: true,
      coloring: 'checker',
    },
    ops: [BALANCE, LOWER, FILL],
    cards: 1,
    titles: ['A是雷'],
    recordIndices: [[0, 1, 2]],
  },
  {
    name: 'total-rescan',
    id: 'normal:N:5x5/[N][@c]5x5-10-12625@r18',
    input: {
      N: 5,
      rows: ['.0..?', 'F100F', 'F02?F', 'FF3F3', '.?F3F'],
      target: { cell: 2, value: 0 },
      evidence: [
        { kind: 'clue', cell: 7, value: 0, cancellation: true, coloring: 'checker' },
        { kind: 'total', value: 10 },
      ],
      cancellation: true,
      coloring: 'checker',
      total: 10,
    },
    ops: [SOURCE, BALANCE, COMBINE, TIGHT, REMAINDER, BALANCE, UPPER, FILL],
    cards: 2,
    titles: ['B为空', 'A为空'],
    recordIndices: [[0, 1, 2, 3, 4], [5, 6, 7]],
  },
];

const caseByName = name => {
  const found = CASES.find(item => item.name === name);
  assert(found, '未知 N 完整链样例：' + name);
  return found;
};
const plain = html => String(html).replace(/<[^>]*>/g, '');
const stable = value => {
  if (value === undefined) return 'undefined';
  if (value === null || typeof value !== 'object') return JSON.stringify(value);
  if (Array.isArray(value) || ArrayBuffer.isView(value))
    return '[' + Array.from(value).map(stable).join(',') + ']';
  return '{' + Object.keys(value).sort()
    .map(key => JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
};
const BANNED =
  /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|坐标|格号|undefined|NaN|\u0001|\u0002/;
const FORMULA = /[=≤≥+−×÷]/;

function runProduction(testCase) {
  const input = structuredClone(testCase.input);
  const supplied = structuredClone(input);
  const result = Prover.proveHint(supplied);
  assert.equal(result.ok, true, testCase.id + ' 无 options Prover 失败：' + (result.error || ''));
  assert.deepEqual(supplied, input, testCase.id + ' 公共入口不得修改输入');
  assert.deepEqual(result.proof.root.steps.map(step => step.op || step.rule?.type),
    testCase.ops, testCase.id + ' 无 options Prover 完整原子链');
  assert.deepEqual(result.proof.clues,
    input.evidence.filter(item => item.kind === 'clue').map(item => ({ cell: item.cell, value: item.value })),
    testCase.id + ' 只能使用最小证据里的零线索');
  assert.equal(result.proof.total ?? null, input.total ?? null, testCase.id + ' 总雷数授权');
  return { input, result };
}

function readableAndCards(testCase, proof, trace, rendered) {
  assert.equal(rendered.cards.length, testCase.cards, testCase.id + ' 实际卡数');
  assert.deepEqual(rendered.cards.map(card => card.recordIndices),
    testCase.recordIndices, testCase.id + ' recordIndices 归属');
  assert.deepEqual(rendered.cards.map(card => plain(card.title)),
    testCase.titles, testCase.id + ' 标题直接写结论');
  assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices).slice().sort((a, b) => a - b),
    trace.steps.map((_, index) => index), testCase.id + ' 每步恰好覆盖一次');
  for (let index = 0; index < rendered.cards.length; index++) {
    const card = rendered.cards[index];
    const first = trace.steps[card.recordIndices[0]];
    const last = trace.steps[card.recordIndices.at(-1)];
    assert.deepEqual(Array.from(card.before), Array.from(first.before), testCase.id + ' before 时序');
    assert.deepEqual(Array.from(card.after), Array.from(last.after), testCase.id + ' after 时序');
    assert.equal(card.number, index + 1, testCase.id + ' 卡号');
    assert.equal(card.scope, 'root', testCase.id + ' 根 scope');
    assert.equal(card.role, 'derive', testCase.id + ' derive role');
    const title = plain(card.title), text = plain(card.text);
    assert(!/[？?]/.test(title), testCase.id + ' 标题不得是问句');
    assert(!BANNED.test(title + text), testCase.id + ' 不得含抽象术语或占位符：' + title + text);
    assert(!FORMULA.test(title + text), testCase.id + ' 正文不得写算式：' + text);
    assert.equal(card.opts.letters.get(proof.target.cell), 'A', testCase.id + ' 目标字母 A');
    assert(card.references.singles.includes(proof.target.cell), testCase.id + ' 目标字母必须实际出现在卡面');
    assert(card.references.clues.length > 0 && card.opts.clueBadges.size > 0,
      testCase.id + ' 必须标注授权线索编号');
    for (const cell of card.references.clues)
      assert(card.opts.clueBadges.has(cell), testCase.id + ' 线索缺少编号标记');
    for (const cell of card.opts.newCells) {
      if (card.opts.newCells.size > 1)
        assert(card.opts.regionColors.has(cell), testCase.id + ' 新多格结论必须染色');
    }
    const changedCells = card.after.flatMap((value, cell) =>
      value !== card.before[cell] ? [cell] : []);
    assert.deepEqual([...card.opts.newCells].sort((a, b) => a - b), changedCells,
      testCase.id + ' 图卡只标出本阶段新定格格');
  }
  assert.equal(rendered.text, View.text(proof, trace), testCase.id + ' text 入口');
  assert.equal(rendered.html, View.html(proof, trace), testCase.id + ' HTML 入口');
  assert(rendered.html.includes('pcolor-difference-chain'), testCase.id + ' 完整链卡类');
  assert(rendered.text.includes('线索 ①'), testCase.id + ' 文本含授权线索编号');
  assert(rendered.html.includes('pbadge'), testCase.id + ' HTML 含线索编号徽记');
  if (rendered.cards.some(card => card.opts.regionColors.size > 0))
    assert(rendered.html.includes('wr-'), testCase.id + ' HTML 含色区');
}

function assertStrictRejections(testCase, proof, trace) {
  const rejected = (label, run, pattern = /颜色差图卡/) =>
    assert.throws(run, pattern, testCase.id + ' 必须拒绝：' + label);

  const changedField = structuredClone(trace);
  changedField.steps[0].extra = true;
  rejected('trace 额外字段', () => View.render(proof, changedField), /完整 trace 不一致/);

  const cut = structuredClone(trace);
  cut.steps.pop();
  rejected('trace 缺步', () => View.render(proof, cut), /完整 trace 不一致|完整重放步骤/);
  rejected('trace 数组缺步', () => View.render(proof, cut.steps), /完整.*重放步骤/);

  const changedState = structuredClone(trace);
  const last = changedState.steps.at(-1);
  const lateCell = last.after.findIndex((value, cell) => value === -1 && last.before[cell] === -1);
  assert(lateCell >= 0, testCase.id + ' 真 trace 应留有未定格作时序拒绝测试');
  last.after[lateCell] = 0;
  rejected('末步补写安全格', () => View.render(proof, changedState), /完整 trace 不一致/);

  const badCertificate = structuredClone(proof);
  const badBody = badCertificate.root.steps[1].claims[0].prop.body;
  badBody.value = badBody.side === 'min' ? badBody.value - 1 : badBody.value + 1;
  rejected('未通过 Certificate.verifyProof', () => View.render(badCertificate, trace),
    /Certificate\.verifyProof/);

  const imported = structuredClone(proof);
  imported.root.imports.push({ kind: 'prop', scope: 'root', id: 1 });
  rejected('imports 非空', () => View.render(imported, trace));

  const assumed = structuredClone(proof);
  assumed.root.assumptions.push({ cell: proof.target.cell, val: 1 });
  rejected('assumptions 非空', () => View.render(assumed, trace));

  const branch = structuredClone(proof);
  branch.root.steps[0].children = [{ branch: 1 }];
  rejected('分支步骤', () => View.render(branch, trace));

  const unsupported = structuredClone(proof);
  unsupported.root.steps[0].op = 'count.source';
  rejected('不支持算子', () => View.render(unsupported, trace));

  const extraStep = structuredClone(proof);
  extraStep.root.steps.push(structuredClone(extraStep.root.steps.at(-1)));
  rejected('extra step', () => View.render(extraStep, trace));

  const unauthorizedClue = structuredClone(proof);
  const balanceIndex = unauthorizedClue.root.steps.findIndex(step => step.op === BALANCE);
  assert(balanceIndex >= 0, testCase.id + ' 必须含颜色差步骤');
  unauthorizedClue.root.steps[balanceIndex].args.clue.value = 1;
  rejected('非零普通线索冒充授权零线索', () => View.render(unauthorizedClue, trace));

  if (testCase.name === 'parity-mine') {
    const rawClueRead = structuredClone(proof);
    rawClueRead.root.steps[1].args.clues = [{ cell: testCase.input.evidence[0].cell, value: 0 }];
    rejected('下界算子直接读取普通线索', () => View.render(rawClueRead, trace));
    const detachedLower = structuredClone(proof);
    detachedLower.root.steps[1].premises = [];
    rejected('下界缺少颜色差前提', () => View.render(detachedLower, trace));
    const wrongLowerPremise = structuredClone(proof);
    wrongLowerPremise.root.steps[1].premises[0].id = 99;
    rejected('下界引用不存在的颜色差命题', () => View.render(wrongLowerPremise, trace));
    const bypassLower = structuredClone(proof);
    bypassLower.root.steps[2].rule.from = {
      kind: 'prop', scope: 'root', id: proof.root.steps[0].claims[0].id,
    };
    rejected('填格越过下界直接引用颜色差', () => View.render(bypassLower, trace));
  }
  if (testCase.name === 'total-rescan') {
    const parityClueRead = structuredClone(proof);
    const combineIndex = parityClueRead.root.steps.findIndex(step => step.op === COMBINE);
    assert(combineIndex >= 0, testCase.id + ' 必须含奇偶合并步骤');
    parityClueRead.root.steps[combineIndex].args.clues =
      [{ cell: testCase.input.evidence[0].cell, value: 0 }];
    rejected('奇偶算子直接读取普通线索', () => View.render(parityClueRead, trace));
    const noTotal = structuredClone(proof);
    delete noTotal.total;
    rejected('未授权总雷数', () => View.render(noTotal, trace));
    assert.equal(proof.total, 10, testCase.id + ' 总数示例保留授权总雷数');
  }
}

function assertLowerReadChain(testCase, proof, trace) {
  if (!testCase.ops.includes(LOWER)) return;
  const steps = proof.root.steps;
  assert.deepEqual(steps.map(step => step.op || step.rule?.type), testCase.ops,
    testCase.id + ' 下界链原子顺序');
  const [balanceStep, lowerStep, fillStep] = steps;
  assert.equal(balanceStep.op, BALANCE, testCase.id + ' 首步颜色差');
  assert.equal(lowerStep.op, LOWER, testCase.id + ' 第二步下界');
  assert.equal(fillStep.rule?.type, FILL, testCase.id + ' 第三步填格');
  const balanceRef = { kind: 'prop', scope: 'root', id: balanceStep.claims[0].id };
  const lowerRef = { kind: 'prop', scope: 'root', id: lowerStep.claims[0].id };
  assert.deepEqual(lowerStep.premises, [balanceRef],
    testCase.id + ' 下界必须直接引用颜色差命题');
  assert.deepEqual(lowerStep.args, {}, testCase.id + ' 下界不得携带额外参数或线索');
  assert.deepEqual(fillStep.rule.from, lowerRef,
    testCase.id + ' count-fill 必须直接引用下界命题');
  const balanceProp = balanceStep.claims[0].prop;
  const lowerProp = lowerStep.claims[0].prop;
  assert.equal(balanceProp.theory, 'color-difference', testCase.id + ' 颜色差前提理论');
  assert.deepEqual(balanceProp.body,
    { positive: [16, 20], negative: [15], side: 'exact', value: -1 },
    testCase.id + ' 当前默认颜色差事实');
  assert.equal(lowerProp.theory, 'count', testCase.id + ' 下界结论为普通计数');
  assert.deepEqual(lowerProp.body,
    { cells: [proof.target.cell], side: 'min', value: 1 },
    testCase.id + ' 当前默认下界结论');
  assert(fillStep.conclusions.some(item =>
    item.cell === proof.target.cell && item.val === proof.target.value),
    testCase.id + ' 填格结论包含目标');
  assert.equal(trace.steps.length, 3, testCase.id + ' 下界链 trace 步数');
  assert.deepEqual(trace.steps[1].premises.map(item => item.ref), [balanceRef],
    testCase.id + ' trace 下界前提引用颜色差');
  assert.deepEqual(trace.steps[1].premises[0].prop, balanceProp,
    testCase.id + ' trace 下界前提命题等于颜色差');
  assert.deepEqual(trace.steps[1].facts[0].content, lowerProp,
    testCase.id + ' trace 下界发表命题');
  assert.deepEqual(trace.steps[2].premises.map(item => item.ref), [lowerRef],
    testCase.id + ' trace 填格引用下界');
  assert(trace.steps[2].reads.some(item =>
    item.cell === proof.target.cell && item.val === -1),
    testCase.id + ' trace 填格读取目标未知格');
}

function checkCase(testCase) {
  const { input, result } = runProduction(testCase);
  const proof = result.proof;
  const checked = Certificate.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, testCase.id + ' 公共重放失败：' + (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert(trace.steps.every((entry, index) =>
    entry.index === index && entry.scope === 'root' && entry.step &&
    Array.isArray(entry.before) && Array.isArray(entry.after) &&
    Array.isArray(entry.facts) && Array.isArray(entry.reads)),
  testCase.id + ' 完整根 trace 字段');
  assert.equal(trace.after[proof.target.cell], proof.target.value, testCase.id + ' 目标结束状态');
  assertLowerReadChain(testCase, proof, trace);

  const rendered = View.render(proof, trace);
  readableAndCards(testCase, proof, trace, rendered);
  assert.doesNotThrow(() => View.analyzeChain(proof, trace.steps), testCase.id + ' 接受完整步骤数组');
  assert.doesNotThrow(() => View.render(proof, undefined), testCase.id + ' 省略 trace 时自行公共重放');
  assertStrictRejections(testCase, proof, trace);
  return { testCase, input, result, proof, trace, rendered };
}

function findFor(name) {
  const testCase = caseByName(name);
  let cached = null;
  return function find(ctx, initial, target) {
    assert.deepEqual(ctx.rows, testCase.input.rows, testCase.id + ' check_pattern 盘面');
    assert.deepEqual(target, testCase.input.target, testCase.id + ' check_pattern 目标');
    assert.deepEqual(ctx.clues, testCase.input.evidence
      .filter(item => item.kind === 'clue')
      .map(item => ({ cell: item.cell, value: item.value })), testCase.id + ' check_pattern 线索');
    if (!cached) {
      const checked = checkCase(testCase);
      cached = checked.result;
    }
    return cached.proof.root;
  };
}

function auditAll() {
  if (!fs.existsSync(ERROR_DATA)) return null;
  const data = JSON.parse(fs.readFileSync(ERROR_DATA, 'utf8'));
  assert(Array.isArray(data) && data.length === 244, 'N5 错误 DATA 必须恰有 244 条');
  const counts = { A: 0, B: 0, C: 0 };
  const fillSizes = { A: { 1: 0, 2: 0, 3: 0 }, B: 0, C: 0 };
  for (const item of data) {
    assert.equal(item.status, 'error', item.id + ' 原始状态');
    assert.equal(item.certificateVerification?.ok, true, item.id + ' 原证书可重放');
    const proof = item.result.proof;
    const checked = Certificate.verifyProof(structuredClone(proof));
    assert.equal(checked.ok, true, item.id + ' 当前公共重放');
    const trace = checked.trace;
    const ops = trace.steps.map(entry => entry.step.op || entry.step.rule?.type);
    const signature = ops.join('>');
    let family;
    let expectedCards;
    if (signature === `${BALANCE}>${UPPER}>${FILL}`) {
      family = 'A';
      expectedCards = [[0, 1, 2]];
      const conclusions = trace.steps[2].step.conclusions;
      assert(conclusions.some(entry => entry.cell === proof.target.cell), item.id + ' A 直接推出目标');
      assert.equal(conclusions[0].val, 0);
      fillSizes.A[conclusions.length]++;
    } else if (signature === `${BALANCE}>${UPPER}>${FILL}>${COMBINE}>${TIGHT}>${FILL}`) {
      family = 'B';
      expectedCards = [[0, 1, 2], [3, 4, 5]];
      assert.equal(proof.target.value, 1);
      fillSizes.B++;
    } else if (signature === `${SOURCE}>${BALANCE}>${COMBINE}>${TIGHT}>${REMAINDER}>${BALANCE}>${UPPER}>${FILL}`) {
      family = 'C';
      expectedCards = [[0, 1, 2, 3, 4], [5, 6, 7]];
      assert.equal(proof.total, 10);
      fillSizes.C++;
    } else {
      assert.fail(item.id + ' 出现未分类完整链：' + signature);
    }
    counts[family]++;
    const rendered = View.render(proof, trace);
    assert.deepEqual(rendered.cards.map(card => card.recordIndices), expectedCards,
      item.id + ' 图卡覆盖');
    assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices).slice().sort((a, b) => a - b),
      trace.steps.map((_, index) => index), item.id + ' 每步一次');
    for (const card of rendered.cards) {
      const title = plain(card.title);
      assert(!BANNED.test(title + plain(card.text)) && !FORMULA.test(title + plain(card.text)),
        item.id + ' 可读文字');
      assert.equal(card.opts.letters.get(proof.target.cell), 'A', item.id + ' 目标 A');
      assert(card.references.clues.length > 0 && card.opts.clueBadges.size > 0,
        item.id + ' 授权线索编号');
      assert.deepEqual(Array.from(card.after),
        Array.from(trace.steps[card.recordIndices.at(-1)].after), item.id + ' 时序');
    }
  }
  assert.deepEqual(counts, { A: 236, B: 7, C: 1 }, '244 条错误族分类');
  assert.deepEqual(fillSizes.A, { 1: 193, 2: 38, 3: 5 }, 'A 族首条填格长度');
  return { total: data.length, counts, fillSizes, cards: 252, steps: 758 };
}

function optionalPublicReplay(results, requirePublic) {
  const pending = [];
  for (const { testCase, proof, rendered } of results) {
    try {
      const text = Prover.renderProofText(structuredClone(proof));
      const html = Prover.renderProofHtml(structuredClone(proof));
      assert.equal(typeof text, 'string');
      assert.equal(typeof html, 'string');
      for (const title of testCase.titles) {
        assert(plain(text).includes(title), testCase.id + ' 公共文本漏卡：' + title);
        assert(plain(html).includes(title), testCase.id + ' 公共 HTML 漏卡：' + title);
      }
      const cardTextLines = text.split('\n').filter(line => /^第 \d+ 步：/.test(line));
      assert.equal(cardTextLines.length, rendered.cards.length, testCase.id + ' 公共文本卡数');
      assert.equal((html.match(/data-proof-title=/g) || []).length, rendered.cards.length,
        testCase.id + ' 公共 HTML 卡数');
      const audit = require('../scan_proof_audit.js').auditProof(
        structuredClone(testCase.input), { ok: true, proof });
      assert.equal(audit.classification, 'verified-simple-candidate',
        testCase.id + ' 完整 View 的公共可读性审计');
      assert.equal(audit.cardMetric.renderedCardCount, rendered.cards.length,
        testCase.id + ' 审计统计实际公开卡数');
    } catch (error) {
      if (requirePublic) throw error;
      pending.push(testCase.id + ': ' + error.message);
    }
  }
  return pending;
}

function main({ requirePublic = process.argv.includes('--require-public') } = {}) {
  const results = CASES.map(checkCase);
  for (let index = 0; index < results.length; index++) {
    const item = results[index];
    console.log(`PASS n5-render-chain[${index}] · ${item.testCase.id} · ` +
      `${item.trace.steps.length} 步 → ${item.rendered.cards.length} 张卡 · ` +
      `View HTML ${item.rendered.html.length} / text ${item.rendered.text.length}`);
  }
  const pending = optionalPublicReplay(results, requirePublic);
  const audit = auditAll();
  if (audit) console.log(`PASS n5-render-chain audit · ${audit.counts.A}/${audit.counts.B}/${audit.counts.C} · ` +
    `${audit.steps} 步 → ${audit.cards} 张卡 · A 首条填格 1/2/3 格 = ` +
    `${audit.fillSizes.A[1]}/${audit.fillSizes.A[2]}/${audit.fillSizes.A[3]}`);
  if (pending.length)
    console.log('PENDING parent integration · 公共 Prover.renderProofText/Html 尚未接入：' + pending.join('；'));
  console.log('PASS n5-render-chain strict · 完整 Certificate trace、缺步/加字段/改状态、imports、' +
    'assumptions、分支、unsupported、extra step、未授权线索均拒绝');
  return { results, audit, pending };
}

if (require.main === module) main();

module.exports = {
  CASES, caseByName, runProduction, checkCase, findFor, auditAll, optionalPublicReplay, main,
};
