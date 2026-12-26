'use strict';

/*
 * Acceptance for the ten [E] replay renderer failures at baseline 5fd42c8.
 *
 * Each fixture is the exact input from e5-render-errors-5fd42c8.json. The
 * production no-options Prover finds the proof; the public certificate checker
 * replays it; the full relation view renders every checked step; and the
 * public HTML and text writers are exercised without options.
 *
 * This file neither registers nor mutates shared production.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const Prover = require('../prover.js');
const Audit = require('../scan_proof_audit.js');
const Certificate = require('../proof_certificate.js');
const Core = require('../proof_core.js');
const Relation = require('../proof_eye_visible_relation.js');
const EyePrefix = require('../proof_eye_prefix.js');
const EyeExtreme = require('../proof_eye_extreme.js');
const RelationView = require('../proof_eye_visible_relation_view.js');

const ERROR_DATA =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/e5-render-errors-5fd42c8.json';
const FROZEN_RESULTS =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/frozen-replay-5fd42c8-cohort/runs/E-5/results.jsonl';

const BASE_OPS = [
  Relation.OP_DIFFERENCE,
  Relation.OP_LENGTH_LOWER,
  Relation.OP_PREFIX_SAFE,
  EyeExtreme.OP_END_MINE,
];
const BASE_ITEMS = ['difference', 'length-prefix', 'eye-end'];
const EXTENDED_OPS = [
  ...BASE_OPS,
  EyePrefix.OP_PREFIX_SAFE,
  EyeExtreme.OP_END_MINE,
];
const EXTENDED_ITEMS = [
  'difference', 'length-prefix', 'eye-end', 'eye-prefix', 'eye-end',
];

const CASES = [
  {
    id: 'normal:E:5x5/[E]5x5-10-11243@r14',
    input: {
      N: 5,
      rows: ['.5?5.', 'F2F35', '2F.F4', '?..36', 'F.2..'],
      target: { cell: 16, value: 1 },
      evidence: [
        { kind: 'clue', cell: 9, value: 5, e: true },
        { kind: 'clue', cell: 19, value: 6, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-7465@r4',
    input: {
      N: 5,
      rows: ['...2F', '....4', '.....', '...?5', '...45'],
      target: { cell: 8, value: 1 },
      evidence: [
        { kind: 'clue', cell: 23, value: 4, e: true },
        { kind: 'clue', cell: 24, value: 5, e: true },
      ],
      e: true,
    },
    ops: EXTENDED_OPS,
    items: EXTENDED_ITEMS,
    cards: 5,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-11113@r2',
    input: {
      N: 5,
      rows: ['.....', '5?..4', '....3', '.....', '4....'],
      target: { cell: 7, value: 1 },
      evidence: [
        { kind: 'clue', cell: 9, value: 4, e: true },
        { kind: 'clue', cell: 14, value: 3, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-11881@r3',
    input: {
      N: 5,
      rows: ['3....', '.F2..', '.....', '.....', '.554.'],
      target: { cell: 12, value: 1 },
      evidence: [
        { kind: 'clue', cell: 22, value: 5, e: true },
        { kind: 'clue', cell: 23, value: 4, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-12989@r8',
    input: {
      N: 5,
      rows: ['.63..', 'F4F..', '.5..4', '.?..3', '.F.2.'],
      target: { cell: 12, value: 1 },
      evidence: [
        { kind: 'clue', cell: 14, value: 4, e: true },
        { kind: 'clue', cell: 19, value: 3, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-8457@r7',
    input: {
      N: 5,
      rows: ['1F3?.', 'F..F2', '.....', '..?..', '.465.'],
      target: { cell: 7, value: 1 },
      evidence: [
        { kind: 'clue', cell: 21, value: 4, e: true },
        { kind: 'clue', cell: 22, value: 6, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-11159@r8',
    input: {
      N: 5,
      rows: ['..53.', '?45F.', '..?..', '..F.2', '.544.'],
      target: { cell: 11, value: 1 },
      evidence: [
        { kind: 'clue', cell: 21, value: 5, e: true },
        { kind: 'clue', cell: 22, value: 4, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-9471@r15',
    input: {
      N: 5,
      rows: ['656??', '?F?..', 'FFF..', '.555.', 'F3?F.'],
      target: { cell: 8, value: 1 },
      evidence: [
        { kind: 'clue', cell: 16, value: 5, e: true },
        { kind: 'clue', cell: 18, value: 5, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-7064@r1',
    input: {
      N: 5,
      rows: ['..5..', '.....', '....3', '.....', '...34'],
      target: { cell: 9, value: 1 },
      evidence: [
        { kind: 'clue', cell: 23, value: 3, e: true },
        { kind: 'clue', cell: 24, value: 4, e: true },
      ],
      e: true,
    },
    ops: BASE_OPS,
    items: BASE_ITEMS,
    cards: 3,
  },
  {
    id: 'normal:E:5x5/[E]5x5-10-7064@r2',
    input: {
      N: 5,
      rows: ['..5..', '....F', '....3', '.....', '...34'],
      target: { cell: 13, value: 1 },
      evidence: [
        { kind: 'clue', cell: 23, value: 3, e: true },
        { kind: 'clue', cell: 24, value: 4, e: true },
      ],
      e: true,
    },
    ops: EXTENDED_OPS,
    items: EXTENDED_ITEMS,
    cards: 5,
  },
];

function stable(value) {
  if (value === null || typeof value !== 'object') return JSON.stringify(value);
  if (Array.isArray(value)) return '[' + value.map(stable).join(',') + ']';
  return '{' + Object.keys(value).sort()
    .map(key => JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
}

// Used by the new check_pattern fixtures. This is the real no-options Prover.
function findProduction(ctx, initial, target) {
  const result = Prover.proveHint({
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: ctx.clues.map(clue => ({ kind: 'clue', ...clue, e: true })),
    e: true,
  });
  assert.equal(result.ok, true, '生产 no-options Prover 未找到证明：' + (result.error || '未知失败'));
  return result.proof.root;
}

const plain = value => String(value).replace(/<[^>]*>/g, '').replace(/&amp;/g, '&');
const BANNED_TEXT =
  /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|如果|前缀|下界|差关系|undefined|NaN|\u0001|\u0002/;
const BANNED_TITLE = /[？?]|计数|扣减|方法|推理|联立|枚举|反证|分类|假设/;

function checkCardOrdering(testCase, proof, trace, rendered) {
  assert.equal(rendered.cards.length, testCase.cards, testCase.id + ' 实际卡数');
  assert.deepEqual(
    rendered.items.map(item => item.kind), testCase.items, testCase.id + ' 卡片顺序');

  const shown = rendered.items.flatMap(item => item.entries.map(entry => entry.index));
  assert.equal(new Set(shown).size, shown.length, testCase.id + ' 步骤不能被重复展示');
  assert.deepEqual(
    shown.slice().sort((a, b) => a - b),
    trace.steps.map(entry => entry.index),
    testCase.id + ' 每个公共重放步骤必须恰好进入一张卡');

  for (let index = 0; index < rendered.items.length; index++) {
    const item = rendered.items[index];
    const ordered = item.entries.slice().sort((a, b) => a.index - b.index);
    const card = item.card, title = plain(card.title), text = plain(card.text);
    assert.equal(card.number, index + 1, testCase.id + ' 卡号');
    assert.equal(card.scope, 'root', testCase.id + ' scope');
    assert.equal(card.role, 'derive', testCase.id + ' role');
    assert.deepEqual(
      card.proof.atoms, ordered.map(entry => entry.step.op),
      testCase.id + ' 卡片必须保留原子步骤顺序');
    assert.deepEqual(
      Array.from(card.after), Array.from(ordered.at(-1).after),
      testCase.id + ' 卡片结束状态');
    assert.ok(title.length, testCase.id + ' 标题为空');
    assert.doesNotMatch(title, BANNED_TITLE, testCase.id + ' 标题不得写做法或问句');
    assert.doesNotMatch(text, BANNED_TEXT, testCase.id + ' 正文含实现术语');
    assert.ok(card.opts.clueBadges.size > 0, testCase.id + ' 必须给线索编号');
    assert.ok(card.references.clues.length > 0, testCase.id + ' 必须引用授权线索');
    if (item.kind === 'difference') {
      assert.match(title, /线索 [①②③④]/, testCase.id + ' 关系卡标题必须点名线索');
    } else if (item.kind === 'length-prefix' || item.kind === 'eye-prefix') {
      assert.match(title, /为空$/, testCase.id + ' 安全结论标题');
    } else {
      assert.match(title, /是雷$|全是雷$/, testCase.id + ' 雷结论标题');
    }
    if (item.kind !== 'difference') {
      assert.ok(card.opts.newCells.size > 0, testCase.id + ' 结论卡必须确定新格');
      for (const cell of card.opts.newCells) {
        assert.equal(card.opts.regionColors.get(cell), 'blue',
          testCase.id + ' 结论格必须染色');
      }
      if (card.opts.newCells.size === 1) {
        const cell = [...card.opts.newCells][0];
        assert.ok(card.opts.letters.has(cell), testCase.id + ' 单格结论必须标字母');
        if (cell === proof.target.cell)
          assert.equal(card.opts.letters.get(cell), 'A', testCase.id + ' 目标用 A');
      } else {
        assert.ok(card.references.groups.some(group =>
          [...card.opts.newCells].every(cell => group.includes(cell))),
        testCase.id + ' 多格结论必须有同色区域');
      }
    }
  }
}

function checkCase(testCase) {
  const result = Prover.proveHint(structuredClone(testCase.input));
  assert.equal(result.ok, true,
    testCase.id + ' 生产 no-options Prover 失败：' + (result.error || ''));
  assert.equal(result.proof?.verified, true, testCase.id + ' proof.verified');

  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, testCase.id + ' 公共校验失败：' +
    (checked.errors || []).join('；'));
  const proof = result.proof, trace = checked.trace;
  assert.deepEqual(trace.steps.map(entry => entry.step.op), testCase.ops,
    testCase.id + ' 原子链');
  assert.equal(Certificate.directGoalSteps(trace, proof.target).length,
    trace.steps.length, testCase.id + ' 必须全由目标推导链使用');
  assert.equal(trace.after[proof.target.cell], proof.target.value,
    testCase.id + ' 结束状态');

  for (const entry of trace.steps) {
    const inspected = RelationView.inspect(proof, entry);
    assert.ok(inspected, testCase.id + ' 独立重放拒绝第 ' + (entry.index + 1) + ' 步');
    assert.deepEqual(inspected.reads, entry.reads, testCase.id + ' 读取记录');
    assert.deepEqual(Array.from(inspected.after), Array.from(entry.after),
      testCase.id + ' 独立重放结束状态');
  }

  const rendered = RelationView.render(proof, trace);
  checkCardOrdering(testCase, proof, trace, rendered);
  assert.equal(rendered.text, RelationView.text(proof, trace), testCase.id + ' text 入口');
  assert.ok(rendered.html.length > 0, testCase.id + ' relation view HTML');

  const publicText = Prover.renderProofText(proof);
  const publicHtml = Prover.renderProofHtml(proof);
  const targetWord = proof.target.value ? '雷' : '空';
  assert.equal(publicText,
    `定理：目标必为${targetWord}。\n${rendered.text}\n综上，目标必为${targetWord}。`,
    testCase.id + ' 公共文本必须使用整链图卡');
  assert.equal((publicText.match(/^第 \d+ 步：/gm) || []).length,
    rendered.cards.length, testCase.id + ' 公共文本实际卡数');
  assert.equal((publicHtml.match(/data-proof-title=/g) || []).length,
    rendered.cards.length, testCase.id + ' 公共 HTML 实际卡数');
  const expectedClasses = {
    difference: ['peye-visible-difference-card', 1],
    'length-prefix': ['peye-visible-length-card', 1],
    'eye-prefix': ['peye-prefix-card', 1],
    'eye-end': ['peye-extreme-card', testCase.items.filter(x => x === 'eye-end').length],
  };
  for (const [kind, [className, count]] of Object.entries(expectedClasses)) {
    if (testCase.items.includes(kind)) {
      assert.equal((publicHtml.match(new RegExp(className, 'g')) || []).length,
        count, testCase.id + ' 公共 HTML 卡类 ' + kind);
    }
  }
  assert.doesNotMatch(plain(publicText), BANNED_TEXT, testCase.id + ' 公共正文');
  assert.doesNotMatch(publicHtml, /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|undefined|NaN|\u0001|\u0002/,
    testCase.id + ' 公共 HTML');

  if (testCase.input.rows[0] === '656??') {
    const card = rendered.cards[0];
    assert.equal(card.opts.clueBadges.size, 2, '相同读数差卡仍须显示两条线索编号');
    assert.match(plain(card.title), /线索 ①和线索 ②/, '相同读数差卡点名两条线索');
  }

  const audit = Audit.auditProof(structuredClone(testCase.input), result);
  assert.equal(audit.classification, 'verified-simple-candidate',
    testCase.id + ' audit classification：' + audit.reason);
  assert.equal(audit.renderedCardCount, testCase.cards, testCase.id + ' audit 卡数');
  assert.equal(audit.cardMetric.available, true, testCase.id + ' audit 卡指标');
  for (const op of new Set(testCase.ops)) {
    assert.ok(audit.flags.includes('checked-readable-relation:' + op),
      testCase.id + ' audit 未认可可读算子 ' + op);
  }
  return { result, checked, rendered, publicText, publicHtml, audit };
}

function expectViewReject(label, proof, supplied) {
  assert.throws(() => RelationView.render(proof, supplied),
    error => error instanceof Error &&
      error.message.startsWith('E 可见长度关系图卡：'),
    label + ' 必须拒绝整链');
}

function strictChecks() {
  const fixture = CASES[1];
  const result = Prover.proveHint(structuredClone(fixture.input));
  const proof = result.proof, trace = Prover.verifyProof(proof).trace;

  assert.equal(RelationView.handles(Relation.OP_DIFFERENCE), true);
  assert.equal(RelationView.handles(Relation.OP_LENGTH_LOWER), true);
  assert.equal(RelationView.handles(Relation.OP_PREFIX_SAFE), true);
  assert.equal(RelationView.handles(EyePrefix.OP_PREFIX_SAFE), true);
  assert.equal(RelationView.handles(EyeExtreme.OP_END_MINE), true);
  assert.equal(RelationView.handles('bool.eye-visible-fill-safe'), false);

  expectViewReject('关系三步子集', proof, trace.steps.slice(0, 3));
  expectViewReject('末尾步骤子集', proof, trace.steps.slice(1, 6));
  expectViewReject('步骤数组只留四步',
    proof, trace.steps.filter(entry => entry.index !== 4));
  expectViewReject('trace steps 子集',
    proof, { ...structuredClone(trace), steps: trace.steps.slice(0, 4) });
  expectViewReject('追加重复步骤',
    proof, { ...structuredClone(trace), steps: [...trace.steps, trace.steps.at(-1)] });

  const wrongScope = structuredClone(trace);
  wrongScope.scope = 'root/other';
  expectViewReject('trace scope 被改', proof, wrongScope);
  const wrongImports = structuredClone(trace);
  wrongImports.imports = [{ kind: 'prop', scope: 'root', id: 1 }];
  expectViewReject('trace imports 非空', proof, wrongImports);
  const wrongAssumptions = structuredClone(trace);
  wrongAssumptions.assumptions = [{ kind: 'cell', cell: 0, val: 0 }];
  expectViewReject('trace assumptions 非空', proof, wrongAssumptions);
  const wrongChildren = structuredClone(trace);
  wrongChildren.steps[4].children = [{ value: 0, status: 'proved' }];
  expectViewReject('trace 子步非空', proof, wrongChildren);
  const wrongStep = structuredClone(trace);
  wrongStep.steps[4].step.args.clue.value += 1;
  expectViewReject('trace step 与根声明不一致', proof, wrongStep);

  const tamperedAfter = structuredClone(trace.steps[4]);
  tamperedAfter.after[13] = 1;
  assert.throws(() => RelationView.inspect(proof, tamperedAfter),
    /E 可见长度关系图卡.*重放后状态与检查器结论不一致/,
    '篡改前缀步骤结束状态必须被独立重放拒绝');
  const tamperedReads = structuredClone(trace.steps[4]);
  tamperedReads.reads.pop();
  assert.throws(() => RelationView.inspect(proof, tamperedReads),
    /E 可见长度关系图卡.*读取记录与独立重算不一致/,
    '篡改前缀步骤读取记录必须被独立重放拒绝');
  const tamperedMineReads = structuredClone(trace.steps[5]);
  tamperedMineReads.reads.pop();
  assert.throws(() => RelationView.inspect(proof, tamperedMineReads),
    /E 可见长度关系图卡.*读取记录与独立重算不一致/,
    '篡改终点雷步骤读取记录必须被独立重放拒绝');

  // A formally valid prefix step that a later relation step merely reads
  // through its visibility window must not hitchhike onto the card chain.
  const base = Prover.proveHint({
    N: 5,
    rows: ['.....', '..77.', '2F5?.', '.....', '....4'],
    target: { cell: 6, value: 0 },
    evidence: [
      { kind: 'clue', cell: 7, value: 7, e: true },
      { kind: 'clue', cell: 12, value: 5, e: true },
    ],
    e: true,
  }).proof;
  const extraStep = {
    kind: 'operator', op: EyePrefix.OP_PREFIX_SAFE,
    args: { clue: { cell: 0, value: 6 } }, premises: [],
    claims: [
      { id: 1, prop: { theory: 'bool', body: { cell: 1, val: 0 } } },
      { id: 2, prop: { theory: 'bool', body: { cell: 5, val: 0 } } },
    ],
    children: [],
  };
  const remap = (step, delta) => {
    const copy = structuredClone(step);
    for (const claim of copy.claims || []) claim.id += delta;
    for (const premise of copy.premises || [])
      if (premise.id !== undefined) premise.id += delta;
    return copy;
  };
  const extraProof = structuredClone(base);
  extraProof.rows[0] = '6....';
  extraProof.facts = Array.from(Core.parseRows(5, extraProof.rows, false));
  extraProof.clues.push({ cell: 0, value: 6 });
  extraProof.root.steps = [
    extraStep, ...extraProof.root.steps.map(step => remap(step, 2)),
  ];
  const extraChecked = Certificate.verifyProof(extraProof);
  assert.equal(extraChecked.ok, true, '额外前缀步骤的证书本身应有效');
  expectViewReject('仅在读取窗口出现、对目标无作用的前缀步骤',
    extraProof, extraChecked.trace);
  return { totalSteps: trace.steps.length, checked: true };
}

function proofWithoutStats(proof) {
  const copy = structuredClone(proof);
  delete copy.stats;
  return copy;
}

function compareFrozen() {
  if (!fs.existsSync(ERROR_DATA) || !fs.existsSync(FROZEN_RESULTS)) return null;
  const errorData = JSON.parse(fs.readFileSync(ERROR_DATA, 'utf8'));
  assert.equal(errorData.errors.length, CASES.length);
  for (let index = 0; index < CASES.length; index++) {
    assert.equal(errorData.errors[index].id, CASES[index].id);
    assert.equal(stable(errorData.errors[index].input), stable(CASES[index].input),
      CASES[index].id + ' 输入必须与 DATA 完全一致');
  }
  const wanted = new Map(CASES.map(item => [item.id, item]));
  const frozen = new Map();
  for (const line of fs.readFileSync(FROZEN_RESULTS, 'utf8').trim().split(/\r?\n/)) {
    if (!line) continue;
    const record = JSON.parse(line);
    if (wanted.has(record.id)) frozen.set(record.id, record);
  }
  assert.equal(frozen.size, CASES.length, '完整证明 DATA 必须包含全部 10 例');
  for (const item of CASES) {
    const record = frozen.get(item.id);
    assert.equal(stable(record.input), stable(item.input), item.id + ' 冻结输入');
    const current = Prover.proveHint(structuredClone(item.input));
    assert.equal(stable(proofWithoutStats(current.proof)),
      stable(proofWithoutStats(record.result.proof)),
      item.id + ' 无 options 重算证书（搜索统计除外）必须与冻结完整证书一致');
    assert.equal(stable(current.proof.root.steps.map(step => step.op)),
      stable(item.ops), item.id + ' 冻结步骤链');
  }
  return CASES.length;
}

function main() {
  const results = CASES.map(item => ({ id: item.id, ...checkCase(item) }));
  const cardCounts = results.map(item => item.rendered.cards.length);
  const totalCards = cardCounts.reduce((sum, value) => sum + value, 0);
  const strict = strictChecks();
  const frozen = compareFrozen();

  for (let index = 0; index < results.length; index++) {
    const item = results[index];
    console.log(
      `PASS e5-render-chain[${index}] · ${item.id} · ` +
      `${item.checked.trace.steps.length} 步 → ${item.rendered.cards.length} 张卡 · ` +
      `公共 HTML ${item.publicHtml.length} 字符 / 文本 ${item.publicText.length} 字符 · ` +
      `audit ${item.audit.renderedCardCount}`);
  }
  console.log(`PASS e5-render-chain total · 10/10 例公共 HTML/文本通过 · ` +
    `实际卡数 ${cardCounts.join(', ')} · 合计 ${totalCards} 张 · 单例最多 ${Math.max(...cardCounts)} 张`);
  console.log(`PASS e5-render-chain strict · 整链 ${strict.totalSteps} 步逐项重放；` +
    '子集、追加、scope/imports/assumptions/children/step、读取记录与结束状态篡改均拒绝');
  if (frozen !== null)
    console.log(`PASS e5-render-chain frozen · 精确输入与完整证明 DATA 的 ${frozen} 例全部复现一致`);
  console.log('PASS e5-render-chain · 未修改数学 checker、搜索、共享渲染器或冻结数据');
  return { results, cardCounts, totalCards, strict, frozen };
}

if (require.main === module) main();

module.exports = {
  CASES,
  findProduction,
  checkCase,
  main,
};
