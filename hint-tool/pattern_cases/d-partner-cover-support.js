'use strict';

/*
 * Acceptance support for count.domino-partner-existence.
 *
 * Every proof used here comes from the unmodified default Prover.proveHint(input)
 * with no options.  The same run also checks the public replay, public text/HTML,
 * audit flags, card wording/layout, direct premise and coverage rejections, the
 * [D] guard, G1's final-step-only clue-24 deletion, and G2's multi-partner P(7)
 * generator/check condition.  Rejections are asserted directly on the replay
 * state; the check_pattern negative helper is not used to misattribute an
 * earlier operator's failure to this atom.
 */
const assert = require('node:assert/strict');
const P = require('../prover.js');
const Core = require('../proof_core.js');
const Cert = require('../proof_certificate.js');
const State = require('../proof_state.js');
const Operators = require('../proof_operators.js');
const Partner = require('../proof_domino_partner_existence.js');
const PartnerView = require('../proof_domino_partner_existence_view.js');
const Audit = require('../scan_proof_audit.js');

const OP = Partner.OPERATOR;
const CONTACT = 'count.domino-known-mine-contact-cap';
const REMAINDER = 'count.remainder';
const UNIQUE = 'bool.unique-intersection';

const ORIGINAL_BOARD = {
  rows: [
    '........',
    '.....F..',
    '.....431',
    '..12.F..',
    '........',
    '........',
    '........',
    '........',
  ],
  domino: true,
  clues: [{ cell: 26, value: 1 }, { cell: 27, value: 2 }],
  target: { cell: 17, value: 0 },
};

const G1_BOARD = {
  rows: [
    '........',
    '...F....',
    '....??..',
    '1.2?1?..',
    '....??..',
    '...F....',
    '........',
    '........',
  ],
  domino: true,
  clues: [
    { cell: 24, value: 1 },
    { cell: 26, value: 2 },
    { cell: 28, value: 1 },
  ],
  target: { cell: 16, value: 0 },
};

const G2_BOARD = {
  rows: ['?.1??', '.....', '??1.?', 'F.???', '.????'],
  domino: true,
  clues: [{ cell: 2, value: 1 }, { cell: 12, value: 1 }],
  target: { cell: 16, value: 0 },
};

const ORIGINAL_EXPECTED = {
  label: '原盘',
  cardCount: 4,
  ops: [CONTACT, REMAINDER, OP, UNIQUE],
  clueCells: [26, 27],
  A: [18, 19, 20, 34, 35],
  B: [18, 19, 34, 35],
  missing: 19,
  partnerRows: [{ x: 20, partners: [19] }],
  block4: '另外两个未知格',
};

const G1_EXPECTED = {
  label: 'G1',
  cardCount: 3,
  ops: [REMAINDER, OP, UNIQUE],
  clueCells: [24, 26, 28],
  A: [17, 18, 25, 33, 34],
  B: [17, 25, 33],
  missing: 17,
  partnerRows: [{ x: 18, partners: [17] }, { x: 34, partners: [33] }],
  block4: '另外一格',
};

const INPUT_CACHE = new Map();
let supportChecked = false;

const sorted = cells => cells.slice().sort((a, b) => a - b);
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ').trim();
const BANNED = /若|如果|假如|假设|假定|反证|反设|分类|枚举|矛盾|违反|不可能|名额|容量|联立|可行解|坐标|undefined|NaN|\u0001|\u0002/;
const ARITHMETIC = /[\d零一二三四五六七八九十]+\s*[+−×÷=]\s*[\d零一二三四五六七八九十]/;

function inputOf(board) {
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence: [
      ...board.clues.map(clue => ({ kind: 'clue', cell: clue.cell, value: clue.value })),
      { kind: 'domino' },
    ],
    domino: true,
  };
}

function contextFor(board) {
  const N = board.rows.length, n = N * N;
  const rows = board.rows.slice();
  const facts = Array.from(Core.parseRows(N, rows, false));
  const clues = structuredClone(board.clues);
  assert(Core.validRows(N, rows), board.label + ' 盘面行无效');
  assert(Core.validTarget(board.target, n), board.label + ' 目标无效');
  assert.equal(facts[board.target.cell], Core.UNK, board.label + ' 目标必须未知');
  assert.equal(Core.clueEvidenceError(N, rows, facts, clues, false, false, false, false, false), null,
    board.label + ' 线索证据与盘面不符');
  return {
    N, n, rows, facts, clues, adj: Core.buildAdj(N), target: { ...board.target },
    domino: true, wall: false, multi: false, liar: false, cancellation: false,
    coloring: 'checker', cross: false, reach: 2, total: null, conn: false,
    outside: false, quad: false, triple: false, p: false, e: false, snake: false,
    balance: false, version: 2,
  };
}

function boardKey(board) {
  return JSON.stringify([board.rows, board.clues, board.target]);
}

function defaultProof(board, label) {
  const key = boardKey(board);
  if (INPUT_CACHE.has(key)) return INPUT_CACHE.get(key);
  const input = inputOf(board);
  const result = P.proveHint(structuredClone(input));
  assert.equal(result.ok, true, `${label}：默认无 options P.proveHint 未出证：${result.error || ''}`);
  const proof = result.proof;
  assert.equal(proof.mode, 'direct', `${label}：默认证明必须是直接证明`);
  assert.equal(proof.root.direct, true, `${label}：根节点必须是直接证明`);
  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, `${label}：公共 verifyProof 失败：${checked.errors.join('；')}`);
  const verified = Cert.verifyProof(structuredClone(proof));
  assert.equal(verified.ok, true, `${label}：公共证书回放失败：${verified.errors.join('；')}`);
  assert.equal(verified.trace.assumptions.length, 0, `${label}：直接证明不得引入目标假设`);
  assert(verified.trace.steps.every(entry => entry.children.length === 0),
    `${label}：直接证明不得分类分支`);
  const text = P.renderProofText(structuredClone(proof), structuredClone(input));
  const html = P.renderProofHtml(structuredClone(proof), structuredClone(input));
  assert.equal(typeof text, 'string', `${label}：公共 Text 不是字符串`);
  assert.equal(typeof html, 'string', `${label}：公共 Html 不是字符串`);
  const entry = { input, result, proof, verified, text, html };
  INPUT_CACHE.set(key, entry);
  return entry;
}

function assertProof(entry, expected, board) {
  const used = Cert.directGoalSteps(entry.verified.trace, board.target);
  const ops = used.map(record => record.step.op || record.step.rule?.type);
  assert.deepEqual(ops, expected.ops, `${expected.label}目标依赖链不符：${ops.join(' → ')}`);
  assert.equal(ops.filter(op => op === OP).length, 1,
    `${expected.label}目标依赖链必须恰含一个新原子步骤`);
  const newEntry = used.find(record => record.step.op === OP);
  assert.deepEqual(newEntry.step.args, {}, `${expected.label}新原子 args 必须为空`);
  assert.equal(newEntry.step.children.length, 0, `${expected.label}新原子不得有分支`);
  assert.equal(newEntry.step.premises.length, 1, `${expected.label}新原子必须恰引用一条 count 前提`);
  assert.deepEqual(sorted(newEntry.step.claims[0].prop.body.cells), expected.B,
    `${expected.label}新原子结论 B 不符`);
  assert.equal(newEntry.step.claims[0].prop.body.side, 'min');
  assert.equal(newEntry.step.claims[0].prop.body.value, 1);
  const premiseFact = newEntry.premises[0].fact;
  assert.deepEqual(sorted(premiseFact.cells), expected.A, `${expected.label}新原子前提 A 不符`);
  assert(['min', 'exact'].includes(premiseFact.side));
  assert(premiseFact.value >= 1);

  const clueRefs = new Set();
  for (const record of used) {
    for (const premise of record.premises || []) if (premise.ref?.kind === 'clue') clueRefs.add(premise.ref.cell);
  }
  assert.deepEqual([...clueRefs].sort((a, b) => a - b), expected.clueCells,
    `${expected.label}目标依赖链必须使用全部线索证据：${[...clueRefs].join(',')}`);
  assert.equal(entry.proof.domino, true, `${expected.label}必须记录 [D]`);
  assert.equal(entry.proof.total, null, `${expected.label}不得读取总雷数`);

  const remainder = used.find(record => record.step.op === REMAINDER);
  assert(remainder, `${expected.label}缺少 count.remainder`);
  assert.deepEqual(remainder.step.claims.map(claim => claim.prop.body), [
    { cells: expected.A, side: expected.label === '原盘' ? 'min' : 'exact', value: 1 },
  ], `${expected.label}余数 A 不符`);
  if (expected.label === '原盘') {
    assert(remainder.step.premises.some(ref => ref.kind === 'clue' && ref.cell === 27),
      '原盘余数必须直接引用 clue27');
  } else {
    assert.deepEqual(remainder.step.premises.map(ref => ref.kind === 'clue' ? ref.cell : ref.kind), [26, 28],
      'G1 余数必须直接引用 clue26 与 clue28');
  }

  const unique = used.find(record => record.step.op === UNIQUE);
  assert(unique, `${expected.label}缺少末步 bool.unique-intersection`);
  assert.deepEqual(unique.step.args, { val: 1 });
  assert(unique.step.premises.some(ref => ref.kind === 'clue' && ref.cell === expected.clueCells.find(cell =>
    cell !== 27 && (expected.label !== 'G1' || cell === 24))), `${expected.label}末步必须接线索`);
  const conclusions = unique.step.claims.map(claim => claim.prop.body);
  assert(conclusions.some(body => body.cell === board.target.cell && body.val === Core.SAFE),
    `${expected.label}末步必须推出目标为空`);

  const rawText = entry.text;
  assert(!BANNED.test(rawText), `${expected.label}公共 Text 含禁用措辞`);
  assert(!ARITHMETIC.test(rawText), `${expected.label}公共 Text 含算式口述`);
  assert(!BANNED.test(plain(entry.html)), `${expected.label}公共 Html 卡面含禁用措辞`);
  assert.equal((rawText.match(/第 \d+ 步：/g) || []).length, expected.cardCount,
    `${expected.label}公共 Text 卡数不符`);
  assert(rawText.includes(`第 ${expected.cardCount} 步：A为空。`),
    `${expected.label}末卡标题必须固定为目标 A 为空`);

  if (expected.label === '原盘') {
    assert.match(rawText, /第 1 步：B、C中至多一颗雷。/);
    assert(rawText.includes('每颗雷只有唯一一个上下左右相邻的雷搭档'));
    assert(rawText.includes('不能同时为雷'));
    assert.match(rawText, /第 2 步：蓝区至少有 1 颗雷。/);
    assert.match(rawText, /第 3 步：蓝区中至少有一颗雷。/);
    assert(rawText.includes('所有可能雷对都经过蓝区'));
    assert(rawText.includes('已有一对经过蓝区'));
    assert(rawText.includes(`由线索 ①，蓝区、A和${expected.block4}合起来恰有 1 颗雷。`));
    assert(rawText.includes(expected.block4));
    assert(!/\(\s*\d+\s*,\s*\d+\s*\)/.test(rawText), '卡面不得写未标注坐标');
    assert(!/坐标|cell/i.test(rawText), '卡面不得提坐标或 cell');
  } else {
    assert.match(rawText, /第 1 步：蓝区恰有 1 颗雷。/);
    assert.match(rawText, /第 2 步：蓝区中至少有一颗雷。/);
    assert.match(rawText, new RegExp(`第 3 步：A为空。`));
    assert(rawText.includes(expected.block4));
    assert(!/\(\s*\d+\s*,\s*\d+\s*\)/.test(rawText), '卡面不得写未标注坐标');
  }
  assert(entry.text.includes('domino-partner-cover-positive') === false, 'Text 不应出现 anchor 字符串');
  assert(entry.html.includes('proof-wiki.html#domino-partner-cover-positive'),
    `${expected.label}公共 Html 缺少新 Wiki 链接 anchor`);
  assert(entry.html.includes('雷对经过蓝区'), `${expected.label}公共 Html 缺少规则名“雷对经过蓝区”`);

  return { used, newEntry, remainder, unique };
}

function assertCards(entry, expected, board, records) {
  const reference = ref => ref.kind === 'clue' ? apiClue(ref.cell)
    : `<button type="button" class="proof-ref" data-proof-ref="${ref.id}">结论 ${ref.id}</button>`;
  const apiClue = cell => `线索 ${String.fromCharCode(0x2460 + Math.max(0, board.clues.findIndex(clue => clue.cell === cell)))}`;
  const newRendered = PartnerView.renderStep(entry.proof, records.newEntry, {
    number: records.newEntry.index + 1, reference,
  });
  assert(newRendered, '公共新 View 未生成搭档边覆盖卡');
  assert.equal(plain(newRendered.card.title), '蓝区中至少有一颗雷');
  assert.deepEqual(newRendered.analysis.A, expected.A);
  assert.deepEqual(newRendered.analysis.B, expected.B);
  assert.deepEqual(newRendered.analysis.rows, expected.partnerRows,
    `${expected.label}P(x) 可行搭档不符`);
  assert.deepEqual(newRendered.card.references.clues, [], '新原子卡不得读取任何数字线索');
  assert(!newRendered.card.opts.letters.has(board.target.cell),
    '新原子卡不得把目标格当作结论；目标字母只应在末卡出现');
  const newText = plain(newRendered.html + ' ' + newRendered.text);
  assert(newText.includes('所有可能雷对都经过'), '新原子卡缺少覆盖结论');
  assert(newText.includes('已有一对经过'), '新原子卡缺少存在见证');
  assert(newText.includes('雷对经过蓝区'), '新原子卡缺少统一规则名');
  assert(!BANNED.test(newText), '新原子卡含禁用措辞');

  const uniqueRendered = PartnerView.renderStep(entry.proof, records.unique, {
    number: records.unique.index + 1, reference,
  });
  assert(uniqueRendered, '公共新 View 未接管含新原子的末步唯一交集卡');
  assert.equal(plain(uniqueRendered.card.title), 'A为空');
  assert.equal(uniqueRendered.card.opts.letters.get(board.target.cell), 'A',
    '目标格字母必须全篇固定为 A');
  const uniqueText = plain(uniqueRendered.html + ' ' + uniqueRendered.text);
  assert(uniqueText.includes('由线索 ①'), '末卡必须引用线索①');
  assert(uniqueText.includes(expected.block4), `末卡必须只称${expected.block4}`);
  assert(!BANNED.test(uniqueText), '末卡含禁用措辞');
  assert(!/\(\s*\d+\s*,\s*\d+\s*\)/.test(uniqueText), '末卡不得写未标注坐标');

  if (expected.label === '原盘') {
    const contactRecord = records.used.find(record => record.step.op === CONTACT);
    assert(contactRecord, '原盘缺少接触上界卡');
    const contactRendered = PartnerView.renderStep(entry.proof, contactRecord, {
      number: contactRecord.index + 1, reference,
    });
    assert(contactRendered, '新 View 未接管第1卡直接措辞');
    const contactText = plain(contactRendered.html + ' ' + contactRendered.text);
    assert(contactText.includes('每颗雷只有唯一一个上下左右相邻的雷搭档'));
    assert(contactText.includes('不能同时为雷'));
    assert(!/若/.test(contactText), '第1卡不得使用“若”条件反设');
    assert(!BANNED.test(contactText), '第1卡含禁用措辞');
    assert.deepEqual(contactRendered.analysis.cells, [28, 36]);
    assert.equal(contactRendered.analysis.mine, 29);
    assert.deepEqual(contactRendered.card.opts.letters.get(28), 'B');
    assert.deepEqual(contactRendered.card.opts.letters.get(36), 'C');
    assert.deepEqual(contactRendered.card.opts.letters.get(29), 'D');
  }
  assert(entry.html.includes('data-proof-number="1"'));
}

function assertAudit(entry, expected) {
  const audit = Audit.auditProof(structuredClone(entry.input), structuredClone(entry.result));
  assert.deepEqual(audit.unmet, [], `${expected.label}审计仍列 unmet`);
  assert.equal(audit.longProof, false, `${expected.label}卡数超过长证明阈值`);
  assert.equal(audit.cardMetric.renderedCardCount, expected.cardCount,
    `${expected.label}审计卡数不符`);
  assert(audit.flags.includes('checked-readable-relation:' + OP),
    `${expected.label}审计未标新原子可读关系`);
  assert(audit.flags.includes('checked-readable-relation:' + UNIQUE),
    `${expected.label}审计未标末步唯一交集可读关系`);
  assert(!audit.flags.some(flag => flag.startsWith('implication:') || flag.startsWith('attention:')),
    `${expected.label}审计不应有 implication/attention 标志`);
  assert(!audit.flags.includes('unknown-operator'), `${expected.label}审计不得把相关算子当作 unknown-operator`);
  assert.equal(audit.classification, 'verified-simple-candidate',
    `${expected.label}审计分类不符：${audit.classification} / ${audit.reason}`);
}

function replayPrefix(ctx, initial, steps) {
  let state = State.createState(ctx, Array.from(initial), { scope: 'root', version: 2 });
  assert(state, '无法建立重放初态');
  for (const step of steps) {
    const effect = Operators.inspectOperator(ctx, state, step);
    assert(effect, '前缀步骤应仍可重放：' + (step.op || step.rule?.type));
    state = State.commitChecked(state, effect);
    assert(state, '前缀步骤应仍可提交');
  }
  return state;
}

function directCheck(st, N, A, B, options = {}) {
  const side = options.side || 'min', value = options.value === undefined ? 1 : options.value;
  const step = {
    kind: 'operator', op: OP, premises: [{ kind: 'prop', scope: 'root', id: 1 }], args: {},
    children: [], claims: [{ id: 2, prop: { theory: 'count', body: { cells: B.slice(), side: 'min', value: 1 } } }],
  };
  const premise = {
    ref: { kind: 'prop', scope: 'root', id: 1 },
    prop: { theory: 'count', body: { cells: A.slice(), side, value } },
    fact: { cells: A.slice(), side, value },
  };
  return Partner.check(
    { domino: options.domino !== undefined ? options.domino : true, N },
    { st: Array.from(st), facts: [], scope: 'root', version: 2 },
    { step, claims: structuredClone(step.claims), premises: [premise] },
  );
}

function assertRejections(entry, expected, board) {
  const ctx = contextFor({ ...board, label: expected.label });
  const initial = Array.from(ctx.facts);
  const records = assertProof(entry, expected, board);
  const newEntry = records.newEntry;
  const prefix = records.used.filter(record => record.index < newEntry.index).map(record => record.step);
  const prefixOps = prefix.map(step => step.op || step.rule?.type);
  assert(prefixOps.length > 0, '新原子之前应已有生产步骤');
  const state = replayPrefix(ctx, initial, prefix);

  // 1) Delete the count premise of the new step; earlier steps still replay.
  const noPremise = structuredClone(newEntry.step);
  noPremise.premises = [];
  assert.equal(Operators.inspectOperator(ctx, state, noPremise), null,
    `${expected.label}删新 step count 引用后新 step 应被拒`);
  assert.equal(Partner.check(ctx, State.snapshot(state), {
    step: noPremise,
    claims: structuredClone(noPremise.claims),
    premises: [structuredClone(newEntry.premises[0])],
  }), false, `${expected.label}裸 check 也必须拒绝缺前提`);

  // 2) B misses the blocking partner; claim change is consistent with empty args.
  const badB = structuredClone(newEntry.step);
  const remaining = sorted(newEntry.step.claims[0].prop.body.cells.filter(cell => cell !== expected.missing));
  badB.claims[0].prop.body.cells = remaining;
  assert.deepEqual(badB.args, {}, '坏 B 例不得偷偷改 args');
  assert.equal(Operators.inspectOperator(ctx, state, badB), null,
    `${expected.label}B 漏掉搭档 ${expected.missing} 时覆盖必须拒绝`);
  const snap = State.snapshot(state);
  assert.equal(Partner.check(ctx, snap, {
    step: badB,
    claims: structuredClone(badB.claims),
    premises: structuredClone(newEntry.premises),
  }), false, `${expected.label}B 漏搭档时裸 check 必须拒绝`);

  // 3) [D] guard is checked directly on the same state and same new step.
  const noDominoCtx = { ...ctx, domino: false };
  assert.equal(Operators.inspectOperator(noDominoCtx, state, newEntry.step), null,
    `${expected.label}禁用 [D] 时新原子必须被拒`);
  assert.equal(Partner.check(noDominoCtx, snap, {
    step: structuredClone(newEntry.step),
    claims: structuredClone(newEntry.step.claims),
    premises: structuredClone(newEntry.premises),
  }), false, `${expected.label}数学 guard 禁用 [D] 时必须直接拒绝`);

  // 4) G1 deleting clue 24 leaves the prefix valid and rejects only the final step.
  if (expected.label === 'G1') {
    const no24 = { ...ctx, clues: ctx.clues.filter(clue => clue.cell !== 24) };
    const beforeUnique = records.used.filter(record => record.index < records.unique.index)
      .map(record => record.step);
    assert.deepEqual(beforeUnique.map(step => step.op), [REMAINDER, OP],
      'G1 删 24 后前面的余数与新原子仍应依序有效');
    const state24 = replayPrefix(no24, initial, beforeUnique);
    assert.equal(Operators.inspectOperator(no24, state24, records.unique.step), null,
      'G1 删 24 只应让末步 unique-intersection 被拒');
  }
  return records;
}

function assertLocalAndGeneralChecks() {
  const UNK = Core.UNK, SAFE = Core.SAFE, MINE = Core.MINE;
  const far = Array.from({ length: 25 }, () => UNK);
  far[19] = SAFE; far[24] = MINE;
  assert.deepEqual(directCheck(far, 5, [0], [1, 5], { N: 5 }), { reads: [] },
    '5×5 远格已知不应进入 reads');
  const local = far.slice(); local[2] = MINE;
  assert.deepEqual(directCheck(local, 5, [0], [5], { N: 5 }), { reads: [{ cell: 2, val: 1 }] },
    '局部已知雷必须准确报在 reads 中');
  const knownMine = Array.from({ length: 9 }, () => UNK);
  knownMine[0] = MINE;
  assert.deepEqual(directCheck(knownMine, 3, [0], [1, 3], { N: 3 }), { reads: [{ cell: 0, val: 1 }] },
    '已知雷在 A\\B 时必须报告自身局部已知格');
  assert.deepEqual(directCheck(far, 5, [0], [1, 5, 6], { N: 5 }), { reads: [] },
    'B 含 A 外格且覆盖成立时必须接受');
  assert.equal(directCheck(knownMine, 3, [0], [1], { N: 3 }), false,
    '已知雷漏掉正交搭档必须拒绝');
  assert.equal(directCheck(far, 5, [0], [1, 5], { N: 5, side: 'max', value: 1 }), false,
    'max 前提不得作为 count-positive 前提');
  assert.equal(directCheck(far, 5, [0], [1, 5], { N: 5, value: 0 }), false,
    'value=0 前提必须拒绝');
  assert.equal(directCheck(far, 5, [0], [1, 5], { N: 5, domino: false }), false,
    '禁用 [D] 时 check 必须拒绝');
}

function assertG2() {
  const ctx = contextFor({ ...G2_BOARD, label: 'G2' });
  const initial = Array.from(ctx.facts);
  const U12 = sorted(ctx.adj[12].filter(cell => initial[cell] === Core.UNK));
  const A = sorted(ctx.adj[2].filter(cell => initial[cell] === Core.UNK));
  assert.deepEqual(A, [1, 6, 7, 8], 'G2 A 应为 clue2 的未知邻格');
  assert.deepEqual(U12, [6, 7, 8, 13, 16], 'G2 U12 不符');
  const intersection = A.filter(cell => U12.includes(cell));
  assert.deepEqual(intersection, [6, 7, 8], 'G2 A∩U12 实为 {6,7,8}，不是 {6,8}');
  assert.deepEqual(Partner.partnersWithSupport(initial, 5, 1).partners, [6], 'G2 P(1) 应为 {6}');
  assert.deepEqual(Partner.partnersWithSupport(initial, 5, 7).partners, [6, 8],
    'G2 P(7) 应为多搭档种子 {6,8}');
  const Bseed = [6, 8];
  assert(!same(Bseed, intersection), 'G2 B={6,8} 不是 A∩U12，而是 P(7) 种子');

  // Existing production default on G2 stays on its 4-step existing-rule proof.
  const g2Entry = defaultProof(G2_BOARD, 'G2');
  const g2DefaultOps = g2Entry.proof.root.steps.map(step => step.op || step.rule?.type);
  assert.equal(g2Entry.proof.root.steps.length, 4, 'G2 默认生产应保持 4 步既有规则证明');
  assert.deepEqual(g2DefaultOps, [
    'domino-partner-set-cap', 'domino-partner-set-cap',
    'domino-partner-set-cap', 'clue-overlap-unit',
  ], 'G2 默认生产如改用新原子必须重新披露，不能冒充既有 4 步');
  assert(!g2DefaultOps.includes(OP), 'G2 默认生产当前不应声称使用新原子');

  // Generator candidate for the real G2 count.source state includes P(7) seed B={6,8}.
  let state = State.createState(ctx, initial, { scope: 'root', version: 2 });
  const sourceStep = {
    kind: 'operator', op: 'count.source', premises: [{ kind: 'clue', cell: 2 }], args: {},
    children: [], claims: [{ id: 1, prop: { theory: 'count', body: { cells: A, side: 'exact', value: 1 } } }],
  };
  const effect = Operators.inspectOperator(ctx, state, sourceStep);
  assert(effect, 'G2 clue2 count.source 应可重放');
  state = State.commitChecked(state, effect);
  const snap = State.snapshot(state);
  const candidates = [];
  for (const candidate of Partner.generate(ctx, snap, { type: 'goal', target: G2_BOARD.target })) {
    candidates.push(candidate);
  }
  const newBodies = [];
  for (const candidate of candidates) {
    for (const step of candidate.steps || [candidate]) {
      if (step.op === OP) newBodies.push(sorted(step.claims[0].prop.body.cells));
    }
  }
  assert(newBodies.some(cells => same(cells, [6, 8])),
    'generator 必须产出 P(7) 种子 B={6,8} 候选');
  assert(newBodies.some(cells => same(cells, [6, 7, 8])),
    'generator 必须产出 A∩U12={6,7,8} 候选');

  // Direct check accepts P(7) multi-partner coverage and rejects B={6}.
  const goodStep = structuredClone(sourceStep);
  goodStep.op = OP; goodStep.premises = [{ kind: 'prop', scope: 'root', id: 1 }]; goodStep.claims = [
    { id: 2, prop: { theory: 'count', body: { cells: [6, 8], side: 'min', value: 1 } } },
  ];
  assert(Operators.inspectOperator(ctx, state, goodStep), 'G2 P(7) 覆盖 B={6,8} 必须接受');
  const badStep = structuredClone(goodStep);
  badStep.claims[0].prop.body.cells = [6];
  assert.equal(Operators.inspectOperator(ctx, state, badStep), null,
    'G2 B={6} 漏掉 8 时覆盖必须拒绝');
  assert.equal(Operators.inspectOperator({ ...ctx, domino: false }, state, goodStep), null,
    'G2 禁用 [D] 时新原子必须拒绝');
  const g2Outside = structuredClone(goodStep);
  g2Outside.claims[0].prop.body.cells = [6, 8, 20];
  assert(Operators.inspectOperator(ctx, state, g2Outside), 'G2 B 含 A 外格时覆盖也应接受');

  // Public 3-step G2 prototype checks check/generator math, not default promotion.
  const prototype = {
    version: 2, mode: 'direct', N: 5, rows: G2_BOARD.rows.slice(), facts: initial.slice(),
    clues: ctx.clues.map(({ cell, value }) => ({ cell, value })), domino: true, total: null,
    target: { ...G2_BOARD.target },
    root: {
      scope: 'root', imports: [], assumptions: [], direct: true,
      steps: [
        sourceStep,
        goodStep,
        {
          kind: 'operator', op: UNIQUE,
          premises: [{ kind: 'clue', cell: 12 }, { kind: 'prop', scope: 'root', id: 2 }],
          args: { val: 1 }, children: [],
          claims: [
            { id: 3, prop: { theory: 'bool', body: { cell: 7, val: 0 } } },
            { id: 4, prop: { theory: 'bool', body: { cell: 13, val: 0 } } },
            { id: 5, prop: { theory: 'bool', body: { cell: 16, val: 0 } } },
          ],
        },
      ],
      finish: { type: 'goal' },
    },
  };
  const checked = Cert.verifyProof(structuredClone(prototype));
  assert(checked.ok, 'G2 三步原型公共回放失败：' + checked.errors.join('；'));
  assert.deepEqual(checked.trace.assumptions, []);
  assert.equal(checked.trace.steps.every(entry => entry.children.length === 0), true);
  return { U12, A_intersect_U12: intersection, P1: [6], P7: [6, 8], Bseed, defaultOps: g2DefaultOps };
}

function ensureSupport() {
  if (supportChecked) return supportReports;
  supportChecked = true;
  const originalEntry = defaultProof(ORIGINAL_BOARD, '原盘');
  const g1Entry = defaultProof(G1_BOARD, 'G1');
  const originalRecords = assertProof(originalEntry, ORIGINAL_EXPECTED, ORIGINAL_BOARD);
  const g1Records = assertProof(g1Entry, G1_EXPECTED, G1_BOARD);
  assertCards(originalEntry, ORIGINAL_EXPECTED, ORIGINAL_BOARD, originalRecords);
  assertCards(g1Entry, G1_EXPECTED, G1_BOARD, g1Records);
  assertAudit(originalEntry, ORIGINAL_EXPECTED);
  assertAudit(g1Entry, G1_EXPECTED);
  const originalReject = assertRejections(originalEntry, ORIGINAL_EXPECTED, ORIGINAL_BOARD);
  const g1Reject = assertRejections(g1Entry, G1_EXPECTED, G1_BOARD);
  assertLocalAndGeneralChecks();
  const g2 = assertG2();
  supportReports = {
    original: {
      ops: originalRecords.used.map(record => record.step.op),
      cards: Audit.measureRenderedCards(originalEntry.proof, { proofText: originalEntry.text }).renderedCardCount,
      A: ORIGINAL_EXPECTED.A, B: ORIGINAL_EXPECTED.B, partnerRows: ORIGINAL_EXPECTED.partnerRows,
      P20: [19], wikiAnchor: 'domino-partner-cover-positive',
    },
    g1: {
      ops: g1Records.used.map(record => record.step.op),
      cards: Audit.measureRenderedCards(g1Entry.proof, { proofText: g1Entry.text }).renderedCardCount,
      A: G1_EXPECTED.A, B: G1_EXPECTED.B, partnerRows: G1_EXPECTED.partnerRows,
      clueCells: G1_EXPECTED.clueCells, delete24: 'only bool.unique-intersection rejected; prefix remainder/new still valid',
    },
    g2,
    localReads: {
      far: [], localMine2: [{ cell: 2, val: 1 }], knownMine0: [{ cell: 0, val: 1 }],
    },
    rejections: {
      missingCountPremise: 'new step rejected; prefix steps still replay',
      BmissingPartner: { original: 19, g1: 17 },
      dominoGuard: 'direct check rejected on same replay state without changing earlier steps',
    },
  };
  return supportReports;
}

let supportReports = null;

function assertContext(board, expected, ctx, initial, target) {
  assert.equal(ctx.N, board.rows.length, `${expected.label} ctx 尺寸不符`);
  assert.deepEqual(ctx.rows, board.rows, `${expected.label} ctx 行不符`);
  assert.deepEqual(ctx.clues, board.clues, `${expected.label} ctx 线索不符`);
  assert.deepEqual(ctx.target, target, `${expected.label}目标不符`);
  assert.equal(ctx.domino, true, `${expected.label} ctx 必须开启 [D]`);
  assert.deepEqual(Array.from(initial), ctx.facts, `${expected.label}初态与 ctx 事实不符`);
}

function find(board, expected, ctx, initial, target) {
  assertContext(board, expected, ctx, initial, target);
  ensureSupport();
  const entry = defaultProof(board, expected.label);
  return entry.proof.root;
}

module.exports = {
  OP, CONTACT, REMAINDER, UNIQUE,
  ORIGINAL_BOARD, G1_BOARD, G2_BOARD,
  ORIGINAL_EXPECTED, G1_EXPECTED,
  find, ensureSupport, defaultProof, inputOf,
  get report() { return ensureSupport(); },
};
