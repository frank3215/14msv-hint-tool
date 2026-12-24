'use strict';

/*
 * Independent acceptance support for the D5-9834 round-13 partner-exclusion
 * atoms and direct recipe. The shared registry is not modified: the two atoms
 * are already registered by the parent, and this fixture builds an extended
 * registry with the ordinary count-difference generators enabled for [D]
 * contexts, then checks:
 *   - the original 5x5 certificate through public Cert.verifyProof;
 *   - a genuine counting promotion where 7 mine => 8 mine is derived from
 *     four ordinary clues (no uniqueSource);
 *   - the independent recipe assembling complete atomic sequences from the
 *     default registry, with no private propagation and no model enumeration;
 *   - scope visibility of an ancestor implication inside a cases child;
 *   - the reader-facing cards rendered from real replay trace entries;
 *   - public no-options P.proveHint, P.renderProofHtml/Text, and audit output
 *     on both the original and count-derived promotion;
 *   - the actual no-options P.proveHint status and precise shared breakpoints.
 *
 * This is a public replay and checker acceptance fixture. It reports whether
 * the shared default entry is already wired instead of assuming it is not.
 */
const assert = require('node:assert/strict');
const E = require('../engine');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Cases = require('../proof_cases');
const Rules = require('../proof_rules');
const CountDifference = require('../proof_count_difference');
const DominoImplication = require('../proof_domino_implication');
const Exclusion = require('../proof_domino_partner_exclusion');
const ExclusionView = require('../proof_domino_partner_exclusion_view');
const Contact = require('../proof_domino_known_mine_contact');
const ContactView = require('../proof_domino_known_mine_contact_view');
const ChainView = require('../proof_domino_partner_exclusion_chain_view');
const Recipes = require('../proof_domino_partner_exclusion_recipes');
const Audit = require('../scan_proof_audit');
const Original = require('./d5-9834-r13');
const Promoted = require('./d5-9834-r13-promoted');
const PromotedCount = require('./d5-9834-r13-promoted-count');

const registry = Composition.createRegistry({
  operators: {
    ...CountDifference.operators,
  },
});
const runtime = Certificate.createRuntime(registry);
const services = {
  registry,
  inspectOperator: runtime.inspectOperator,
  generateOperators: runtime.generateOperators,
  createConflictHandle: runtime.createConflictHandle,
  replayNode: runtime.replayNode,
  createReplayHandle: runtime.createReplayHandle,
  inspectOverlapCases: runtime.inspectOverlapCases,
};

const BANNED_CARD_TEXT =
  /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|如果|undefined|NaN|\u0001|\u0002|[=≤≥+−]/;
const plain = value => String(value).replace(/<[^>]*>/g, '');
const stable = value => JSON.stringify(value, (key, item) => {
  if (item && typeof item === 'object' && !Array.isArray(item))
    return Object.fromEntries(Object.keys(item).sort().map(k => [k, item[k]]));
  return item;
});
const same = (a, b) => stable(a) === stable(b);

function makeContext(def) {
  const board = def.board || def;
  const rows = board.rows.slice();
  const N = board.N || rows.length;
  assert(Core.validRows(N, rows, false), '盘面编码无效');
  const facts = Array.from(Core.parseRows(N, rows));
  return {
    N, n: N * N, rows, facts, adj: Core.buildAdj(N),
    clues: board.clues.map(clue => ({ cell: clue.cell, value: clue.value })),
    target: { ...board.target }, domino: board.domino === true, version: 2,
  };
}

function makeProof(ctx, steps) {
  return {
    version: 2,
    mode: 'direct',
    N: ctx.N,
    rows: ctx.rows.slice(),
    facts: Array.from(ctx.facts),
    clues: ctx.clues.map(clue => ({ cell: clue.cell, value: clue.value })),
    domino: ctx.domino === true,
    total: null,
    target: { ...ctx.target },
    root: {
      scope: 'root', imports: [], assumptions: [],
      steps: structuredClone(steps),
      finish: { type: 'goal' }, direct: true,
    },
  };
}

function verifyProof(proof) {
  const checked = runtime.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, '公共重放失败：' + (checked.errors || []).join('；'));
  return checked;
}

function createEmitter(ctx) {
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  assert(state, '无法创建根状态');
  const steps = [];
  const states = [state];
  function emit(op, premises = [], props = [], args = {}) {
    const scope = State.snapshot(state).scope;
    const id = State.nextId(state, 'prop');
    const step = {
      kind: 'operator', op,
      premises: structuredClone(premises),
      args: structuredClone(args),
      claims: props.map((prop, index) => ({ id: id + index, prop: structuredClone(prop) })),
      children: [],
    };
    const effect = runtime.inspectOperator(ctx, state, step);
    assert(effect, '独立检查器拒绝了 ' + op + '：' + JSON.stringify(step));
    const next = State.commitChecked(state, effect);
    assert(next, '受检状态提交失败：' + op);
    state = next;
    steps.push(step);
    states.push(state);
    return {
      step, state, claimProps: props.map(prop => structuredClone(prop)),
      ref: { kind: 'prop', scope, id },
      ids: props.map((_, index) => id + index),
    };
  }
  return { emit, steps, states, get state() { return state; } };
}

function buildOriginal() {
  const ctx = makeContext(Original);
  const emitter = createEmitter(ctx);
  const whole = emitter.emit('count.source', [{ kind: 'clue', cell: 13 }],
    [Composition.count({ cells: [7, 12, 14, 18, 19], side: 'exact', value: 2 })]);
  const cap712 = emitter.emit(Contact.OPERATOR, [],
    [Composition.count({ cells: [7, 12], side: 'max', value: 1 })]);
  const cap1823 = emitter.emit(Contact.OPERATOR, [],
    [Composition.count({ cells: [18, 23], side: 'max', value: 1 })]);
  const imp2324 = emitter.emit('bool.domino-partner-implication', [],
    [Composition.implies({ cell: 23, val: 1 }, { cell: 24, val: 1 })]);
  const imp1419 = emitter.emit('bool.domino-partner-implication', [],
    [Composition.implies({ cell: 14, val: 1 }, { cell: 19, val: 1 })]);
  const excl1923 = emitter.emit(Exclusion.OPERATOR, [imp2324.ref],
    [Composition.count({ cells: [19, 23], side: 'max', value: 1 })]);
  const floor = emitter.emit('count.remainder', [whole.ref, cap712.ref],
    [Composition.count({ cells: [14, 18, 19], side: 'min', value: 1 })]);
  const imp18safe = emitter.emit('bool.count-implication', [cap1823.ref],
    [Composition.implies({ cell: 18, val: 1 }, { cell: 23, val: 0 })]);
  const imp19safe = emitter.emit('bool.count-implication', [excl1923.ref],
    [Composition.implies({ cell: 19, val: 1 }, { cell: 23, val: 0 })]);
  const imp14safe = emitter.emit('bool.transitive', [imp1419.ref, imp19safe.ref],
    [Composition.implies({ cell: 14, val: 1 }, { cell: 23, val: 0 })]);
  const goal = emitter.emit('bool.cover',
    [floor.ref, imp14safe.ref, imp18safe.ref, imp19safe.ref],
    [Composition.bool(23, 0)]);
  const proof = makeProof(ctx, emitter.steps);
  const checked = verifyProof(proof);
  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  return {
    ctx, emitter, proof, checked, used,
    refs: { whole: whole.ref, cap712: cap712.ref, cap1823: cap1823.ref, imp2324: imp2324.ref,
      imp1419: imp1419.ref, excl1923: excl1923.ref, floor: floor.ref,
      imp18safe: imp18safe.ref, imp19safe: imp19safe.ref, imp14safe: imp14safe.ref, goal: goal.ref },
  };
}

function buildPromotedCore() {
  const ctx = makeContext(Promoted);
  const emitter = createEmitter(ctx);
  const sources = ctx.clues.map(clue => {
    const cells = ctx.adj[clue.cell].filter(cell => ctx.facts[cell] === -1)
      .sort((a, b) => a - b);
    return emitter.emit('count.source', [{ kind: 'clue', cell: clue.cell }],
      [Composition.count({ cells, side: 'exact', value: clue.value })]);
  });
  const cmp1 = emitter.emit('count.compare', [sources[0].ref, sources[1].ref],
    [{ theory: 'color-difference', body: { positive: [7], negative: [26], side: 'exact', value: 0 } }],
    { signs: [1, -1] });
  const cmp2 = emitter.emit('count.compare', [sources[2].ref, sources[3].ref],
    [{ theory: 'color-difference', body: { positive: [26], negative: [8], side: 'exact', value: 0 } }],
    { signs: [1, -1] });
  const diff1 = emitter.emit('bool.difference-implication', [cmp1.ref], [
    Composition.implies({ cell: 7, val: 1 }, { cell: 26, val: 1 }),
    Composition.implies({ cell: 26, val: 1 }, { cell: 7, val: 1 }),
  ]);
  const diff2 = emitter.emit('bool.difference-implication', [cmp2.ref], [
    Composition.implies({ cell: 26, val: 1 }, { cell: 8, val: 1 }),
    Composition.implies({ cell: 8, val: 1 }, { cell: 26, val: 1 }),
  ]);
  const ref7to26 = { kind: 'prop', scope: 'root', id: diff1.ids[0] };
  const ref26to8 = { kind: 'prop', scope: 'root', id: diff2.ids[0] };
  const trans = emitter.emit('bool.transitive', [ref7to26, ref26to8],
    [Composition.implies({ cell: 7, val: 1 }, { cell: 8, val: 1 })]);
  return { ctx, emitter, sources, cmp1, cmp2, diff1, diff2, ref7to26, ref26to8, trans };
}

function finishPromoted(core) {
  const { ctx, emitter, trans } = core;
  const excl = emitter.emit(Exclusion.OPERATOR, [trans.ref],
    [Composition.count({ cells: [1, 7], side: 'max', value: 1 })]);
  const cover = emitter.emit('bool.domino-partner-cover-safe', [excl.ref],
    [Composition.bool(1, 0)]);
  const proof = makeProof(ctx, emitter.steps);
  const checked = verifyProof(proof);
  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  return { ...core, excl, cover, proof, checked, used };
}

function buildScopeProof(core) {
  const { ctx, emitter, trans } = core;
  const childScopes = ['root/step:9/case:0', 'root/step:9/case:1'];
  const children = [0, 1].map(val => {
    const scope = childScopes[val];
    const steps = [
      {
        kind: 'operator', op: Exclusion.OPERATOR,
        premises: [structuredClone(trans.ref)], args: {},
        claims: [{ id: 1, prop: Composition.count({ cells: [1, 7], side: 'max', value: 1 }) }],
        children: [],
      },
      {
        kind: 'operator', op: 'bool.domino-partner-cover-safe',
        premises: [{ kind: 'prop', scope, id: 1 }], args: {},
        claims: [{ id: 2, prop: Composition.bool(1, 0) }],
        children: [],
      },
    ];
    return {
      scope,
      imports: [structuredClone(trans.ref)],
      assumptions: [{ kind: 'cell', cell: 18, val }],
      steps,
      finish: { type: 'goal' },
    };
  });
  const casesStep = {
    kind: 'operator', op: 'cases', premises: [],
    args: { split: Composition.bool(18, 1) },
    claims: [{ id: State.nextId(emitter.state, 'prop'), prop: Composition.bool(1, 0) }],
    children,
  };
  const steps = [...emitter.steps, casesStep];
  const proof = makeProof(ctx, steps);
  const checked = verifyProof(proof);
  return { ...core, proof, checked, casesStep, childScopes };
}

function candidateSteps(candidate) {
  return (candidate.steps || []).map(step => {
    if (step.kind === 'operator')
      return { op: step.op, premises: step.premises || [], props: (step.claims || []).map(claim => claim.prop) };
    if (step.kind === 'bound' && step.rule)
      return { op: 'count.' + step.rule.type, premises: step.rule.from || [],
        props: [{ theory: 'count', body: step.bound }] };
    return { op: step.rule?.type || step.kind, premises: step.rule?.from || [], props: [] };
  });
}

function drainCandidates(ctx, state, limit = 800) {
  const session = Cases.createSession({ ms: 2500, work: 250000, checks: 25000 });
  const handle = runtime.generateOperators(ctx, state,
    { type: 'goal', target: ctx.target }, session);
  const out = [];
  for (let index = 0; index < limit; index++) {
    const result = handle.advance();
    if (result.status !== 'candidate') break;
    out.push(result.candidate);
  }
  return out;
}

function hasCandidate(candidates, op, predicate) {
  return candidates.some(candidate => candidateSteps(candidate).some(step =>
    step.op === op && (!predicate || predicate(step))));
}

function renderExclusion(proof, entry, expectedRef) {
  const seen = [];
  const rendered = ExclusionView.renderStep(proof, entry, {
    reference: ref => {
      seen.push(ref);
      return '前置搭档结论';
    },
  });
  assert(rendered, '排斥视图没有渲染真实重放步骤');
  assert.deepEqual(seen, [expectedRef], '排斥视图必须引用真实的已发表蕴含');
  const title = plain(rendered.card.title).trim();
  const text = rendered.text;
  assert.match(title, /中至多一颗雷$/, '排斥卡标题必须直接写出结论');
  assert(text.includes('由前置搭档结论'), '排斥卡必须引用前置结论');
  assert(text.includes('若是雷') && text.includes('就只能与'),
    '排斥卡的搭档关系必须保留完整条件前提：' + text);
  assert(!BANNED_CARD_TEXT.test(title + ' ' + text),
    '排斥卡只能使用朴实的雷空语言：' + title + ' ' + text);
  assert(!/undefined|NaN|\u0001|\u0002/.test(rendered.html + '\n' + text),
    '排斥视图输出不能含 undefined/NaN 或内部占位符');
  assert.equal(rendered.card.references.clues.length, 0, '排斥卡不得重新引用数字线索');
  const info = rendered.analysis;
  const letters = rendered.card.opts.letters;
  for (const cell of [info.x, info.y, info.z])
    assert(letters.has(cell), '排斥卡缺少单格字母：' + cell);
  const colors = rendered.card.opts.regionColors;
  assert(colors.has(info.x) && colors.has(info.z), '排斥卡的两格没有共同区域颜色');
  assert.deepEqual(info.cells, [Math.min(info.x, info.z), Math.max(info.x, info.z)]);
  return { title, text, analysis: info };
}

function renderContact(proof, entry) {
  const rendered = ContactView.renderStep(proof, entry);
  assert(rendered, '已知雷接触视图没有渲染真实重放步骤');
  const title = plain(rendered.card.title).trim();
  const text = rendered.text;
  assert.match(title, /中至多一颗雷$/, '接触卡标题必须直接写出结论');
  assert(/已知.*是雷/.test(text), '接触卡必须从已知雷出发');
  assert(text.includes('雷搭档'), '接触卡必须说明搭档关系');
  assert(text.includes('若是雷') && text.includes('就只能与') &&
    text.includes('不能再同时成为雷'), '接触卡必须把端点写成条件雷并直接说明互斥：' + text);
  assert(!text.includes('已经是'), '接触卡不得把未定格说成已知雷搭档');
  assert(!BANNED_CARD_TEXT.test(title + ' ' + text),
    '接触卡只能使用朴实的雷空语言：' + title + ' ' + text);
  assert(!/undefined|NaN|\u0001|\u0002/.test(rendered.html + '\n' + text),
    '接触视图输出不能含 undefined/NaN 或内部占位符');
  assert.equal(rendered.card.references.clues.length, 0, '接触卡不得重新引用数字线索');
  const info = rendered.analysis;
  const letters = rendered.card.opts.letters;
  for (const cell of info.support)
    assert(letters.has(cell), '接触卡缺少单格字母：' + cell);
  const colors = rendered.card.opts.regionColors;
  assert(colors.has(info.cells[0]) && colors.has(info.cells[1]),
    '接触卡的两格没有共同区域颜色');
  return { title, text, analysis: info };
}

function assertLegacyContactGap(ctx) {
  const local = Rules.createLocalRules(ctx);
  assert.equal(Array.from(local.capacityCandidates(ctx.facts) || []).length, 0,
    '当前共享容量候选在原盘初始状态应没有产出');
  assert.equal(Array.from(local.clueCapCandidates(ctx.facts) || []).length, 0,
    '当前共享线索容量候选在原盘初始状态应没有产出');
  assert.equal(Array.from(local.partnerCapCandidates(ctx.facts) || []).length, 0,
    '当前共享搭档容量候选只产出目标必雷，原盘初始状态应没有产出');
}

function assertRegistryBoundary() {
  for (const name of [Exclusion.OPERATOR, Contact.OPERATOR]) {
    const api = Composition.registry.operators[name];
    assert(api && typeof api.check === 'function' && typeof api.generate === 'function',
      '共享默认 registry 必须已接入独立算子：' + name);
  }
  const ctx = makeContext(Promoted);
  const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const generated = Array.from(
    Composition.registry.operators['count.compare'].generate(ctx, state,
      { type: 'goal', target: ctx.target }));
  assert.equal(generated.length, 0,
    '共享默认 count.compare 生成在非 [L]/[B] 语境应被门控');
}

function checkOriginal() {
  const built = buildOriginal();
  const { ctx, proof, checked, used, refs } = built;
  assert.equal(proof.total, null, '原盘证明不得读取总雷数');
  assert.deepEqual(proof.clues, [{ cell: 13, value: 4 }], '原盘只能读取授权线索 13');
  assert.equal(checked.trace.assumptions.length, 0, '直接证明不得引入目标反设');
  assert(checked.trace.steps.every(entry => entry.children.length === 0),
    '原盘直接证明不得分支');
  const ops = used.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, [
    'count.source',
    Contact.OPERATOR,
    Contact.OPERATOR,
    'bool.domino-partner-implication',
    'bool.domino-partner-implication',
    Exclusion.OPERATOR,
    'count.remainder',
    'bool.count-implication',
    'bool.count-implication',
    'bool.transitive',
    'bool.cover',
  ], '原盘目标依赖链必须由 11 个独立步骤组成');
  assert.equal(used.length, 11);
  assert.deepEqual(used[0].step.claims[0].prop.body,
    { cells: [7, 12, 14, 18, 19], side: 'exact', value: 2 });
  assert.deepEqual(used[1].step.claims[0].prop.body,
    { cells: [7, 12], side: 'max', value: 1 });
  assert.deepEqual(used[2].step.claims[0].prop.body,
    { cells: [18, 23], side: 'max', value: 1 });
  const exclusionEntry = used.find(entry => entry.step.op === Exclusion.OPERATOR);
  assert(exclusionEntry, '目标依赖链必须包含新的排斥原子');
  assert.deepEqual(exclusionEntry.step.premises, [refs.imp2324],
    '排斥原子必须引用已发表的 23 雷 => 24 雷');
  assert.deepEqual(exclusionEntry.step.claims[0].prop.body,
    { cells: [19, 23], side: 'max', value: 1 });
  assert.deepEqual(exclusionEntry.premises.map(item => item.ref), [refs.imp2324],
    '真实重放记录必须解析到祖先/当前可见的蕴含');
  assert.equal(exclusionEntry.premises[0].prop.body.when.cell, 23);
  assert.equal(exclusionEntry.premises[0].prop.body.then.cell, 24);
  const clueCells = used.filter(entry => entry.step.op === 'count.source')
    .flatMap(entry => entry.step.premises.filter(ref => ref.kind === 'clue').map(ref => ref.cell));
  assert.deepEqual(clueCells, [13], '原盘只能读取线索 13');

  const exclusionCard = renderExclusion(proof, exclusionEntry, refs.imp2324);
  const contactEntries = used.filter(entry => entry.step.op === Contact.OPERATOR);
  assert.equal(contactEntries.length, 2);
  const contactCards = contactEntries.map(entry => renderContact(proof, entry));
  assert(contactCards[0].text.includes('已知') && contactCards[0].text.includes('雷搭档'));
  assert(contactCards[1].text.includes('已知') && contactCards[1].text.includes('雷搭档'));

  // Existing shared generators do not publish the two contact caps on this board.
  assertLegacyContactGap(ctx);
  const initial = drainCandidates(ctx, emitterInitialState(ctx));
  assert(hasCandidate(initial, 'count.source', step =>
    same(step.props[0]?.body, { cells: [7, 12, 14, 18, 19], side: 'exact', value: 2 })),
  '扩展生成器必须从线索 13 生成整组余量');
  assert(hasCandidate(initial, Contact.OPERATOR, step =>
    same(step.props[0]?.body, { cells: [7, 12], side: 'max', value: 1 })),
  '扩展生成器必须生成 {7,12} 至多一雷');
  assert(hasCandidate(initial, Contact.OPERATOR, step =>
    same(step.props[0]?.body, { cells: [18, 23], side: 'max', value: 1 })),
  '扩展生成器必须生成 {18,23} 至多一雷');
  assert(hasCandidate(initial, 'bool.domino-partner-implication', step =>
    step.props[0]?.theory === 'implication' &&
    step.props[0].body.when.cell === 23 && step.props[0].body.then.cell === 24),
  '扩展生成器必须生成 23 雷 => 24 雷');
  const beforeExclusion = drainCandidates(ctx, built.emitter.states[5]);
  assert(hasCandidate(beforeExclusion, Exclusion.OPERATOR, step =>
    same(step.premises[0], refs.imp2324) &&
    same(step.props[0]?.body, { cells: [19, 23], side: 'max', value: 1 })),
  '扩展生成器必须在已发表 23=>24 后生成 {19,23} 至多一雷');

  return {
    id: Original.id, steps: 11, ops,
    exclusionCard, contactCards: contactCards.map(card => card.title),
  };
}

function checkChainViewOriginal(original) {
  const rendered = ChainView.render(original.proof, original.checked.trace);
  assert(rendered, '严格整链视图应接受独立构造的原盘 11 步证书');
  assert.equal(rendered.cards.length, 5, '原盘严格整链应压缩为 5 张图卡');
  assert.deepEqual(rendered.cards.map(card => card.recordIndices), [
    [0, 1, 6], [3, 5, 8], [2, 7], [4, 9], [10],
  ], '严格整链应按语义依赖分组，而不是按固定步骤下标分组');
  const covered = rendered.cards.flatMap(card => card.recordIndices).sort((a, b) => a - b);
  assert.deepEqual(covered, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    '严格整链必须恰好覆盖全部 11 步');
  const titles = rendered.cards.map(card => plain(card.title).trim());
  for (const title of titles)
    assert(!/[?？]$/.test(title), '整链卡片标题必须直接写结论：' + title);
  for (const card of rendered.cards) {
    const text = plain(card.title + ' ' + card.text);
    assert(!BANNED_CARD_TEXT.test(text), '整链卡片只能使用朴实的雷空语言：' + text);
  }
  assert(rendered.html.includes('proof-wiki.html#domino-known-mine-contact'),
    '整链渲染必须链接已知雷接触 Wiki 条目');
  assert(rendered.html.includes('proof-wiki.html#domino-partner-exclusion'),
    '整链渲染必须链接搭档排斥 Wiki 条目');
  return { cardCount: rendered.cards.length, titles };
}

function checkChainViewPromotedCount(proof, checked) {
  const rendered = ChainView.render(proof, checked.trace);
  assert(rendered, '严格整链视图应接受真实默认计数推广证书');
  assert.equal(rendered.info.kind, 'count-derived');
  assert.equal(rendered.cards.length, 5,
    '计数推广 11 步应把初等来源并入比较，压为 5 卡');
  assert.deepEqual(rendered.cards.map(card => card.recordIndices), [
    [1, 2, 3], [4, 5, 6], [7], [8, 9], [0, 10],
  ], '计数推广应按真实依赖覆盖全部 11 步');
  assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices).sort((a, b) => a - b),
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], '计数推广不得漏步或重复');
  assert.deepEqual(rendered.cards.flatMap(card => card.proof.conclusions)
    .map(ref => `${ref.scope}:${ref.id}`).sort(),
  checked.trace.steps.flatMap(entry => entry.step.claims
    .map(claim => `${entry.scope || 'root'}:${claim.id}`)).sort(),
  '卡片主结论应覆盖全部已发表重放结论');
  assert.deepEqual(rendered.cards.map(card => card.proof.cardReferences), [
    [], [], [1, 2], [3], [4],
  ], '卡间引用应与已发表依赖一致');
  const titles = rendered.cards.map(card => plain(card.title).trim());
  for (const title of titles)
    assert(!/[?？]$/.test(title), '计数整链标题必须直接写结论：' + title);
  for (const card of rendered.cards) {
    const text = plain(card.title + ' ' + card.text);
    assert(!BANNED_CARD_TEXT.test(text),
      '计数整链卡片只能使用朴实的雷空语言：' + text);
  }
  assert(titles[0].includes('中恰有') && titles[1].includes('中恰有'),
    '前两张卡应把两条来源数与其合并结论放在同一张卡');
  assert(titles[2].includes('同为雷或同为空'),
    '共同区比较卡标题应直接写出两格同为雷或同为空');
  assert(titles[3].endsWith('中至多一颗雷') && titles[4].endsWith('为空'),
    '条件卡和末卡应分别写出至多一雷与目标为空');
  const conditional = plain(rendered.cards[3].text);
  assert(conditional.includes('同为雷或同为空') &&
    conditional.includes('若是雷') && conditional.includes('搭档') &&
    conditional.includes('不能再同时是雷') && conditional.includes('至多有一颗雷'),
  '第 4 卡应完整说明条件搭档与旁格排斥');
  const cover = plain(rendered.cards[4].text);
  assert(cover.includes('已知') && cover.includes('雷搭档') &&
    cover.includes('第 4 张图卡') && cover.includes('A与E') &&
    cover.includes('A与B') && !cover.includes('绿框') && cover.includes('为空'),
  '末卡应以 A与E、A与B 单格字母合并已知雷接触并完成搭档覆盖');
  assert(rendered.html.includes('proof-wiki.html#domino-known-mine-contact') &&
    rendered.html.includes('proof-wiki.html#domino-partner-exclusion'),
  '计数整链应链接两张通用关系 Wiki 条目');
  const self = ChainView.render(proof);
  assert(self && self.cards.length === 5 &&
    self.cards.map(card => card.title).join('\n') ===
      rendered.cards.map(card => card.title).join('\n'),
  '省略 trace 时计数整链应自行公共重放得到同一 5 卡');
  return { cardCount: rendered.cards.length, titles, coveredSteps: 11 };
}

function emitterInitialState(ctx) {
  return State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
}

function checkPromoted() {
  const core = buildPromotedCore();
  const built = finishPromoted(core);
  const { ctx, proof, checked, used, trans, excl, cover, sources, cmp1, cmp2 } = built;
  assert.equal(proof.total, null, '推广证明不得读取总雷数');
  assert.deepEqual(proof.clues.map(clue => clue.cell), [12, 19, 21, 9],
    '推广证明只能读取四条授权线索');
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));
  assert.deepEqual(sources.map(source => source.claimProps[0].body.cells),
    Promoted.expect.sourceCells, '四条线索的未知邻与推广盘定义不符');
  const ops = used.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, [
    'count.source', 'count.source', 'count.source', 'count.source',
    'count.compare', 'count.compare',
    'bool.difference-implication', 'bool.difference-implication',
    'bool.transitive', Exclusion.OPERATOR, 'bool.domino-partner-cover-safe',
  ], '推广目标依赖链必须包含计数比较与新的排斥原子');
  assert.equal(used.length, 11);
  assert(!ops.includes('bool.domino-partner-implication'),
    '推广不得使用不依赖计数的唯一搭档生成');
  assert.deepEqual(used[8].step.premises, [built.ref7to26, built.ref26to8],
    '传递步骤必须使用两条计数差分蕴含');
  assert.deepEqual(used[9].step.premises, [trans.ref],
    '排斥步骤必须引用计数传递得到的 7 雷 => 8 雷');
  assert.deepEqual(used[9].step.claims[0].prop.body,
    { cells: [1, 7], side: 'max', value: 1 });
  assert.deepEqual(used[10].step.premises, [excl.ref],
    '最后一步必须由排斥得到的至多一雷组推出目标 1 安全');
  assert.equal(State.snapshot(cover.state).st[1], 0);
  const diffClaims = [used[6], used[7]].flatMap(entry => entry.step.claims.map(claim => claim.prop));
  for (const implication of [
    { when: { cell: 7, val: 1 }, then: { cell: 26, val: 1 } },
    { when: { cell: 26, val: 1 }, then: { cell: 8, val: 1 } },
  ]) assert(diffClaims.some(prop => same(prop.body, implication)),
    '差分蕴含缺少计数得到的搭档方向');
  const exclusionEntry = used.find(entry => entry.step.op === Exclusion.OPERATOR);
  const exclusionCard = renderExclusion(proof, exclusionEntry, trans.ref);
  assert.equal(exclusionCard.analysis.x, 7);
  assert.equal(exclusionCard.analysis.y, 8);
  assert.equal(exclusionCard.analysis.z, 1);

  // Generation observes every downstream step at its prefix state.
  const afterSources = drainCandidates(ctx, built.emitter.states[4]);
  assert(hasCandidate(afterSources, 'count.compare', step =>
    same(step.props[0]?.body, { positive: [7], negative: [26], side: 'exact', value: 0 })),
  '计数来源后必须能生成 7=26 的零差');
  assert(hasCandidate(afterSources, 'count.compare', step =>
    same(step.props[0]?.body, { positive: [26], negative: [8], side: 'exact', value: 0 })),
  '计数来源后必须能生成 26=8 的零差');
  const afterDiffs = drainCandidates(ctx, built.emitter.states[8]);
  assert(hasCandidate(afterDiffs, 'bool.transitive', step =>
    step.props[0]?.theory === 'implication' &&
    step.props[0].body.when.cell === 7 && step.props[0].body.then.cell === 8),
  '两条差分蕴含后必须能生成 7=>8 传递');
  const beforeExclusion = drainCandidates(ctx, built.emitter.states[9]);
  assert(hasCandidate(beforeExclusion, Exclusion.OPERATOR, step =>
    same(step.premises[0], trans.ref) &&
    same(step.props[0]?.body, { cells: [1, 7], side: 'max', value: 1 })),
  '计数传递后必须能生成 {1,7} 至多一雷');
  const beforeCover = drainCandidates(ctx, built.emitter.states[10]);
  assert(hasCandidate(beforeCover, 'bool.domino-partner-cover-safe', step =>
    same(step.premises[0], excl.ref) &&
    same(step.props[0]?.body, { cell: 1, val: 0 })),
  '排斥至多一雷后必须能生成目标 1 安全');

  return { id: Promoted.id, steps: 11, ops, exclusionCard };
}

function checkScope() {
  const core = buildPromotedCore();
  const built = buildScopeProof(core);
  const { ctx, proof, checked, trans, childScopes } = built;
  assert.equal(checked.trace.steps.length, 10,
    '嵌套证明的根层应有 9 条计数前缀和 1 条 cases 步骤');
  assert.equal(checked.trace.steps[9].step.op, 'cases');
  assert.equal(checked.trace.steps[9].children.length, 2);
  for (let index = 0; index < 2; index++) {
    const child = checked.trace.steps[9].children[index];
    assert.equal(child.status, 'proved', '分类子证明必须完成目标');
    assert.equal(child.trace.scope, childScopes[index]);
    assert.deepEqual(child.trace.imports, [trans.ref]);
    const exclusion = child.trace.steps.find(entry => entry.step.op === Exclusion.OPERATOR);
    assert(exclusion, '子作用域必须执行排斥原子');
    assert.equal(exclusion.scope, childScopes[index]);
    assert.deepEqual(exclusion.step.premises, [trans.ref],
      '子作用域引用的前提必须保留祖先 scope/id');
    assert.deepEqual(exclusion.premises.map(item => item.ref), [trans.ref]);
    assert(exclusion.facts.some(fact => fact.scope === childScopes[index] && fact.id === 1),
      '子作用域发布的新事实必须只落在当前 scope');
    const childCard = renderExclusion(proof, exclusion, trans.ref);
    assert.deepEqual(childCard.analysis.premiseRef, trans.ref,
      '子作用域图卡必须保留祖先引用的 scope/id');
  }
  assert.equal(State.snapshot(checked.state).st[1], 0);
  assert(State.readFact(checked.state, trans.ref), '根作用域仍应保留祖先蕴含事实');
  assert.equal(State.readFact(checked.state,
    { kind: 'prop', scope: childScopes[0], id: 1 }), null,
  '子作用域事实不得泄漏回根作用域');

  // Generation in a child scope cites the ancestor fact and allocates id 1
  // only in the current scope.
  const childState = State.forkState(built.emitter.states[9],
    [{ kind: 'cell', cell: 18, val: 0 }],
    { scope: childScopes[0], imports: [trans.ref] });
  assert(childState, '无法创建带祖先导入的子状态');
  const snapshot = State.snapshot(childState);
  assert(snapshot.facts.some(fact => same({ kind: fact.kind, scope: fact.scope, id: fact.id }, trans.ref)),
    '子快照必须看见导入的祖先蕴含');
  assert.equal(State.nextId(childState, 'prop'), 1);
  const candidates = Exclusion.candidates(ctx, snapshot);
  const match = candidates.find(item =>
    same(item.premise, trans.ref) && same(item.prop.body, { cells: [1, 7], side: 'max', value: 1 }));
  assert(match, '子作用域候选必须允许引用可见的祖先事实');
  const generated = [...Exclusion.generate(ctx, snapshot,
    { type: 'goal', target: { cell: 1, value: 0 } })];
  const step = generated.find(item =>
    same(item.premises[0], trans.ref) &&
    same(item.claims[0].prop.body, { cells: [1, 7], side: 'max', value: 1 }));
  assert(step, '子作用域生成必须保留祖先前提');
  assert.equal(step.claims[0].id, 1, '生成的新目标编号只能按当前 scope 分配');
  const effect = runtime.inspectOperator(ctx, childState, step);
  assert(effect, '子作用域生成的排斥步骤必须通过公共算子检查');
  const next = State.commitChecked(childState, effect);
  assert(next, '子作用域生成步骤必须能提交');
  assert.deepEqual(State.snapshot(next).facts.filter(fact => fact.scope === childScopes[0])
    .map(fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id })), [{ kind: 'prop', scope: childScopes[0], id: 1 }],
  '子作用域只应新增当前 scope 的 id 1 事实');

  return {
    childScopes, imported: trans.ref, generatedClaimId: step.claims[0].id,
    rootFactVisible: !!State.readFact(checked.state, trans.ref),
    childFactLeaked: State.readFact(checked.state, { kind: 'prop', scope: childScopes[0], id: 1 }),
  };
}

function recipeResult(ctx, state, target = ctx.target) {
  const before = stable(State.snapshot(state));
  const stats = {};
  const candidates = [...Recipes.generate(ctx, State.snapshot(state),
    { type: 'goal', target: { ...target } }, { state, stats })];
  assert.equal(stable(State.snapshot(state)), before,
    'recipe 生成不得修改调用方的状态或快照');
  return { candidates, stats };
}

function assertCleanRecipeSteps(steps, label) {
  assert(steps.length > 0, label + ' recipe 应产出完整步骤序列');
  assert(steps.every(step => step.kind === 'operator'),
    label + ' recipe 的每一步都应是公开算子步骤');
  assert(steps.every(step => Array.isArray(step.children) && step.children.length === 0),
    label + ' recipe 不得生成子证明或分类分支');
  assert(steps.every(step => !['cases', 'assume', 'root', 'refute'].includes(step.op)),
    label + ' recipe 不得包含反设、分类或私有传播步骤');
  assert(steps.every(step => step.args && typeof step.args === 'object' &&
    !Array.isArray(step.args)), label + ' recipe args 必须是普通对象');
  assert(steps.every(step => {
    const op = Composition.registry.operators[step.op];
    return op && (typeof op.check === 'function' || typeof op.bridge === 'string');
  }), label + ' recipe 只能使用默认 registry 中已注册的公共算子');
}

function checkOriginalRecipe() {
  const ctx = makeContext(Original);
  const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const { candidates } = recipeResult(ctx, state);
  assert(candidates.length > 0, '原盘默认 registry 下 recipe 必须产出直接候选');
  const candidate = candidates[0];
  assert.equal(candidate.provider, 'composition');
  assert.equal(candidate.trust, 'atomic');
  assert.equal(candidate.variant, Recipes.VARIANT);
  const steps = candidate.steps;
  assertCleanRecipeSteps(steps, '原盘');
  assert.equal(steps.length, 11, '原盘 recipe 应给出 11 步直接序列');

  const checked = verifyProof(makeProof(ctx, structuredClone(steps)));
  assert.equal(checked.trace.assumptions.length, 0, 'recipe 原盘序列不得含目标反设');
  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  assert.equal(used.length, 11, 'recipe 原盘 11 步都应进入目标依赖链');
  const ops = used.map(entry => entry.step.op);
  assert.equal(ops.filter(op => op === Exclusion.OPERATOR).length, 1);
  assert.equal(ops.filter(op => op === Contact.OPERATOR).length, 2);
  assert.equal(ops.filter(op => op === 'bool.domino-partner-implication').length, 2);
  assert.equal(ops.filter(op => op === 'count.remainder').length, 1);
  assert.equal(ops.filter(op => op === 'count.source').length, 1);
  assert.equal(ops.filter(op => op === 'count.compare').length, 0,
    '原盘局部路线应优先于计数比较闭包');
  assert(ops.includes('bool.count-implication') && ops.includes('bool.transitive') &&
    ops.includes('bool.cover'), '原盘 recipe 应接上余量、蕴含、传递与覆盖');

  const clueCells = used.filter(entry => entry.step.op === 'count.source')
    .flatMap(entry => entry.step.premises.filter(ref => ref.kind === 'clue').map(ref => ref.cell));
  assert.deepEqual(clueCells, [13], 'recipe 只能读取最小证据中的线索 13');
  const exclusionEntry = used.find(entry => entry.step.op === Exclusion.OPERATOR);
  assert.deepEqual(exclusionEntry.step.claims[0].prop.body,
    { cells: [19, 23], side: 'max', value: 1 });
  const premiseProp = exclusionEntry.premises[0].prop.body;
  assert.deepEqual(premiseProp, { when: { cell: 23, val: 1 }, then: { cell: 24, val: 1 } },
    '排斥前提必须是已发表的 23 雷 => 24 雷');
  const partnerClaims = used.filter(entry => entry.step.op === 'bool.domino-partner-implication')
    .flatMap(entry => entry.step.claims.map(claim => claim.prop.body));
  for (const implication of [
    { when: { cell: 14, val: 1 }, then: { cell: 19, val: 1 } },
    { when: { cell: 23, val: 1 }, then: { cell: 24, val: 1 } },
  ]) assert(partnerClaims.some(body => same(body, implication)),
    '原盘 recipe 缺少几何搭档蕴含：' + JSON.stringify(implication));
  const goal = used[used.length - 1];
  assert.equal(goal.step.op, 'bool.cover');
  assert.deepEqual(goal.step.claims[0].prop.body, { cell: 23, val: 0 });

  const valid = Recipes.validateSequence(ctx, State.snapshot(state), structuredClone(steps), { state });
  assert.equal(valid.ok, true, 'recipe 输出应通过公共 inspector 的整序列预演');
  const withoutState = Recipes.validateSequence(ctx, State.snapshot(state), structuredClone(steps));
  assert.equal(withoutState.ok, true, '空事实初始快照可由 recipe 自动建立预演状态');
  const tampered = structuredClone(steps);
  const badExclusion = tampered.find(step => step.op === Exclusion.OPERATOR);
  badExclusion.claims[0].prop.body.cells = [19, 24];
  assert.equal(Recipes.validateSequence(ctx, State.snapshot(state), tampered, { state }).ok, false,
    '篡改排斥结论后整序列预演必须拒绝');
  const badPremise = structuredClone(steps);
  badPremise.find(step => step.op === Exclusion.OPERATOR).premises[0].id = 99;
  assert.equal(Recipes.validateSequence(ctx, State.snapshot(state), badPremise, { state }).ok, false,
    '篡改排斥前提引用后整序列预演必须拒绝');
  return { steps: steps.length, ops };
}

function checkPromotedRecipe() {
  const ctx = makeContext(Promoted);
  const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const { candidates } = recipeResult(ctx, state);
  assert(candidates.length > 0, '推广盘默认 registry 下 recipe 必须产出候选');
  const candidate = candidates[0];
  assert.equal(candidate.provider, 'composition');
  assert.equal(candidate.trust, 'atomic');
  const steps = candidate.steps;
  assertCleanRecipeSteps(steps, '推广盘');
  assert.equal(steps.length, 10, '推广盘 recipe 应给出 10 步直接序列');
  const expectedOps = [
    'count.source', 'count.source', 'count.compare',
    'count.source', 'count.source', 'count.compare', 'count.compare',
    'bool.difference-implication', Exclusion.OPERATOR,
    'bool.domino-partner-cover-safe',
  ];
  const checked = verifyProof(makeProof(ctx, structuredClone(steps)));
  assert.equal(checked.trace.assumptions.length, 0, '推广 recipe 序列不得含目标反设');
  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  const ops = used.map(entry => entry.step.op);
  assert.deepEqual(ops, expectedOps,
    '推广目标依赖链必须由三条计数比较合成搭档关系，再交给排斥与覆盖');
  assert.equal(ops.includes('bool.domino-partner-implication'), false,
    '推广不得使用不依赖计数的几何搭档生成');
  assert.equal(ops.includes('bool.transitive'), false,
    'recipe 应直接组合计数差分关系，无需三段传递');

  const clueCells = used.filter(entry => entry.step.op === 'count.source')
    .flatMap(entry => entry.step.premises.filter(ref => ref.kind === 'clue').map(ref => ref.cell))
    .sort((a, b) => a - b);
  assert.deepEqual(clueCells, [9, 12, 19, 21], '四条授权线索都必须进入推广依赖链');
  const compares = used.filter(entry => entry.step.op === 'count.compare');
  assert.equal(compares.length, 3);
  for (const entry of compares) {
    assert.equal(entry.step.premises.length, 2, '每次比较必须引用两条显式前提');
    assert(entry.step.args.signs.length === 2 &&
      entry.step.args.signs.every(sign => sign === 1 || sign === -1));
    const prop = entry.step.claims[0].prop;
    assert.equal(prop.theory, 'color-difference');
    assert.equal(prop.body.side, 'exact');
    assert.equal(prop.body.value, 0, '计数比较必须得到零差');
  }
  const zeroPairs = compares.flatMap(entry => {
    const body = entry.step.claims[0].prop.body;
    return body.positive.length === 1 && body.negative.length === 1 ? [body] : [];
  });
  assert(zeroPairs.some(body =>
    new Set([...body.positive, ...body.negative]).size === 2 &&
    [body.positive[0], body.negative[0]].sort((a, b) => a - b).join(',') === '7,8'),
  '最后一次比较必须合成 8 = 7 的零差');

  const diffEntry = used.find(entry => entry.step.op === 'bool.difference-implication');
  assert.deepEqual(diffEntry.step.claims[0].prop.body,
    { when: { cell: 7, val: 1 }, then: { cell: 8, val: 1 } });
  assert.equal(diffEntry.premises[0].prop.theory, 'color-difference');
  assert.equal(diffEntry.premises[0].prop.body.value, 0);
  const exclusionEntry = used.find(entry => entry.step.op === Exclusion.OPERATOR);
  assert.deepEqual(exclusionEntry.step.claims[0].prop.body,
    { cells: [1, 7], side: 'max', value: 1 });
  assert(same(exclusionEntry.step.premises[0],
    { kind: 'prop', scope: 'root', id: diffEntry.step.claims[0].id }),
  '排斥必须引用计数比较推出的 7 雷 => 8 雷');
  const coverEntry = used[used.length - 1];
  assert.equal(coverEntry.step.op, 'bool.domino-partner-cover-safe');
  assert.deepEqual(coverEntry.step.premises,
    [{ kind: 'prop', scope: 'root', id: exclusionEntry.step.claims[0].id }]);
  assert.deepEqual(coverEntry.step.claims[0].prop.body, { cell: 1, val: 0 });

  const valid = Recipes.validateSequence(ctx, State.snapshot(state), structuredClone(steps), { state });
  assert.equal(valid.ok, true);
  const tampered = structuredClone(steps);
  tampered.find(step => step.op === Exclusion.OPERATOR).premises[0].id = 999;
  assert.equal(Recipes.validateSequence(ctx, State.snapshot(state), tampered, { state }).ok, false,
    '篡改计数搭档前提后整序列预演必须拒绝');
  return { steps: steps.length, ops, clueCells };
}

function checkRecipeScope() {
  const core = buildPromotedCore();
  const parentState = core.emitter.states[9];
  const trans = core.trans.ref;
  const target = { cell: 1, value: 0 };
  const childScopes = ['root/step:9/case:0', 'root/step:9/case:1'];
  const firstState = State.forkState(parentState, [{ kind: 'cell', cell: 18, val: 0 }],
    { scope: childScopes[0], imports: [trans] });
  assert(firstState, '无法创建带祖先导入的子状态');
  const { candidates } = recipeResult(core.ctx, firstState, target);
  assert(candidates.length > 0, '子作用域 recipe 必须引用可见祖先蕴含');
  const steps = candidates[0].steps;
  assertCleanRecipeSteps(steps, '子作用域');
  assert.equal(steps.length, 2);
  assert.equal(steps[0].op, Exclusion.OPERATOR);
  assert.deepEqual(steps[0].premises, [trans], '子作用域前提必须保留祖先 scope/id');
  assert.equal(steps[0].claims[0].id, 1, '子作用域新结论编号只能按当前 scope 分配');
  assert.deepEqual(steps[0].claims[0].prop.body, { cells: [1, 7], side: 'max', value: 1 });
  assert.equal(steps[1].op, 'bool.domino-partner-cover-safe');
  assert.deepEqual(steps[1].premises, [{ kind: 'prop', scope: childScopes[0], id: 1 }]);
  assert.equal(steps[1].claims[0].id, 2);
  assert.deepEqual(steps[1].claims[0].prop.body, { cell: 1, val: 0 });

  const valid = Recipes.validateSequence(core.ctx, State.snapshot(firstState),
    structuredClone(steps), { state: firstState });
  assert.equal(valid.ok, true, '子作用域 recipe 序列必须通过公共预演');
  const noImport = State.forkState(parentState, [{ kind: 'cell', cell: 18, val: 0 }],
    { scope: childScopes[0], imports: [] });
  const noImportCandidates = recipeResult(core.ctx, noImport, target).candidates;
  for (const candidate of noImportCandidates)
    for (const step of candidate.steps)
      assert.equal((step.premises || []).some(ref => same(ref, trans)), false,
        '未导入祖先事实时 recipe 候选不得引用它');
  assert.equal(Recipes.validateSequence(core.ctx, State.snapshot(noImport),
    structuredClone(steps), { state: noImport }).ok, false,
  '未导入祖先事实时引用祖先 ref 的序列必须被公共预演拒绝');

  const children = [0, 1].map(val => {
    const scope = childScopes[val];
    const st = State.forkState(parentState, [{ kind: 'cell', cell: 18, val }],
      { scope, imports: [trans] });
    const out = recipeResult(core.ctx, st, target);
    assert(out.candidates.length > 0, '两个分类分支都能由 recipe 组装');
    return {
      scope, imports: [structuredClone(trans)],
      assumptions: [{ kind: 'cell', cell: 18, val }],
      steps: out.candidates[0].steps, finish: { type: 'goal' },
    };
  });
  const casesStep = {
    kind: 'operator', op: 'cases', premises: [],
    args: { split: Composition.bool(18, 1) },
    claims: [{ id: State.nextId(core.emitter.state, 'prop'), prop: Composition.bool(1, 0) }],
    children,
  };
  const proof = makeProof(core.ctx, [...core.emitter.steps, casesStep]);
  const nested = verifyProof(proof);
  const casesEntry = nested.trace.steps[9];
  assert.equal(casesEntry.step.op, 'cases');
  for (let index = 0; index < 2; index++) {
    const child = casesEntry.children[index];
    assert.equal(child.status, 'proved', 'recipe 子证明必须完成目标');
    assert.equal(child.trace.scope, childScopes[index]);
    assert.deepEqual(child.trace.imports, [trans]);
    const exclusion = child.trace.steps.find(entry => entry.step.op === Exclusion.OPERATOR);
    assert(exclusion && exclusion.scope === childScopes[index]);
    assert.deepEqual(exclusion.step.premises, [trans]);
    assert(exclusion.facts.some(fact => fact.scope === childScopes[index] && fact.id === 1));
  }
  assert.equal(State.snapshot(nested.state).st[1], 0);
  assert(State.readFact(nested.state, trans), '根作用域仍应保留祖先蕴含');
  assert.equal(State.readFact(nested.state, { kind: 'prop', scope: childScopes[0], id: 1 }), null,
    '子作用域事实不得泄漏回根作用域');
  return { childScope: childScopes[0], imported: trans, generatedClaimId: 1 };
}

function checkRecipes() {
  const original = checkOriginalRecipe();
  const promoted = checkPromotedRecipe();
  const scope = checkRecipeScope();
  return { original, promoted, scope };
}

function checkPublicDefaultOutput(P, input, result, expectedTitles) {
  const checked = P.verifyProof(structuredClone(result.proof));
  assert.equal(checked.ok, true, '公共默认证明应通过根 trace 重放');
  assert.equal(checked.trace.scope, 'root', '公共默认重放必须从根作用域开始');
  assert.equal((result.proof.root.imports || []).length, 0, '公共默认根证明不得依赖导入');
  assert.equal((result.proof.root.assumptions || []).length, 0, '公共默认根证明不得依赖假设');
  assert.equal(checked.trace.steps.some(entry => entry.children?.length), false,
    '公共默认根 trace 不得包含子分支');

  const html = P.renderProofHtml(result.proof);
  const text = P.renderProofText(result.proof);
  const htmlTitles = [...html.matchAll(/data-proof-title="([^"]*)"/g)].map(match => match[1]);
  const textCards = text.split('\n').filter(line => /^第 \d+ 步：/.test(line));
  const textTitles = textCards.map(line => {
    const match = line.match(/^第 \d+ 步：(.+?)。/);
    assert(match, '公共文本卡应带直接结论标题：' + line);
    return match[1];
  });
  assert.equal(htmlTitles.length, 5, '公共默认 HTML 必须实际输出 5 卡');
  assert.equal(textCards.length, 5, '公共默认 Text 必须实际输出 5 卡');
  assert.deepEqual(htmlTitles, expectedTitles, '公共默认 HTML 标题应与 5 卡整链一致');
  assert.deepEqual(textTitles, expectedTitles, '公共默认 Text 标题应与 5 卡整链一致');

  const audit = Audit.auditProof(input, result);
  assert.equal(audit.verified, true, '公共 audit 应接受默认证书');
  assert.deepEqual(audit.unmet, [], '公共默认证书经 Algebra/Render 完整审计后 unmet 必须为空');
  assert.equal(audit.renderedCardCount, 5, '公共 audit 测得的实际图卡数应为 5');
  assert.equal(audit.cardMetric?.available, true, '公共 audit 应取得实际卡片度量');
  assert.equal(audit.cardMetric?.renderedCardCount, 5,
    '公共 audit 卡片度量应来自实际 5 卡公共输出');
  return {
    htmlCards: htmlTitles.length,
    textCards: textCards.length,
    auditUnmet: audit.unmet.slice(),
    renderedCardCount: audit.renderedCardCount,
    titles: htmlTitles,
  };
}

function probePromotedCountDefault() {
  const P = require('../prover');
  const def = PromotedCount;
  const N = def.board.N, n = N * N;
  const input = {
    N, rows: def.board.rows.slice(),
    target: { ...def.board.target },
    evidence: def.evidence.map(item => ({ ...item })),
  };
  const result = P.proveHint(input);
  if (!result?.ok) return {
    ok: false, status: 'unresolved', error: result?.error || null,
  };
  const checked = P.verifyProof(structuredClone(result.proof));
  assert.equal(checked.ok, true, '推广默认入口返回的证明必须通过公共重放');
  const steps = checked.trace?.steps || [];
  const assumptions = checked.trace?.assumptions?.length || 0;
  const ops = steps.map(entry => entry.step.op || entry.step.rule?.type);
  const clueCells = (result.proof.clues || []).map(clue => clue.cell);
  assert.deepEqual(clueCells, [14, 17, 20, 21],
    '推广默认入口只能读取四条授权线索');
  assert.equal(result.proof.total ?? null, null, '推广默认入口不得借入总雷数');
  const direct = assumptions === 0 && !steps.some(entry => entry.children?.length);
  const chain = direct ? checkChainViewPromotedCount(result.proof, checked) : null;
  const publicOutput = checkPublicDefaultOutput(P, input, result, [
    '蓝区、橙区中恰有四颗雷',
    '蓝区、橙区中恰有四颗雷',
    'B和C同为雷或同为空',
    'A、B中至多一颗雷',
    'A为空',
  ]);

  const exclusionEntry = steps.find(entry => entry.step.op === Exclusion.OPERATOR);
  let premiseDiff = null, countCompareSteps = 0, usesGeometry = false;
  if (exclusionEntry) {
    const byKey = new Map();
    for (const entry of steps)
      for (const claim of entry.step.claims || [])
        byKey.set((entry.scope || 'root') + ':' + claim.id, entry);
    const seen = new Set(), stack = [exclusionEntry];
    while (stack.length) {
      const entry = stack.pop();
      if (!entry || seen.has(entry.index)) continue;
      seen.add(entry.index);
      if (entry.step.op === 'count.compare') countCompareSteps++;
      if (entry.step.op === DominoImplication.OPERATOR) usesGeometry = true;
      for (const ref of entry.step.premises || []) {
        if (!ref || ref.kind === 'clue') continue;
        const owner = byKey.get((ref.scope || 'root') + ':' + ref.id);
        if (owner) stack.push(owner);
      }
    }
    const ref = exclusionEntry.step.premises?.[0];
    const owner = ref && byKey.get((ref.scope || 'root') + ':' + ref.id);
    premiseDiff = owner?.step?.op || null;
  }
  const initial = Array.from(Core.parseRows(N, def.board.rows));
  const geometry = DominoImplication.inspect({
    N, n, rows: def.board.rows.slice(), facts: initial.slice(),
    adj: Core.buildAdj(N), domino: true, version: 2,
  }, { st: initial.slice(), facts: [], scope: 'root', version: 2 },
  DominoImplication.proposition(9, 10));
  const countDerived = !!exclusionEntry && direct &&
    premiseDiff === 'bool.difference-implication' &&
    countCompareSteps >= 3 && !usesGeometry && geometry === null;

  // Check the stored complete model directly against all four clues and [D].
  const model = def.expect.model.slice();
  const facts = Array.from(Core.parseRows(N, def.board.rows));
  for (const clue of def.board.clues) {
    const seenMines = Core.buildAdj(N)[clue.cell].filter(cell => model.includes(cell)).length;
    assert.equal(seenMines, clue.value, '推广盘合法模型应满足线索 ' + clue.cell);
  }
  for (const mine of model)
    assert.equal(E.orthNeighbors(N, mine).filter(cell => model.includes(cell)).length, 1,
      '推广盘合法模型每颗雷应恰有一个正交搭档：' + mine);
  for (let cell = 0; cell < n; cell++) {
    if (facts[cell] === 1) assert(model.includes(cell), '推广盘模型应保留已知旗：' + cell);
    if (facts[cell] === 0) assert(!model.includes(cell), '推广盘模型不得把已翻开安全格当雷：' + cell);
  }
  assert(!model.includes(def.board.target.cell), '推广盘模型中目标为空');

  return {
    ok: true,
    status: countDerived ? 'default-count-derived' : 'default-not-count-derived',
    version: result.proof.version ?? null,
    mode: result.proof.mode || (assumptions ? 'refutation' : 'direct'),
    assumptions, traceSteps: steps.length, ops, clueCells, total: result.proof.total ?? null,
    direct, hasExclusion: !!exclusionEntry, premiseDiff, countCompareSteps,
    usesGeometry, geometryInspect: geometry !== null, countDerived, chain,
    publicOutput,
  };
}

function probeDefaultEntry() {
  const P = require('../prover');
  const input = {
    N: 5,
    rows: ['FF3.?', '23.F?', '02.4.', '??F..', '.....'],
    target: { cell: 23, value: 0 },
    evidence: [{ kind: 'clue', cell: 13, value: 4 }, { kind: 'domino' }],
  };
  const result = P.proveHint(input);
  if (!result?.ok) return { ok: false, error: result?.error || null, direct: false };
  const checked = P.verifyProof(structuredClone(result.proof));
  assert.equal(checked.ok, true, '默认入口返回的证明必须通过公共重放');
  const assumptions = checked.trace?.assumptions?.length || 0;
  const steps = checked.trace?.steps || [];
  const clueCells = [...new Set((result.proof.clues || []).map(clue => clue.cell))];
  const total = result.proof.total ?? null;
  assert.deepEqual(clueCells, [13], '默认入口只能读取最小证据中的线索 13');
  assert.equal(total, null, '默认入口不得借入总雷数');
  const ops = steps.map(entry => entry.step.op || entry.step.rule?.type);
  const direct = checked.ok && assumptions === 0;
  if (direct)
    assert(ops.includes(Exclusion.OPERATOR), '默认直接证明应使用新的搭档排斥原子');
  const publicOutput = checkPublicDefaultOutput(P, input, result, [
    '紫区中至少有一颗雷',
    'E是雷时，A为空',
    'F是雷时，A为空',
    'J是雷时，A为空',
    'A为空',
  ]);
  return {
    ok: true, verified: checked.ok,
    version: result.proof.version ?? null,
    mode: result.proof.mode || (assumptions ? 'refutation' : 'direct'),
    assumptions, traceSteps: steps.length, clueCells, total, ops, direct,
    publicOutput,
  };
}

function inspectResearch() {
  assertRegistryBoundary();
  const original = checkOriginal();
  const chainView = checkChainViewOriginal(buildOriginal());
  const promoted = checkPromoted();
  const scope = checkScope();
  const recipes = checkRecipes();
  const defaultEntry = probeDefaultEntry();
  const promotedCount = probePromotedCountDefault();
  return {
    defaultEntry,
    defaultWired: defaultEntry.direct === true,
    productionSearchAutoDiscovery: defaultEntry.direct
      ? (promotedCount.countDerived ? 'original+count-promotion-direct' : 'original-direct-only')
      : 'open',
    original,
    chainView,
    promoted: {
      id: promoted.id, steps: promoted.steps, ops: promoted.ops,
      exclusionTitle: promoted.exclusionCard.title },
    promotedCount,
    scope,
    recipes,
    sharedBreakpoint: {
      originalExistingCandidates: {
        capacity: 0, clueCap: 0, partnerCap: 0,
        note: '共享现有生成只产出目标必雷复合结论，不发布 {7,12}≤1 与 {18,23}≤1 两条格组上界',
      },
      promotionDefaultCountCompareGenerate: 0,
      note: '共享默认 count.compare 生成被门控在 [L]/[B]；recipe 按公共 CountDiff.checkCompare 校验关系组合，默认统一入口已通过父层 recipe 钩子与 preferDominoDirect 找到原盘 11 步与四条线索计数推广证书。',
    },
  };
}

module.exports = {
  ORIGINAL: Original,
  PROMOTED: Promoted,
  registry,
  runtime,
  services,
  makeContext,
  makeProof,
  verifyProof,
  createEmitter,
  buildOriginal,
  buildPromotedCore,
  finishPromoted,
  buildScopeProof,
  renderExclusion,
  renderContact,
  checkChainViewOriginal,
  checkChainViewPromotedCount,
  drainCandidates,
  hasCandidate,
  candidateSteps,
  checkRecipes,
  probePromotedCountDefault,
  probeDefaultEntry,
  BANNED_CARD_TEXT,
  inspectResearch,
};

if (require.main === module) {
  const report = inspectResearch();
  console.log('PASS original · ' + report.original.id + ' · 11 steps · ' +
    '公共重放、两张单步视图与严格 5 卡整链通过');
  console.log('PASS promoted-atoms · ' + report.promoted.id + ' · 11 steps · ' +
    '独立证书：计数推导搭档关系 + 排斥 + 覆盖');
  console.log('PASS chain · 原盘严格整链 ' + report.chainView.cardCount + ' 卡 · ' +
    report.chainView.titles.map(plain).join(' / '));
  console.log('PASS scope · 子作用域导入祖先 ' + JSON.stringify(report.scope.imported) +
    ' · 新编号 ' + report.scope.generatedClaimId);
  console.log('PASS recipe · 原盘 ' + report.recipes.original.steps + ' 步 · 推广盘 ' +
    report.recipes.promoted.steps + ' 步 · 比较 ' +
    report.recipes.promoted.ops.filter(op => op === 'count.compare').length + ' 次 · 子作用域祖先引用 ' +
    JSON.stringify(report.recipes.scope.imported));
  if (report.defaultWired)
    console.log('PASS default · 无 options P.proveHint 直接证明 · ' +
      report.defaultEntry.traceSteps + ' 步 · assumptions=0 · 公共 HTML/Text ' +
      report.defaultEntry.publicOutput.htmlCards + ' 卡 · audit unmet=' +
      JSON.stringify(report.defaultEntry.publicOutput.auditUnmet));
  else
    console.log('OPEN default · 无 options P.proveHint 当前为 ' +
      report.defaultEntry.mode + ' · assumptions=' + report.defaultEntry.assumptions +
      ' · traceSteps=' + report.defaultEntry.traceSteps + '；需父层接入 Operators recipe 钩子');
  if (report.promotedCount.status === 'default-count-derived')
    console.log('PASS promotion-default · 无 options P.proveHint 计数推导搭档关系 · ' +
      report.promotedCount.traceSteps + ' 步 · 比较 ' +
      report.promotedCount.countCompareSteps + ' 次 · 排斥/覆盖 · 几何唯一搭档来源=' +
      report.promotedCount.usesGeometry + ' · 严格整链 ' +
      report.promotedCount.chain.cardCount + ' 卡 · 公共 HTML/Text ' +
      report.promotedCount.publicOutput.htmlCards + ' 卡 · audit unmet=' +
      JSON.stringify(report.promotedCount.publicOutput.auditUnmet));
  else
    console.log('UNRESOLVED promotion-default · 无 options P.proveHint 当前为 ' +
      (report.promotedCount.status || 'unresolved') +
      (report.promotedCount.traceSteps ? ' · ' + report.promotedCount.traceSteps + ' 步' : '') +
      (report.promotedCount.ops ? ' · ops=' + report.promotedCount.ops.join('→') : ''));
  console.log('NOTE ' + (report.defaultWired ? '原盘默认直接证明已接通' :
    '原盘共享默认直接证明仍未接通，不能冒充完成') + '；' +
    (report.promotedCount.status === 'default-count-derived'
      ? '计数搭档推广默认入口已使用新排斥原子' :
        '计数搭档推广默认入口未消费新排斥原子，保持未解决') +
    '；详见 docs/research-d5-9834-r13.md');
}
