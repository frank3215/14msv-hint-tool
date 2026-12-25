'use strict';
// Both fixtures use the same default Prover.proveHint entry and shared replay.
const assert = require('node:assert/strict');
const path = require('node:path');
const fs = require('node:fs');
const Core = require('../proof_core');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Prover = require('../prover');
const State = require('../proof_state');
const Reach = require('../proof_conn_reach_group');
const View = require('../proof_conn_reach_group_view');

const runtime = Certificate;

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows));
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert(Core.validTarget(board.target, N * N));
  assert.equal(facts[board.target.cell], -1);
  const clues = (board.evidence || []).filter(item => item.kind === 'clue')
    .map(({cell, value}) => ({cell, value}));
  assert.deepEqual(clues, board.clues);
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues, false, false, false), null);
  const total = (board.evidence || []).find(item => item.kind === 'total')?.value ?? null;
  const conn = (board.evidence || []).some(item => item.kind === 'conn');
  return { N, n: N*N, rows: board.rows.slice(), facts, clues,
    evidence: structuredClone(board.evidence || []),
    adj: Core.buildAdj(N), conn, total, target: {...board.target}, version: 2 };
}

function inspectAndCommit(ctx, state, step) {
  const effect = runtime.inspectOperator(ctx, state, step);
  return effect ? State.commitChecked(state, effect) : null;
}

function search(ctx, initial = ctx.facts, target = ctx.target) {
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(ctx.N, ctx.rows)),
    '默认入口必须从原盘状态开始，不预先注入来源或定格');
  return Prover.proveHint({
    N: ctx.N, rows: ctx.rows.slice(), target: {...target},
    evidence: structuredClone(ctx.evidence || []),
  });
}

function checkFixture(board) {
  const ctx = context(board);
  assert(Number.isInteger(ctx.total), '样例需要总雷数证据');
  const flags = ctx.facts.flatMap((value, cell) => value === 1 ? [cell] : []);
  assert(Array.isArray(board.fullMines) && board.fullMines.length === ctx.total,
    '完整布局的雷数与总雷数不符');
  const mines = new Set(board.fullMines);
  assert.equal(mines.size, ctx.total);
  for (const flag of flags) assert(mines.has(flag), '完整布局遗漏已知旗 ' + flag);
  for (const cell of mines) assert(ctx.facts[cell] !== 0, '完整布局把已知安全格设成雷：' + cell);
  for (const clue of ctx.clues) {
    assert.equal(ctx.adj[clue.cell].filter(cell => mines.has(cell)).length, clue.value,
      '完整布局与授权线索不符');
  }
  const vertices = new Set([...flags, ...mines]);
  const first = mines.values().next().value;
  const seen = new Set([first]), queue = [first];
  for (let at = 0; at < queue.length; at++) {
    for (const next of ctx.adj[queue[at]]) {
      if (!vertices.has(next) || seen.has(next)) continue;
      seen.add(next);
      queue.push(next);
    }
  }
  assert.equal(seen.size, vertices.size, '完整布局的雷没有连成一片');
  assert(!mines.has(ctx.target.cell), '完整布局中的目标不是空');
  return ctx;
}

function verifyFound(ctx, found) {
  assert(found.ok, found.error || '默认 Prover.proveHint 未完成目标');
  const proof = found.proof;
  assert.equal(proof.mode, 'direct');
  assert(proof.root?.direct, '默认入口应生成直接证明');
  assert(!proof.root.assumptions?.length);
  assert(!proof.root.imports?.length);
  assert(proof.root.steps.every(step => !step.children?.length));
  assert.deepEqual(proof.clues, ctx.clues, '只可读取本轮最小证据的线索');
  assert.deepEqual(proof.target, ctx.target);
  assert.deepEqual(proof.rows, ctx.rows);
  assert.equal(proof.conn, true);
  assert.equal(proof.total, ctx.total);
  const checked = Prover.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  assert(!checked.trace.assumptions.length);
  assert(checked.trace.steps.every(entry => !entry.children.length));
  const used = runtime.directGoalSteps(checked.trace, ctx.target);
  const names = used.map(entry => entry.step.op || entry.step.rule?.type);
  assert(names.includes(Reach.OPERATOR), '目标依赖链缺少 ' + Reach.OPERATOR + '：' + names.join(' → '));
  const link = used.find(entry => entry.step.op === Reach.OPERATOR);
  assert.equal(proof.root.steps.at(-1).op, Reach.OPERATOR,
    '原例与推广必须由共享的同一 C 算子完成目标');
  assert(link && link.step.claims.some(item => item.prop.theory === 'bool' &&
    item.prop.body.cell === ctx.target.cell && item.prop.body.val === ctx.target.value),
  '共享 C 算子须位于目标实际读取链并推出目标');
  const fact = link.premises[0]?.fact;
  assert(fact && fact.cells.includes(ctx.target.cell), '单格连接步骤没有消费含目标的格组两雷事实');
  assert(fact.side === 'exact' && fact.value === 2, '原例与推广应推出含目标格组恰有两雷');
  return { proof, checked, used, names, link, fact };
}

function replayPrefix(ctx, steps, count) {
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  for (const step of steps.slice(0, count)) {
    state = inspectAndCommit(ctx, state, step);
    assert(state, '撤关键前提前的既有步骤失效：' + (step.op || step.rule?.type));
  }
  return state;
}

function rejectKeyPreconditions(ctx, verified) {
  const steps = verified.proof.root.steps;
  const index = steps.findIndex(step => step.op === Reach.OPERATOR);
  assert(index >= 0);
  const withoutConnection = {...ctx, conn: false};
  // Rebuild and replay every prior step inside the changed context. This
  // verifies the missing theorem premise rather than a matchesContext failure.
  const before = replayPrefix(withoutConnection, steps, index);
  assert(State.matchesContext(withoutConnection, before));
  assert.equal(runtime.inspectOperator(withoutConnection, before, steps[index]), null,
    '全部前序成立但撤 [C] 后最终单格连接步骤必须拒绝');

  const withoutTotal = {...ctx, total: null};
  let prefix = State.createState(withoutTotal, ctx.facts, {scope:'root', version:2});
  let failedPrefix = false;
  for (const step of steps.slice(0,index)) {
    prefix = inspectAndCommit(withoutTotal, prefix, step);
    if (!prefix) {failedPrefix=true; break;}
  }
  assert(failedPrefix || runtime.inspectOperator(withoutTotal, prefix, steps[index]) === null);
  // Reject the actual certificate's missing premise. A different default
  // proof under the reduced evidence is allowed and needs no second search.
}

function validateAtomicBoundaries() {
  const ctx = { N: 5, n: 25, conn: true, version: 2 };
  const step = cell => ({
    kind: 'operator',
    op: Reach.OPERATOR,
    args: {},
    premises: [],
    claims: [{ id: 1, prop: Composition.bool(cell, 0) }],
    children: [],
  });
  const checked = (state, fact, cell) => Reach.check(ctx, { st: state, facts: [] }, {
    step: step(cell),
    claims: [{ id: 1, prop: Composition.bool(cell, 0) }],
    premises: [{ prop: Composition.count(fact), fact }],
  });

  // Known flags 0 and 2 are separate after G={6,12} is removed, while G-cell 6
  // touches both and target 12. The single connector exists, so 12 is not safe.
  const bridged = Array(25).fill(0);
  bridged[0] = 1; bridged[2] = 1; bridged[6] = -1; bridged[12] = -1;
  const bridgedFact = { cells: [6, 12], side: 'exact', value: 2 };
  assert.equal(checked(bridged, bridgedFact, 12), false,
    '存在同时邻接目标与全部已知雷块的单格时必须拒绝空结论');
  const bridgedView = View.analyze({ N: 5 }, bridged, bridgedFact, 12);
  assert.deepEqual(bridgedView.blocks, [[0], [2]]);
  assert.deepEqual(bridgedView.near, [6]);
  assert.deepEqual(bridgedView.common, [6]);
  assert.deepEqual(bridgedView.connectors, [6]);

  // The same two external blocks, but the two G-cells neighbouring target 12
  // touch neither block. The required intersection is empty.
  const safe = Array(25).fill(0);
  safe[0] = 1; safe[2] = 1; safe[11] = -1; safe[12] = -1; safe[13] = -1;
  const safeFact = { cells: [11, 12, 13], side: 'max', value: 2 };
  assert(checked(safe, safeFact, 12), '交集为空时目标必为空');
  const safeView = View.analyze({ N: 5 }, safe, safeFact, 12);
  assert.deepEqual(safeView.blocks, [[0], [2]]);
  assert.deepEqual(safeView.near, [11, 13]);
  assert.deepEqual(safeView.common, []);
  assert.deepEqual(safeView.connectors, []);

  // With only one unknown mine allowed in G, target 12 has no remaining G-mine
  // to serve as connector, even though cell 6 would touch both other blocks.
  assert(checked(bridged, { ...bridgedFact, side: 'exact', value: 1 }, 12),
    '上界为 1 时不存在第二颗 G 雷作连接者');

  // Opening one non-G unknown cell next to the target creates an outside
  // relaxed neighbour, so the isolated-target premise no longer holds.
  const exposed = bridged.slice();
  exposed[7] = -1;
  assert.equal(checked(exposed, bridgedFact, 12), false,
    '目标邻接放宽图外部格时不得使用本定理');

  assert.equal(checked(safe, { ...safeFact, side: 'min' }, 12), false,
    '只有下界计数不能冒充至多两雷前提');
  const noFlags = Array(25).fill(0);
  noFlags[11] = -1; noFlags[12] = -1; noFlags[13] = -1;
  assert.equal(checked(noFlags, safeFact, 12), false, '没有已知雷外部块时不能判空');
}

function plain(value) {
  return String(value).replace(/<[^>]*>/g, '');
}

function validateCards(proof, verified, fixture) {
  const rendered = View.renderTrace(proof, verified.checked.trace);
  const count = rendered.items.find(item => item.kind === 'count');
  const link = rendered.items.find(item => item.kind === 'connector');
  assert(count && link);
  assert.match(plain(count.card.title), /恰有两颗雷/);
  assert.match(plain(link.card.title), /为空/);
  assert(rendered.cards.some(card => card.opts.clueBadges.has(proof.clues[0].cell)),
    '来源或先行定格图卡缺少证据线索序号');
  assert.deepEqual(count.card.before, count.analysis.creator.before,
    '计数卡必须使用实际计数生产者之前的状态');
  assert.deepEqual(count.card.after, count.analysis.creator.before,
    '纯计数卡不能提前加入后续定格');
  for (const item of rendered.items) {
    assert.equal(item.card.scope, item.entry.scope);
    assert.equal(item.card.role, 'step');
    assert.deepEqual(item.card.before, item.entry.before);
  }
  for (const card of rendered.cards) {
    assert(card.references.groups.some(group => group.length > 1), '图卡缺少着色格组');
  }
  const targetLetter = link.card.opts.letters.get(proof.target.cell);
  assert(targetLetter, '目标格必须有单格字母');
  assert(rendered.text.includes(targetLetter + '为空'), '结论标题应使用目标格单格字母');
  assert(!/名额|容量|份雷|联立|反证|分类|假设| = |≥|≤|undefined|NaN|\u0001|\u0002/
    .test(plain(rendered.text + rendered.html)), '图卡正文含抽象术语或未替换标记');
  assert(rendered.html.includes('class="pfig"'));
  assert(rendered.html.includes('data-proof-number="1"'));
  assert(rendered.html.includes('data-proof-number="2"'));
  assert(rendered.html.includes('proof-wiki.html#c-single-connector'), '图卡缺少单格兼顾连接 Wiki 链接');
  assert(link && link.analysis.blocks.length >= 1, '缺少放宽图已知雷块分析');
  assert.deepEqual(link.analysis.connectors, [], '图卡必须直接算出单格连接交集为空');
  if (fixture.board.expectedConnectorAnalysis) {
    const expected = fixture.board.expectedConnectorAnalysis;
    assert.deepEqual(link.analysis.near, expected.near, '目标在 G 内的邻格集合不符');
    assert.deepEqual(link.analysis.common, expected.common, '同时邻接全部已知雷块的 G 格集合不符');
    assert.deepEqual(link.analysis.connectors, expected.connectors, '最终单格连接交集不符');
  }
  for (const group of [link.analysis.near, link.analysis.common, ...link.analysis.blocks]) {
    if (group.length > 1)
      assert(group.every(cell => link.card.opts.regionColors.has(cell)), '交集或已知雷块未完整着色');
  }
  assert(/没有共同格/.test(plain(link.text)), '正文应直接说明两组邻格没有共同格');
  assert(!/另一颗是|逐一|每一种|枚举/.test(plain(rendered.text)),
    '直接证明卡不得改回逐搭档枚举');
  assert(!/全部打开|翻开组外|组外.*是已知雷/.test(plain(rendered.text)));
  assert(/暂时允许.*都能经过/.test(plain(link.text)));
  return rendered;
}

function checkOrdinaryRemainder(ctx, verified) {
  const steps = verified.used.map(entry => entry.step);
  const index = steps.findIndex(step => step.op === 'count.remainder');
  if (index < 0) return;
  const initial = replayPrefix(ctx, steps, index);
  const snapshot = State.snapshot(initial);
  const proposals = [...Reach.generate(ctx, snapshot, {target:ctx.target})];
  const remainder = proposals.find(item => item.steps[0].op === 'count.remainder');
  assert(remainder && remainder.steps.length === 1, '只提议一个所需中间事实');
  const checked = inspectAndCommit(ctx, initial, remainder.steps[0]);
  assert(checked, '余组必须经公共 count.remainder 校验');
  assert([...Reach.generate(ctx, State.snapshot(checked), {target:ctx.target})]
    .some(item => item.steps.length === 1 && item.steps[0].op === Reach.OPERATOR),
  '发布余组后由下一次普通队列生成目标步骤');
  const foreign = structuredClone(snapshot);
  foreign.facts.forEach(fact => {fact.scope = 'other';});
  assert(![...Reach.generate(ctx, foreign, {target:ctx.target})]
    .some(item => item.steps[0].op === 'count.remainder'), '不得跨作用域拼两个计数');
}

function checkCountCardDoesNotLeak(ctx, verified) {
  // A locally valid geometric step cannot authorize extra facts in a supplied
  // whole-proof trace. Reject the changed trace, then check the real count
  // card against the canonical source state.
  const trace = structuredClone(verified.checked.trace);
  const link = trace.steps.find(entry => entry.step.op === Reach.OPERATOR);
  const later = verified.fact.cells.find(cell => cell !== ctx.target.cell);
  link.before[later] = 0;
  link.after[later] = 0;
  const checked = Reach.check(ctx, {st:link.before}, {
    step:link.step, claims:link.step.claims, premises:link.premises,
  });
  assert(checked);
  link.reads = checked.reads;
  assert.throws(() => View.renderTrace(verified.proof, trace),
    /传入轨迹不是公共完整重放/,
    '未经整条证书推出的后置空格不能加入 supplied trace');
  const rendered = View.renderTrace(verified.proof, verified.checked.trace);
  const count = rendered.items.find(item => item.kind === 'count');
  assert.equal(count.card.before[later], -1);
  assert.equal(count.card.after[later], -1);
}

function validateWikiExample() {
  const rows = ['F?F?', '?.??', '.???', '.???'];
  const st = Array.from(Core.parseRows(4, rows));
  const fact = {cells:[5,8,12], side:'max', value:2};
  const ctx = {N:4, n:16, conn:true};
  const prop = Composition.bool(12,0);
  assert(Reach.check(ctx, {st}, {
    step:{args:{},children:[]}, claims:[{id:1,prop}],
    premises:[{prop:Composition.count(fact),fact}],
  }), 'Wiki 蓝组上界示例必须通过同一独立数学检查器');
  const info = View.analyze(ctx, st, fact, 12);
  assert.deepEqual(info.blocks, [[0],[2]]);
  assert.deepEqual(info.near, [8]);
  assert.deepEqual(info.common, [5]);
  assert.deepEqual(info.connectors, []);
  for (const mines of [[0,2,5], [0,2,5,8]]) {
    assert(mines.every(cell => st[cell] !== 0));
    assert(mines.filter(cell=>fact.cells.includes(cell)).length<=2);
    const seen = new Set([0]), queue = [0], adj = Core.buildAdj(4);
    for (let at=0;at<queue.length;at++) for (const cell of mines)
      if (!seen.has(cell) && adj[queue[at]].includes(cell)) {seen.add(cell);queue.push(cell);}
    assert.equal(seen.size,mines.length);
  }
  const html = fs.readFileSync(path.join(__dirname,
    '../../docs/c-single-connector-wiki-fragment.html'), 'utf8');
  assert(html.includes('href="#c-single-connector"'));
  assert(html.includes('id="c-single-connector"'));
  assert.equal((html.match(/class="csc-cell /g)||[]).length,32);
  assert(html.includes('csc-derived-safe csc-target" data-cell="12"'));
  assert(/此前已知.*至多有两颗雷/.test(html));
}

function runDefault(ctx, initial, target, fixture = {board:ctx}) {
  assert.deepEqual(target, ctx.target);
  const found = search(ctx, initial, target);
  const verified = verifyFound(ctx, found);
  const rendered = validateCards(verified.proof, verified, fixture);
  checkOrdinaryRemainder(ctx, verified);
  checkCountCardDoesNotLeak(ctx, verified);
  rejectKeyPreconditions(ctx, verified);
  return { ctx, found, verified, rendered };
}

function find(ctx, initial, target) {
  return runDefault(ctx, initial, target).verified.proof.root;
}

function runCase(name) {
  const fixture = require(path.join(__dirname, name + '.js'));
  const ctx = checkFixture(fixture.board);
  return runDefault(ctx, ctx.facts, ctx.target, fixture);
}

function main(names) {
  validateAtomicBoundaries();
  validateWikiExample();
  const selected = names.length ? names : ['c6-7160-r19', 'c6-7160-r19-promoted'];
  for (const name of selected) {
    const result = runCase(name);
    const fact = result.verified.fact;
    console.log('PASS ' + name + ' · 默认 Prover.proveHint · ' +
      result.verified.names.join(' → ') + ' · 含目标格组恰有 ' + fact.value +
      ` 雷 · 共享 C 目标读取链 / 公共重放 / 撤 conn 前序重放通过、末步拒绝 / ${result.rendered.cards.length} 张图卡`);
  }
}

module.exports = { find, runtime, context, search, runCase, run: main };
if (require.main === module) main(process.argv.slice(2));
