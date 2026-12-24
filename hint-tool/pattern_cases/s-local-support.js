'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const Engine = require('../engine');
const Snake = require('../snake_proof');
const Local = require('../proof_snake_local');
const LocalView = require('../proof_snake_local_view');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Cases = require('../proof_cases');
const View = require('../proof_view');

const registry = Composition.createRegistry({ operators: Object.fromEntries(
  Object.entries(Local.operators).filter(([op]) => !Composition.registry.operators[op]),
) });
const runtime = Certificate.createRuntime(registry);
// Budgets restrict discovery, not either mathematical checker.
const SEARCH = Object.freeze({ ms: 3000, work: 12000, checks: 1200,
  maxStates: 16, maxDepth: 0, avoidRefutation: true });
const names = ['s-local-degree-original', 's-local-degree-promoted',
  's-local-partner-original', 's-local-partner-promoted'];

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows, false));
  assert(Core.validTarget(board.target, N * N));
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert.equal(facts[board.target.cell], -1);
  const clues = (board.clues || []).map(clue => ({ ...clue }));
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues, false, false, false), null);
  return { N, n: N * N, version: 2, rows: board.rows.slice(),
    clues, facts, adj: Core.buildAdj(N), snake: board.snake === true,
    total: null, target: { ...board.target } };
}

function search(ctx, initial, target) {
  return Cases.generateProof(ctx, Array.from(initial), target, SEARCH, runtime);
}

function replay(ctx, initial, node, target) {
  return runtime.replayNode(ctx, node, State.createState(ctx, initial),
    { type: 'goal', target }, []);
}

function find(ctx, initial, target) {
  const generated = search(ctx, initial, target);
  assert.equal(generated.status, 'proved', 'Cases.generateProof 未完成目标');
  assert(generated.node.direct);
  const checked = replay(ctx, initial, generated.node, target);
  assert.equal(checked.status, 'proved', checked.error);
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));
  return generated.node;
}

function prefix(ctx, node, index) {
  let state = State.createState(ctx, ctx.facts);
  for (const step of node.steps.slice(0, index)) {
    const effect = runtime.inspectOperator(ctx, state, step);
    assert(effect, '待测步骤之前的生产步骤必须仍成立');
    state = State.commitChecked(state, effect);
    assert(state);
  }
  return state;
}

function cards(ctx, entry) {
  const writer = View.createProofWriter(ctx);
  const original = structuredClone(entry);
  const rendered = LocalView.render(ctx, entry, { writer, number: entry.index + 1 });
  assert.equal(rendered.writer, writer);
  assert.equal(rendered.cards.length, 1);
  const { analysis: info, card } = rendered.items[0];
  assert.deepEqual(info.before, entry.before);
  assert.deepEqual(card.after, entry.after);
  assert.deepEqual(info.conclusions, entry.step.claims.map(claim => claim.prop.body));
  assert.deepEqual([...card.opts.newCells].sort((a, b) => a - b), info.cells);
  assert(card.opts.letters.has(ctx.target.cell), '目标格必须有单独字母');
  assert(card.opts.letters.has(info.mine), '单格雷必须使用字母');
  assert.deepEqual(card.references.clues, [], 'S 局部图卡不能额外读取数字线索');
  if (info.cells.length > 1) {
    assert(info.cells.every(cell => card.opts.regionColors.get(cell) === 'blue'));
    assert(info.partners.every(cell => card.opts.regionColors.get(cell) === 'orange'));
  }
  for (let cell = 0; cell < entry.before.length; cell++) {
    if (!info.cells.includes(cell)) assert.equal(card.after[cell], entry.before[cell]);
  }
  assert.deepEqual(entry, original, '展示适配器不得改动重放记录或 claims');
  assert.equal(LocalView.text(ctx, entry), rendered.text);
  assert.equal(LocalView.html(ctx, [entry]), rendered.html);
  assert.deepEqual(LocalView.render(ctx, { steps: [entry] }).cards, rendered.cards);
  const plain = value => String(value).replace(/<[^>]*>/g, '');
  assert.match(plain(card.title), info.val === 0 ? /为空/ : /是雷/);
  assert.match(plain(card.text), /\[S\]/);
  assert(!/反证|假设|分类|枚举|名额|容量|总雷|联立|undefined|NaN|\u0001|\u0002/
    .test(plain(rendered.text + rendered.html)));
  if (info.cells.length > 1)
    assert(rendered.text.includes(card.opts.letters.get(ctx.target.cell) + '为空'));

  for (const mutate of [
    item => { item.before[info.mine] = 0; },
    item => { item.before[ctx.target.cell] = info.val; },
    item => { item.after[ctx.target.cell] = 1 - info.val; },
    item => { item.after[info.mine] = 0; },
    item => { item.step.claims[0].prop.body.val = 1 - info.val; },
    item => { item.step.claims.pop(); },
    item => { item.reads = []; },
  ]) {
    const forged = structuredClone(entry);
    mutate(forged);
    assert.throws(() => LocalView.render(ctx, forged), /S 局部图卡/);
  }
  const otherKnown = ctx.facts.findIndex((val, cell) => val !== -1 && cell !== info.mine);
  const changed = structuredClone(entry);
  changed.before[otherKnown] = -1;
  assert.throws(() => LocalView.inspect(ctx, changed), /改变了盘面已知事实/);
  assert.throws(() => LocalView.card({ ...ctx, snake: false }, entry), /S 局部图卡/);
  assert.equal(LocalView.inspect(ctx, { step: { op: 'unrelated' } }), null);
  assert.equal(LocalView.card(ctx, { step: { op: 'unrelated' } }), null);
  return { title: plain(card.title), text: plain(card.text) };
}

function checkPattern(pattern) {
  const ctx = context(pattern.board);
  const root = pattern.find(ctx, ctx.facts, ctx.target);
  const checked = replay(ctx, ctx.facts, root, ctx.target);
  assert.equal(checked.status, 'proved', checked.error);
  const used = runtime.directGoalSteps(checked.trace, ctx.target);
  const atom = used.find(entry => entry.step.op === pattern.op);
  assert(atom, '目标依赖链必须包含所测 S 原子');
  assert.equal(atom.step.args.mine, pattern.mine);
  assert.equal(atom.step.premises.length, 0);
  assert(atom.step.claims.every(({ prop }) => prop.theory === 'bool'));
  assert.equal(atom.before[ctx.target.cell], -1);
  assert.equal(atom.after[ctx.target.cell], ctx.target.value);

  // Compare the actual production proposal with the existing local relation.
  const existingType = pattern.op === Local.DEGREE_SAFE
    ? 'snake-degree-cap-safe' : 'snake-partner-mine';
  const existing = Snake.findDirectSteps(atom.before, ctx.N, [], ctx.target)
    .find(step => step.rule.type === existingType && step.rule.mine === pattern.mine);
  assert(existing);
  assert.deepEqual(atom.step.claims.map(({ prop }) => prop.body),
    existing.conclusions.slice().sort((a, b) => a.cell - b.cell));

  const state = prefix(ctx, root, atom.index);
  assert(runtime.inspectOperator(ctx, state, atom.step));
  const withoutSnake = { ...ctx, snake: false };
  const ruleState = prefix(withoutSnake, root, atom.index);
  assert.equal(runtime.inspectOperator(withoutSnake, ruleState, atom.step), null,
    '撤 [S] 后数学 checker 必须拒绝');

  // Remove the cited central known mine. Earlier ordinary steps remain valid
  // on the representative original boards, and the local step must fail.
  if (!pattern.derived) {
    const info = Local.analyze(ctx, State.snapshot(state), pattern.op, pattern.mine);
    const crucial = [pattern.mine, ...info.partners];
    for (const cell of crucial) {
      const rows = ctx.rows.slice(), r = Math.floor(cell / ctx.N), c = cell % ctx.N;
      rows[r] = rows[r].slice(0, c) + '.' + rows[r].slice(c + 1);
      const removed = context({ ...pattern.board, rows });
      const before = prefix(removed, root, atom.index);
      assert.equal(runtime.inspectOperator(removed, before, atom.step), null,
        '撤关键已知雷后数学 checker 必须拒绝');
    }
  }

  // Wrong value, missing/extra claims, malformed anchor and explicit
  // premises are not an alternative way to certify this atom.
  for (const mutate of [
    step => { step.claims[0].prop.body.val = 1 - step.claims[0].prop.body.val; },
    step => { step.claims.push(structuredClone(step.claims[0])); },
    step => { step.claims.pop(); },
    step => { step.args.mine = -1; },
    step => { step.premises.push({ kind: 'cell', cell: pattern.mine, val: 1 }); },
  ]) {
    const forged = structuredClone(atom.step);
    mutate(forged);
    assert.equal(runtime.inspectOperator(ctx, state, forged), null);
  }

  if (pattern.derived) {
    const { cell, val, clue } = pattern.derived;
    assert.equal(ctx.facts[cell], -1);
    const ordinary = used.find(entry => entry.index < atom.index &&
      entry.before[cell] === -1 && entry.after[cell] === val);
    assert(ordinary, '生产搜索必须先由普通计数定出关键邻格');
    assert.notEqual(ordinary.step.op, pattern.op);
    assert(atom.reads.some(read => read.cell === cell && read.val === val),
      'S 原子的实际读取链必须包含已推导的关键邻格');
    assert.equal(atom.before[cell], val);
    assert(used.some(entry => entry.step.rule?.clue?.cell === clue ||
      entry.refs.some(ref => ref.kind === 'clue' && ref.cell === clue)),
      '目标依赖链必须使用授权普通线索');

    const reduced = { ...ctx, clues: ctx.clues.filter(item => item.cell !== clue) };
    const old = replay(reduced, reduced.facts, root, reduced.target);
    assert.equal(old.status, 'open', '撤线索后原生产链必须被公共重放拒绝');
    assert.notEqual(search(reduced, reduced.facts, reduced.target).status, 'proved',
      '撤线索后同一生产搜索不能重新推出目标');
    const missing = State.snapshot(state);
    missing.st[cell] = -1;
    assert.equal(Local.operators[pattern.op].check(ctx, missing, {
      step: atom.step, claims: atom.step.claims, premises: [],
    }), false, '缺少已推导的关键邻格时 S checker 必须拒绝');
  }

  // Poisoning a total property is safe here because these pure functions
  // only read snake, N and the current checked cells.
  const noTotal = new Proxy(ctx, { get(object, key) {
    assert.notEqual(key, 'total', 'S 原子不得读取未知或未授权总雷数');
    return object[key];
  } });
  const snapshot = State.snapshot(state);
  assert(Local.operators[pattern.op].check(noTotal, snapshot, {
    step: atom.step, claims: atom.step.claims, premises: [],
  }));
  assert([...Local.operators[pattern.op].generate(noTotal, snapshot,
    { type: 'goal', target: ctx.target })].length > 0);
  const card = cards(ctx, atom);
  return { ops: used.map(entry => entry.step.op || entry.step.rule?.type), card };
}

function checkPartialAndBoundaries() {
  // An unrelated unpaired flag still has unknown partners. The legacy
  // verifyStep's post-inspectSnake rejects this partial board at degree 0;
  // the new independent checker accepts the valid local conclusion.
  const ctx = context({ rows: ['F..', '??.', '..F'], snake: true,
    clues: [], target: { cell: 1, value: 1 } });
  const root = find(ctx, ctx.facts, ctx.target);
  const checked = replay(ctx, ctx.facts, root, ctx.target);
  const entry = runtime.directGoalSteps(checked.trace, ctx.target)
    .find(item => item.step.op === Local.ONLY_PARTNER && item.step.args.mine === 0);
  assert(entry);
  const old = Snake.findDirectSteps(entry.before, ctx.N, [], ctx.target)
    .find(step => step.rule.type === 'snake-partner-mine' && step.rule.mine === 0);
  assert.equal(Snake.verifyStep(entry.before, ctx.N, [], old), 'produces-bad-degree');

  const one = { snake: true, N: 1 };
  assert.equal(Local.analyze(one, { version: 2, st: [1] }, Local.ONLY_PARTNER, 0), null);
  assert.equal(Local.analyze(one, { version: 2, st: [1] }, Local.DEGREE_SAFE, 0), null);
  const branch = { snake: true, N: 3 };
  assert.equal(Local.analyze(branch, { version: 2, st: [0, 1, 0, 1, 1, 1, 0, -1, 0] },
    Local.DEGREE_SAFE, 4), null, '已有三个雷邻不符合恰两个的原子前提');
  assert.equal(Local.analyze(branch, { version: 1, st: [0, 1, 0, 1, 1, -1, 0, -1, 0] },
    Local.DEGREE_SAFE, 4), null, '不接受 v1');

  // Browser UMD keeps the production module's dependency boundary exact.
  const browser = { self: { HintEngine: Engine, HintSnakeProof: Snake } };
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_snake_local'), 'utf8'), browser);
  assert.equal(typeof browser.self.HintProofSnakeLocal.operators[Local.ONLY_PARTNER].check, 'function');
  browser.self.HintProofView = View;
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_snake_local_view'), 'utf8'), browser);
  assert(browser.self.HintProofSnakeLocalView.handles(Local.ONLY_PARTNER));
  assert(browser.self.HintProofSnakeLocalView.handles(Local.DEGREE_SAFE));
}

function main(args) {
  checkPartialAndBoundaries();
  for (const name of args.length ? args : names) {
    assert(names.includes(name), '未知 s-local 样例');
    const result = checkPattern(require('./' + name));
    console.log('PASS ' + name + ' · ' + result.ops.join(' → ') + ' · ' + result.card.title);
  }
  console.log('PASS S 局部拒绝检查、partial degree 0、UMD 与边界');
}

module.exports = { context, find, checkPattern, runtime, SEARCH };
if (require.main === module) main(process.argv.slice(2));
