'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const Wall2 = require('../wall2_core');
const Simple = require('../proof_wall2_simple');
const Cards = require('../proof_wall2_simple_view');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Cases = require('../proof_cases');

// This sidecar registry authorizes only these two new P operators, while
// retaining the public property theories. It cannot consume a P number as an
// ordinary clue through a default bridge that the parent has not wired yet.
// No property theory is added by this module. Reuse public theories without
// registering the operators twice if the parent wires them during our task.
const extended = Composition.createRegistry();
const registry = Object.freeze({ ...extended, operators: Simple.operators });
const runtime = Certificate.createRuntime(registry);
const SEARCH = Object.freeze({ ms: 3000, work: 12000, checks: 1200,
  maxStates: 16, maxDepth: 0, avoidRefutation: true });
const names = ['p-simple-zero-original', 'p-simple-zero-promoted',
  'p-simple-odd-arc-original', 'p-simple-odd-arc-promoted'];
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const plain = value => String(value).replace(/<[^>]*>/g, '');

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows));
  assert(Core.validTarget(board.target, N * N));
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert.equal(facts[board.target.cell], -1);
  return { N, n: N * N, rows: board.rows.slice(), p: board.p === true,
    clues: structuredClone(board.clues), facts, adj: Core.buildAdj(N),
    target: { ...board.target }, version: 2 };
}
function replay(ctx, initial, node, target) {
  return runtime.replayNode(ctx, node, State.createState(ctx, initial),
    { type: 'goal', target }, []);
}
function find(ctx, initial, target) {
  const generated = Cases.generateProof(ctx, Array.from(initial), target, SEARCH, runtime);
  assert.equal(generated.status, 'proved', 'custom registry 的 Cases.generateProof 未找到证明');
  assert(generated.node.direct);
  const checked = replay(ctx, initial, generated.node, target);
  assert.equal(checked.status, 'proved', checked.error);
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));
  return generated.node;
}
function prefix(ctx, initial, node, index) {
  let state = State.createState(ctx, initial);
  for (const step of node.steps.slice(0, index)) {
    const effect = runtime.inspectOperator(ctx, state, step);
    assert(effect, '待测步骤之前的生产步骤必须仍然成立');
    state = State.commitChecked(state, effect);
    assert(state);
  }
  return state;
}
function rejected(ctx, initial, root, atom, message) {
  const state = prefix(ctx, initial, root, atom.index);
  assert.equal(runtime.inspectOperator(ctx, state, atom.step), null, message);
  assert.equal(replay(ctx, initial, root, ctx.target).status, 'open', message);
}
function checkCard(ctx, checked, atom) {
  const result = Cards.render(ctx, checked.trace);
  assert.equal(result.cards.length, 1);
  const built = result.items[0], card = built.card;
  assert.match(plain(card.title), /为空|是雷/);
  assert(!/范式|证明方法|计数|？|\?/.test(plain(card.title)));
  assert.match(result.text, /\[P\]/);
  assert(!/名额|容量|份雷计数|反证|假设|分类|枚举|联立|undefined|NaN/.test(result.text));
  assert(card.opts.letters.has(ctx.target.cell), '目标要单列字母');
  assert(card.opts.clueBadges.has(atom.step.args.clue.cell), '授权线索要编号');
  assert.deepEqual(card.after, atom.after, '原生小图显示本步推得的雷空');
  const info = built.analysis;
  const group = info.op === Simple.ZERO_SAFE ? info.unknown : info.arc;
  if (group.length > 1) {
    for (const cell of group) assert(card.opts.regionColors.has(cell), '推理格组要着色');
  }
  if (info.op === Simple.ODD_ARC_FILL) {
    for (const cell of info.arc) assert(card.opts.letters.has(cell), '沿弧次序使用单格字母');
    assert.match(result.text, /两端不会接成一圈/);
    assert.match(result.text, /每组至少有一颗雷/);
    assert.match(result.text, /相邻两组之间至少有一个空格/);
    assert.match(result.text, /雷、空依次交替/);
  }
  assert.match(result.html, /class="pfig"/);
  assert.match(result.html, /pbadge/);
  assert.match(result.html, /target/);
  assert(!/undefined|NaN/.test(result.html));
  const corrupted = structuredClone(atom);
  corrupted.after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => Cards.render(ctx, corrupted), /P 图卡校验失败/);
  const missingRead = structuredClone(atom);
  missingRead.reads.pop();
  assert.throws(() => Cards.render(ctx, missingRead), /读取记录/);
  assert.throws(() => Cards.render({ ...ctx, p: false }, atom), /P 图卡校验失败/);
  return { title: plain(card.title), text: result.text };
}
function checkPattern(pattern) {
  const ctx = context(pattern.board);
  const root = pattern.find(ctx, ctx.facts, ctx.target);
  const checked = replay(ctx, ctx.facts, root, ctx.target);
  assert.equal(checked.status, 'proved', checked.error);
  const used = runtime.directGoalSteps(checked.trace, ctx.target);
  const atom = used.find(entry => entry.step.op === pattern.op);
  assert(atom, '目标读取链必须包含所测 P 原子');
  assert.equal(atom.step.args.clue.cell, ctx.clues[0].cell);
  assert.equal(atom.step.args.clue.value, ctx.clues[0].value);
  assert.equal(atom.step.premises.length, 0);
  assert.equal(atom.before[ctx.target.cell], -1);
  assert.equal(atom.after[ctx.target.cell], ctx.target.value);
  assert.deepEqual(atom.step.claims.map(c => c.prop.body), pattern.expected);
  const state = prefix(ctx, ctx.facts, root, atom.index);
  const snapshot = State.snapshot(state);
  const info = Simple.analyze(ctx, snapshot, atom.step.args.clue);
  assert(info);
  if (pattern.arc) {
    assert.deepEqual(info.arc, pattern.arc);
    assert.equal(info.arc.length, 2 * info.clue.value - 1);
    for (const cell of pattern.arc) assert(atom.reads.some(r => r.cell === cell && r.val === -1));
  }
  const reads = [ctx.clues[0].cell, ...Wall2.ring(ctx.N, ctx.clues[0].cell).filter(c => c >= 0)];
  assert.deepEqual(atom.reads.map(r => r.cell), [...new Set(reads)].sort((a, b) => a - b));

  rejected({ ...ctx, p: false }, ctx.facts, root, atom, '缺少 P 规则必须拒绝');
  rejected({ ...ctx, clues: [] }, ctx.facts, root, atom, '缺少授权线索必须拒绝');
  rejected({ ...ctx, clues: [ctx.clues[0], { ...ctx.clues[0] }] }, ctx.facts,
    root, atom, '重复授权线索必须拒绝');
  rejected({ ...ctx, clues: [{ ...ctx.clues[0], value: (ctx.clues[0].value + 1) % 5 }] },
    ctx.facts, root, atom, '授权值不匹配必须拒绝');
  const wrongRows = ctx.rows.slice();
  const clueCell = ctx.clues[0].cell, rr = Math.floor(clueCell / ctx.N), cc = clueCell % ctx.N;
  const row = [...wrongRows[rr]];
  row[cc] = String((ctx.clues[0].value + 1) % 5);
  wrongRows[rr] = row.join('');
  rejected({ ...ctx, rows: wrongRows }, ctx.facts, root, atom, '数字与授权值不匹配必须拒绝');
  const unsafeClue = ctx.facts.slice();
  unsafeClue[clueCell] = -1;
  rejected(ctx, unsafeClue, root, atom, '线索本身未确定安全时必须拒绝');
  const knownMine = ctx.facts.slice();
  knownMine[info.unknown[0]] = 1;
  rejected(ctx, knownMine, root, atom, '环上已有雷不符合两个原子的前提');
  const badClaim = structuredClone(atom.step);
  badClaim.claims[0].prop.body.val = 1 - badClaim.claims[0].prop.body.val;
  assert.equal(runtime.inspectOperator(ctx, state, badClaim), null, '逐格雷空声明不得改写');
  const repeated = structuredClone(atom.step);
  repeated.claims.push({ ...structuredClone(repeated.claims[0]),
    id: repeated.claims.at(-1).id + 1 });
  assert.equal(runtime.inspectOperator(ctx, state, repeated), null, '重复格子声明必须拒绝');

  if (pattern.weaken !== undefined) {
    const weakened = ctx.facts.slice();
    assert.equal(weakened[pattern.weaken], 0);
    weakened[pattern.weaken] = -1;
    const weaker = { ...ctx, rows: ctx.rows.slice() };
    const wr = Math.floor(pattern.weaken / ctx.N), wc = pattern.weaken % ctx.N;
    const weakerRow = [...weaker.rows[wr]];
    weakerRow[wc] = '.';
    weaker.rows[wr] = weakerRow.join('');
    rejected(weaker, weakened, root, atom, '撤去截断弧的已知空格，弧长变偶必须拒绝旧声明');
    const changedValue = { ...ctx, rows: ctx.rows.slice(),
      clues: [{ ...ctx.clues[0], value: ctx.clues[0].value - 1 }] };
    const changedRow = [...changedValue.rows[rr]];
    changedRow[cc] = String(changedValue.clues[0].value);
    changedValue.rows[rr] = changedRow.join('');
    const sameArgs = structuredClone(atom.step);
    sameArgs.args.clue.value--;
    assert.equal(runtime.inspectOperator(changedValue,
      State.createState(changedValue, changedValue.facts), sameArgs), null,
    '读数改变时，原长度弧不能维持交替结论');
    if (pattern.arc.length === 5) {
      const shorter = { ...ctx, rows: ctx.rows.slice(), facts: ctx.facts.slice() };
      const far = pattern.arc.at(-1), fr = Math.floor(far / ctx.N), fc = far % ctx.N;
      const farRow = [...shorter.rows[fr]];
      farRow[fc] = '?';
      shorter.rows[fr] = farRow.join('');
      shorter.facts[far] = 0;
      const targetOnly = structuredClone(atom.step);
      targetOnly.claims = targetOnly.claims.filter(c => c.prop.body.cell === ctx.target.cell);
      targetOnly.claims[0].id = 1;
      assert.equal(runtime.inspectOperator(shorter,
        State.createState(shorter, shorter.facts), targetOnly), null,
      '推广盘远端未知格参与五格弧推导，移除后连目标单格声明也必须拒绝');
    }
  } else {
    // Same unknown cells with a nonzero authorized source cannot justify
    // zero-safe, even if the different reading has another direct theorem.
    const nonzero = { ...ctx, rows: ctx.rows.slice(), clues: [{ cell: clueCell, value: 1 }] };
    const digit = [...nonzero.rows[rr]];
    digit[cc] = '1';
    nonzero.rows[rr] = digit.join('');
    const sameArgs = structuredClone(atom.step);
    sameArgs.args.clue.value = 1;
    assert.equal(runtime.inspectOperator(nonzero,
      State.createState(nonzero, nonzero.facts), sameArgs), null, '非零读数不能使用 zero-safe');
  }

  const noTotal = new Proxy(ctx, { get(object, key) {
    assert.notEqual(key, 'total', 'P 原子不得读取总雷数');
    assert.notEqual(key, 'adj', 'P 原子须重算环，不能信任 supplied adjacency');
    return object[key];
  } });
  assert(Simple.check(noTotal, snapshot, { step: atom.step, claims: atom.step.claims, premises: [] }));
  assert([...Simple.generate(noTotal, snapshot)].some(step => step.op === pattern.op));
  const result = checkCard(ctx, checked, atom);
  return { ops: used.map(entry => entry.step.op), ...result };
}
function boundaries() {
  // A clockwise arc may cross slot 7->0. Also exercise the single-cell
  // odd arc as a mine goal, rather than only safe goals in the two fixtures.
  for (const [board, expectedArc] of [
    [{ rows: ['..?', '.2?', '???'], p: true, clues: [{ cell: 4, value: 2 }],
      target: { cell: 0, value: 0 } }, [3, 0, 1]],
    [{ rows: ['?1', '?.'], p: true, clues: [{ cell: 1, value: 1 }],
      target: { cell: 3, value: 1 } }, [3]],
  ]) {
    const q = context(board);
    const found = find(q, q.facts, q.target);
    const checked = replay(q, q.facts, found, q.target);
    const entry = runtime.directGoalSteps(checked.trace, q.target)
      .find(item => item.step.op === Simple.ODD_ARC_FILL);
    assert(entry);
    assert.deepEqual(Simple.analyze(q, { st: entry.before, version: 2 }, q.clues[0]).arc, expectedArc);
    const rendered = Cards.render(q, checked.trace);
    assert.equal(rendered.cards[0].after[q.target.cell], q.target.value);
    assert.match(plain(rendered.cards[0].title), q.target.value ? /是雷/ : /为空/);
  }
  const original = require('./p-simple-odd-arc-original');
  const ctx = context(original.board);
  const root = find(ctx, ctx.facts, ctx.target);
  const checked = replay(ctx, ctx.facts, root, ctx.target);
  const atom = runtime.directGoalSteps(checked.trace, ctx.target)[0];
  const fullRing = ctx.facts.map((val, cell) => cell === 4 ? 0 : -1);
  rejected({ ...ctx, rows: ['...', '.2.', '...'] }, fullRing,
    root, atom, '整环未定时没有开放弧，必须拒绝');
  const separated = context({ rows: ['.?.', '?2?', '??.'], p: true,
    clues: [{ cell: 4, value: 2 }], target: { cell: 0, value: 1 } });
  assert.deepEqual(Simple.analyze(separated, State.snapshot(State.createState(separated, separated.facts)),
    separated.clues[0]).oddClaims, [], '多个分开的未知弧不能拼成一条开放弧');

  // A subset of zero's unknown cells is a legitimate conclusion.
  const zero = context(require('./p-simple-zero-promoted').board);
  const zeroState = State.createState(zero, zero.facts);
  const zeroStep = [...Simple.generate(zero, State.snapshot(zeroState))][0];
  zeroStep.claims = zeroStep.claims.filter(c => c.prop.body.cell === zero.target.cell);
  zeroStep.claims[0].id = 1;
  assert(runtime.inspectOperator(zero, zeroState, zeroStep));
  for (const flag of ['e', 'multi', 'liar', 'wall', 'cancellation', 'cross'])
    assert.equal(Simple.analyze({ ...ctx, [flag]: true },
      State.snapshot(State.createState(ctx, ctx.facts)), ctx.clues[0]), null);
  const allSafe = { ...zero, facts: zero.facts.map(v => v === -1 ? 0 : v) };
  assert.equal([...Simple.generate(allSafe, State.snapshot(State.createState(allSafe, allSafe.facts)))].length, 0);
  assert.equal(Simple.analyze(ctx, { st: ctx.facts, version: 1 }, ctx.clues[0]), null);

  // A proposal outside the source ring cannot acquire a valid bool claim.
  const promoted = require('./p-simple-odd-arc-promoted').board;
  const outside = context({ ...promoted, rows: ['....', ...promoted.rows.slice(1)] });
  const outsideState = State.createState(outside, outside.facts);
  const outsideStep = [...Simple.generate(outside, State.snapshot(outsideState))][0];
  outsideStep.claims = [{ id: 1, prop: { theory: 'bool', body: { cell: 3, val: 0 } } }];
  assert.equal(runtime.inspectOperator(outside, outsideState, outsideStep), null);

  // UMD uses only core ring geometry. Domain/enumeration are not available.
  const browser = { self: { HintWall2Core: { ring: Wall2.ring } } };
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_wall2_simple'), 'utf8'), browser);
  assert.equal(typeof browser.self.HintProofWall2Simple.check, 'function');
  assert(browser.self.HintProofWall2Simple.check(ctx, { st: ctx.facts, version: 2 },
    { step: atom.step, claims: atom.step.claims, premises: [] }));
  browser.self.HintProofCore = Core;
  browser.self.HintProofView = require('../proof_view');
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_wall2_simple_view'), 'utf8'), browser);
  assert.match(browser.self.HintProofWall2SimpleView.render(ctx, atom).text, /雷、空依次交替/);
}
function main(args) {
  boundaries();
  for (const name of args.length ? args : names) {
    assert(names.includes(name), '未知 p-simple 样例');
    const result = checkPattern(require('./' + name));
    console.log('PASS ' + name + ' · ' + result.ops.join(' → ') + ' · ' + result.title);
  }
  console.log('PASS P 授权、逐格声明、关键空格撤销、开放弧、图卡与 UMD 拒绝检查');
}
module.exports = { context, find, checkPattern, runtime, registry, SEARCH };
if (require.main === module) main(process.argv.slice(2));
