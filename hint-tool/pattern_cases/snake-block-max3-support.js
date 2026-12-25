'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const registeredBeforeImport = Composition.registry.operators['count.snake-block-max3'];
const Block = require('../proof_snake_block_count');
const Certificate = require('../proof_certificate');
const Operators = require('../proof_operators');
const Snake = require('../snake_proof');
const Original = require('./snake-block-max3-original');
const Promoted = require('./snake-block-max3-promoted');

// An isolated test registry. It is never assigned to the production registry.
const registry = Composition.createRegistry({ operators: Block.operators });
const runtime = Certificate.createRuntime(registry);
const name = step => step.op || step.rule?.type;
const snap = State.snapshot;

function context(input) {
  const N = input.N;
  return {
    ...structuredClone(input), version: 2, n: N * N,
    facts: Array.from(Core.parseRows(N, input.rows, false)),
    clues: input.evidence.filter(e => e.kind === 'clue')
      .map(({ cell, value }) => ({ cell, value })),
    adj: Core.buildAdj(N),
  };
}

function commit(ctx, state, step) {
  const effect = runtime.inspectOperator(ctx, state, step);
  assert(effect, '公共独立重放拒绝 ' + name(step));
  const next = State.commitChecked(state, effect);
  assert(next);
  return next;
}

function findExisting(ctx, state, accepts) {
  const handle = Operators.generateOperators(ctx, state,
    { type: 'goal', target: ctx.target }, {}, registry);
  try {
    for (let turns = 0; turns < 128; turns++) {
      const result = handle.advance({ workLeft: 4096, checksLeft: 512 });
      if (result.status === 'done') break;
      if (result.status === 'candidate' && accepts(result.candidate.steps))
        return result.candidate.steps;
    }
  } finally { handle.close(); }
  assert.fail('已有生产生成入口没有给出所需的计数步骤');
}

function replay(ctx, steps, target) {
  const node = { scope: 'root', imports: [], assumptions: [], direct: true,
    steps, finish: { type: 'goal' } };
  const result = runtime.replayNode(ctx, node, State.createState(ctx, ctx.facts),
    { type: 'segment', ...(target ? { target } : {}) }, []);
  assert.equal(result.status, 'proved', result.error);
  assert.equal(result.trace.assumptions.length, 0);
  assert(result.trace.steps.every(e => e.children.length === 0));
  return result;
}

function sourcePrefix(ctx, state, kind) {
  const steps = findExisting(ctx, state, steps => steps.length === 1 &&
    name(steps[0]) === 'source' && steps[0].rule.from[0].kind === kind);
  return { steps, state: commit(ctx, state, steps[0]) };
}

function rejectAfterPrefix(input, prefix, atom, change) {
  const changed = structuredClone(input);
  change(changed);
  const ctx = context(changed);
  let state = State.createState(ctx, ctx.facts);
  for (const step of prefix) state = commit(ctx, state, step);
  assert.equal(runtime.inspectOperator(ctx, state, atom), null,
    '移除关键前提后仍接受 block 原子');
}

function checkOriginal() {
  const frozen = JSON.parse(fs.readFileSync(
    '/home/cgf/文档/GitHub/14msv-proof-scan-data/next-sp-gap-dispatch-5fd42c8.json', 'utf8'));
  assert.deepEqual(frozen.hints.find(e => e.id === Original.id).input, Original.input);
  const ctx = context(Original.input);
  const initial = State.createState(ctx, ctx.facts);
  const prefix = sourcePrefix(ctx, initial, 'total');
  const proposals = [...Block.generate(ctx, snap(prefix.state))];
  assert.deepEqual(proposals.map(step => step.args.top), Original.expectedTops);
  const differentGoal = [...Block.generate(ctx, snap(prefix.state),
    { target: { cell: 24, value: 0 } })];
  assert.deepEqual(differentGoal, proposals, '原子不能按目标删去其他有效块');
  for (const atom of proposals) {
    const cells = atom.claims[0].prop.body.cells;
    const result = replay(ctx, [...prefix.steps, atom], Composition.count({
      cells, side: 'max', value: 3,
    }));
    assert.deepEqual(result.trace.steps.at(-1).reads,
      cells.map(cell => ({ cell, val: ctx.facts[cell] })));
    assert.equal(snap(result.state).st[9], -1, '只验证 block 来源，不能宣称已证明 r9');
    const published = [...Block.generate(ctx, snap(result.state))];
    assert(!published.some(step => step.args.top === atom.args.top));
  }
  const atom = proposals[0];
  rejectAfterPrefix(Original.input, prefix.steps, atom, input => { input.snake = false; });
  // Replace its full 2x2 by a four-cell group spanning an extra row. The raw
  // total source stays valid, while the geometry claim must be rejected.
  const forged = structuredClone(atom);
  forged.claims[0].prop.body.cells = [3, 4, 8, 14];
  assert.equal(runtime.inspectOperator(ctx, prefix.state, forged), null);
  const wrongTop = structuredClone(atom);
  wrongTop.args.top = 4; // Right edge, which cannot be a 2x2 top-left.
  assert.equal(runtime.inspectOperator(ctx, prefix.state, wrongTop), null);
  return proposals.length;
}

function checkPromotion() {
  const ctx = context(Promoted.input);
  let state = State.createState(ctx, ctx.facts);
  const prefix = sourcePrefix(ctx, state, 'clue');
  state = prefix.state;
  const fill = findExisting(ctx, state, steps => steps.length === 1 &&
    name(steps[0]) === 'count-fill' &&
    steps[0].conclusions.some(a => a.cell === Promoted.derivedMine && a.val === 1));
  for (const step of fill) state = commit(ctx, state, step);
  assert.equal(snap(state).st[7], 1);
  const proposed = [...Block.generate(ctx, snap(state))];
  assert.equal(proposed.length, 1);
  const atom = proposed[0];
  assert.equal(atom.args.top, Promoted.top);
  assert.deepEqual(atom.claims[0].prop.body,
    { cells: Promoted.block, side: 'max', value: 3 });
  state = commit(ctx, state, atom);
  const reduce = findExisting(ctx, state, steps => steps.length === 1 &&
    name(steps[0]) === 'reduce-known' &&
    steps[0].bound.side === 'max' && steps[0].bound.value === 0 &&
    steps[0].bound.cells.length === 1 && steps[0].bound.cells[0] === 8);
  for (const step of reduce) state = commit(ctx, state, step);
  const tail = findExisting(ctx, state, steps => steps.length === 1 &&
    name(steps[0]) === 'count-fill' &&
    steps[0].rule.from.kind === 'bound' &&
    steps[0].rule.from.id === reduce[0].id &&
    steps[0].conclusions.some(a => a.cell === 8 && a.val === 0));
  const steps = [...prefix.steps, ...fill, atom, ...reduce, ...tail];
  const checked = replay(ctx, steps, ctx.target);
  const used = runtime.directGoalSteps(checked.trace, ctx.target);
  assert.equal(used.length, steps.length, '推广每个步骤都应在目标读取链上');
  const blockEntry = used.find(e => e.step.op === Block.OPERATOR);
  assert(blockEntry.reads.some(r => r.cell === 7 && r.val === 1));
  assert.equal(blockEntry.before[7], 1);
  assert.deepEqual(used.map(e => name(e.step)), [
    'source', 'count-fill', Block.OPERATOR, 'reduce-known', 'count-fill',
  ]);
  rejectAfterPrefix(Promoted.input, [...prefix.steps, ...fill], atom,
    input => { input.snake = false; });
  const forged = structuredClone(atom);
  forged.args.top = 3;
  assert.equal(runtime.inspectOperator(ctx,
    replay(ctx, [...prefix.steps, ...fill]).state, forged), null);
  const mineState = [0, 0, 0, 0, 1, 1, 0, 1, 0];
  assert(Snake.inspectSnake(mineState, 3).ok, '推广盘必须可满足');
  assert.equal(Core.buildAdj(3)[6].filter(c => mineState[c] === 1).length, 2);
  return used.map(e => name(e.step));
}

function checkUnknownRelationAndKnownSafe() {
  const ctx = context({ N: 3, rows: ['?FF', '?..', '???'],
    target: { cell: 4, value: 0 }, snake: true, evidence: [{ kind: 'snake' }] });
  let state = State.createState(ctx, ctx.facts);
  const atom = [...Block.generate(ctx, snap(state))][0];
  assert.deepEqual(atom.claims[0].prop.body.cells, [1, 2, 4, 5]);
  state = commit(ctx, state, atom);
  const reduce = findExisting(ctx, state, steps => steps.length === 1 &&
    name(steps[0]) === 'reduce-known' && steps[0].bound.cells.length === 2 &&
    steps[0].bound.value === 1 && steps[0].bound.side === 'max');
  const result = replay(ctx, [atom, ...reduce],
    Composition.count({ cells: [4, 5], side: 'max', value: 1 }));
  assert.equal(snap(result.state).st[4], -1);
  assert.equal(snap(result.state).st[5], -1);

  const safeSnap = snap(State.createState(ctx, ctx.facts));
  safeSnap.st[4] = 0;
  assert.equal([...Block.generate(ctx, safeSnap)].length, 0,
    '物理上界已经是3时不要重复生成');
  assert(Block.check(ctx, safeSnap,
    { step: atom, claims: atom.claims, premises: [] }),
  '物理上界已足够不应使合法block来源失效');
}

function checkIsolationAndBoundaries() {
  const ctx = { N: 6, snake: true };
  const empty = { version: 2, scope: 'root', st: Array(36).fill(-1), facts: [] };
  const deny = key => { throw Error('block 原子偷偷读取 ' + String(key)); };
  const isolated = new Proxy(ctx, { get(obj, key) {
    if (['total', 'rows', 'clues', 'adj', 'evidence'].includes(key)) return deny(key);
    return obj[key];
  } });
  const proposals = [...Block.generate(isolated, empty)];
  assert.equal(proposals.length, 25, '改变棋盘大小后仍扫描全部25个2x2');
  assert.equal([...Block.generate(isolated, empty, null, { workLimit: 2 })].length, 2);
  for (const step of proposals) assert(Block.check(isolated, empty,
    { step, claims: step.claims, premises: [] }));
  const atom = proposals.at(-1);
  assert(Block.check(isolated, empty, { step: atom, claims: atom.claims, premises: [] }),
    '生成预算不改变数学checker');
  for (const mutate of [
    step => { step.args.extra = true; },
    step => { step.args.top = -1; },
    step => { step.claims[0].prop.body.value = 2; },
    step => { step.claims[0].prop.body.side = 'min'; },
    step => { step.claims[0].prop.body.cells.pop(); },
    step => { step.claims.push(structuredClone(step.claims[0])); },
    step => { step.premises.push({ kind: 'total' }); },
    step => { step.children.push({}); },
  ]) {
    const bad = structuredClone(atom);
    mutate(bad);
    assert.equal(Block.check(isolated, empty, { step: bad, claims: bad.claims, premises: [] }), false);
  }
  const fourFlags = structuredClone(empty);
  for (const c of atom.claims[0].prop.body.cells) fourFlags.st[c] = 1;
  assert.equal(Block.check(ctx, fourFlags, { step: atom, claims: atom.claims, premises: [] }), false);
  const browser = { self: {} };
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_snake_block_count'), 'utf8'), browser);
  assert.equal(browser.self.HintProofSnakeBlockCount.OPERATOR, Block.OPERATOR);
  const umd = browser.self.HintProofSnakeBlockCount;
  assert.equal([...umd.generate(ctx, empty)].length, proposals.length);
  assert(umd.check(ctx, empty, { step: atom, claims: atom.claims, premises: [] }));
  assert.equal(Composition.registry.operators[Block.OPERATOR], registeredBeforeImport,
    '独立模块不能偷偷修改共享默认注册表');
}

function main() {
  const count = checkOriginal();
  const chain = checkPromotion();
  checkUnknownRelationAndKnownSafe();
  checkIsolationAndBoundaries();
  console.log('PASS original · ' + count + ' independent full-block count prefixes; r9 remains open');
  console.log('PASS promoted · ' + chain.join(' → '));
  console.log('PASS unknown relation / known-safe dedup / removed S and geometry / isolated UMD');
}

module.exports = { main };
if (require.main === module) main();
