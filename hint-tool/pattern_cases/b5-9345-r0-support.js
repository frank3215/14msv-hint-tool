'use strict';

/*
 * Public-entry acceptance for b.equal-line-floor.
 *
 * The parent has registered the atom in Composition and connected the leaf
 * recipe through Operators.  Both positive fixtures therefore enter the
 * real no-options Prover.proveHint production API and are replayed by the
 * public Prover.verifyProof.  Independent atom rejections and weakened-board
 * checks remain below so the mathematical boundaries are still tested.
 */
const assert = require('node:assert/strict');
const { performance } = require('node:perf_hooks');
const Engine = require('../engine.js');
const Core = require('../proof_core.js');
const State = require('../proof_state.js');
const Composition = require('../proof_composition.js');
const Certificate = require('../proof_certificate.js');
const Prover = require('../prover.js');
const Floor = require('../proof_balance_equal_line_floor.js');
const Recipes = require('../proof_balance_equal_line_floor_recipes.js');
const Original = require('./b5-9345-r0.js');
const Promoted = require('./b5-9345-r0-promoted.js');

const registry = Composition.registry;
const runtime = Certificate.createRuntime(registry);
const lastSearch = new Map();
assert.equal(typeof registry.operators?.[Floor.OPERATOR]?.check, 'function',
  '默认 Composition registry 必须已登记 b.equal-line-floor');
const refKey = ref => JSON.stringify([ref?.kind || 'prop', ref?.scope, ref?.id]);
const sameCells = (a, b) => a.length === b.length && a.every((cell, i) => cell === b[i]);
const lineCells = (N, line) => Array.from({ length: N }, (_, i) =>
  line.kind === 'row' ? line.index * N + i : i * N + line.index);

function assertFixtureEvidence(fixture) {
  const board = fixture.board;
  assert.equal(board.balance, true, fixture.id + ': 必须开启 [B]');
  assert.equal(Object.prototype.hasOwnProperty.call(board, 'total'), false,
    fixture.id + ': 不能携带未授权的总雷数');
  assert(Array.isArray(board.evidence), fixture.id + ': 缺少精确 evidence');
  const clues = board.evidence.filter(item => item?.kind === 'clue')
    .map(item => ({ cell: item.cell, value: item.value }));
  assert.deepEqual(clues, board.clues, fixture.id + ': 授权线索与 evidence 不符');
  assert.equal(board.evidence.filter(item => item?.kind === 'balance').length, 1,
    fixture.id + ': evidence 中应恰有一个 balance');
  assert(board.evidence.every(item => item?.kind === 'clue' || item?.kind === 'balance'),
    fixture.id + ': evidence 出现未支持规则');
}

function context(board) {
  const rows = board.rows.slice();
  const N = board.N || rows.length;
  assert(Core.validRows(N, rows, false), '盘面行编码无效');
  const facts = Array.from(Core.parseRows(N, rows, false));
  assert(Core.validTarget(board.target, N * N), '目标无效');
  assert.equal(facts[board.target.cell], -1, '目标格必须是未知格');
  const clues = structuredClone(board.clues || []);
  assert.equal(Core.clueEvidenceError(N, rows, facts, clues,
    false, false, false, false, false, {}), null, '线索证据与盘面不符');
  return {
    N, n: N * N, rows, facts, clues,
    adj: Core.buildAdj(N),
    balance: board.balance === true,
    total: null,
    target: { ...board.target },
    version: 2,
  };
}

function publicInput(ctx, target) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: [
      ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      ...(ctx.balance ? [{ kind: 'balance' }] : []),
    ],
  };
}

function find(fixture, ctx, initial, target) {
  assert.deepEqual(initial, ctx.facts);
  assert.deepEqual(target, ctx.target);
  const started = performance.now();
  const result = Prover.proveHint(publicInput(ctx, target));
  const ms = Math.round(performance.now() - started);
  assert.equal(result.ok, true, fixture.id + ': 无 options 的默认 P.proveHint 未找到证明：' +
    (result.error || '未知错误'));
  assert(result.proof && result.proof.mode === 'direct',
    fixture.id + ': 默认入口必须返回直接证明');
  const checked = Prover.verifyProof(structuredClone(result.proof));
  assert.equal(checked.ok, true, fixture.id + ': 默认证明未通过公共 verifyProof：' +
    (checked.errors || []).join('；'));
  assert.equal(result.proof.verified, true, fixture.id + ': P.proveHint 必须返回已校验证书');
  assert(result.proof.root?.direct === true && result.proof.root?.scope === 'root',
    fixture.id + ': 默认证明必须是根作用域的完整直接证书');
  assert(result.proof.root.steps.length <= fixture.maxSteps,
    fixture.id + ': 证明超过声明步数');
  lastSearch.set(fixture.id, {
    ms, method: result.method, verified: checked.ok,
    production: true,
  });
  return structuredClone(result.proof.root);
}

function makeProof(fixture, ctx, root) {
  return {
    version: 2,
    mode: 'direct',
    N: ctx.N,
    rows: ctx.rows.slice(),
    facts: Array.from(ctx.facts),
    clues: structuredClone(ctx.clues),
    balance: true,
    total: null,
    target: { ...ctx.target },
    root: structuredClone(root),
  };
}

function producerOf(trace, entry, ref) {
  const key = refKey(ref);
  const hits = trace.steps.filter(candidate => candidate.index < entry.index &&
    (candidate.facts || []).some(fact => refKey(fact) === key));
  assert.equal(hits.length, 1,
    '下限前提必须唯一由前面已发布的计数事实提供：' + key);
  return hits[0];
}

function checkFloor(fixture, checked, ctx) {
  const entries = checked.trace.steps.filter(entry => entry.step.op === Floor.OPERATOR);
  assert.equal(entries.length, 1, fixture.id + ': 必须实际使用一次等线下界原子');
  const entry = entries[0];
  const premise = entry.premises[0];
  assert(premise?.prop?.theory === 'count', '下限前提不是 count');
  const body = premise.fact;
  assert(body && Array.isArray(body.cells) && ['min', 'exact'].includes(body.side),
    '下限前提方向无效');
  const expected = fixture.expect.floor;
  assert.deepEqual(body.cells, expected.groupCells, fixture.id + ': 下限格组不符');
  assert.equal(body.value, expected.lower, fixture.id + ': 下界值不符');

  const cover = entry.step.args.cover;
  const line = entry.step.args.line;
  assert(Array.isArray(cover) && cover.length >= 2, '覆盖线必须为多条');
  assert(cover.every(item => item.kind === cover[0].kind), '覆盖线必须同向');
  assert.equal(new Set(cover.map(item => item.index)).size, cover.length, '覆盖线不能重复');
  const dSet = new Set(body.cells);
  const coverCells = new Set();
  for (const item of cover) {
    const cells = lineCells(ctx.N, item);
    assert(cells.some(cell => dSet.has(cell)),
      fixture.id + ': 覆盖线必须实际含有下限格组中的格');
    cells.forEach(cell => coverCells.add(cell));
  }
  assert(body.cells.every(cell => coverCells.has(cell)),
    fixture.id + ': 下限格组必须被所选覆盖线完整覆盖');
  assert.equal(cover[0].kind, expected.cover.kind);
  assert.deepEqual(cover.map(item => item.index), expected.cover.indexes,
    fixture.id + ': 实际覆盖线集合不符');
  assert.deepEqual(line, expected.line, fixture.id + ': 实际输出整线不符');

  const floor = Math.ceil(body.value / cover.length);
  assert.equal(floor, expected.floor);
  const targetLine = lineCells(ctx.N, line);
  const unknown = targetLine.filter(cell => entry.before[cell] === -1);
  const flags = targetLine.filter(cell => entry.before[cell] === 1).length;
  const claim = entry.step.claims[0].prop.body;
  assert.deepEqual(claim.cells, expected.claimCells, fixture.id + ': 下限结论格组不符');
  assert.equal(claim.side, 'min');
  assert.equal(claim.value, floor - flags);
  assert.equal(claim.value, expected.claimValue);
  assert.deepEqual(claim.cells, unknown.filter(cell => cell !== undefined));
  assert(targetLine.includes(ctx.target.cell), '整线下界必须落到目标所在行或列');
  return { entry, premise, body, floor, producer: producerOf(checked.trace, entry, premise.ref) };
}

function checkTraceEvidence(fixture, proof, result) {
  const evidence = new Map(fixture.board.evidence
    .filter(item => item.kind === 'clue')
    .map(item => [item.cell + ':' + item.value, { cell: item.cell, value: item.value }]));
  const usedClues = new Map();
  for (const entry of result.checked.trace.steps) {
    assert.equal(entry.children.length, 0, '证明不能包含未声明的分支');
    for (const premise of entry.step.premises || []) {
      if (premise.kind !== 'clue') continue;
      const key = premise.cell + ':' + premise.value;
      assert(evidence.has(key), fixture.id + ': 使用了未授权线索 ' + key);
      usedClues.set(key, evidence.get(key));
    }
    if (entry.step.op === 'count.source') {
      assert.equal(entry.step.premises.length, 1);
      const premise = entry.step.premises[0];
      assert.equal(premise.kind, 'clue');
      const key = premise.cell + ':' + premise.value;
      assert(evidence.has(key), fixture.id + ': count.source 来源不在 evidence');
      usedClues.set(key, evidence.get(key));
    }
  }
  assert.deepEqual([...usedClues.values()].sort((a, b) => a.cell - b.cell),
    fixture.board.clues.slice().sort((a, b) => a.cell - b.cell),
    fixture.id + ': 实际使用的线索必须与授权 evidence 完全一致');
  assert.deepEqual(proof.clues, fixture.board.clues);
  assert.equal(proof.total, null);
  assert.equal(proof.balance, true);
  assert.deepEqual(result.used.map(entry => entry.index),
    result.checked.trace.steps.map(entry => entry.index),
    fixture.id + ': 每个步骤都必须参与目标依赖链');
}

function checkDerivedPremise(fixture, result, info) {
  const expected = fixture.expect.floor;
  if (expected.premiseClue) {
    assert.equal(info.producer.step.op, 'count.source');
    assert.deepEqual(info.producer.step.premises, [{ kind: 'clue', ...expected.premiseClue }]);
    return;
  }
  assert.equal(info.producer.step.op, 'count.sum',
    fixture.id + ': 推广下限前提必须来自已推导 count.sum');
  assert.equal(info.producer.facts[0].content.body.value, expected.lower);
  const sourceClues = info.producer.premises.map(premise => {
    const producer = producerOf(result.checked.trace, info.producer, premise.ref);
    assert.equal(producer.step.op, 'count.source');
    return { ...producer.step.premises[0], kind: undefined };
  }).map(({ cell, value }) => ({ cell, value }))
    .sort((a, b) => a.cell - b.cell);
  assert.deepEqual(sourceClues,
    expected.derivedFromClues.slice().sort((a, b) => a.cell - b.cell));
  const bodies = info.producer.premises.map(premise => premise.fact);
  assert.equal(new Set(bodies.flatMap(body => body.cells)).size,
    bodies.reduce((sum, body) => sum + body.cells.length, 0),
    'count.sum 的两个来源格组必须互不相交');
  assert.equal(bodies.reduce((sum, body) => sum + body.value, 0), expected.lower);
}

function checkFixture(fixture) {
  assertFixtureEvidence(fixture);
  const ctx = context(fixture.board);
  const initial = ctx.facts.slice();
  const root = fixture.find(ctx, initial, ctx.target);
  const proof = makeProof(fixture, ctx, root);
  const checked = Prover.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, fixture.id + ': 公共重放失败：' +
    (checked.errors || []).join('；'));
  assert.equal(checked.trace.after[ctx.target.cell], ctx.target.value);
  assert.equal(checked.trace.assumptions.length, 0);
  assert.deepEqual(root.steps.map(step => step.op), fixture.expectedOps,
    fixture.id + ': 实际生成的算子序列不符');
  const used = runtime.directGoalSteps(checked.trace, ctx.target);
  const result = { fixture, ctx, initial, root, proof, checked, used };
  checkTraceEvidence(fixture, proof, result);
  const floor = checkFloor(fixture, checked, ctx);
  result.floor = floor;
  checkDerivedPremise(fixture, result, floor);
  const search = lastSearch.get(fixture.id);
  assert.equal(search.production, true, fixture.id + ': 正例必须由默认 P.proveHint 生成');
  assert.equal(search.verified, true, fixture.id + ': 正例必须通过公共 verifyProof');
  result.search = search;
  return result;
}

function satPossible(ctx, clues, targetValue, balance = true) {
  const constraints = clues.map(clue => ({ kind: 'clue', ...clue }));
  if (balance) constraints.push({ kind: 'balance' });
  const encoded = Engine.encodeConstraints(ctx.N, constraints);
  const solver = new Engine.SatSolver();
  for (let i = 0; i < encoded.varCount; i++) solver.newVar();
  for (const group of encoded.enc) for (const clause of group) solver.addClause(clause);
  for (let cell = 0; cell < ctx.facts.length; cell++) {
    if (ctx.facts[cell] === 1) solver.addClause([cell + 1]);
    else if (ctx.facts[cell] === 0) solver.addClause([-(cell + 1)]);
  }
  solver.addClause([targetValue ? ctx.target.cell + 1 : -(ctx.target.cell + 1)]);
  return solver.ok && solver.solve();
}

function prefixState(ctx, steps, count) {
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  assert(state);
  for (let i = 0; i < count; i++) {
    const effect = runtime.inspectOperator(ctx, state, structuredClone(steps[i]));
    assert(effect, '反例的前缀步骤必须先通过公共检查：' + steps[i].op);
    state = State.commitChecked(state, effect);
    assert(state);
  }
  return state;
}

function checkAtomRejections(result, fixture) {
  const { ctx, checked, floor } = result;
  const step = floor.entry.step;
  const state = prefixState(ctx, result.root.steps, floor.entry.index);
  let rejected = 0;
  const reject = (label, change) => {
    const changed = structuredClone(step);
    change(changed);
    assert.equal(runtime.inspectOperator(ctx, state, changed), null,
      fixture.id + ': ' + label + ' 必须被公共检查器拒绝');
    rejected++;
  };
  reject('少一条覆盖线', changed => { changed.args.cover.pop(); });
  const orientation = step.args.cover[0].kind;
  const used = new Set(step.args.cover.map(line => line.index));
  const extraIndex = Array.from({ length: ctx.N }, (_, i) => i).find(i => !used.has(i));
  reject('加入不含下限格组的凑数线', changed => {
    changed.args.cover.push({ kind: orientation, index: extraIndex });
  });
  reject('混用行列覆盖', changed => {
    changed.args.cover[changed.args.cover.length - 1] = {
      kind: orientation === 'row' ? 'column' : 'row', index: 0,
    };
  });
  reject('重复覆盖线', changed => {
    changed.args.cover[changed.args.cover.length - 1] = { ...changed.args.cover[0] };
  });
  reject('抬高结论下界', changed => {
    changed.claims[0].prop.body.value += 1;
  });
  reject('删掉结论格', changed => {
    changed.claims[0].prop.body.cells.pop();
  });
  reject('引用不存在的计数事实', changed => {
    changed.premises[0].id = 999;
  });
  return rejected;
}

function checkLoweredPromotion(result) {
  const fixture = result.fixture;
  const proof = result.proof;
  const changedBoard = structuredClone(fixture.board);
  changedBoard.rows[2] = '..3..???';
  changedBoard.clues[0].value = 3;
  changedBoard.evidence[0].value = 3;
  const ctx = context(changedBoard);
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const originalSteps = result.root.steps;
  const sourceA = structuredClone(originalSteps[0]);
  sourceA.premises[0].value = 3;
  sourceA.claims[0].prop.body.value = 3;
  let effect = runtime.inspectOperator(ctx, state, sourceA);
  assert(effect, '降低 A 读数后的 count.source 应先通过公共检查');
  state = State.commitChecked(state, effect);
  const sourceB = structuredClone(originalSteps[1]);
  effect = runtime.inspectOperator(ctx, state, sourceB);
  assert(effect);
  state = State.commitChecked(state, effect);
  const sum = structuredClone(originalSteps[2]);
  sum.claims[0].prop.body.value = 8;
  effect = runtime.inspectOperator(ctx, state, sum);
  assert(effect, 'A=3、B=5 应能公开推出合并下界 8');
  state = State.commitChecked(state, effect);
  const staleFloor = structuredClone(originalSteps[3]);
  assert.equal(runtime.inspectOperator(ctx, state, staleFloor), null,
    '合并下界降到 8 后，声称每条整线至少 3 颗雷必须被拒绝');
  const corrected = structuredClone(staleFloor);
  corrected.claims[0].prop.body.value = 2;
  assert(runtime.inspectOperator(ctx, state, corrected),
    '合并下界为 8、覆盖四列时，每条整线至少 2 颗雷应被接受');
  assert.equal(satPossible(ctx, ctx.clues, 0, true), true,
    '推广下界 9 降到 8 后必须允许目标为空');
  assert.equal(Prover.proveHint(publicInput(ctx, ctx.target)).ok, false,
    '推广下界 9 降到 8 后，默认入口不得再生成目标定格证明');
  assert.equal(runtime.verifyProof({ ...structuredClone(proof), rows: changedBoard.rows,
    facts: Array.from(ctx.facts), clues: ctx.clues }).ok, false);
}

function checkLoweredOriginal(result) {
  const fixture = result.fixture;
  const changedBoard = structuredClone(fixture.board);
  changedBoard.rows[3] = '...33';
  changedBoard.clues[0].value = 3;
  changedBoard.evidence[0].value = 3;
  const ctx = context(changedBoard);
  let state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const original = result.root.steps;
  const source = structuredClone(original[0]);
  source.premises[0].value = 3;
  source.claims[0].prop.body.value = 3;
  const effect = runtime.inspectOperator(ctx, state, source);
  assert(effect);
  state = State.commitChecked(state, effect);
  const staleFloor = structuredClone(result.floor.entry.step);
  assert.equal(runtime.inspectOperator(ctx, state, staleFloor), null,
    'H 的计数从 4 降到 3 后，每行至少 2 颗雷的旧结论必须被拒绝');
  const corrected = structuredClone(staleFloor);
  corrected.claims[0].prop.body.value = 1;
  assert(runtime.inspectOperator(ctx, state, corrected),
    'H=3 覆盖三行时，每行至少 1 颗雷应被接受');
}

function noRecipeProof(ctx) {
  const state = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const stats = {};
  for (const ignored of Recipes.generate(ctx, State.snapshot(state), { target: ctx.target }, {
    state,
    registry,
    inspect: runtime.inspectOperator,
    stats,
    budgets: { states: 160, work: 12000, candidates: 1 },
  })) {
    void ignored;
    return false;
  }
  return true;
}

function checkNecessity(results) {
  let checks = 0;
  for (const result of results) {
    const { fixture, ctx, proof } = result;
    assert.equal(satPossible(ctx, ctx.clues, ctx.target.value, true), true,
      fixture.id + ': 原证据必须存在真实 [B] 布局');
    assert.equal(satPossible(ctx, ctx.clues, 1 - ctx.target.value, true), false,
      fixture.id + ': 原证据下目标另一取值必须无 [B] 布局');
    assert.equal(satPossible(ctx, ctx.clues, 1 - ctx.target.value, false), true,
      fixture.id + ': 去掉 [B] 后必须允许目标另一取值');
    const withoutBalance = structuredClone(proof);
    withoutBalance.balance = false;
    assert.equal(runtime.verifyProof(withoutBalance).ok, false,
      fixture.id + ': 去掉 [B] 后完整证书必须被拒绝');
    assert.equal(Floor.guard({ ...ctx, balance: false }), false);
    for (const flag of Floor.MIXED_RULES) {
      assert.equal(Floor.guard({ ...ctx, [flag]: true }), false,
        fixture.id + ': 不允许与其他规则混用：' + flag);
    }
    for (let drop = 0; drop < fixture.board.clues.length; drop++) {
      const changed = structuredClone(fixture.board);
      const removed = changed.clues[drop];
      changed.clues.splice(drop, 1);
      changed.evidence = changed.evidence.filter(item =>
        !(item.kind === 'clue' && item.cell === removed.cell));
      const changedCtx = context(changed);
      assert.equal(satPossible(changedCtx, changedCtx.clues, 1 - changedCtx.target.value, true), true,
        fixture.id + ': 移除线索 ' + removed.cell + ' 后目标不应再被定格');
      assert.equal(noRecipeProof(changedCtx), true,
        fixture.id + ': 移除线索 ' + removed.cell + ' 后 recipe 不应伪造证明');
      const badProof = structuredClone(proof);
      badProof.clues = changedCtx.clues;
      assert.equal(runtime.verifyProof(badProof).ok, false,
        fixture.id + ': 删去授权线索后旧证书必须被拒绝');
      checks += 3;
    }
    checks += 2 + Floor.MIXED_RULES.length;
    checks += checkAtomRejections(result, fixture);
  }
  const original = results.find(result => result.fixture === Original);
  const promoted = results.find(result => result.fixture === Promoted);
  checkLoweredOriginal(original);
  checkLoweredPromotion(promoted);
  // Changing clue 19 to 2 keeps the board satisfiable but no longer fixes target.
  const changed = structuredClone(Original.board);
  changed.rows[3] = '...42';
  changed.clues[1].value = 2;
  changed.evidence[1].value = 2;
  const changedCtx = context(changed);
  assert.equal(satPossible(changedCtx, changedCtx.clues, 0, true), true);
  assert.equal(noRecipeProof(changedCtx), true);
  assert.equal(Prover.proveHint(publicInput(changedCtx, changedCtx.target)).ok, false,
    '原盘关键线索读数改变后，默认入口不得再生成目标定格证明');
  return checks + 5;
}

function main() {
  const results = [checkFixture(Original), checkFixture(Promoted)];
  const rejected = checkNecessity(results);
  for (const result of results) {
    const floor = result.floor;
    console.log(`PASS ${result.fixture.id}: ${result.root.steps.length} steps / ` +
      `${result.search.ms} ms / no-options Prover.proveHint + public verify / ` +
      `floor cover ${floor.entry.step.args.cover.map(line =>
        line.kind + '[' + line.index + ']').join(',')} / ` +
      `b=${floor.body.value}, m=${floor.entry.step.args.cover.length}, ` +
      `ceil=${floor.floor}`);
  }
  console.log(`PASS counters: full [B] uniqueness, every-clue necessity, lower-bound change, ` +
    `missing balance, mixed-rule guard, cover tampering, ${rejected} negative checks`);
  console.log('PASS default production entry: Composition atom + Operators leaf recipe; ' +
    'shared registry and public replay verified');
  return results;
}

module.exports = {
  registry,
  runtime,
  context,
  find,
  checkFixture,
  checkNecessity,
  satPossible,
  main,
};

if (require.main === module) main();
