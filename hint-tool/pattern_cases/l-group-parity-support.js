'use strict';
// Standalone bounded production composition and acceptance.
// No theorem, count checker, bound adapter or replacement bridge is defined here.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('../proof_core');
const Count = require('../count_bounds_core');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const State = require('../proof_state');
const Group = require('../proof_group_parity');
const Source = require('../proof_liar_count_source');
const Difference = require('../proof_count_difference');
const Cases = require('../proof_cases');
const registry = Composition.createRegistry({
  theories: Group.extension.theories,
  operators: { ...Source.operators, ...Group.extension.operators, ...Difference.operators },
});
const runtime = Certificate.createRuntime(registry);
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const refOf = f => ({ kind: f.kind, scope: f.scope, id: f.id });
const asCount = body => ({ theory: 'count', body });
function context(board) {
  const N = board.rows.length, facts = Array.from(Core.parseRows(N, board.rows));
  assert(Core.validRows(N, board.rows));
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, board.clues, false, true), null);
  return { N, n: N * N, rows: board.rows.slice(), clues: structuredClone(board.clues),
    facts, adj: Core.buildAdj(N), liar: true, multi: false, total: null };
}
function commit(ctx, state, step) {
  const effect = runtime.inspectOperator(ctx, state, step);
  assert(effect, '公共 inspector 拒绝 ' + step.op);
  const result = State.commitChecked(state, effect);
  assert(result);
  return result;
}
const UPPER_COMPOSITION_WORK = 256;
function* generateUpperCompositions(ctx, snap) {
  // Propose existing operators only. Any published upper count can supply the
  // intersection; the rest has the ordinary physical upper bound. Neither an
  // expected group nor a clue/board shape is an input to this composition.
  const counts = snap.facts.filter(f => f.kind === 'prop' && f.content?.theory === 'count' &&
    f.content.body.side !== 'min' && f.content.body.cells.every(c => snap.st[c] === -1));
  let work = UPPER_COMPOSITION_WORK;
  for (const parity of snap.facts.filter(f => f.content?.theory === Group.THEORY)) {
    const cells = parity.content.body.cells;
    if (!cells.length || cells.some(c => snap.st[c] !== -1)) continue;
    for (const source of counts) {
      if (work-- <= 0) return;
      const b = source.content.body, inside = cells.filter(c => b.cells.includes(c)),
        outside = cells.filter(c => !b.cells.includes(c));
      const upper = Math.min(inside.length, b.value) + outside.length;
      if (!inside.length || upper >= cells.length) continue;
      const wanted = asCount({ cells, side: 'max', value: upper });
      if (snap.facts.some(f => same(f.content, wanted))) continue;
      const steps = [];
      let id = 1 + Math.max(0, ...snap.facts.filter(f => f.kind === 'prop' &&
        f.scope === snap.scope).map(f => f.id));
      function add(op, premises, prop) {
        const ref = { kind: 'prop', scope: snap.scope, id };
        steps.push({ kind: 'operator', op, args: {}, premises,
          claims: [{ id: id++, prop }], children: [] });
        return ref;
      }
      const part = add('count.project', [refOf(source)],
        asCount({ cells: inside, side: 'max', value: Math.min(inside.length, b.value) }));
      if (outside.length) {
        const rest = add('count.source', [{ kind: 'capacity', cells: outside }],
          asCount({ cells: outside, side: 'max', value: outside.length }));
        add('count.sum', [part, rest], wanted);
      }
      yield { steps, provider: 'composition', variant: 'count.project-sum' };
    }
  }
}
function adopt(ctx, initial, proposal) {
  let state = initial;
  const steps = [], refs = new Map(), key = r => JSON.stringify([r.kind, r.scope, r.id]);
  for (const original of proposal.steps) {
    assert.equal(original.kind, 'operator');
    const step = structuredClone(original), snap = State.snapshot(state);
    step.premises = step.premises.map(r => refs.get(key(r)) || r);
    const first = State.nextId(state, 'prop'), claims = [];
    for (const c of step.claims) {
      const old = { kind: 'prop', scope: snap.scope, id: c.id },
        known = snap.facts.find(f => f.kind === 'prop' && same(f.content, c.prop));
      const ref = known ? refOf(known) : { kind: 'prop', scope: snap.scope, id: first + claims.length };
      refs.set(key(old), ref);
      if (!known) claims.push({ ...c, id: ref.id });
    }
    if (!claims.length) continue;
    step.claims = claims;
    state = commit(ctx, state, step);
    steps.push(step);
  }
  return { state, steps };
}
function composeAtoms(ctx, initial) {
  let state = initial;
  const steps = [];
  for (const generate of [Source.generate, Group.generateCombine,
    generateUpperCompositions, Group.generateTight,
    Difference.generateCompare, Difference.generateImplications]) {
    for (const proposal of generate(ctx, State.snapshot(state))) {
      const adopted = adopt(ctx, state, proposal);
      state = adopted.state; steps.push(...adopted.steps);
    }
  }
  return { state, steps };
}
const IMPLICATION_COMPOSITION_WORK = 512, COVER_COMPOSITION_WORK = 256;
function* generateCountImplications(ctx, snap, target) {
  if (!target || target.value !== 0) return;
  let work = IMPLICATION_COMPOSITION_WORK;
  // Derived exact counts first, so their short implications can immediately
  // compose with difference implications before weaker duplicate routes.
  const facts = snap.facts.filter(f => f.kind === 'prop' && f.content?.theory === 'count')
    .sort((a, b) => Number(b.step?.op === Group.OP_TIGHT) - Number(a.step?.op === Group.OP_TIGHT));
  for (const f of facts) {
    const b = f.content.body;
    if (b.side === 'min' || b.value > 1 || !b.cells.includes(target.cell) ||
        b.cells.some(c => snap.st[c] !== -1)) continue;
    const claims = [];
    let id = 1 + Math.max(0, ...snap.facts.filter(f => f.kind === 'prop' && f.scope === snap.scope).map(f => f.id));
    for (const a of b.cells) {
      if (work-- <= 0) return;
      if (a === target.cell) continue;
      claims.push({ id: id++, prop: Composition.implies({ cell: a, val: 1 },
        { cell: target.cell, val: 0 }) });
    }
    if (claims.length) yield { steps: [{ kind: 'operator', op: 'bool.count-implication',
      args: {}, premises: [refOf(f)], claims, children: [] }] };
  }
}
function* generateTransitives(ctx, snap) {
  let work = IMPLICATION_COMPOSITION_WORK;
  const facts = snap.facts.filter(f => f.content?.theory === 'implication'), seen = new Set();
  for (const a of facts) for (const b of facts) {
    if (work-- <= 0) return;
    const x = a.content.body, y = b.content.body;
    if (!same(x.then, y.when) || x.when.cell === y.then.cell) continue;
    const prop = Composition.implies(x.when, y.then), key = JSON.stringify(prop);
    if (seen.has(key) || snap.facts.some(f => same(f.content, prop))) continue;
    seen.add(key);
    yield { steps: [{ kind: 'operator', op: 'bool.transitive', args: {},
      premises: [refOf(a), refOf(b)],
      claims: [{ id: 1 + Math.max(0, ...snap.facts.filter(f => f.kind === 'prop' &&
        f.scope === snap.scope).map(f => f.id)), prop }], children: [] }] };
  }
}
function* generateCovers(ctx, snap, target) {
  if (!target || target.value !== 0 || snap.st[target.cell] !== -1) return;
  const routes = new Map();
  for (const f of snap.facts) if (f.content?.theory === 'implication') {
    const b = f.content.body;
    if (b.when.val === 1 && b.then.cell === target.cell && b.then.val === 0 &&
        !routes.has(b.when.cell)) routes.set(b.when.cell, f);
  }
  let work = COVER_COMPOSITION_WORK;
  for (const source of snap.facts.filter(f => f.kind === 'prop' && f.content?.theory === 'count')) {
    if (work-- <= 0) return;
    const b = source.content.body;
    if (b.side === 'max' || b.cells.some(c => snap.st[c] !== -1)) continue;
    const inside = b.cells.filter(c => routes.has(c)), outside = b.cells.filter(c => !routes.has(c));
    const value = b.value - outside.length;
    if (!inside.length || value <= 0) continue;
    const steps = [];
    let id = 1 + Math.max(0, ...snap.facts.filter(f => f.kind === 'prop' && f.scope === snap.scope).map(f => f.id));
    function add(op, premises, prop) {
      const ref = { kind: 'prop', scope: snap.scope, id };
      steps.push({ kind: 'operator', op, args: {}, premises,
        claims: [{ id: id++, prop }], children: [] });
      return ref;
    }
    let floor = refOf(source);
    if (outside.length) {
      const rest = add('count.source', [{ kind: 'capacity', cells: outside }],
        asCount({ cells: outside, side: 'max', value: outside.length }));
      floor = add('count.remainder', [floor, rest], asCount({ cells: inside, side: 'min', value }));
    }
    add('bool.cover', [floor, ...inside.map(c => refOf(routes.get(c)))], Composition.bool(target.cell, 0));
    yield { steps, provider: 'composition', variant: 'count-implication-cover' };
  }
}
function composeGoal(ctx, initial, target) {
  let { state, steps } = composeAtoms(ctx, initial);
  for (const proposal of generateCountImplications(ctx, State.snapshot(state), target)) {
    let adopted = adopt(ctx, state, proposal);
    state = adopted.state; steps.push(...adopted.steps);
    for (const transitive of generateTransitives(ctx, State.snapshot(state))) {
      adopted = adopt(ctx, state, transitive);
      state = adopted.state; steps.push(...adopted.steps);
    }
  }
  for (const proposal of generateCovers(ctx, State.snapshot(state), target)) {
    const adopted = adopt(ctx, state, proposal);
    state = adopted.state; steps.push(...adopted.steps);
    if (State.snapshot(state).st[target.cell] === target.value) break;
  }
  return { state, steps };
}
function generateProduction(ctx, state, objective, session) {
  // One bounded forward composition candidate, made entirely of independently
  // checked atomic steps. Cases owns the search and public goal replay.
  let pending = true;
  return { close() { pending = false; }, advance(slice) {
    if (!pending) return { status: 'done' };
    if (!session.take(1, 0, slice)) return { status: 'paused' };
    pending = false;
    if (!objective?.target || State.snapshot(state).st[objective.target.cell] !== -1)
      return { status: 'done' };
    const result = composeGoal(ctx, state, objective.target);
    let steps = result.steps;
    if (State.snapshot(result.state).st[objective.target.cell] === objective.target.value) {
      const node = { scope: State.snapshot(state).scope, imports: [], assumptions: [], steps,
        finish: { type: 'goal' } };
      const replay = runtime.replayNode(ctx, node, state, { type: 'segment', target: objective.target }, []);
      assert.equal(replay.status, 'proved', replay.error);
      const needed = runtime.directGoalSteps(replay.trace, objective.target).map(e => e.step);
      steps = adopt(ctx, state, { steps: needed }).steps;
    }
    return steps.length ? { status: 'candidate', candidate: { steps,
      provider: 'composition', variant: 'group-count-atoms' } } : { status: 'done' };
  } };
}
function findFull(board) {
  const ctx = context(board);
  const found = Cases.generateProof(ctx, ctx.facts, board.target,
    { avoidRefutation: true, maxDepth: 0, work: 12000, checks: 1000, maxStates: 8, ms: 1500 },
    { ...runtime, generateOperators: generateProduction });
  assert.equal(found.status, 'proved', '生产 Cases 入口未完成目标');
  const proof = { version: 2, mode: 'direct', N: ctx.N, rows: ctx.rows,
    facts: ctx.facts, clues: ctx.clues, liar: true, total: null, target: board.target, root: found.node };
  const verified = runtime.verifyProof(proof);
  assert(verified.ok, verified.errors.join('; '));
  assert(!verified.trace.assumptions.length && verified.trace.steps.every(e => !e.children.length));
  return { ctx, found, proof, verified };
}
function find(board) {
  const ctx = context(board);
  // Fixed forward passes over production generators, without a source choice,
  // proof template, search tree or expected group given to generators.
  const { state, steps } = composeAtoms(ctx, State.createState(ctx, ctx.facts));
  const node = { scope: 'root', imports: [], assumptions: [], steps, finish: { type: 'goal' } };
  const replay = runtime.replayNode(ctx, node, State.createState(ctx, ctx.facts), { type: 'segment' }, []);
  assert.equal(replay.status, 'proved', replay.error);
  assert(!replay.trace.assumptions.length && replay.trace.steps.every(s => !s.children.length));
  const snap = State.snapshot(replay.state);
  // Compare real source effects with existing semantics. This independent
  // numerical reader is never used to mint an effect or a bound.
  for (const entry of replay.trace.steps.filter(e => e.step.op === Source.OPERATOR)) {
    const clue = ctx.clues.find(c => c.cell === entry.step.args.clue.cell);
    const numeric = Count.numericClueInfo(ctx, ctx.facts, clue);
    const min = entry.step.claims.find(c => c.prop.body.side === 'min').prop.body;
    const max = entry.step.claims.find(c => c.prop.body.side === 'max').prop.body;
    assert.deepEqual(min.cells, numeric.cells);
    assert.equal(min.value, numeric.need[0]);
    assert.equal(max.value, numeric.need.at(-1));
    assert.equal(entry.step.claims.some(c => c.prop.body.side === 'exact'), numeric.need.length === 1);
  }
  const parity = snap.facts.find(f => f.kind === 'prop' && f.content?.theory === Group.THEORY &&
    same(f.content.body.cells, board.expect.cells) && f.content.body.value === 1);
  assert(parity, '生产 generator 未生成预期的多格奇偶');
  assert.equal(parity.content.body.cells.length, board.expect.size);
  const sourceExact = snap.facts.find(f => f.content?.theory === 'count' && f.content.body.side === 'exact' &&
    f.step.op === Source.OPERATOR);
  assert(sourceExact, '应自动发布一个唯一允许值的单线索来源');
  return { ctx, steps, replay, snap, parity, sourceExact, state: replay.state };
}
function rejectSources(result) {
  const { ctx, steps } = result;
  for (const step of steps.filter(s => s.op === Source.OPERATOR)) {
    const cell = step.args.clue.cell;
    const reduced = { ...ctx, clues: ctx.clues.filter(c => c.cell !== cell) };
    let state = State.createState(reduced, reduced.facts);
    for (const earlier of steps.slice(0, steps.indexOf(step))) state = commit(reduced, state, earlier);
    assert.equal(runtime.inspectOperator(reduced, state, step), null, '撤授权线索后必须拒绝来源');
  }
  for (const flag of ctx.facts.flatMap((v, c) => v === 1 ? [c] : [])) {
    const affected = steps.find(s => s.op === Source.OPERATOR && ctx.adj[s.args.clue.cell].includes(flag));
    if (!affected) continue;
    const rows = ctx.rows.slice(), r = Math.floor(flag / ctx.N), c = flag % ctx.N;
    rows[r] = rows[r].slice(0, c) + '?' + rows[r].slice(c + 1);
    const removed = context({ rows, clues: ctx.clues });
    let state = State.createState(removed, removed.facts);
    for (const earlier of steps.slice(0, steps.indexOf(affected))) state = commit(removed, state, earlier);
    assert.equal(runtime.inspectOperator(removed, state, affected), null, '撤旗后必须拒绝旧来源');
  }
  const step = steps.find(s => s.op === Source.OPERATOR);
  const superset = structuredClone(step);
  superset.args.cells = result.parity.content.body.cells;
  assert.equal(runtime.inspectOperator(ctx, State.createState(ctx, ctx.facts), superset), null,
    '不得向原始定理传入目标区域或超集');
  const falseClaim = structuredClone(step);
  const extra = ctx.facts.findIndex((v, c) => v === -1 && !step.claims[0].prop.body.cells.includes(c));
  if (extra >= 0) {
    falseClaim.claims.forEach(c => c.prop.body.cells.push(extra));
    assert.equal(runtime.inspectOperator(ctx, State.createState(ctx, ctx.facts), falseClaim), null,
      '只允许线索本身的未知邻域');
  }
  const forgedAdj = { ...ctx, adj: ctx.adj.map(() => []) };
  const fresh = structuredClone(step);
  fresh.claims.forEach((c, i) => { c.id = i + 1; });
  assert(runtime.inspectOperator(forgedAdj, State.createState(forgedAdj, forgedAdj.facts), fresh),
    '来源 checker 应独立重算几何');
  const withoutRows = { ...ctx };
  delete withoutRows.rows;
  assert(runtime.inspectOperator(withoutRows, State.createState(withoutRows, withoutRows.facts), fresh),
    '公共 verifyProof 的无 rows 授权上下文也应可核验来源');
  const unauthorized = { ...withoutRows,
    clues: withoutRows.clues.filter(c => c.cell !== step.args.clue.cell) };
  assert.equal(runtime.inspectOperator(unauthorized,
    State.createState(unauthorized, unauthorized.facts), fresh), null,
  '公共无 rows 上下文撤授权仍须拒绝');
  assert(Composition.registry.operators[Source.OPERATOR], '来源须在默认注册表登记');
  assert(Composition.registry.operators[Group.OP_COMBINE], '奇偶组合须在默认注册表登记');
}
function countChain(board, result) {
  const { ctx, steps, state } = result,
    desired = asCount({ cells: board.expect.cells, side: 'exact', value: board.expect.value });
  const fact = result.snap.facts.find(f => same(f.content, desired));
  assert(fact, '生产组合必须建立所需 exact');
  const used = new Set(), visit = ref => {
    const f = State.readFact(state, ref);
    if (!f) return;
    const index = steps.findIndex(s => same(s, f.step));
    assert(index >= 0, '依赖必须来自本入口实际提交的步骤');
    if (used.has(index)) return;
    used.add(index);
    f.refs.forEach(visit);
  };
  visit(refOf(fact));
  const compact = adopt(ctx, State.createState(ctx, ctx.facts),
    { steps: steps.filter((_, i) => used.has(i)) });
  const chain = compact.steps;
  for (const op of [Source.OPERATOR, 'count.project', 'count.source', 'count.sum',
    Group.OP_COMBINE, Group.OP_TIGHT]) {
    assert(chain.some(s => s.op === op), '实际 exact 依赖应包含 ' + op);
  }
  const node = { scope: 'root', imports: [], assumptions: [], steps: chain, finish: { type: 'goal' } };
  const replay = runtime.replayNode(ctx, node, State.createState(ctx, ctx.facts),
    { type: 'segment', target: { prop: desired } }, []);
  assert.equal(replay.status, 'proved', replay.error);
  assert(!replay.trace.assumptions.length && replay.trace.steps.every(s => !s.children.length));
  const sum = chain.find(s => s.op === 'count.sum');
  assert.deepEqual(sum.claims[0].prop.body, { cells: board.expect.cells, side: 'max', value: 2 });
  const project = chain.find(s => s.op === 'count.project');
  const source = State.readFact(compact.state, project.premises[0]);
  assert.equal(source.step.op, Source.OPERATOR);
  const inside = project.claims[0].prop.body.cells,
    outside = board.expect.cells.filter(c => !inside.includes(c));
  assert.equal(inside.length, board.expect.size - 1);
  assert.equal(outside.length, 1);
  // Remove the actual source citation from the generated project. Every
  // preceding step is replayed unchanged and still checks.
  let prefix = State.createState(ctx, ctx.facts);
  for (const earlier of chain.slice(0, chain.indexOf(project))) {
    prefix = commit(ctx, prefix, earlier);
  }
  assert(State.readFact(prefix, project.premises[0]));
  assert(runtime.inspectOperator(ctx, prefix, project));
  const noPremise = structuredClone(project);
  noPremise.premises = [];
  assert.equal(runtime.inspectOperator(ctx, prefix, noPremise), null,
    '撤 project 实际关键来源必须拒绝，前序步骤仍成立');
  const missingFact = structuredClone(project);
  missingFact.premises[0].id = State.nextId(prefix, 'prop');
  assert.equal(runtime.inspectOperator(ctx, prefix, missingFact), null,
    'project 也不能引用尚未发布的计数');
  let beforeTight = State.createState(ctx, ctx.facts);
  const tight = chain.find(s => s.op === Group.OP_TIGHT);
  for (const earlier of chain.slice(0, chain.indexOf(tight))) beforeTight = commit(ctx, beforeTight, earlier);
  for (const ref of tight.premises) {
    const reduced = structuredClone(tight);
    reduced.premises = reduced.premises.filter(r => !same(r, ref));
    assert.equal(runtime.inspectOperator(ctx, beforeTight, reduced), null,
      '撤奇偶或上界后 tight 必须拒绝');
  }
  return { chain, inside, outside };
}
function rejectOrdinaryL(result) {
  const { ctx } = result, initial = State.createState(ctx, ctx.facts);
  for (const clue of ctx.clues) {
    const info = Source.analyze(ctx, { st: ctx.facts }, clue);
    const step = { kind: 'operator', op: 'count.source', args: {},
      premises: [{ kind: 'clue', cell: clue.cell, value: clue.value }],
      claims: [{ id: 1, prop: asCount(info.counts[0]) }], children: [] };
    assert.equal(runtime.inspectOperator(ctx, initial, step), null,
      '普通 count.source 仍须拒绝原始 [L] 数字');
  }
}
function reusePublishedDifference(result) {
  const { ctx, state, snap } = result;
  for (const proposal of Difference.generateCompare(ctx, snap)) {
    const step = proposal.steps[0];
    const index = step.premises.findIndex(r => State.readFact(state, r)?.content?.theory === Difference.THEORY);
    if (index < 0) continue;
    assert(runtime.inspectOperator(ctx, state, step), '生产 generator 应继续组合已发布 difference');
    const parent = State.readFact(state, step.premises[index]).step;
    if (parent.op !== Difference.OP_COMPARE || parent.premises.length !== 2) continue;
    // Inline one actually generated comparison mechanically, keeping its
    // original claim. This exercises a three-input checker signature without
    // a sample-selected count or a hand-written positive conclusion.
    const expanded = structuredClone(step), sign = expanded.args.signs[index];
    expanded.premises.splice(index, 1, ...parent.premises);
    expanded.args.signs.splice(index, 1, ...parent.args.signs.map(k => k * sign));
    assert.equal(expanded.premises.length, 3);
    assert(runtime.inspectOperator(ctx, state, expanded), 'checker 应支持可变长签名');
    return;
  }
  assert.fail('生产 generator 未复用已发布 difference');
}
function differenceProof(board, full, fragment) {
  const { ctx, proof, verified } = full, steps = proof.root.steps;
  assert.equal(Difference.THEORY, 'color-difference');
  assert.equal(Difference.extension.theories, undefined, '不应另建同雷数理论');
  assert(Composition.registry.theories[Difference.THEORY]);
  assert(Composition.registry.operators[Difference.OP_COMPARE], '计数比较须在默认注册表登记');
  const compare = steps.find(s => s.op === Difference.OP_COMPARE &&
    same(s.claims[0].prop.body, board.difference));
  assert(compare, '完整目标实际依赖必须使用预期多格差值');
  const implication = steps.find(s => s.op === Difference.OP_IMPLICATION);
  assert(implication);
  assert.equal(implication.claims.length, board.difference.positive.length,
    '推广的每一格都应获得独立的携雷蕴含');
  assert.deepEqual(implication.claims.map(c => c.prop.body.when.cell), board.difference.positive);
  assert(implication.claims.every(c => c.prop.body.then.cell === board.difference.negative[0]));
  const needed = runtime.directGoalSteps(verified.trace, board.target).map(e => e.step);
  for (const op of [Group.OP_TIGHT, Difference.OP_COMPARE, Difference.OP_IMPLICATION,
    'bool.transitive', 'count.remainder', 'bool.cover'])
    assert(needed.some(s => s.op === op), '完整目标实际依赖必须包含 ' + op);
  let beforeCompare = State.createState(ctx, ctx.facts);
  for (const earlier of steps.slice(0, steps.indexOf(compare)))
    beforeCompare = commit(ctx, beforeCompare, earlier);
  assert(compare.premises.some(r => State.readFact(beforeCompare, r).step.op === Group.OP_TIGHT),
    '比较必须消费真正推导的 exact count');
  for (let i = 0; i < compare.premises.length; i++) {
    const reduced = structuredClone(compare);
    reduced.premises.splice(i, 1); reduced.args.signs.splice(i, 1);
    assert.equal(runtime.inspectOperator(ctx, beforeCompare, reduced), null,
      '撤关键 exact count 后 compare 必须拒绝，签名仍合法且前序成立');
  }
  const nonUnit = structuredClone(compare);
  nonUnit.args.signs[0] = 2;
  assert.equal(runtime.inspectOperator(ctx, beforeCompare, nonUnit), null);
  const count = State.readFact(beforeCompare, compare.premises[0]);
  const lower = State.snapshot(beforeCompare).facts.find(f => f.content?.theory === 'count' &&
    f.content.body.side === 'min' && same(f.content.body.cells, count.content.body.cells));
  assert(lower);
  const notExact = structuredClone(compare);
  notExact.premises[0] = refOf(lower);
  assert.equal(runtime.inspectOperator(ctx, beforeCompare, notExact), null,
    '只有下界的前提不能冒充 exact count');
  let beforeImplication = State.createState(ctx, ctx.facts);
  for (const earlier of steps.slice(0, steps.indexOf(implication)))
    beforeImplication = commit(ctx, beforeImplication, earlier);
  const noRelation = structuredClone(implication);
  noRelation.premises = [];
  assert.equal(runtime.inspectOperator(ctx, beforeImplication, noRelation), null);
  const wrongEndpoint = structuredClone(implication);
  wrongEndpoint.claims[0].prop.body.then.cell = board.difference.positive[0];
  assert.equal(runtime.inspectOperator(ctx, beforeImplication, wrongEndpoint), null);
  assert.equal(State.snapshot(verified.state).st[board.target.cell], 0);
  assert(!full.found.stats.countLemmas.length && !full.found.stats.countLemmaFailures.length);
  reusePublishedDifference(fragment);
  return steps.length;
}
function flagPromotion(board, result) {
  const step = result.steps.find(s => s.op === Source.OPERATOR);
  const info = Source.analyze(result.ctx, { st: result.ctx.facts }, step.args.clue);
  assert.deepEqual(info.allowed, [3]);
  assert.equal(info.flags.length, 2);
  assert.deepEqual(info.remaining, [1]);
  // Removing one flag to an unknown reopens both actual values. This checks
  // that the changed condition caused the exact source, not merely a new shape.
  const rows = board.rows.slice();
  rows[0] = '2.?';
  const changed = context({ ...board, rows });
  const source = Source.analyze(changed, { st: changed.facts }, step.args.clue);
  assert.deepEqual(source.allowed, [1, 3]);
  assert.deepEqual(source.remaining, [0, 2]);
  assert(!source.counts.some(c => c.side === 'exact'));
}
function main(names) {
  assert(names.length, '提供独立样例名');
  assert(!registry.operators['support.l-clue-bound'], '临时上界 adapter 必须移除');
  for (const name of names) {
    const board = require(path.resolve(__dirname, name + '.js')).board;
    if (name === 'l-group-parity-original') {
      const record = JSON.parse(fs.readFileSync(
        '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/0f7dc38a28ad3b0f.json', 'utf8'));
      assert.deepEqual(board.rows, record.rows);
      assert.deepEqual(board.clues, record.evidence.map(({ cell, value }) => ({ cell, value })));
      assert.deepEqual(record.target, { cell: 5, value: 0 });
    }
    const result = find(board);
    rejectSources(result);
    rejectOrdinaryL(result);
    if (board.flagsPromotion) {
      flagPromotion(board, result);
      console.log('PASS ' + name + ' · 生产来源实际3雷 / 两旗 / 未知一雷 · 公共片段重放与撤前提拒绝通过');
    } else {
      const chain = countChain(board, result);
      const fullSteps = board.difference ? differenceProof(board, findFull(board), result) : null;
      console.log('PASS ' + name + ' · l.count-source → project/source/sum → parity.tight' +
        ' · ' + board.expect.size + '格奇数雷 + 至多2雷 → 恰1雷 · ' + chain.chain.length +
        '步实际依赖公共重放 / 撤关键来源与授权拒绝 / 普通L source拒绝' +
        (fullSteps ? ' · count.compare / difference-implication / remainder / cover' +
          ' · Cases完整目标proof ' + fullSteps + '步 / 公共verifyProof通过 / 新数学撤前提拒绝' : '') +
        ' · 公共验收入口');
    }
  }
}
if (require.main === module) main(process.argv.slice(2));
module.exports = { find, findFull, generateProduction, generateUpperCompositions, runtime, registry,
  budgets: { upperCompositions: UPPER_COMPOSITION_WORK,
    implications: IMPLICATION_COMPOSITION_WORK, covers: COVER_COMPOSITION_WORK } };
