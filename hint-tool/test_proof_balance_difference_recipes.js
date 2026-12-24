'use strict';
// Focused acceptance; production Recipes contains only the exported module.
// Every continuation comes from a production generator and public replay.
function run() {
  const assert = require('node:assert/strict');
  const Recipes = require('./proof_balance_difference_recipes');
  const Source = require('./proof_balance_count_source');
  assert(require.cache[require.resolve('./proof_balance_difference_recipes')].loaded,
    'Recipes must be fully loaded before Source is inspected');
  assert(Object.isFrozen(Recipes), 'Keep the production export contract');
  const Core = require('./proof_core'), State = require('./proof_state');
  const Certificate = require('./proof_certificate'), Engine = require('./engine');
  const promoted = require('./pattern_cases/b-balance-promoted').board;
  const summaries = [];
  function context(board) {
    const N = board.rows.length;
    return { N, n: N * N, rows: board.rows.slice(), clues: board.clues.map(q => ({ ...q })),
      facts: Array.from(Core.parseRows(N, board.rows)), adj: Core.buildAdj(N),
      balance: true, total: null, target: { ...board.target }, version: 2 };
  }
  function* lines(ctx, snapshot) {
    const all = Array.from({ length: ctx.N * 2 }, (_, i) =>
      ({ kind: i < ctx.N ? 'row' : 'column', index: i % ctx.N }));
    const id = 1 + Math.max(0, ...snapshot.facts.filter(f =>
      f.kind === 'prop' && f.scope === snapshot.scope).map(f => f.id));
    for (let i = 0; i < all.length; i++) for (let j = i + 1; j < all.length; j++) {
      const args = { a: all[i], b: all[j] }, info = Source.analyze(ctx, snapshot, args);
      if (!info) continue;
      const prop = { theory: 'color-difference', body: {
        positive: info.positive, negative: info.negative, side: 'exact', value: info.value } };
      const step = { kind: 'operator', op: Source.OP, args, premises: [],
        claims: [{ id, prop }], children: [] };
      assert(Source.check(ctx, snapshot, { step, claims: step.claims, premises: [] }));
      yield { steps: [step] };
    }
  }
  function find(ctx, state, lineCandidates) {
    const stats = {}, started = Date.now();
    const iterator = Recipes.generate(ctx, State.snapshot(state), { target: ctx.target },
      { lineCandidates, stats, budgets: { candidates: 1 } });
    const result = iterator.next().value;
    iterator.return();
    assert(result, 'Sidecar did not find a recipe');
    const root = { scope: State.snapshot(state).scope, imports: [], assumptions: [],
      direct: true, steps: result.steps, finish: { type: 'goal' } };
    const checked = Certificate.replayNode(ctx, root, state, { type: 'segment', target: ctx.target }, []);
    assert.equal(checked.status, 'proved', checked.error);
    assert.equal(State.snapshot(checked.state).st[ctx.target.cell], ctx.target.value);
    assert(result.steps.every(s => s.kind === 'operator' && !s.children.length));
    assert(!JSON.stringify(result.steps).includes('"kind":"total"'));
    return { root, stats, ms: Date.now() - started };
  }
  function fullProof(ctx, root) {
    return { version: 2, N: ctx.N, rows: ctx.rows, facts: ctx.facts, clues: ctx.clues,
      balance: true, total: null, target: ctx.target, mode: 'direct', root };
  }
  function rejects(proof) {
    const checked = Certificate.verifyProof(proof);
    assert.equal(checked.ok, false, 'A removed source must reject the old certificate');
  }
  const ctx = context(promoted);
  const initial = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const original = find(ctx, initial, lines), proof = fullProof(ctx, original.root);
  assert(Certificate.verifyProof(proof).ok);
  assert.deepEqual(original.root.steps.map(s => s.op), ['count.source', 'count.source',
    'count.compare', 'b.line-difference', 'count.compare', 'n.difference-upper-bound', 'count.fill']);
  const difference = original.root.steps[4].claims[0].prop.body;
  assert.deepEqual(difference.value > 0 ?
    [difference.positive, difference.negative, difference.value] :
    [difference.negative, difference.positive, -difference.value], [[9, 21], [2], 2]);
  for (const q of ctx.clues) rejects({ ...proof, clues: ctx.clues.filter(p => p !== q) });
  rejects({ ...proof, balance: false });
  const changed = context({ ...promoted, rows: promoted.rows.map((r, i) => i === 1 ? '...7.' : r) });
  const changedInitial = State.createState(changed, changed.facts, { scope: 'root', version: 2 });
  assert.deepEqual(find(changed, changedInitial, lines).root, original.root);
  assert.deepEqual([...Recipes.generate({ ...ctx, balance: false }, State.snapshot(initial),
    { target: ctx.target }, { lineCandidates: lines })], []);
  assert.deepEqual([...Recipes.generate(ctx, State.snapshot(initial), { target: ctx.target },
    { lineCandidates: lines, budgets: { pairs: 0 } })], []);
  summaries.push({ sample: 'normal[B]5x5-10-10250', steps: 7, ...original.stats, ms: original.ms });

  // Published non-clue relations enter the same recipe generator. The
  // continuation references the actual inspected prefix, without reissuing it.
  let prefix = initial;
  for (const old of original.root.steps.filter(s =>
    s.op === 'count.source' || s.op === 'b.line-difference')) {
    const step = structuredClone(old);
    step.claims[0].id = State.nextId(prefix, 'prop');
    const effect = Certificate.inspectOperator(ctx, prefix, step);
    assert(effect); prefix = State.commitChecked(prefix, effect); assert(prefix);
  }
  const continuation = find(ctx, prefix, []);
  assert.equal(continuation.root.steps.length, 4);
  assert.deepEqual(continuation.root.steps.map(s => s.op),
    ['count.compare', 'count.compare', 'n.difference-upper-bound', 'count.fill']);
  assert.equal(continuation.root.steps[0].claims[0].id, State.nextId(prefix, 'prop'));
  const publishedOnly = Recipes.generate({ ...ctx, clues: [] }, State.snapshot(prefix),
    { target: ctx.target }, { budgets: { candidates: 1 } }).next().value;
  assert.deepEqual(publishedOnly.steps, continuation.root.steps);
  summaries.push({ sample: 'published-group-continuation', steps: 4, ...continuation.stats });

  // Source.groupCover must reuse already published source/line/upper facts.
  // Both the prefix and the continuation are selected from Source.generate;
  // no target claim, line pair or intermediate count is filled in here.
  function sourceGoal(sourceCtx, state) {
    let candidates = 0;
    for (const candidate of Source.generate(sourceCtx, State.snapshot(state),
      { target: sourceCtx.target })) {
      if (!candidate?.steps?.length) continue;
      candidates++;
      const root = { scope: State.snapshot(state).scope, imports: [],
        assumptions: [], direct: true, steps: candidate.steps,
        finish: { type: 'goal' } };
      const replay = Certificate.replayNode(sourceCtx, root, state,
        { type: 'segment', target: sourceCtx.target }, []);
      if (replay.status !== 'proved') continue;
      assert.equal(State.snapshot(replay.state).st[sourceCtx.target.cell],
        sourceCtx.target.value);
      return { root, replay, candidates };
    }
    assert.fail('Production Source.generate did not yield a publicly valid goal');
  }
  const key = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(key).join(',') + ']'
      : '{' + Object.keys(value).sort().map(k => JSON.stringify(k) + ':' + key(value[k])).join(',') + '}';
  const bOriginal = context(require('./pattern_cases/b5-7172-r0').board);
  const bInitial = State.createState(bOriginal, bOriginal.facts,
    { scope: 'root', version: 2 });
  const bGenerated = sourceGoal(bOriginal, bInitial);
  const bChecked = Certificate.verifyProof(fullProof(bOriginal, bGenerated.root));
  assert(bChecked.ok, bChecked.errors.join('；'));
  for (const op of ['count.source', Source.OP, 'n.difference-upper-bound']) {
    const end = bGenerated.root.steps.findIndex(step => step.op === op) + 1;
    assert(end > 0, 'Production original chain must contain ' + op);
    const prefixSteps = bGenerated.root.steps.slice(0, end);
    let published = bInitial;
    for (const step of prefixSteps) {
      const effect = Certificate.inspectOperator(bOriginal, published, step);
      assert(effect, 'Production prefix must inspect: ' + step.op);
      published = State.commitChecked(published, effect);
      assert(published, 'Production prefix must commit: ' + step.op);
    }
    assert.equal(State.snapshot(published).st[bOriginal.target.cell], -1,
      'Continuation input must leave the target unknown');
    const next = sourceGoal(bOriginal, published);
    assert.equal(next.candidates, 1,
      'The first production continuation candidate must replay without duplicate publication');
    const snapshot = State.snapshot(published);
    const publishedKeys = new Set(snapshot.facts.map(fact => key(fact.content)));
    const publishedIds = new Set(snapshot.facts.map(fact => fact.id));
    let id = State.nextId(published, 'prop');
    const imported = [];
    for (const step of next.root.steps) {
      assert.equal(step.kind, 'operator');
      assert.equal(step.children.length, 0);
      for (const claim of step.claims) {
        assert(!publishedKeys.has(key(claim.prop)), 'Continuation republished an existing fact');
        publishedKeys.add(key(claim.prop));
        assert.equal(claim.id, id++, 'Continuation must advance the shared prop allocator');
      }
      imported.push(...step.premises.filter(ref =>
        ref.kind === 'prop' && ref.scope === snapshot.scope && publishedIds.has(ref.id)));
    }
    assert(imported.length > 0, 'Continuation must read the actual published prefix');
    assert(!next.root.steps.some(step => step.op === 'count.source'),
      'Already published clue count must be reused');
    if (op === 'n.difference-upper-bound') {
      assert(!next.root.steps.some(step => step.op === op),
        'Already published upper bound must be reused');
    }
    const combined = { ...next.root, steps: [...prefixSteps, ...next.root.steps] };
    const checked = Certificate.verifyProof(fullProof(bOriginal, combined));
    assert(checked.ok, checked.errors.join('；'));
    const used = new Set(Certificate.directGoalSteps(checked.trace, bOriginal.target)
      .map(entry => entry.index));
    prefixSteps.forEach((step, index) =>
      assert(used.has(index), 'Published prefix must participate in the goal: ' + step.op));
    assert(!JSON.stringify(combined.steps).includes('"kind":"total"'));
    summaries.push({ sample: 'original-Source-continuation-after-' + op,
      prefixSteps: prefixSteps.length, steps: next.root.steps.length,
      candidates: next.candidates, reusedReads: imported.length });
  }

  // Publish legacy bound counts through the public source/project rules.
  // Bodies and dependencies come from the generated original chain; the
  // state is built by public prior steps, never by injecting snapshot facts.
  function boundPrefix(end) {
    let state = bInitial;
    const steps = [], refs = new Map();
    for (const old of bGenerated.root.steps.slice(0, end)) {
      const premises = old.premises.map(ref => refs.get(key(ref)) || ref);
      let step;
      if (['count.source', 'count.project'].includes(old.op)) {
        assert.equal(old.claims.length, 1);
        assert.equal(old.claims[0].prop.theory, 'count');
        const id = State.nextId(state, 'bound');
        step = { kind: 'bound', id, bound: structuredClone(old.claims[0].prop.body),
          rule: { type: old.op.slice('count.'.length), from: premises } };
        refs.set(key({ kind: 'prop', scope: 'root', id: old.claims[0].id }),
          { kind: 'bound', scope: 'root', id });
      } else {
        step = structuredClone(old);
        step.premises = premises;
        let id = State.nextId(state, 'prop');
        for (const claim of step.claims) {
          const oldRef = { kind: 'prop', scope: 'root', id: claim.id };
          claim.id = id++;
          refs.set(key(oldRef), { kind: 'prop', scope: 'root', id: claim.id });
        }
      }
      const effect = Certificate.inspectOperator(bOriginal, state, step);
      assert(effect, 'Public legacy prior must inspect: ' + (step.rule?.type || step.op));
      state = State.commitChecked(state, effect);
      assert(state);
      steps.push(step);
    }
    const root = { scope: 'root', imports: [], assumptions: [], direct: true,
      steps, finish: { type: 'goal' } };
    const prior = Certificate.replayNode(bOriginal, root, bInitial, { type: 'segment' }, []);
    assert.equal(prior.status, 'proved', prior.error);
    assert.deepEqual(State.snapshot(prior.state).facts, State.snapshot(state).facts);
    assert.equal(State.snapshot(prior.state).st[bOriginal.target.cell], -1);
    return { root, state: prior.state };
  }
  const sourceEnd = bGenerated.root.steps.findIndex(step => step.op === 'count.source') + 1;
  const projectEnd = bGenerated.root.steps.findIndex(step => step.op === 'count.project') + 1;
  assert(projectEnd > sourceEnd, 'Production original must project the upper bound');
  const countKey = fact => key(fact.kind === 'bound'
    ? { theory: 'count', body: fact.content } : fact.content);
  for (const [name, end] of [['bound-source', sourceEnd], ['bound-source-and-upper', projectEnd]]) {
    const prior = boundPrefix(end), snapshot = State.snapshot(prior.state);
    const bounds = snapshot.facts.filter(fact => fact.kind === 'bound');
    assert(bounds.length > 0);
    if (end === projectEnd) assert(bounds.some(fact => fact.content.side === 'max'));
    const next = sourceGoal(bOriginal, prior.state);
    assert.equal(next.candidates, 1, 'First bound-input continuation must publicly replay');
    const seen = new Set(snapshot.facts.map(countKey));
    let id = State.nextId(prior.state, 'prop');
    for (const step of next.root.steps) for (const claim of step.claims) {
      assert(!seen.has(key(claim.prop)), 'Bound input must not be republished as a prop');
      seen.add(key(claim.prop));
      assert.equal(claim.id, id++);
    }
    const reused = new Set(next.root.steps.flatMap(step => step.premises)
      .filter(ref => ref.kind === 'bound').map(key));
    for (const fact of bounds) {
      assert(reused.has(key({ kind: 'bound', scope: fact.scope, id: fact.id })),
        'Continuation must read the actual bound source/upper');
    }
    assert(!next.root.steps.some(step => step.op === 'count.source'));
    if (end === projectEnd) assert(!next.root.steps.some(step => step.op === 'count.project'));
    // hasProp must also suppress single-step count proposals already stored
    // as bound facts, even outside the selected groupCover candidate.
    const knownCounts = new Set(snapshot.facts.filter(fact => fact.kind === 'bound' ||
      fact.content?.theory === 'count').map(countKey));
    for (const candidate of Source.generate(bOriginal, snapshot, { target: bOriginal.target })) {
      if (candidate.steps?.length !== 1) continue;
      for (const claim of candidate.steps[0].claims || []) {
        assert(!knownCounts.has(key(claim.prop)), 'Single-step source duplicated a published count');
      }
    }
    const combined = { ...next.root, steps: [...prior.root.steps, ...next.root.steps] };
    const checked = Certificate.verifyProof(fullProof(bOriginal, combined));
    assert(checked.ok, checked.errors.join('；'));
    const used = new Set(Certificate.directGoalSteps(checked.trace, bOriginal.target)
      .map(entry => entry.index));
    prior.root.steps.forEach((step, index) => assert(used.has(index),
      'Public bound prior must participate in the target proof'));
    summaries.push({ sample: 'original-Source-continuation-after-' + name,
      prefixSteps: prior.root.steps.length, boundInputs: bounds.length,
      steps: next.root.steps.length, candidates: next.candidates, reusedBounds: reused.size });
  }

  // Three count sources, changed group sizes and an 8x8 board. All three
  // readings are necessary even under B, as checked by independent SAT.
  const triple = context({
    rows: ['........', '........', '........', '.6.2.6..',
      '...?....', '........', '........', '........'],
    clues: [{ cell: 25, value: 6 }, { cell: 27, value: 2 }, { cell: 29, value: 6 }],
    target: { cell: 19, value: 0 },
  });
  const tripleState = State.createState(triple, triple.facts, { scope: 'root', version: 2 });
  const generalized = find(triple, tripleState, []);
  assert(Certificate.verifyProof(fullProof(triple, generalized.root)).ok);
  assert.equal(generalized.root.steps.filter(s => s.op === 'count.source').length, 3);
  assert.equal(generalized.root.steps.filter(s => s.op === 'count.compare').length, 2);
  assert.equal(generalized.root.steps.filter(s => s.op === Source.OP).length, 0);
  function possible(clues, opposite) {
    const encoded = Engine.encodeConstraints(triple.N,
      [...clues.map(q => ({ kind: 'clue', ...q })), { kind: 'balance' }]);
    const solver = new Engine.SatSolver();
    for (let v = 0; v < encoded.varCount; v++) solver.newVar();
    encoded.enc.flat().forEach(c => solver.addClause(c));
    triple.facts.forEach((v, cell) => { if (v !== -1) solver.addClause([v ? cell + 1 : -cell - 1]); });
    if (opposite) solver.addClause([triple.target.cell + 1]);
    return solver.ok && solver.solve();
  }
  assert(possible(triple.clues, false));
  assert(!possible(triple.clues, true));
  for (const q of triple.clues) {
    const fewer = triple.clues.filter(p => p !== q);
    assert(possible(fewer, true), 'All three generalized count sources must be necessary');
    rejects({ ...fullProof(triple, generalized.root), clues: fewer });
  }
  summaries.push({ sample: 'three-necessary-counts-8x8', steps: 7, ...generalized.stats });
  // Exactly one call through each real default fixture finder, with the
  // existing checkPattern verifier and unchanged production search budgets.
  const { checkPattern } = require('./check_pattern');
  for (const name of ['b5-7172-r0', 'b-balance-promoted']) {
    const checked = checkPattern(require('./pattern_cases/' + name));
    summaries.push({ sample: 'default-' + name, ops: checked.ops,
      negative: checked.negative, ms: checked.ms });
  }
  console.log(JSON.stringify({ ok: true, publicReplay: true, productionSourceContinuation: true,
    publicBoundInputs: true, defaultFixturesOnce: true, samples: summaries }, null, 2));
}

if (require.main === module) run();
module.exports = { run };
