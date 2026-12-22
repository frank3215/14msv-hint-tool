'use strict';
const assert = require('node:assert/strict');
const vm = require('node:vm'), fs = require('node:fs');
const State = require('./proof_state'), Operators = require('./proof_operators');
const Core = require('./proof_core');
const copy = value => JSON.parse(JSON.stringify(value));
const ctx = { N: 3, adj: Array.from({ length: 9 }, () => []), clues: [{ cell: 8, value: 1 }], triple: true };
ctx.adj[8] = [0, 1, 2];
const ref = (id, scope = 'root') => ({ kind: 'bound', scope, id });
const step = (id, cells, side, value, type, from, extra = {}) =>
  ({ kind: 'bound', id, bound: { cells, side, value }, rule: { type, from, ...extra } });
function apply(c, state, s) {
  const effect = Operators.inspectOperator(c, state, s);
  assert(effect, JSON.stringify(s));
  const next = State.commitChecked(state, effect); assert(next); return next;
}
function assumed(c, facts, st = Array(9).fill(-1)) {
  const parent = State.createState(c, st, { scope: 'entry', version: 2 });
  return State.forkState(parent, facts.map(b => ({ kind: 'count', ...b })), { scope: 'root', imports: [] });
}
function runSegment(c, state, steps) {
  for (const s of steps) state = apply(c, state, s);
  return state;
}
function collect(handle, limit = 200000) {
  const out = [];
  for (let i = 0; i < limit; i++) {
    const slice = { workLeft: 32, checksLeft: 2 }, r = handle.advance(slice);
    assert(slice.workLeft >= 0 && slice.workLeft <= 32);
    if (r.status === 'candidate') out.push(r.candidate);
    else if (r.status === 'done') return out;
    else assert.equal(r.status, 'paused');
  }
  throw new Error('Generator did not finish within test work limit');
}

// Opaque storage, defensive copies and one-shot, state-specific checked effects.
{
  const initial = Array(9).fill(-1), s = State.createState(ctx, initial);
  initial[0] = 1; ctx.adj[8].push(3);
  const source = step(1, [0, 1, 2], 'exact', 1, 'source', [{ kind: 'clue', cell: 8, value: 1 }]);
  const e = Operators.inspectOperator(ctx, s, source); assert(e);
  ctx.adj[8].pop();
  assert.equal(State.installChecker, undefined);
  assert.equal(State.claimOperatorCapability(), null);
  assert.equal(State.commitChecked(s, copy(e)), null);
  assert.equal(State.commitChecked(State.createState(ctx, Array(9).fill(-1)), e), null);
  e.facts[0].content.cells[0] = 7; e.before[0] = 1; e.after[0] = 1;
  const next = State.commitChecked(s, e); assert(next);
  assert.equal(State.commitChecked(s, e), null);
  assert.equal(State.snapshot(s).facts.length, 0);
  assert.equal(State.snapshot(next).revision, 1);
  const snap = State.snapshot(next), f = State.readFact(next, ref(1));
  snap.st[0] = 1; snap.facts[0].bound.value = 3; f.content.cells[0] = 7;
  assert.deepEqual(State.readFact(next, ref(1)).content, { cells: [0, 1, 2], side: 'exact', value: 1 });
  assert.equal(State.snapshot(next).st[0], -1);
  assert.equal(State.readFact(next, { kind: 'mine-fact', scope: 'root', id: 1 }), null);
  assert.equal(Operators.inspectOperator({ ...ctx }, next, source), null);
  const repeat = { ...source, id: 1 }; assert.equal(Operators.inspectOperator(ctx, next, repeat), null);
  assert.equal(State.createState(ctx, [-1, 2]), null);
  assert.equal(State.createState(ctx, [-1], { version: null }), null);
}
// Source contracts do not relabel evidence or use unselected numbers.
{
  const s = State.createState(ctx, Array(9).fill(-1));
  for (const bad of [
    step(1, [0, 1, 2], 'max', 1, 'source', [{ kind: 'clue', cell: 8 }]),
    step(1, [0, 1, 2], 'exact', 1, 'source', [{ kind: 'clue', cell: 7 }]),
    step(1, [0, 1, 2], 'exact', 1, 'source', [{ kind: 'clue', cell: 8, value: 2 }]),
    step(1, [0, 2, 1], 'exact', 1, 'source', [{ kind: 'clue', cell: 8 }]),
    step(1, [0, 1, 2], 'exact', 2, 'source', [{ kind: 'triple', cells: [0, 1, 2] }]),
    step(1, [0, 1, 3], 'max', 2, 'source', [{ kind: 'triple', cells: [0, 1, 3] }]),
    step(1, [0, 1], 'max', 1, 'source', [{ kind: 'capacity', cells: [0, 1] }]),
    step(1, [0, 1, 2], 'exact', 1, 'source', [{ kind: 'total' }]),
    step(1, [0, 1, 2], 'exact', 1, 'source', [ref(1)]),
  ]) assert.equal(Operators.inspectOperator(ctx, s, bad), null, JSON.stringify(bad));
  assert(Operators.inspectOperator(ctx, s, step(1, [0, 1, 2], 'max', 2, 'source', [{ kind: 'triple', cells: [0, 1, 2] }])));
  assert(Operators.inspectOperator(ctx, s, step(1, [0, 1], 'max', 2, 'source', [{ kind: 'capacity', cells: [0, 1] }])));
  for (const mode of ['wall', 'multi', 'liar']) {
    const c = { ...ctx, [mode]: true }, state = State.createState(c, Array(9).fill(-1));
    assert.equal(Operators.inspectOperator(c, state, step(1, [0, 1, 2], 'max', 2, 'source', [{ kind: 'triple', cells: [0, 1, 2] }])), null);
  }
}
// Imports are fixed at branch entry; no sibling/forward/cross-family refs.
{
  const parent = apply(ctx, State.createState(ctx, Array(9).fill(-1)),
    step(1, [0, 1, 2], 'exact', 1, 'source', [{ kind: 'clue', cell: 8 }]));
  const child = State.forkState(parent, [{ kind: 'cell', cell: 0, val: 1 }], { scope: 'root/a', imports: [ref(1)] });
  assert(child); assert.equal(State.nextId(child), 1);
  assert(State.readFact(child, ref(1)));
  assert.equal(State.forkState(parent, [], { scope: 'root/a', imports: [ref(2)] }), null);
  assert.equal(State.forkState(parent, [], { scope: 'root/a', imports: [ref(1), ref(1)] }), null);
  assert.equal(State.forkState(parent, [{ cell: 0, val: 0 }, { cell: 0, val: 1 }], { scope: 'root/a' }), null);
  assert.equal(State.forkState(child, [], { scope: 'root', imports: [] }), null);
  const next = apply(ctx, child, step(1, [1, 2], 'exact', 0, 'reduce-known', [ref(1)]));
  assert.equal(State.readFact(parent, ref(1, 'root/a')), null);
  assert.equal(State.readFact(next, ref(1)).content.cells.length, 3);
  assert.equal(Operators.inspectOperator(ctx, next, step(2, [1, 2], 'exact', 0, 'sum', [ref(1, 'root/b')])), null);
  assert.equal(Operators.inspectOperator(ctx, next, step(2, [1, 2], 'exact', 0, 'sum', [ref(2, 'root/a')])), null);
  assert.notEqual(State.key(parent), State.key(next));
}
// Exact/min/max projection, full fill and declared partial fill.
{
  for (const [side, value, known, out] of [
    ['exact', 1, 1, 0], ['min', 0, 1, 0], ['max', 2, 0, 1],
  ]) {
    const st = Array(9).fill(-1); st[0] = known;
    const s = assumed(ctx, [{ cells: [0, 1], side, value }], st);
    const e = Operators.inspectOperator(ctx, s, step(2, [1], side, out, 'reduce-known', [ref(1)])); assert(e);
  }
  const st = Array(9).fill(-1); st[0] = 1;
  let s = assumed(ctx, [{ cells: [0, 1, 2], side: 'exact', value: 1 }], st);
  const fill = { kind: 'derive', rule: { type: 'count-fill', from: ref(1) }, conclusions: [{ cell: 1, val: 0 }, { cell: 2, val: 0 }] };
  assert.equal(Operators.inspectOperator(ctx, s, { ...fill, conclusions: fill.conclusions.slice(0, 1) }), null);
  assert.equal(Operators.inspectOperator(ctx, s, { ...fill, conclusions: [...fill.conclusions, fill.conclusions[0]] }), null);
  assert(Operators.inspectOperator(ctx, s, { ...fill, rule: { ...fill.rule, partial: true }, conclusions: fill.conclusions.slice(0, 1) }));
  assert.equal(Operators.inspectOperator(ctx, s, { ...fill, rule: { ...fill.rule, partial: true }, conclusions: [] }), null);
  s = apply(ctx, s, fill); assert.deepEqual(State.snapshot(s).st.slice(0, 3), [1, 0, 0]);
  assert.deepEqual(State.readFact(s, ref(1)).content.cells, [0, 1, 2]);
}
// Role-aware arithmetic and exact partition full-cover verification.
{
  const s = assumed(ctx, [
    { cells: [0, 1, 2, 3], side: 'exact', value: 2 },
    { cells: [0, 1], side: 'exact', value: 1 },
    { cells: [2, 3], side: 'max', value: 1 },
  ]);
  assert(Operators.inspectOperator(ctx, s, step(4, [2, 3], 'exact', 1, 'partition-tight', [ref(1), ref(2), ref(3)])));
  assert(Operators.inspectOperator(ctx, s, step(4, [2, 3], 'min', 1, 'remainder', [ref(1), ref(2)])));
  assert(Operators.inspectOperator(ctx, s, step(4, [0, 1], 'min', 1, 'remainder', [ref(1), ref(3)])));
  assert.equal(Operators.inspectOperator(ctx, s, step(4, [0, 1], 'exact', 1, 'remainder', [ref(1), ref(3)])), null);
  assert(Operators.inspectOperator(ctx, s, step(4, [0, 1, 2, 3], 'max', 2, 'sum', [ref(2), ref(3)])));
  assert.equal(Operators.inspectOperator(ctx, s, step(4, [0, 1, 2, 3], 'exact', 2, 'sum', [ref(2), ref(3)])), null);
  assert.equal(Operators.inspectOperator(ctx, s, step(4, [0, 1], 'exact', 1, 'partition-tight', [ref(1), ref(2), ref(2)])), null);
  const missing = assumed(ctx, [{ cells: [0, 1, 2], side: 'exact', value: 1 },
    { cells: [0], side: 'max', value: 0 }, { cells: [1], side: 'max', value: 1 }]);
  assert.equal(Operators.inspectOperator(ctx, missing, step(4, [1], 'exact', 1, 'partition-tight', [ref(1), ref(2), ref(3)])), null);
  const t = assumed(ctx, [{ cells: [0, 1], side: 'min', value: 1 }, { cells: [0, 1], side: 'exact', value: 1 }]);
  assert.equal(Operators.inspectOperator(ctx, t, step(3, [0, 1], 'exact', 1, 'tight', [ref(1), ref(2)])), null);
}
// Exclusive intersection, clique and comparison cover inspect without search.
{
  const s = assumed(ctx, [
    { cells: [0, 1], side: 'exact', value: 1 }, { cells: [0, 2], side: 'max', value: 1 },
    { cells: [1, 2], side: 'min', value: 1 },
  ]);
  assert(Operators.inspectOperator(ctx, s, step(4, [0], 'max', 0, 'intersection', [ref(1), ref(2), ref(3)], { via: 'exclusive' })));
  assert.equal(Operators.inspectOperator(ctx, s, step(4, [0], 'max', 0, 'intersection', [ref(1), ref(1), ref(3)], { via: 'exclusive' })), null);
  const c = assumed(ctx, [{ cells: [0, 1], side: 'exact', value: 1 }, { cells: [0, 2], side: 'max', value: 1 }, { cells: [1, 2], side: 'max', value: 1 }]);
  assert(Operators.inspectOperator(ctx, c, step(4, [0, 1, 2], 'max', 1, 'clique', [ref(1), ref(2), ref(3)])));
  assert.equal(Operators.inspectOperator(ctx, c, step(4, [0, 1, 2], 'exact', 1, 'clique', [ref(1), ref(2), ref(3)])), null);
  const d = assumed(ctx, [{ cells: [0, 1], side: 'min', value: 1 }, { cells: [0, 2], side: 'exact', value: 1 }, { cells: [1, 3], side: 'max', value: 1 }]);
  const cover = step(4, [2, 3], 'max', 1, 'source-cover', [ref(3)],
    { replacements: [{ index: 0, low: 2, high: 1, comparison: { lower: [ref(1)], upper: [ref(2)] } }] });
  assert(Operators.inspectOperator(ctx, d, cover));
  const bad = copy(cover); delete bad.rule.replacements[0].comparison; bad.rule.replacements[0].trace = [];
  assert.equal(Operators.inspectOperator(ctx, d, bad), null);
}
// Explicit conflicts never equate a failed generator with refutation.
{
  const st = Array(9).fill(-1); st[0] = st[1] = st[2] = 1;
  const s = State.createState(ctx, st), cf = Operators.getConflict(ctx, s);
  assert(cf); assert(Operators.checkConflict(ctx, s, cf));
  assert.equal(Operators.checkConflict(ctx, s, { ...cf, remaining: 99 }), null);
  const c = { ...ctx, clues: [] }, t = State.createState(c, st);
  assert.equal(Operators.getConflict(c, t).type, 'triple-conflict');
  assert.equal(Operators.checkConflict(c, t, { type: 'triple-conflict', cells: [0, 1, 3] }), null);
  const b = assumed(ctx, [{ cells: [0, 1], side: 'exact', value: 0 }], st);
  assert(Operators.checkConflict(ctx, b, { type: 'bound-conflict', from: ref(1) }));
  assert.equal(Operators.checkConflict(ctx, b, { type: 'bound-conflict', from: ref(1), cells: [7] }), null);
  const a = State.forkState(t, [{ cell: 0, val: 0 }], { scope: 'child', imports: [] });
  assert.equal(Operators.getConflict(c, a).type, 'assume-conflict');
  const pair = assumed(ctx, [{ cells: [3], side: 'min', value: 1 }, { cells: [3, 4], side: 'max', value: 0 }]);
  assert(Operators.checkConflict(ctx, pair, { type: 'bound-pair-conflict', lower: ref(1), upper: ref(2) }));
}
// The critical non-target whole automatically yields all four exact parts.
{
  const N = 8, rows = ['2....2..', '........', '..5.....', '........', '........', '........', '........', '........'];
  const c = { N, clues: [{ cell: 0, value: 2 }, { cell: 18, value: 5 }], adj: Core.buildAdj(N), triple: true };
  const st = Array.from(Core.parseRows(N, rows)); st[3] = 1;
  const s = State.createState(c, st), session = { workLeft: 500000 }, handle = Operators.generateExactPartitions(c, s, session);
  const candidates = collect(handle);
  const wanted = ['9:1', '10,17:1', '11,19:1', '25,26,27:2'].sort();
  const found = candidates.find(p => p.parts.map(b => b.cells.join(',') + ':' + b.value).sort().join('|') === wanted.join('|'));
  assert(found, 'Missing non-target saturated partition');
  assert(found.steps.every(s => s.kind === 'bound' && !s.conclusions));
  assert.equal(found.steps.filter(s => s.rule.type === 'partition-tight').length, 4);
  let next = runSegment(c, s, found.steps);
  const mine = State.listFacts(next).find(f => f.content.side === 'exact' && sameArray(f.content.cells, [9]));
  assert(mine); next = apply(c, next, { kind: 'derive', rule: { type: 'count-fill', from: ref(mine.id) }, conclusions: [{ cell: 9, val: 1 }] });
  assert.equal(State.snapshot(next).st[9], 1);
  const imports = State.listFacts(next).map(f => ref(f.id, f.scope));
  for (const val of [0, 1]) {
    const child = State.forkState(next, [{ cell: 10, val }], { scope: 'root/case' + val, imports });
    const exact = State.listFacts(child).find(f => f.content.side === 'exact' && sameArray(f.content.cells, [10, 17]));
    const filled = apply(c, child, { kind: 'derive', rule: { type: 'count-fill', from: ref(exact.id) }, conclusions: [{ cell: 17, val: 1 - val }] });
    assert.equal(State.snapshot(filled).st[17], 1 - val);
  }
  assert(session.records[0].exhausted); assert.equal(session.records[0].stopReason, 'done');
  for (const mirror of [false, true]) for (let turn = 0; turn < 4; turn++) {
    const move = cell => {
      let row = Math.floor(cell / N), col = cell % N;
      if (mirror) col = N - 1 - col;
      for (let i = 0; i < turn; i++) [row, col] = [col, N - 1 - row];
      return row * N + col;
    };
    const rotated = Array(N * N); st.forEach((v, cell) => { rotated[move(cell)] = v; });
    const rc = { ...c, clues: c.clues.map(q => ({ ...q, cell: move(q.cell) })) };
    const rs = State.createState(rc, rotated), out = collect(Operators.generateExactPartitions(rc, rs, { workLeft: 500000 }));
    const desired = [[9], [10, 17], [11, 19], [25, 26, 27]].map((cells, i) =>
      cells.map(move).sort((a, b) => a - b).join(',') + ':' + [1, 1, 1, 2][i]).sort().join('|');
    const proof = out.find(p => p.parts.map(b => b.cells.join(',') + ':' + b.value).sort().join('|') === desired);
    assert(proof, 'Missing transformed partition'); runSegment(rc, rs, proof.steps);
  }
}
function sameArray(a, b) { return a.length === b.length && a.every((c, i) => c === b[i]); }
// Same total capacity does not collapse different mathematical partitions.
{
  const s = assumed(ctx, [{ cells: [0, 1, 2, 3], side: 'exact', value: 2 },
    ...[[0, 1], [2, 3], [0, 2], [1, 3]].map(cells => ({ cells, side: 'max', value: 1 }))]);
  const out = collect(Operators.generateExactPartitions(ctx, s, { workLeft: 100000 }));
  const signatures = out.map(p => p.parts.map(b => b.cells.join(',')).sort().join('|'));
  assert(signatures.includes('0,1|2,3')); assert(signatures.includes('0,2|1,3'));
  for (const candidate of out) runSegment(ctx, s, candidate.steps);
}
// Pauses retain work; closing, cancellation and candidate limits do not exhaust.
{
  const s = State.createState(ctx, Array(9).fill(-1)), session = { workLeft: 10000 }, h = Operators.generateOperators(ctx, s, {}, session);
  assert.equal(h.advance({ workLeft: 0, checksLeft: 1 }).status, 'paused');
  assert(!session.records[0].exhausted);
  h.close('consumer-close'); h.close('ignored');
  assert.equal(session.records[0].stopReason, 'consumer-close'); assert(!session.records[0].exhausted);
  const cancelled = { cancelled: true }, ch = Operators.generateOperators(ctx, s, {}, cancelled);
  assert.equal(ch.advance().status, 'done'); assert.equal(cancelled.records[0].stopReason, 'cancelled');
  const custom = { records: [], workLeft: 100, take(w, checks) { this.workLeft -= w; return true; } };
  const g = Operators.generateOperators(ctx, s, {}, custom), slice = { workLeft: 1, checksLeft: 1 };
  g.advance(slice); assert.equal(slice.workLeft, 0); g.close('test-close');
}
// Version one retains its wire shape and side restrictions.
{
  const s = State.createState(ctx, Array(9).fill(-1), { version: 1 });
  const p = { kind: 'bound', id: 1, bound: { cells: [0, 1, 2], side: 'exact', value: 1 },
    rule: { type: 'sum', from: [{ kind: 'clue', cell: 8, side: 'exact' }] } };
  assert(Operators.inspectOperator(ctx, s, p));
  assert.equal(Operators.inspectOperator(ctx, s, { ...p, rule: { type: 'source', from: p.rule.from } }), null);
  const fake = copy(p); fake.rule.from = [{ kind: 'bound', scope: 'root', id: 1 }];
  assert.equal(Operators.inspectOperator(ctx, s, fake), null);
  const session = { workLeft: 10000, maxCandidates: 1 }, h = Operators.generateOperators(ctx, s, {}, session);
  const out = collect(h); assert(out.length);
  for (const c of out) { assert(c.steps.every(s => s.kind !== 'bound' || s.bound)); runSegment(ctx, s, c.steps); }
  assert(!session.records[0].exhausted); assert.equal(session.records[0].stopReason, 'candidate-limit');
}
// UMD has the same API and no facade dependency.
// Actual v1 overlap atoms remain discoverable after both exact remainders.
{
  const N = 7, rows = ['....3..', '.?3..5.', '..F4...', '..4F?..', '..313..', '..223..', '.......'];
  const c = { N, n: N * N, clues: [{ cell: 4, value: 3 }, { cell: 12, value: 5 }], adj: Core.buildAdj(N), triple: true };
  const entry = State.createState(c, Core.parseRows(N, rows), { scope: 'entry', version: 1 });
  let state = State.forkState(entry, [{ kind: 'count', cells: [5, 11], value: 1 }], { scope: 'root', imports: [] });
  const bound = (id, cells, side, value, type, from, conclusions) => ({ kind: 'bound', id,
    bound: { cells, side, value }, rule: { type, from }, ...(conclusions ? { conclusions } : {}) });
  const r = id => ({ kind: 'bound', id });
  const chain = [
    bound(2, [3, 10], 'exact', 2, 'remainder', [{ kind: 'clue', cell: 4, side: 'exact' }, r(1)]),
    bound(3, [6, 13, 18, 19, 20], 'exact', 4, 'remainder', [{ kind: 'clue', cell: 12, side: 'exact' }, r(1)]),
    { kind: 'derive', rule: { type: 'case-count-unit', from: r(2) }, conclusions: [{ cell: 3, val: 1 }, { cell: 10, val: 1 }] },
    bound(4, [6, 13, 18, 19, 20], 'min', 4, 'reduce-known', [r(3)]),
    bound(5, [6, 13, 20], 'max', 2, 'source', [{ kind: 'triple', cells: [6, 13, 20] }]),
    bound(6, [18, 19], 'min', 2, 'remainder', [r(4), r(5)], [{ cell: 18, val: 1 }, { cell: 19, val: 1 }]),
    { kind: 'derive', rule: { type: 'triple-unit', cells: [3, 11, 19] }, conclusions: [{ cell: 11, val: 0 }] },
    { kind: 'derive', rule: { type: 'case-count-unit', from: r(1) }, conclusions: [{ cell: 5, val: 1 }] },
  ];
  for (const expected of chain) {
    const session = { workLeft: 120000 }, h = Operators.generateOperators(c, state, { type: 'goal', target: { cell: 5, value: 1 } }, session);
    let found;
    for (let i = 0; i < 2000; i++) {
      const result = h.advance();
      if (result.status === 'done') break;
      if (result.status !== 'candidate') continue;
      const matches = result.candidate.steps.some(s => expected.kind === 'bound'
        ? s.kind === 'bound' && JSON.stringify(s.bound) === JSON.stringify(expected.bound) && s.rule.type === expected.rule.type
        : s.kind === 'derive' && JSON.stringify(s.conclusions) === JSON.stringify(expected.conclusions));
      if (matches) { found = result.candidate; break; }
    }
    h.close('test-found'); assert(found, 'Not generated: ' + JSON.stringify(expected));
    runSegment(c, state, found.steps); state = apply(c, state, expected);
  }
  assert.equal(State.snapshot(state).st[5], 1);
}
// Old fact families use the same opaque storage and independent legacy adapters.
{
  const adj = Array.from({ length: 9 }, () => []); adj[8] = [0];
  const inputs = [
    [{ N: 3, adj, clues: [{ cell: 8, value: 0 }], multi: true },
      { kind: 'weighted-count', id: 1, count: { cells: [0], value: 0 }, rule: { type: 'weighted-balance', clue: 8, subtract: [] }, conclusions: [{ cell: 0, val: 0 }] }],
    [{ N: 3, adj, clues: [{ cell: 8, value: 0 }], multi: true },
      { kind: 'weighted-parity', id: 1, parity: { cells: [0], value: 0 }, rule: { type: 'parity-combination', clues: [8] }, conclusions: [{ cell: 0, val: 0 }] }],
    [{ N: 3, adj, clues: [{ cell: 8, value: 0 }] },
      { kind: 'linear-bound', id: 1, bound: { terms: [[0, -1]], min: 0 }, rule: { type: 'linear-combination', from: [{ kind: 'clue', cell: 8, side: 'max' }] }, conclusions: [{ cell: 0, val: 0 }] }],
    [{ N: 3, adj, clues: [{ cell: 8, value: 1 }] },
      { kind: 'mine-fact', id: 1, fact: { type: 'group', cells: [0] }, rule: { type: 'group-source', from: { kind: 'clue', cell: 8 } }, conclusions: [{ cell: 0, val: 1 }] }],
  ];
  for (const [c, s] of inputs) {
    const state = State.createState(c, Array(9).fill(-1), { version: 1 }), effect = Operators.inspectOperator(c, state, s);
    assert(effect, s.kind); assert.equal(effect.trust, 'legacy');
    const next = State.commitChecked(state, effect); assert(next);
    assert.equal(State.nextId(next, s.kind), 2); assert.equal(State.snapshot(next).facts[0].kind, s.kind);
    const fake = copy(s); fake.conclusions[0].val = 1 - fake.conclusions[0].val;
    assert.equal(Operators.inspectOperator(c, state, fake), null);
  }
}
{
  const sandbox = { HintCountBoundsCore: require('./count_bounds_core'), HintEngine: require('./engine') };
  sandbox.self = sandbox; vm.createContext(sandbox);
  for (const file of ['outside_rules.js', 'proof_composition.js', 'proof_state.js', 'proof_operators.js']) vm.runInContext(fs.readFileSync(__dirname + '/' + file, 'utf8'), sandbox);
  assert(sandbox.HintProofState && sandbox.HintProofOperators);
  assert(!fs.readFileSync(__dirname + '/proof_operators.js', 'utf8').includes("require('./count_bounds.js')"));
}
console.log('PASS: opaque state, scoped references, checked effects, atomic v1/v2 arithmetic and complete non-target partitions');
