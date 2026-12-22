'use strict';
const assert = require('node:assert/strict');
const State = require('./proof_state'), Operators = require('./proof_operators'), Cases = require('./proof_cases');
const ref = (id, scope = 'root', version = 2) => version === 2 ? { kind: 'bound', scope, id } : { kind: 'bound', id };
function counted(ctx, facts, st, version = 2) {
  const entry = State.createState(ctx, st, { scope: 'entry', version });
  const state = State.forkState(entry, facts.map(f => ({ kind: 'count', ...f })), { scope: 'root', imports: [] });
  assert(state); return state;
}
function drain(ctx, state, session, quantum = 1) {
  const handle = Operators.createConflictHandle(ctx, state, session), candidates = [];
  for (let i = 0; i < 10000; i++) {
    const slice = { workLeft: quantum, checksLeft: quantum }, result = handle.advance(slice);
    assert(slice.workLeft >= 0 && slice.checksLeft >= 0);
    if (result.status === 'candidate') {
      assert(Operators.checkConflict(ctx, state, result.candidate)); candidates.push(result.candidate);
    } else if (result.status === 'done') return { handle, candidates, record: session.records.at(-1) };
    else assert.equal(result.status, 'paused');
  }
  throw new Error('Conflict iterator failed to finish');
}
const empty = { N: 2, adj: [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]], clues: [], triple: false };

// Every failed candidate is checked once, including the full directed pair domain.
{
  const ctx = { ...empty, adj: [[1], [], [3], []], clues: [{ cell: 0, value: 0 }, { cell: 2, value: 0 }] };
  const state = counted(ctx, [{ cells: [1], side: 'max', value: 1 }, { cells: [3], side: 'max', value: 1 }], [0, -1, 0, -1]);
  const session = Cases.createSession({ ms: 1000, work: 100, checks: 100 }), result = drain(ctx, state, session);
  assert.deepEqual(result.candidates, []); assert.equal(Operators.getConflict(ctx, state), null);
  assert.equal(result.record.work, 26); assert.equal(result.record.checks, 4);
  assert.equal(session.workLeft, 74); assert.equal(session.checksLeft, 96);
  assert(result.record.exhausted); assert.equal(result.record.stopReason, 'done');
  result.handle.close('consumer-close'); assert(result.record.exhausted);
  assert.equal(result.record.stopReason, 'done'); assert.deepEqual(result.handle.advance(), { status: 'done' });
}
// Clue, triple, bound and late pair conflicts share the public deterministic checker.
{
  const fixtures = [
    [{ ...empty, clues: [{ cell: 0, value: 0 }] }, [0, 1, -1, -1], [], 'clue-conflict'],
    [{ N: 3, adj: Array.from({ length: 9 }, () => []), clues: [], triple: true },
      [-1, -1, -1, -1, -1, -1, 1, 1, 1], [], 'triple-conflict'],
    [empty, [1, -1, -1, -1], [{ cells: [0, 1], side: 'exact', value: 0 }], 'bound-conflict'],
    [empty, [-1, -1, -1, -1], [{ cells: [0], side: 'min', value: 1 },
      { cells: [0, 1], side: 'max', value: 0 }], 'bound-pair-conflict'],
  ];
  for (const [ctx, st, facts, type] of fixtures) {
    const state = facts.length ? counted(ctx, facts, st) : State.createState(ctx, st);
    const sync = Operators.getConflict(ctx, state); assert.equal(sync.type, type);
    const session = { workLeft: 1000, checksLeft: 1000 }, result = drain(ctx, state, session);
    assert.deepEqual(result.candidates[0], sync); assert(result.record.exhausted);
  }
  for (const version of [1, 2]) {
    const state = counted(empty, [{ cells: [0], side: 'min', value: 1 },
      { cells: [0, 1], side: 'max', value: 0 }], [-1, -1, -1, -1], version);
    const session = { workLeft: 100, checksLeft: 100 }, result = drain(empty, state, session);
    assert.deepEqual(result.candidates[0], { type: 'bound-pair-conflict', lower: ref(1, 'root', version),
      upper: ref(2, 'root', version), low: 1, high: 0 });
    assert.equal(result.record.checks, 3); assert.equal(result.record.work, 8);
  }
}
// Authorized assumption conflicts have the same highest priority as the sync API.
{
  const parent = State.createState(empty, [1, -1, -1, -1]);
  const state = State.forkState(parent, [{ kind: 'cell', cell: 0, val: 0 }], { scope: 'root/child', imports: [] });
  const session = { workLeft: 10, checksLeft: 10 }, handle = Operators.createConflictHandle(empty, state, session);
  const result = handle.advance({ workLeft: 1, checksLeft: 1 });
  assert.equal(result.status, 'candidate'); assert.deepEqual(result.candidate, Operators.getConflict(empty, state));
  assert.equal(result.candidate.type, 'assume-conflict'); assert(Operators.checkConflict(empty, state, result.candidate));
  assert(!session.records[0].exhausted); handle.close('incumbent');
  assert.equal(session.records[0].stopReason, 'incumbent'); assert(!session.records[0].exhausted);
}
// Slice or shared budget exhaustion keeps the exact unconsumed item for resume.
{
  const ctx = { ...empty, adj: [[1], [], [3], []], clues: [{ cell: 0, value: 0 }, { cell: 2, value: 0 }] };
  const state = State.createState(ctx, [0, -1, 0, 1]), session = Cases.createSession({ ms: 1000, work: 10, checks: 10 });
  const handle = Operators.createConflictHandle(ctx, state, session), record = session.records[0];
  assert.equal(handle.advance({ workLeft: 0, checksLeft: 1 }).status, 'paused');
  assert.equal(handle.advance({ workLeft: 1, checksLeft: 0 }).status, 'paused');
  assert.equal(record.work, 0); assert.equal(session.workLeft, 10);
  assert.equal(handle.advance({ workLeft: 1, checksLeft: 1 }).status, 'paused');
  assert.equal(record.work, 1); assert.equal(record.checks, 1);
  session.workLeft = 0;
  assert.equal(handle.advance({ workLeft: 1, checksLeft: 1 }).status, 'paused');
  assert.equal(record.stopReason, 'total-budget'); assert.equal(record.work, 1);
  session.workLeft = 10; session.checksLeft = 0;
  assert.equal(handle.advance({ workLeft: 1, checksLeft: 1 }).status, 'paused'); assert.equal(record.work, 1);
  session.checksLeft = 10;
  const result = handle.advance({ workLeft: 1, checksLeft: 1 }); assert.equal(result.status, 'candidate');
  assert.equal(result.candidate.clue.cell, 2); assert.equal(record.work, 2);
  assert.equal(record.checks, 2); assert(!record.exhausted); handle.close('test-finished');
}
// A custom shared take function is charged once, without double-debiting the slice.
{
  const ctx = { ...empty, clues: [{ cell: 0, value: 0 }] }, state = State.createState(ctx, [0, 1, -1, -1]);
  const calls = [], session = { admit: false, take(work, checks) { calls.push([work, checks]); return this.admit; } };
  const handle = Operators.createConflictHandle(ctx, state, session), slice = { workLeft: 2, checksLeft: 2 };
  assert.equal(handle.advance(slice).status, 'paused'); assert.deepEqual(slice, { workLeft: 2, checksLeft: 2 });
  session.admit = true;
  assert.equal(handle.advance(slice).status, 'candidate'); assert.deepEqual(slice, { workLeft: 1, checksLeft: 1 });
  assert.deepEqual(calls, [[1, 1], [1, 1]]); assert.equal(session.records[0].work, 1); handle.close();
}
// Parent updates and returned candidates cannot mutate the fixed entry snapshot.
{
  const ctx = { ...empty, adj: [[1], [], [], []], clues: [{ cell: 0, value: 0 }] };
  const initial = State.createState(ctx, [0, -1, -1, -1]), session = { workLeft: 100, checksLeft: 100 };
  const handle = Operators.createConflictHandle(ctx, initial, session);
  const branch = State.forkState(initial, [{ cell: 1, val: 1 }], { scope: 'child', imports: [] });
  assert(Operators.getConflict(ctx, branch)); ctx.clues[0].value = 1;
  let result; for (let i = 0; i < 20; i++) { result = handle.advance({ workLeft: 1, checksLeft: 1 }); if (result.status === 'done') break; }
  assert.equal(result.status, 'done'); assert(session.records[0].exhausted); ctx.clues[0].value = 0;
  const childSession = { workLeft: 100, checksLeft: 100 }, child = Operators.createConflictHandle(ctx, branch, childSession);
  const found = child.advance(); assert.equal(found.status, 'candidate'); found.candidate.clue.value = 99;
  assert.equal(Operators.getConflict(ctx, branch).clue.value, 0);
  assert.equal(State.snapshot(branch).st[1], 1); child.close();
}
// Natural empty completion differs from cancellation, deadline, close and errors.
{
  const state = State.createState(empty, [-1, -1, -1, -1]);
  const session = {}, handle = Operators.createConflictHandle(empty, state, session);
  assert.equal(handle.advance().status, 'done'); assert(session.records[0].exhausted); assert.equal(session.records[0].work, 0);
  for (const [options, reason] of [[{ cancelled: true }, 'cancelled'], [{ deadline: Date.now() - 1 }, 'deadline']]) {
    const h = Operators.createConflictHandle(empty, state, options);
    assert.equal(h.advance().status, 'done'); assert(!options.records[0].exhausted); assert.equal(options.records[0].stopReason, reason);
    h.close('ignored'); assert.equal(options.records[0].stopReason, reason);
  }
  const closed = {}, h = Operators.createConflictHandle(empty, state, closed);
  h.close('consumer-close'); h.close('different'); assert.equal(h.advance().status, 'done');
  assert.equal(closed.records[0].stopReason, 'consumer-close'); assert(!closed.records[0].exhausted);
  const wrong = {}, invalid = Operators.createConflictHandle({ ...empty }, state, wrong);
  assert.equal(invalid.advance().status, 'done'); assert.equal(wrong.records[0].stopReason, 'invalid-state'); assert(!wrong.records[0].exhausted);
  for (const slice of ['bad', [], { workLeft: NaN }, { workLeft: -1 }, { checksLeft: Infinity }]) {
    const options = {}, h = Operators.createConflictHandle(empty, state, options);
    assert.equal(h.advance(slice).status, 'done'); assert.equal(options.records[0].stopReason, 'invalid-slice'); assert(!options.records[0].exhausted);
  }
  const broken = { take() { throw new Error('test failure'); } }, ctx = { ...empty, clues: [{ cell: 0, value: 0 }] };
  const error = Operators.createConflictHandle(ctx, State.createState(ctx, [0, -1, -1, -1]), broken);
  assert.equal(error.advance().status, 'done'); assert.equal(broken.records[0].stopReason, 'error'); assert(!broken.records[0].exhausted);
}
console.log('PASS: resumable conflict candidates, shared slice budgets, fixed snapshots and honest exhaustion records');
