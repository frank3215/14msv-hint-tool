'use strict';
// One scoped acceptance command: two default B samples, parity mathematics,
// real published-source continuation, and the existing L parity tests.
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const path = require('node:path');
const Check = require('./check_pattern');
const Core = require('./proof_core');
const State = require('./proof_state');
const Certificate = require('./proof_certificate');
const Parity = require('./proof_group_parity');
const Compare = require('./proof_count_difference');
const Support = require('./pattern_cases/b-parity-support');
const Existing = require('./pattern_cases/b-balance-support');
const ref = Support.refOf;
function atom(state, op, premises, prop, args = {}) {
  return { kind: 'operator', op, args, premises,
    claims: [{ id: State.nextId(state, 'prop'), prop }], children: [] };
}
function source(ctx, state, q) {
  const all = ctx.adj[q.cell], cells = all.filter(c => State.snapshot(state).st[c] === -1);
  const flags = all.filter(c => State.snapshot(state).st[c] === 1).length;
  return atom(state, 'count.source', [{ kind: 'clue', cell: q.cell, value: q.value }],
    { theory: 'count', body: { cells: cells.sort((a, b) => a - b),
      side: 'exact', value: q.value - flags } });
}
function signedKnownMineSources() {
  const ctx = Support.context({ rows: ['?2??', '?..?', '????', '..1?'],
    clues: [{ cell: 1, value: 2 }, { cell: 14, value: 1 }],
    target: { cell: 13, value: 1 } });
  let state = State.createState(ctx, ctx.facts);
  const prefix = [];
  const emit = step => { state = Support.publish(ctx, state, step); prefix.push(step); return step; };
  const C = emit(source(ctx, state, ctx.clues[0]));
  const other = emit(source(ctx, state, ctx.clues[1]));
  const lower = emit(atom(state, 'count.project', [ref(C)],
    { theory: 'count', body: { cells: [5], side: 'min', value: 1 } }));
  const upper = emit(atom(state, 'count.project', [ref(C)],
    { theory: 'count', body: { cells: [5], side: 'max', value: 1 } }));
  emit(atom(state, 'count.tight', [ref(lower), ref(upper)],
    { theory: 'count', body: { cells: [5], side: 'exact', value: 1 } }));
  emit(atom(state, 'count.sum', [ref(C), ref(other)],
    { theory: 'count', body: { cells: [5, 6, 13], side: 'exact', value: 3 } }));
  const findDifference = (positive, negative, value) => {
    const c = [...Compare.generateCompare(ctx, State.snapshot(state))].find(c => {
      const b = c.steps[0].claims[0].prop.body;
      return JSON.stringify(b.positive) === JSON.stringify(positive) &&
        JSON.stringify(b.negative) === JSON.stringify(negative) && b.value === value;
    });
    assert(c);
    return emit(c.steps[0]);
  };
  const positive = findDifference([6, 13], [], 2);
  const negative = findDifference([], [6, 13], -2);
  const fill = { kind: 'operator', op: 'count.fill', args: {}, premises: [ref(C)],
    claims: [5, 6].map((cell, i) => ({ id: State.nextId(state, 'prop') + i,
      prop: { theory: 'bool', body: { cell, val: 1 } } })), children: [] };
  emit(fill);
  assert.equal(State.snapshot(state).st[6], 1);
  assert.equal(State.snapshot(state).st[13], -1);
  const baseState = state, basePrefix = prefix.slice();
  for (const difference of [positive, negative]) {
    state = baseState;
    prefix.splice(0, prefix.length, ...basePrefix);
    const before = state;
    const local = State.snapshot(state);
    local.facts = local.facts.filter(f => ref(difference).kind === f.kind &&
      ref(difference).id === f.id);
    const candidate = [...Parity.generateCombine(ctx, local)].find(c =>
      c.steps[0].premises.length === 1 &&
      JSON.stringify(c.steps[0].claims[0].prop.body) ===
        JSON.stringify({ cells: [13], value: 1 }));
    assert(candidate, '正负已知雷扣除后均应留下另一组的奇数雷');
    candidate.steps[0].claims[0].id = State.nextId(state, 'prop');
    const step = emit(candidate.steps[0]);
    const noSource = structuredClone(step);
    noSource.premises = [];
    assert.equal(Certificate.inspectOperator(ctx, before, noSource), null);
    const staleParity = structuredClone(step);
    staleParity.claims[0].prop.body.value = 0;
    assert.equal(Certificate.inspectOperator(ctx, before, staleParity), null,
      '未扣除已知正/负雷的旧奇偶必须拒绝');
    const replay = Certificate.replayNode(ctx, Support.rootOf(prefix),
      State.createState(ctx, ctx.facts), { type: 'segment' }, []);
    assert.equal(replay.status, 'proved', replay.error);
  }
  console.log('PASS exact positive/negative differences: public count sources → differences → ' +
    'known mine fill → recomputed parity; missing source / stale parity rejected');
}
function naturalAmbiguity() {
  for (const rows of [
    ['?2??', '?..?', '????', '????'],
    ['.1??', '?..?', '????', '????'],
  ]) {
    const value = Number(rows[0][1]);
    const ctx = Support.context({ rows, clues: [{ cell: 1, value }], target: { cell: 5, value: 1 } });
    let state = State.createState(ctx, ctx.facts);
    const count = source(ctx, state, ctx.clues[0]);
    state = Support.publish(ctx, state, count);
    assert(!Parity.canGenerate(ctx, State.snapshot(state)),
      '非 L 盘仅有普通 count 不触发奇偶发现');
    assert(!Parity.canGenerate({ ...ctx, balance: true }, State.snapshot(state)),
      '只有 B 标志也不能代替已发表差分');
    const difference = atom(state, 'count.compare', [ref(count)],
      { theory: 'color-difference', body: { positive: count.claims[0].prop.body.cells,
        negative: [], side: 'exact', value } }, { signs: [1] });
    state = Support.publish(ctx, state, difference);
    assert(Parity.canGenerate(ctx, State.snapshot(state)),
      '普通盘实际已发表 exact 差分应触发奇偶发现');
    const sourceSnapshot = State.snapshot(state);
    sourceSnapshot.facts = sourceSnapshot.facts.filter(f => f.id === difference.claims[0].id);
    const parityCandidate = [...Parity.generateCombine(ctx, sourceSnapshot)][0];
    assert(parityCandidate);
    const parityStep = parityCandidate.steps[0];
    parityStep.claims[0].id = State.nextId(state, 'prop');
    state = Support.publish(ctx, state, parityStep);
    const snap = State.snapshot(state);
    snap.facts = snap.facts.filter(f => f.content?.theory === Parity.THEORY);
    assert.equal([...Parity.generateTight(ctx, snap)].length, 0,
      '两格偶数或三格奇数的自然范围不唯一');
    const step = atom(state, Parity.OP_TIGHT, [ref(parityStep)],
      { theory: 'count', body: { cells: parityStep.claims[0].prop.body.cells,
        side: 'exact', value: value & 1 } });
    assert.equal(Certificate.inspectOperator(ctx, state, step), null);
  }
  console.log('PASS published-fact generation gate (ordinary count/B flag alone rejected; ' +
    'actual exact difference accepted); parity-only tight remains ambiguous for even2 / odd3');
}
function additionalInputs() {
  const [original, promotion] = Support.results;
  Support.checkContinuation(original.ctx, original.root.steps);
  assert.equal(original.rendered.analysis.f, 1);
  assert.equal(promotion.rendered.analysis.f, 2);
  assert.equal(original.rendered.analysis.source.prop.body.value, 2);
  assert.equal(promotion.rendered.analysis.source.prop.body.value, 3);
  const changed = structuredClone(promotion.fixture.board);
  changed.rows[0] = 'F.2?F';
  changed.clues[0].value = 2; changed.evidence[0].value = 2;
  const ctx = Support.context(changed);
  const models = Existing.enumerateBalanceModels(ctx.N, ctx.facts, ctx.clues, { collect: true });
  assert(models.models.some(m => m.cells[ctx.target.cell] === 0),
    '推广授权 clue3 的变化必须真实参与；clue2 允许 A 空');
  for (const r of Support.results) {
    const models = Existing.enumerateBalanceModels(r.proof.N, r.proof.facts, [], { collect: true });
    assert(models.models.some(m => m.cells[r.proof.target.cell] === 0));
    const noB = Uint8Array.from(r.proof.facts, x => x === 1 ? 1 : 0);
    const q = r.proof.clues[0];
    const candidates = r.ctx.adj[q.cell].filter(c => r.proof.facts[c] === -1 &&
      c !== r.proof.target.cell);
    const flags = r.ctx.adj[q.cell].filter(c => r.proof.facts[c] === 1).length;
    candidates.slice(0, q.value - flags).forEach(c => { noB[c] = 1; });
    assert.equal(noB[r.proof.target.cell], 0);
    assert.equal(r.ctx.adj[q.cell].reduce((sum, c) => sum + noB[c], 0), q.value);
  }
  const changedDigits = structuredClone(original.proof);
  changedDigits.rows = ['F.27?', '.....', '8....', '.....', '.....'];
  assert.deepEqual(Array.from(Core.parseRows(changedDigits.N, changedDigits.rows)),
    original.proof.facts);
  assert(require('./prover').verifyProof(changedDigits).ok);
  console.log('PASS real published source+Bline continuation / promotion clue3 necessity / ' +
    'clue and B countermodels / unauthorized digits unchanged certificate');
}
function main() {
  for (const name of ['b5-7172-r1', 'b5-7172-r1-promoted']) {
    const result = Check.checkPattern(require('./pattern_cases/' + name));
    console.log('PASS check_pattern ' + name + ': ' + result.ops.join(' → '));
  }
  signedKnownMineSources();
  naturalAmbiguity();
  additionalInputs();
  const oldL = spawnSync(process.execPath, [path.join(__dirname, 'pattern_cases',
    'l-group-parity-support.js'), 'l-group-parity-original', 'l-group-parity-promoted'],
  { cwd: path.resolve(__dirname, '..'), encoding: 'utf8', timeout: 60000 });
  process.stdout.write(oldL.stdout || '');
  process.stderr.write(oldL.stderr || '');
  assert.equal(oldL.status, 0, '既有 L 奇偶专项失败');
  console.log('PASS B parity scoped acceptance; HTML ' + Support.HTML);
}
if (require.main === module) main();
module.exports = { main, signedKnownMineSources, naturalAmbiguity };
