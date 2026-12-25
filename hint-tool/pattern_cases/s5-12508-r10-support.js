'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const Core = require('../proof_core');
const Operators = require('../proof_operators');
const State = require('../proof_state');
const Certificate = require('../proof_certificate');
const Composition = require('../proof_composition');
const Prover = require('../prover');

const OP = 'count.conn-separator';
const DATA =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/next-sp-gap-dispatch-5fd42c8.json';
const dispatch = JSON.parse(fs.readFileSync(DATA, 'utf8'));
assert.equal(dispatch.parentCommit, '5fd42c88b28f0bc3e710a14c783306db49e7efe3');
const original = dispatch.hints.find(h =>
  h.id === 'normal:S:5x5/[S]5x5-10-12508@r10').input;
assert.deepEqual(original, {
  N: 5, rows: ['??1..', '??1.F', '11?3.', '.....', '.....'],
  target: { cell: 14, value: 1 },
  evidence: [{ kind: 'clue', cell: 10, value: 1 }, { kind: 'snake' }],
  snake: true,
});

function boardOf(input) {
  return {
    rows: input.rows.slice(),
    clues: input.evidence.filter(e => e.kind === 'clue')
      .map(({ cell, value }) => ({ cell, value })),
    evidence: structuredClone(input.evidence),
    snake: input.snake === true,
    target: { ...input.target },
  };
}

function inputOf(ctx) {
  const evidence = [
    ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
    ...(ctx.conn ? [{ kind: 'conn' }] : []),
    ...(ctx.snake ? [{ kind: 'snake' }] : []),
  ];
  return {
    N: ctx.N, rows: ctx.rows.slice(), target: { ...ctx.target }, evidence,
    ...(ctx.snake ? { snake: true } : {}),
  };
}

function context(board) {
  const N = board.rows.length;
  return {
    ...board, N, n: N * N, version: 2,
    clues: board.clues || [], adj: Core.buildAdj(N),
    facts: Array.from(Core.parseRows(N, board.rows)),
  };
}

function prefixState(ctx, steps) {
  let state = State.createState(ctx, ctx.facts);
  assert(state);
  for (const step of steps) {
    const effect = Operators.inspectOperator(ctx, state, step);
    assert(effect, 'source prefix must remain valid before the separator test');
    state = State.commitChecked(state, effect);
    assert(state);
  }
  return state;
}

function separatorStep(cells, premises, id = 1) {
  return {
    kind: 'operator', op: OP, args: {}, premises,
    claims: [{ id, prop: {
      theory: 'count', body: { cells, side: 'min', value: 1 },
    } }],
    children: [],
  };
}

// Replay the generated source steps, then test the same generated separator.
// Changing only the global rule leaves all earlier clue sources valid.
function assertRuleAndSourceRejections(ctx, root, used) {
  const link = used.find(e => e.step.op === OP);
  assert(link);
  const prefix = root.steps.slice(0, link.index);
  const withoutRule = { ...ctx, snake: false, conn: false };
  const stateWithoutRule = prefixState(withoutRule, prefix);
  assert(!Operators.inspectOperator(withoutRule, stateWithoutRule, link.step),
    'removing both connectivity rules must reject the separator');

  const before = prefixState(ctx, prefix);
  for (let index = 0; index < link.step.premises.length; index++) {
    const withOneSource = structuredClone(link.step);
    withOneSource.premises.splice(index, 1);
    assert(!Operators.inspectOperator(ctx, before, withOneSource),
      'removing either source must reject the separator');
  }

  const unknownIndex = link.premises.findIndex(p =>
    p.ref.kind !== 'flag' && p.fact.cells.every(cell => ctx.facts[cell] === -1));
  assert(unknownIndex >= 0);
  // Isolate the theorem's source condition at the checked prefix:
  // a max0 group cannot replace an at-least-one source.
  const premises = structuredClone(link.premises);
  const fact = { ...premises[unknownIndex].fact, side: 'max', value: 0 };
  premises[unknownIndex].fact = fact;
  premises[unknownIndex].prop = { theory: 'count', body: fact };
  assert(!Composition.registry.operators[OP].check(ctx, State.snapshot(before), {
    step: link.step, claims: link.step.claims, premises,
  }));
}

function candidates(ctx, state) {
  const handle = Operators.generateOperators(ctx, state,
    { type: 'goal', target: ctx.target }, {});
  const found = [];
  try {
    for (let work = 0; work < 2000; work++) {
      const result = handle.advance({ workLeft: 512, checksLeft: 512 });
      if (result.status === 'candidate' &&
          result.candidate.steps.some(step => step.op === OP)) found.push(result.candidate);
      if (result.status === 'done') return found;
    }
    assert.fail('separator probe exceeded its independent search budget');
  } finally {
    handle.close('probe-complete');
  }
}

let geometryChecked = false;
function assertGeometryAndOrdinaryGuard() {
  if (geometryChecked) return;
  // The sources are numeric clues at 0 and 8. They establish unknown 3 and 7.
  // Four-neighbour paths require 3--6--7; eight-neighbour paths also have 3--7.
  const board = {
    rows: ['1??', '.??', '..1'], clues: [{ cell: 0, value: 1 }, { cell: 8, value: 1 }],
    target: { cell: 6, value: 1 },
  };
  const modes = [
    { conn: false, snake: true, accepted: true },
    { conn: true, snake: false, accepted: false },
    { conn: true, snake: true, accepted: true },
  ];
  for (const mode of modes) {
    const ctx = context({ ...board, conn: mode.conn, snake: mode.snake });
    const adjBefore = structuredClone(ctx.adj);
    const sources = [
      { kind: 'bound', id: 1, bound: { cells: [3], side: 'exact', value: 1 },
        rule: { type: 'source', from: [{ kind: 'clue', cell: 0 }] } },
      { kind: 'bound', id: 2, bound: { cells: [7], side: 'exact', value: 1 },
        rule: { type: 'source', from: [{ kind: 'clue', cell: 8 }] } },
      // A derived min source is read by the same production generator/checker.
      { kind: 'bound', id: 3, bound: { cells: [3], side: 'min', value: 1 },
        rule: { type: 'project', from: [{ kind: 'bound', scope: 'root', id: 1 }] } },
    ];
    const state = prefixState(ctx, sources);
    const link = separatorStep([6], [
      { kind: 'bound', scope: 'root', id: 3 },
      { kind: 'bound', scope: 'root', id: 2 },
    ]);
    assert.equal(!!Operators.inspectOperator(ctx, state, link), mode.accepted);
    const found = candidates(ctx, state);
    assert.equal(found.length > 0, mode.accepted,
      'discovery must use the same four/eight-neighbour choice as replay');
    if (mode.accepted) {
      assert(found.some(p => p.steps.some(step => step.op === OP &&
        step.premises.some(ref => ref.kind === 'bound' && ref.id === 3))),
      'discovery must actually read the derived min source');
      for (const proposal of found) prefixState(ctx, [...sources, ...proposal.steps]);
    }
    assert.deepEqual(ctx.adj, adjBefore);
    assert(ctx.adj[3].includes(7), 'clue adjacency must retain the diagonal');
  }

  const ctx = context({ ...board, snake: true });
  for (const mode of ['multi', 'liar', 'wall', 'p', 'e']) {
    const changed = { ...ctx, [mode]: true };
    assert.equal(candidates(changed, State.createState(changed, changed.facts)).length, 0,
      'the existing ordinary discovery guard must still exclude ' + mode);
  }
  geometryChecked = true;
}

function find(ctx, st, target) {
  const input = inputOf(ctx);
  assert(!Object.hasOwn(input, 'total'));
  if (ctx.clues.length === 1) assert.deepEqual(input, original);
  const adjBefore = structuredClone(ctx.adj);
  // The production entry receives no options, registry or injected candidates.
  const result = Prover.proveHint(input);
  assert(result.ok, result.error);
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.version, 2);
  assert.deepEqual(result.proof.clues, ctx.clues);
  assert.equal(result.proof.total, null);
  const checked = Prover.verifyProof(result.proof);
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => !entry.children.length));
  const used = Certificate.directGoalSteps(checked.trace, target);
  const link = used.find(entry => entry.step.op === OP);
  assert(link, 'separator must participate in the actual target dependency chain');
  assert.deepEqual(link.step.claims[0].prop.body, { cells: [14], side: 'min', value: 1 });
  assert(used.some(entry => entry.step.rule?.type === 'source'));
  assert(used.some(entry => entry.step.rule?.type === 'count-fill'));
  const groups = link.premises.map(p => p.fact.cells).sort((a, b) => a[0] - b[0]);
  if (ctx.clues.length === 1) {
    assert.deepEqual(groups, [[9], [15, 16]]);
    assert(link.premises.some(p => p.ref.kind === 'flag' && p.ref.cell === 9));
  } else {
    assert.equal(st[9], -1);
    assert(st.every(value => value !== 1), 'promotion has no known mine');
    assert.deepEqual(groups, [[3, 8], [15, 16]]);
    assert(link.premises.every(p => p.ref.kind !== 'flag' &&
      p.fact.side === 'exact' && p.fact.value === 1 &&
      p.fact.cells.every(cell => st[cell] === -1)));
    assert.deepEqual(used.filter(e => e.step.rule?.type === 'source')
      .flatMap(e => e.step.rule.from.map(ref => ref.cell)).sort((a, b) => a - b), [2, 10]);
  }
  assertRuleAndSourceRejections(ctx, result.proof.root, used);
  assertGeometryAndOrdinaryGuard();
  assert.deepEqual(ctx.adj, adjBefore);
  return result.proof.root;
}

module.exports = { original, boardOf, find };
