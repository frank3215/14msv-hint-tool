'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const { isDeepStrictEqual } = require('node:util');
const vm = require('node:vm');
const Prover = require('../prover.js');
const Core = require('../proof_core.js');
const State = require('../proof_state.js');
const Composition = require('../proof_composition.js');
const Certificate = require('../proof_certificate.js');
const P = require('../proof_p_segment_groups.js');

const DATA =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/next-sp-gap-dispatch-5fd42c8.json';
const ID = 'normal:P:5x5/[P]5x5-10-8092@r5';
const ORIGINAL_INPUT = {
  N: 5,
  rows: ['...11', '1.2..', '.2.2F', '...F3', '1..?F'],
  target: { cell: 2, value: 0 },
  evidence: [
    { kind: 'clue', cell: 3, value: 1, p: true },
    { kind: 'clue', cell: 4, value: 1, p: true },
  ],
  p: true,
};
const PROMOTED_INPUT = {
  N: 3,
  rows: ['?F.', '.2.', '?F?'],
  target: { cell: 3, value: 0 },
  evidence: [{ kind: 'clue', cell: 4, value: 2, p: true }],
  p: true,
};

function same(a, b) {
  return JSON.stringify(a) === JSON.stringify(b);
}

function context(input) {
  const N = input.N;
  const clues = input.evidence.filter(e => e.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  return {
    ...structuredClone(input),
    version: 2,
    n: N * N,
    clues,
    facts: Array.from(Core.parseRows(N, input.rows)),
    adj: Core.buildAdj(N),
  };
}

function publicInput(ctx, target) {
  assert.equal(ctx.p, true);
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: ctx.clues.map(clue => ({
      kind: 'clue', cell: clue.cell, value: clue.value, p: true,
    })),
    p: true,
  };
}

function prove(input, label) {
  // Final acceptance uses the real public default, no options or registry.
  const result = Prover.proveHint(structuredClone(input));
  assert.equal(result.ok, true, label + ': ' + (result.error || '无证明'));
  assert.equal(result.proof?.mode, 'direct', label + ' 应返回直接证明');
  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, label + ': ' + (checked.errors || []).join('；'));
  assert.equal(checked.trace?.status, 'proved');
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));
  return { result, checked };
}

function assertFrozen(input, id) {
  if (!fs.existsSync(DATA)) return;
  const dispatch = JSON.parse(fs.readFileSync(DATA, 'utf8'));
  assert.equal(dispatch.parentCommit, '5fd42c88b28f0bc3e710a14c783306db49e7efe3');
  assert.deepEqual(dispatch.hints.find(hint => hint.id === id).input, input);
}

function factRefKey(ref) {
  return JSON.stringify([
    ref?.kind || 'prop', ref?.scope ?? null, ref?.id ?? null, ref?.cell ?? null,
  ]);
}

function hasFact(entry, theory, body) {
  return (entry.facts || []).some(fact =>
    fact.content?.theory === theory &&
    isDeepStrictEqual(fact.content.body, body));
}

function producerMap(entries) {
  const producers = new Map();
  for (const entry of entries)
    for (const fact of entry.facts || [])
      if (fact.id != null) producers.set(factRefKey(fact), entry);
  return producers;
}

function dependsOn(entry, target, producers, seen = new Set()) {
  if (entry === target) return true;
  if (!entry || seen.has(entry)) return false;
  seen.add(entry);
  return (entry.step?.premises || []).some(ref => {
    const producer = producers.get(factRefKey(ref));
    return producer && dependsOn(producer, target, producers, new Set(seen));
  });
}

function usedEntries(trace, target) {
  const byStep = new Map((trace.steps || []).map(entry => [entry.step, entry]));
  return Certificate.directGoalSteps(trace, target)
    .map(entry => byStep.get(entry.step) || entry);
}

function auditOriginal(trace, target = ORIGINAL_INPUT.target) {
  const used = usedEntries(trace, target);
  const sourceCount = { cells: [8, 9], side: 'min', value: 1 };
  const occupied = {
    cells: [9, 8], side: 'exact', value: 1,
    source: {
      clue: { cell: 3, value: 1 },
      cuts: [{ slot: 3, cell: 4 }, { slot: 6, cell: 7 }],
    },
  };
  const zero = {
    cells: [2], side: 'exact', value: 0,
    source: {
      clue: { cell: 3, value: 1 },
      cuts: [{ slot: 6, cell: 7 }, { slot: 0, cell: null }],
    },
  };
  const source = used.find(entry =>
    entry.step.op === P.OP_MINE_SOURCE && hasFact(entry, 'count', sourceCount));
  const allocation = used.find(entry =>
    entry.step.op === P.OP_SEGMENTS &&
    hasFact(entry, P.THEORY, occupied) && hasFact(entry, P.THEORY, zero));
  const empty = used.find(entry =>
    entry.step.op === P.OP_EMPTY &&
    hasFact(entry, 'bool', { cell: 2, val: 0 }));
  assert(source, 'r5 原盘目标链缺少发布 [8,9]≥1 的 P 来源步骤');
  assert(allocation, 'r5 原盘目标链缺少发布 [9,8] 恰 1 组与 [2] 零组的分配步骤');
  assert(empty, 'r5 原盘目标链缺少推出格 2 为空的步骤');
  const producers = producerMap(used);
  assert(dependsOn(allocation, source, producers),
    'r5 分配的占用前提必须实际依赖 P 来源发布的 count.min');
  assert(dependsOn(empty, allocation, producers),
    'r5 排空步骤必须实际依赖分配发布的零组段');
}

function auditPromoted(trace, target = PROMOTED_INPUT.target) {
  const used = usedEntries(trace, target);
  const expected = [{
    cells: [1, 2, 5], side: 'exact', value: 1,
    source: {
      clue: { cell: 4, value: 2 },
      cuts: [{ slot: 0, cell: 0 }, { slot: 4, cell: 8 }],
    },
  }, {
    cells: [7], side: 'exact', value: 1,
    source: {
      clue: { cell: 4, value: 2 },
      cuts: [{ slot: 4, cell: 8 }, { slot: 6, cell: 6 }],
    },
  }, {
    cells: [3], side: 'exact', value: 0,
    source: {
      clue: { cell: 4, value: 2 },
      cuts: [{ slot: 6, cell: 6 }, { slot: 0, cell: 0 }],
    },
  }];
  const allocation = used.find(entry =>
    entry.step.op === P.OP_SEGMENTS &&
    expected.every(body => hasFact(entry, P.THEORY, body)));
  const empty = used.find(entry =>
    entry.step.op === P.OP_EMPTY &&
    hasFact(entry, 'bool', { cell: 3, val: 0 }));
  assert(allocation, 'r5 推广目标链缺少发布两条恰 1 组段和一条零组段的分配步骤');
  assert(empty, 'r5 推广目标链缺少排空格 3 的步骤');
  assert(dependsOn(empty, allocation, producerMap(used)),
    'r5 推广排空步骤必须实际依赖分配发布的零组段');
}

let sharedAudited = false;
function auditSharedLayers() {
  if (sharedAudited) return;
  sharedAudited = true;

  const registry = Composition.createRegistry(P.extension);
  const runtime = Certificate.createRuntime(registry);

  // Full-group source: r7's clue 13 includes its two existing flags and
  // still publishes only min 2, never exact. With flags already meeting the
  // lower bound, the generator omits this tautology (checked in r7 support).
  const r7 = context({
    N: 5,
    rows: ['..211', '1.2F.', '.2.2F', '...F3', '1..?F'],
    target: { cell: 9, value: 1 },
    evidence: [{ kind: 'clue', cell: 13, value: 2, p: true }],
    p: true,
  });
  const r7Snap = State.snapshot(State.createState(r7, r7.facts,
    { scope: 'root', version: 2 }));
  const info = P.analyzeMineSource(r7, r7Snap, { cell: 13, value: 2 });
  assert.deepEqual(info.cells, [8, 9, 12, 14, 17, 18]);
  assert.equal(info.value, 2);
  assert.equal(info.projected.value, -1,
    '读数 2 已被三面已知旗满足，完整 group 的剩余下界不再为正');
  assert.equal(info.useful, false);
  const sourceStep = {
    kind: 'operator', op: P.OP_MINE_SOURCE, args: { clue: { cell: 13, value: 2 } },
    premises: [], claims: [{
      id: 1,
      prop: { theory: 'count', body: {
        cells: [8, 9, 12, 14, 17, 18], side: 'min', value: 2,
      } },
    }], children: [],
  };
  assert(P.operators[P.OP_MINE_SOURCE].check(r7, r7Snap, {
    step: sourceStep, claims: sourceStep.claims, premises: [],
  }));
  const withoutFlags = structuredClone(sourceStep);
  withoutFlags.claims[0].prop.body.cells = [9, 12, 17, 18];
  assert.equal(P.operators[P.OP_MINE_SOURCE].check(r7, r7Snap, {
    step: withoutFlags, claims: withoutFlags.claims, premises: [],
  }), false, '来源必须发布包含已知旗的完整非安全环格');
  assert.deepEqual(
    [...P.operators[P.OP_MINE_SOURCE].generate(r7, r7Snap, r7.target)], [],
    '旗已达到读数的来源不再重复生成');

  // Allocation consumes a fact produced by an existing count operation:
  // count.remainder removes [2] at most 0 from [2,8,9] exactly 1 and yields
  // [8,9] at least 1. The original wide facts cannot occupy one segment.
  const original = context(ORIGINAL_INPUT);
  const root = State.createState(original, original.facts,
    { scope: 'root', version: 2 });
  let fork = State.forkState(root, [
    { kind: 'prop', prop: Composition.count({
      cells: [2, 8, 9], side: 'exact', value: 1,
    }) },
    { kind: 'prop', prop: Composition.count({
      cells: [2], side: 'max', value: 0,
    }) },
  ], { scope: 'root/unit' });
  assert(fork);
  const scope = State.snapshot(fork).scope;
  const remainderStep = {
    kind: 'operator', op: 'count.remainder', args: {},
    premises: [
      { kind: 'prop', scope, id: 1 },
      { kind: 'prop', scope, id: 2 },
    ],
    claims: [{
      id: 3,
      prop: Composition.count({ cells: [8, 9], side: 'min', value: 1 }),
    }],
    children: [],
  };
  const effect = runtime.inspectOperator(original, fork, remainderStep);
  assert(effect, '公共 count.remainder 应接受窄化后的真实雷数下界');
  fork = State.commitChecked(fork, effect);
  assert(fork);
  const derived = P.analyzeSegmentAllocation(original, State.snapshot(fork),
    { cell: 3, value: 1 }, original.target);
  assert(derived);
  assert.deepEqual(derived.premises, [
    { kind: 'prop', scope: 'root/unit', id: 3 },
  ], '分配应消费 count.remainder 发布的事实，不能直接吃跨段整组或 max');

  // A registered p-segment-groups fact from clue 0 occupies [1] for clue 5.
  // The fact is public in the current scope; no clue-number special case is
  // added to the allocator.
  const sourceCtx = context({
    N: 4,
    rows: ['1.?.', '?2F.', '.?..', '....'],
    target: { cell: 8, value: 0 },
    evidence: [
      { kind: 'clue', cell: 0, value: 1, p: true },
      { kind: 'clue', cell: 5, value: 2, p: true },
    ],
    p: true,
  });
  const sourceRoot = State.createState(sourceCtx, sourceCtx.facts,
    { scope: 'root', version: 2 });
  const pFact = {
    theory: P.THEORY,
    body: {
      cells: [1], side: 'exact', value: 1,
      source: {
        clue: { cell: 0, value: 1 },
        cuts: [{ slot: 2, cell: null }, { slot: 4, cell: 5 }],
      },
    },
  };
  const withPSource = State.forkState(sourceRoot, [
    { kind: 'prop', prop: pFact },
  ], { scope: 'root/unit' });
  assert(withPSource);
  const pAllocation = P.analyzeSegmentAllocation(sourceCtx,
    State.snapshot(withPSource), { cell: 5, value: 2 }, sourceCtx.target);
  assert(pAllocation);
  assert.deepEqual(pAllocation.premises, [
    { kind: 'prop', scope: 'root/unit', id: 1 },
  ]);
  assert.deepEqual(pAllocation.claims.map(claim => claim.prop.body.cells),
    [[1], [6, 10], [8]]);

  // An upper bound cannot occupy a segment.
  let upperOnly = State.forkState(root, [
    { kind: 'prop', prop: Composition.count({
      cells: [8, 9], side: 'max', value: 1,
    }) },
  ], { scope: 'root/unit' });
  assert.equal(P.analyzeSegmentAllocation(original, State.snapshot(upperOnly),
    { cell: 3, value: 1 }, original.target), null);

  // The generic theory must reject unordered cells even if the same set is
  // supplied in another order.
  const orderedBody = {
    cells: [6, 10], side: 'exact', value: 1,
    source: {
      clue: { cell: 5, value: 2 },
      cuts: [{ slot: 2, cell: 2 }, { slot: 5, cell: 9 }],
    },
  };
  assert(P.theories[P.THEORY].normalize(orderedBody, State.snapshot(sourceRoot),
    sourceCtx));
  const unordered = structuredClone(orderedBody);
  unordered.cells = [10, 6];
  assert.equal(P.theories[P.THEORY].normalize(unordered,
    State.snapshot(sourceRoot), sourceCtx), null,
  '同一集合换序也必须被拒绝');

  // UMD is self-contained and importing it does not touch the shared registry.
  const operatorsBefore = new Map(Object.entries(Composition.registry.operators));
  const theoriesBefore = new Map(Object.entries(Composition.registry.theories));
  const browser = { self: {} };
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_p_segment_groups.js'), 'utf8'),
    browser);
  assert.equal(browser.self.HintProofPSegmentGroups.THEORY, P.THEORY);
  assert.deepEqual(
    Object.keys(Composition.registry.operators).sort(),
    [...operatorsBefore.keys()].sort(),
    '独立模块不能偷偷增删默认算子');
  for (const [name, operator] of operatorsBefore)
    assert.equal(Composition.registry.operators[name], operator,
      '独立模块不能改写默认算子 ' + name);
  assert.deepEqual(
    Object.keys(Composition.registry.theories).sort(),
    [...theoriesBefore.keys()].sort(),
    '独立模块不能偷偷增删默认理论');
  for (const [name, registeredTheory] of theoriesBefore)
    assert.equal(Composition.registry.theories[name], registeredTheory,
      '独立模块不能改写默认理论 ' + name);
}

function find(ctx, initial, target) {
  assert(same(Array.from(initial), ctx.facts), 'r5 finder 必须从原始盘面出发');
  const input = publicInput(ctx, target);
  assertFrozen(input, ID);
  const { result, checked } = prove(input, 'r5 original');
  auditOriginal(checked.trace, target);
  auditSharedLayers();
  return result.proof.root;
}

function findPromoted(ctx, initial, target) {
  assert(same(Array.from(initial), ctx.facts), 'r5 推广 finder 必须从原始盘面出发');
  const { result, checked } = prove(publicInput(ctx, target), 'r5 promotion');
  auditPromoted(checked.trace, target);
  auditSharedLayers();
  return result.proof.root;
}

module.exports = {
  ORIGINAL_INPUT,
  PROMOTED_INPUT,
  context,
  publicInput,
  find,
  findPromoted,
  auditOriginal,
  auditPromoted,
  auditSharedLayers,
};
