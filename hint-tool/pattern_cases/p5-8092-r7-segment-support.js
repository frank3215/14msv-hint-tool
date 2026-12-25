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
const ID = 'normal:P:5x5/[P]5x5-10-8092@r7';
const ORIGINAL_INPUT = {
  N: 5,
  rows: ['..211', '1.2F.', '.2.2F', '...F3', '1..?F'],
  target: { cell: 9, value: 1 },
  evidence: [{ kind: 'clue', cell: 13, value: 2, p: true }],
  p: true,
};
const PROMOTED_INPUT = {
  N: 3,
  rows: ['?F.', '.1.', '..F'],
  target: { cell: 2, value: 1 },
  evidence: [{ kind: 'clue', cell: 4, value: 1, p: true }],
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
  const expected = [{
    cells: [8, 9, 14], side: 'exact', value: 1,
    source: {
      clue: { cell: 13, value: 2 },
      cuts: [{ slot: 0, cell: 7 }, { slot: 4, cell: 19 }],
    },
  }, {
    cells: [18, 17, 12], side: 'exact', value: 1,
    source: {
      clue: { cell: 13, value: 2 },
      cuts: [{ slot: 4, cell: 19 }, { slot: 0, cell: 7 }],
    },
  }];
  const allocation = used.find(entry =>
    entry.step.op === P.OP_SEGMENTS &&
    expected.every(body => hasFact(entry, P.THEORY, body)));
  const fill = used.find(entry =>
    entry.step.op === P.OP_FILL &&
    hasFact(entry, 'bool', { cell: 9, val: 1 }));
  assert(allocation, 'r7 原盘目标链缺少发布两条恰 1 组段的分配步骤');
  assert(fill, 'r7 原盘目标链缺少推出格 9 为雷的夹旗步骤');
  assert(dependsOn(fill, allocation, producerMap(used)),
    'r7 夹旗步骤必须实际依赖分配发布的单组段');
}

function auditPromoted(trace, target = PROMOTED_INPUT.target) {
  const used = usedEntries(trace, target);
  const segment = {
    cells: [1, 2, 5, 8, 7, 6, 3],
    side: 'exact',
    value: 1,
    source: {
      clue: { cell: 4, value: 1 },
      cuts: [{ slot: 0, cell: 0 }, { slot: 0, cell: 0 }],
    },
  };
  const allocation = used.find(entry =>
    entry.step.op === P.OP_SEGMENTS &&
    hasFact(entry, P.THEORY, segment));
  const fill = used.find(entry =>
    entry.step.op === P.OP_FILL &&
    hasFact(entry, 'bool', { cell: 2, val: 1 }) &&
    hasFact(entry, 'bool', { cell: 5, val: 1 }));
  assert(allocation, 'r7 推广目标链缺少发布七格单组段的分配步骤');
  assert(fill, 'r7 推广目标链缺少同时推出格 2、5 为雷的夹旗步骤');
  assert(dependsOn(fill, allocation, producerMap(used)),
    'r7 推广夹旗步骤必须实际依赖分配发布的单组段');
}

let sharedAudited = false;
function auditSharedLayers() {
  if (sharedAudited) return;
  sharedAudited = true;

  const registry = Composition.createRegistry(P.extension);
  const runtime = Certificate.createRuntime(registry);
  const original = context(ORIGINAL_INPUT);
  const initial = State.createState(original, original.facts,
    { scope: 'root', version: 2 });

  const allocation = P.analyzeSegmentAllocation(original,
    State.snapshot(initial), original.clues[0], original.target);
  assert(allocation);
  assert.deepEqual(allocation.premises, []);
  const allocationStep = {
    kind: 'operator', op: P.OP_SEGMENTS, args: { clue: { cell: 13, value: 2 } },
    premises: [], claims: allocation.claims, children: [],
  };
  const effect = runtime.inspectOperator(original, initial, allocationStep);
  assert(effect);
  const afterAllocation = State.commitChecked(initial, effect);
  assert(afterAllocation);
  assert.deepEqual(
    [...P.operators[P.OP_SEGMENTS].generate(original,
      State.snapshot(afterAllocation), original.target)], [],
    '相同段、切口和读数的已发布事实不能重复生成');

  // The fill consumer reads only one registered exact-one segment fact and
  // two current known mines. It does not read the fact's clue value or any
  // other clue. Supplying the already checked fact as a scoped public premise
  // is therefore enough.
  const intended = State.snapshot(afterAllocation).facts.find(fact =>
    fact.content.theory === P.THEORY &&
    same(fact.content.body.cells, [8, 9, 14]));
  assert(intended);
  const scoped = State.forkState(initial, [
    { kind: 'prop', prop: intended.content },
  ], { scope: 'root/unit' });
  assert(scoped);
  const scopedSnap = State.snapshot(scoped);
  const generatedFill = [...P.operators[P.OP_FILL].generate(original, scopedSnap,
    original.target)];
  assert.equal(generatedFill.length, 1);
  assert.deepEqual(generatedFill[0].claims.map(claim => claim.prop.body),
    [{ cell: 9, val: 1 }]);
  const fillPremise = [{
    ref: { kind: 'prop', scope: 'root/unit', id: 1 },
    prop: scopedSnap.facts[0].content,
  }];
  assert(P.operators[P.OP_FILL].check(original, scopedSnap, {
    step: generatedFill[0], claims: generatedFill[0].claims,
    premises: fillPremise,
  }));

  // The shared [P] guard stays closed to competing numeric rules.
  for (const extra of ['multi', 'cancellation', 'cross']) {
    const wrong = { ...original, [extra]: true };
    assert.deepEqual([...P.operators[P.OP_SEGMENTS].generate(wrong,
      State.snapshot(afterAllocation), wrong.target)], []);
  }

  // Exact-one facts only answer the ordered span between the first and last
  // known mines. A known-safe cell inserted between them invalidates the
  // premise instead of silently printing a mine over it.
  const interrupted = State.forkState(afterAllocation, [
    { kind: 'cell', cell: 9, val: 0 },
  ], { scope: 'root/unit' });
  assert(interrupted);
  assert.deepEqual([...P.operators[P.OP_FILL].generate(original,
    State.snapshot(interrupted), original.target)], []);

  // Re-introducing unordered cells or a wrong cut source cannot borrow the
  // geometry of an otherwise valid ring segment.
  const ordered = State.snapshot(afterAllocation).facts.find(fact =>
    fact.content.theory === P.THEORY &&
    same(fact.content.body.cells, [8, 9, 14])).content;
  assert(P.normalizeSegmentBody(ordered.body, original,
    State.snapshot(afterAllocation), false));
  const wrongCells = structuredClone(ordered.body);
  wrongCells.cells = [9, 8, 14];
  assert.equal(P.normalizeSegmentBody(wrongCells, original,
    State.snapshot(afterAllocation), false), null);
  const wrongCut = structuredClone(ordered.body);
  wrongCut.source.cuts[0].cell = 6;
  assert.equal(P.normalizeSegmentBody(wrongCut, original,
    State.snapshot(afterAllocation), false), null);

  // UMD is self-contained and leaves the shared default registry untouched.
  const operatorsBefore = new Map(Object.entries(Composition.registry.operators));
  const theoriesBefore = new Map(Object.entries(Composition.registry.theories));
  const browser = { self: {} };
  vm.runInNewContext(fs.readFileSync(require.resolve('../proof_p_segment_groups.js'), 'utf8'),
    browser);
  assert.equal(browser.self.HintProofPSegmentGroups.OP_FILL, P.OP_FILL);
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
  assert(same(Array.from(initial), ctx.facts), 'r7 finder 必须从原始盘面出发');
  const input = publicInput(ctx, target);
  assertFrozen(input, ID);
  const { result, checked } = prove(input, 'r7 original');
  auditOriginal(checked.trace, target);
  auditSharedLayers();
  return result.proof.root;
}

function findPromoted(ctx, initial, target) {
  assert(same(Array.from(initial), ctx.facts), 'r7 推广 finder 必须从原始盘面出发');
  const { result, checked } = prove(publicInput(ctx, target), 'r7 promotion');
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
