'use strict';
const assert = require('node:assert/strict'), fs = require('node:fs'), vm = require('node:vm');
const Operators = require('./proof_operators'), State = require('./proof_state'), Core = require('./proof_core');
const copy = value => structuredClone(value);
const ref = id => ({ kind: 'bound', id });
const clue = cell => ({ kind: 'clue', cell, id: cell, side: 'exact' });
const bound = (id, type = 'sum', from = [clue(7)], extra = {}) => ({ kind: 'bound', id,
  bound: { cells: [0, 1], side: 'exact', value: 1 }, rule: { type, from, ...extra } });
const derive = (type, extra = {}) => ({ kind: 'derive', rule: { type, ...extra }, conclusions: [{ cell: 8, val: 0 }] });
const trace = id => [{ ref: ref(id), cells: [2], val: 0 }, { ref: clue(7), cells: [3], val: 1 }];
const offsets = { bound: 10, weighted: 20, linear: 30, parity: 40, mine: 50 };
function rebase(step, delta = offsets) {
  const before = copy(step), result = Operators.rebaseStep(step, delta);
  assert(result, JSON.stringify(step)); assert.deepEqual(step, before); return result;
}
function appendCheck(ctx, initial, steps) {
  let state = initial;
  for (const step of steps) {
    const effect = Operators.inspectOperator(ctx, state, step); assert(effect, JSON.stringify(step));
    state = State.commitChecked(state, effect); assert(state);
  }
  return state;
}

// All five namespaces move independently; numerical board/evidence data does not.
{
  const inputs = [
    [bound(2, 'remainder', [clue(7), ref(1)]), 'bound', 12],
    [{ kind: 'weighted-count', id: 2, count: { cells: [1], value: 2 },
      rule: { type: 'weighted-balance', clue: 7, minus: 9, subtract: [1] } }, 'weighted-count', 22],
    [{ kind: 'linear-bound', id: 2, bound: { terms: [[1, 2]], min: 1 },
      rule: { type: 'linear-combination', divisor: 1, from: [{ kind: 'linear', id: 1, factor: 2 }, clue(7)] } }, 'linear-bound', 32],
    [{ kind: 'weighted-parity', id: 2, parity: { cells: [1], value: 1 },
      rule: { type: 'parity-transfer', clue: 7, from: 1 } }, 'weighted-parity', 42],
    [{ kind: 'mine-fact', id: 2, fact: { type: 'group', cells: [1] },
      rule: { type: 'resolve', group: 1, via: [3, 4] } }, 'mine-fact', 52],
  ];
  for (const [input, kind, id] of inputs) {
    const output = rebase(input); assert.equal(output.id, id);
    const info = Operators.describeStep(input); assert(info);
    assert.equal(info.defines[0].kind, kind); assert.deepEqual(info.defines[0].path, ['id']);
    assert.equal(info.trust, kind === 'bound' ? 'atomic' : 'legacy');
  }
  assert.equal(rebase(inputs[0][0]).rule.from[1].id, 11);
  assert.equal(rebase(inputs[0][0]).rule.from[0].id, 7);
  assert.deepEqual(rebase(inputs[1][0]).rule.subtract, [21]);
  assert.equal(rebase(inputs[2][0]).rule.from[0].id, 31);
  assert.equal(rebase(inputs[2][0]).rule.from[0].factor, 2);
  assert.equal(rebase(inputs[3][0]).rule.from, 41);
  assert.deepEqual(rebase(inputs[4][0]).rule.via, [53, 54]);
  assert.equal(rebase(inputs[4][0]).rule.group, 51);
  const aliases = { bound: 10, 'weighted-count': 20, 'linear-bound': 30, 'weighted-parity': 40, 'mine-fact': 50 };
  for (const [input] of inputs) assert.deepEqual(rebase(input, aliases), rebase(input));
  const cover = { kind: 'mine-fact', id: 1, fact: { type: 'group', cells: [1] }, rule: {
    type: 'cover', cap: clue(7), groups: [{ kind: 'fact', id: 1 }, { kind: 'quad', top: 2 }] } };
  assert.equal(rebase(cover).rule.groups[0].id, 51);
  const group = { ...cover, rule: { type: 'group-source', from: { kind: 'fact', id: 1 } } };
  assert.equal(rebase(group).rule.from.id, 51);
  const compare = { ...cover, rule: { type: 'clue-comparison', small: clue(7), large: clue(9) } };
  assert.deepEqual(rebase(compare).rule, compare.rule);
}
// Every count variant describes bound refs, including legacy paths and replacements.
{
  for (const type of ['source', 'sum', 'remainder', 'tight', 'reduce-known', 'partition-tight', 'intersection', 'clique']) {
    const s = bound(2, type, [ref(1)]), output = rebase(s);
    assert.equal(output.rule.from[0].id, 11);
    const entry = Operators.registry.find(x => x.key === type);
    assert.deepEqual(entry.refs(s), Operators.describeStep(s).refs);
    assert.deepEqual(entry.defines(s), Operators.describeStep(s).defines);
  }
  const s = bound(2, 'source-cover', [ref(1)], { replacements: [{ index: 0, low: 1, high: 2,
    comparison: { lower: ref(1), upper: [ref(2), clue(7)] } }] });
  const output = rebase(s); assert.equal(output.rule.replacements[0].comparison.lower.id, 11);
  assert.equal(output.rule.replacements[0].comparison.upper[0].id, 12);
  assert.equal(output.rule.replacements[0].index, 0); assert.equal(output.rule.replacements[0].low, 1);
  assert.equal(Operators.describeStep(s).trust, 'atomic');
  const path = bound(2, 'source-cover', [ref(1)], { replacements: [{ index: 0, low: 1, high: 2, trace: trace(2) }] });
  assert.equal(rebase(path).rule.replacements[0].trace[0].ref.id, 12);
  assert.equal(Operators.describeStep(path).trust, 'legacy');
  const implication = bound(2, 'implication-cap', [ref(1)], { trace: trace(2) });
  assert.equal(rebase(implication).rule.trace[0].ref.id, 12);
  const joint = bound(2, 'joint-cap', [ref(1)], { exclusion: { trace: trace(2), conflict: ref(1) } });
  assert.equal(rebase(joint).rule.exclusion.trace[0].ref.id, 12);
  assert.equal(rebase(joint).rule.exclusion.conflict.id, 11);
  const change = bound(2, 'group-switch', [ref(1)], { routes: [{ cell: 3, trace: trace(2) }] });
  assert.equal(rebase(change).rule.routes[0].trace[0].ref.id, 12);
  for (const input of [implication, joint, change]) assert.equal(Operators.describeStep(input).trust, 'legacy');
}
// Derive refs and pivot branches inherit the outer fact namespace.
{
  for (const type of ['count-fill', 'case-count-unit', 'triple-forward-exclusion', 'triple-group-exclusion',
    'triple-pack-exclusion', 'triple-clique-exclusion']) {
    const s = derive(type, { from: ref(1), routes: [{ start: 2, trace: trace(2) }] });
    const output = rebase(s); assert.equal(output.rule.from.id, 11);
    assert.equal(output.rule.routes[0].trace[0].ref.id, 12);
  }
  const pivot = derive('triple-pivot-cases', { from: ref(1), pivot: 3, cases: [{ value: 0,
    steps: [bound(2, 'reduce-known', [ref(1)])], finish: trace(2) }] });
  const output = rebase(pivot); assert.equal(output.rule.cases[0].steps[0].id, 12);
  assert.equal(output.rule.cases[0].steps[0].rule.from[0].id, 11);
  assert.equal(output.rule.cases[0].finish[0].ref.id, 12);
  assert.equal(Operators.describeStep(pivot).children[0].inheritFacts, true);
  const deficit = derive('triple-deficit-cover', { from: ref(2), parts: [ref(1), ref(2)],
    saturation: trace(1), routes: [{ start: 3, trace: trace(1) }] });
  const d = rebase(deficit); assert.equal(d.rule.from.id, 12); assert.equal(d.rule.parts[0].id, 11);
  assert.equal(d.rule.saturation[0].ref.id, 1); assert.equal(d.rule.routes[0].trace[0].ref.id, 1);
  const info = Operators.describeStep(deficit);
  assert(info.defines.filter(x => x.implicit).length === 2);
  assert(info.refs.some(x => x.local && x.kind === 'bound'));
}
// Self-contained composite premises, assumptions and terminal refs stay local.
{
  const premises = [bound(1), bound(2, 'remainder', [ref(1)])];
  const composites = [
    derive('total-triple-capacity', { caps: premises, from: ref(2) }),
    derive('exact-group-cover', { premises, from: ref(2), groups: [{ cells: [1], trace: trace(1) }] }),
    derive('triple-pair-cover', { premises, groups: [ref(1), ref(2)] }),
    derive('triple-partition-pack', { premises, cover: { type: 'triple-pack-exclusion', from: ref(2), groups: [] } }),
    derive('group-count-cases', { premises, lower: ref(1), upper: ref(2), cases: [{ count: 1,
      steps: [bound(2, 'remainder', [ref(1)])], conflict: { type: 'bound-conflict', from: ref(2) } }] }),
    derive('cell-count-cases', { shared: [1], cases: [{ count: 1, steps: [derive('case-count-unit', { from: ref(1) })] }] }),
    derive('clue-overlap-cases', { shared: [1, 2], cases: [{ count: 1, steps: [bound(2, 'remainder', [ref(1)])],
      conflict: { type: 'count-capacity-conflict', caps: premises, from: ref(2), clue: { cell: 7, value: 1 } } }] }),
    derive('clue-exclusive-counts', { cases: [{ count: 1, premises, trace: trace(2), conflict: ref(2) }] }),
    derive('clue-layout-cases', { layouts: [{ mines: [1], trace: trace(1) }], excluded: [{ mines: [2], trace: trace(1), conflict: clue(7) }] }),
  ];
  for (const s of composites) {
    assert.deepEqual(rebase(s), s); const info = Operators.describeStep(s);
    assert(info); assert.equal(info.trust, 'legacy'); assert(info.children.length);
    assert(info.refs.every(r => r.local));
  }
  const cover = { caps: [bound(1)], group: bound(2, 'remainder', [ref(1)]), routes: [{ start: 1, trace: trace(1) }] };
  const relay = derive('triple-local-relay', { cover: { ...cover, routes: [{ start: 1, units: trace(1), cover }] } });
  assert.deepEqual(rebase(relay), relay);
  const lemma = { kind: 'lemma', cell: 8, val: 0, subproof: { assume: { cell: 8, val: 1 }, steps: premises,
    conflict: { type: 'clue-conflict', kind: 'too-many', clue: { cell: 7, value: 0 }, m: 1, u: 0 } } };
  assert.deepEqual(rebase(lemma), lemma); assert.equal(Operators.describeStep(lemma).trust, 'legacy');
}
// Wall/LIAR operator numbers and unregistered presentation objects are not fact IDs.
{
  const wall = derive('wall-chain', { ops: [{ clues: [7], from: [], fact: { kind: 'count', cells: [1], lo: 1, hi: 1 } },
    { clues: [8], from: [0], fact: { kind: 'count', cells: [2], lo: 0, hi: 0 } }] });
  assert.deepEqual(rebase(wall), wall);
  const liar = derive('liar-count-chain', { ops: [{ kind: 'clue-count', from: [{ clue: 7 }] },
    { kind: 'combine-bounds', from: [{ step: 1 }, { clue: 8 }] }] });
  assert.deepEqual(rebase(liar), liar); assert.equal(Operators.describeStep(liar).refs[1].kind, 'liar-op');
  const s = bound(1); s.presentation = { id: 1, kind: 'bound', nested: { kind: 'linear', id: 2 }, cells: [1] };
  const output = rebase(s); assert.deepEqual(output.presentation, s.presentation);
  output.presentation.nested.id = 99; assert.equal(s.presentation.nested.id, 2);
  for (const rule of ['wall-flag-relay-cases', 'wall-layout-cases', 'liar-overlap-bound', 'path-split', 'quad-diff-cover']) {
    const s = derive(rule, { ops: [{ from: [0], id: 1 }], clue: { cell: 7, value: 1 } });
    assert.deepEqual(rebase(s), s); assert.equal(Operators.describeStep(s).trust, 'legacy');
  }
}
// Invalid/unknown mappings and unsupported scoped relocation fail atomically.
{
  for (const delta of [{ bound: -1 }, { bound: 0.5 }, { bound: null }, { mine: '1' }, { mystery: 0 },
    { weighted: 1, 'weighted-count': 2 }]) assert.equal(Operators.rebaseStep(bound(1), delta), null);
  assert.equal(Operators.rebaseStep(bound(Number.MAX_SAFE_INTEGER), { bound: 1 }), null);
  for (const s of [bound(0), bound(1, 'mystery'), derive('mystery', { from: ref(1) }),
    { kind: 'new-family', id: 1, rule: { type: 'source' } }, bound(1, 'sum', [{ kind: 'linear', id: 1 }]),
    bound(1, 'sum', [{ kind: 'unknown', id: 1 }]), bound(1, 'sum', [{ kind: 'bound', scope: 'root', id: 1 }])])
    assert.equal(Operators.rebaseStep(s, offsets), null);
  assert.equal(Operators.rebaseStep(bound(1), offsets, { version: 2, scope: 'root' }), null);
  const cyclic = bound(1); cyclic.presentation = cyclic; assert.equal(Operators.rebaseStep(cyclic), null);
  assert.equal(Operators.registry.find(x => x.key === 'sum').refs(derive('mystery')), null);
  const keys = Operators.registry.map(x => x.key); assert.equal(new Set(keys).size, keys.length);
}
// Rebased self-contained segments remain independently checkable when appended.
{
  const N = 3, ctx = { N, clues: [{ cell: 8, value: 1 }], adj: Core.buildAdj(N) };
  const st = Array(9).fill(-1); st[8] = 0;
  const initial = State.createState(ctx, st, { version: 1 });
  const source = { kind: 'bound', id: 1, bound: { cells: [4, 5, 7], side: 'exact', value: 1 },
    rule: { type: 'sum', from: [{ kind: 'clue', cell: 8, side: 'exact' }] } };
  const first = appendCheck(ctx, initial, [source]);
  const segment = [source, { kind: 'bound', id: 2, bound: { cells: [4, 5, 7], side: 'min', value: 1 },
    rule: { type: 'reduce-known', from: [ref(1)] } }];
  const moved = segment.map(s => rebase(s, { bound: 1 }));
  const next = appendCheck(ctx, first, moved); assert.equal(State.snapshot(next).facts.length, 3);
  assert.equal(State.snapshot(next).facts.at(-1).refs[0].id, 2);
  assert.deepEqual(State.snapshot(first).facts[0].content, source.bound);
}
// Archived v1 composite certificates all have registered structures.
{
  const path = '/tmp/unified-proof-baseline-proofs.json';
  if (fs.existsSync(path)) for (const archived of JSON.parse(fs.readFileSync(path, 'utf8'))) {
    for (const s of archived.proof.root.steps) assert.deepEqual(rebase(s, {}), s, archived.name);
  }
  const sandbox = { HintCountBoundsCore: require('./count_bounds_core'), HintEngine: require('./engine'),
    HintProofRules: require('./proof_rules'), HintWeightedCounts: require('./weighted_counts'),
    HintLinearBounds: require('./linear_bounds'), HintMineRules: require('./mine_rules') };
  sandbox.self = sandbox; vm.createContext(sandbox);
  for (const file of ['outside_rules.js', 'proof_composition.js', 'proof_state.js', 'proof_operators.js']) vm.runInContext(fs.readFileSync(__dirname + '/' + file, 'utf8'), sandbox);
  assert.equal(sandbox.HintProofOperators.rebaseStep(bound(1), { bound: 1 }).id, 2);
}
console.log('PASS: shared reference schemas, five-family rebase, inherited/local namespaces and independent appended replay');
