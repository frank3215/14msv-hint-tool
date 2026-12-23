'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const Certificate = require('./proof_certificate.js');
const State = require('./proof_state.js');
const Core = require('./proof_core.js');
const Cases = require('./proof_cases.js');

const clone = x => JSON.parse(JSON.stringify(x));
const N = 3, rows = ['...', '.0.', '...'];
const cells = [0, 1, 2, 3, 5, 6, 7, 8];
const target = { cell: 0, value: 0 }, clue = { cell: 4, value: 0 };
const base = { version: 2, mode: 'direct', N, rows, facts: Array.from(Core.parseRows(N, rows)), clues: [clue], target };
const node = (scope, steps = [], assumptions = [], finish = { type: 'goal' }, imports = []) =>
  ({ scope, imports, assumptions, steps, finish });
const source = { kind: 'bound', id: 1, bound: { cells, side: 'exact', value: 0 },
  rule: { type: 'source', from: [{ kind: 'clue', cell: 4, value: 0 }] } };
const rootRef = { kind: 'bound', scope: 'root', id: 1 };
const fill = { kind: 'derive', rule: { type: 'count-fill', from: rootRef, partial: true }, conclusions: [{ cell: 0, val: 0 }] };
const direct = { ...base, root: node('root', [source, fill]) };
const verified = proof => {
  const result = Certificate.verifyProof(proof);
  assert(result.ok, result.errors.join('\n'));
  return result;
};
const rejected = (proof, mutate) => { const bad = clone(proof); mutate(bad); assert(!Certificate.verifyProof(bad).ok); };

const directReplay = verified(direct);
assert.deepEqual(directReplay.trace.steps[0].before, base.facts);
assert.deepEqual(directReplay.trace.steps[0].after, base.facts);
assert.equal(directReplay.trace.steps[1].after[0], 0);
assert.equal(directReplay.trace.steps[0].premises[0].fact.value, 0);
assert.equal(State.readFact(directReplay.state, rootRef).content.cells.length, 8);
directReplay.trace.steps[0].after[0] = 1;
const stateCopy = State.snapshot(directReplay.state); stateCopy.st[0] = 1;
assert.equal(State.snapshot(directReplay.state).st[0], 0);
for (const version of [null, undefined, '1', '2', 0, 3]) rejected(direct, p => { p.version = version; });
rejected(direct, p => { delete p.root.imports; });
rejected(direct, p => { delete p.root.assumptions; });
rejected(direct, p => { p.root.scope = 'fake'; });
rejected(direct, p => { p.root.assumptions = [{ kind: 'cell', cell: 1, val: 1 }]; });
rejected(direct, p => { p.root.steps[1].rule.from.scope = 'root/case:0'; });
rejected(direct, p => { p.root.steps.reverse(); });
rejected(direct, p => { p.root.steps[1].conclusions.push({ cell: 0, val: 0 }); });
rejected(direct, p => { p.root.steps[1].rule.type = 'case-count-unit'; });
rejected(direct, p => { p.root.finish.extra = true; });
rejected(direct, p => { p.root.finish.type = 'unknown'; });
rejected(direct, p => { p.root.steps[0].version = 1; });
rejected(direct, p => { p.root.steps[0] = { ...p.root.steps[0], ...p.root.steps[0].bound }; delete p.root.steps[0].bound; });

const lemmaScope = 'root/lemma:1';
const lemma = { ...base, root: node('root', [source, { kind: 'lemma', cell: 0, val: 0,
  proof: node(lemmaScope, [], [{ kind: 'cell', cell: 0, val: 1 }],
    { type: 'conflict', conflict: { type: 'bound-conflict', from: rootRef } }, [rootRef]) }]) };
const lemmaReplay = verified(lemma);
assert.equal(lemmaReplay.trace.steps[1].children[0].status, 'refuted');
assert.equal(State.snapshot(lemmaReplay.state).st[1], -1);
rejected(lemma, p => { p.root.steps[1].proof.assumptions[0].val = 0; });
rejected(lemma, p => { p.root.steps[1].proof.assumptions.push({ kind: 'cell', cell: 1, val: 1 }); });
rejected(lemma, p => { p.root.steps[1].proof.imports = []; });
rejected(lemma, p => { p.root.steps[1].proof.scope = 'root/lemma:0'; });
rejected(lemma, p => { p.root.steps[1].proof.finish.conflict.from.kind = 'linear'; });
rejected(lemma, p => { p.root.steps[1].subproof = p.root.steps[1].proof; });
rejected(lemma, p => { p.root.steps[1].proof.finish = { type: 'goal' }; });

const cases = { ...base, root: node('root', [source, { kind: 'derive', rule: { type: 'cases', split: { type: 'cell', cell: 1 },
  cases: [
    { value: 0, node: node('root/step:1/case:0', [fill], [{ kind: 'cell', cell: 1, val: 0 }], { type: 'goal' }, [rootRef]) },
    { value: 1, node: node('root/step:1/case:1', [], [{ kind: 'cell', cell: 1, val: 1 }],
      { type: 'conflict', conflict: { type: 'bound-conflict', from: rootRef } }, [rootRef]) },
  ] }, conclusions: [{ cell: 0, val: 0 }] }]) };
const casesReplay = verified(cases);
assert.equal(casesReplay.trace.steps[1].children.length, 2);
assert.equal(casesReplay.trace.steps[1].children[1].trace.finish.conflict.remaining, -1);
assert.equal(State.snapshot(casesReplay.state).st[1], -1);
rejected(cases, p => { p.root.steps[1].rule.cases.pop(); });
rejected(cases, p => { p.root.steps[1].rule.cases[1].value = 0; });
rejected(cases, p => { p.root.steps[1].rule.cases[1].node.assumptions[0].cell = 2; });
rejected(cases, p => { p.root.steps[1].rule.cases[1].node.imports.push({ kind: 'bound', scope: 'root/step:1/case:0', id: 1 }); });
rejected(cases, p => { p.root.steps[1].rule.cases[0].node.scope = 'root/step:1/case:1'; });
const scopedCases = clone(cases), scopedChild = scopedCases.root.steps[1].rule.cases[0].node;
scopedChild.imports = [];
scopedChild.steps = [clone(source), { ...clone(fill), rule: { ...fill.rule, from: { kind: 'bound', scope: scopedChild.scope, id: 1 } } }];
scopedChild.steps[0].bound.cells = cells.filter(cell => cell !== 1);
const scopedReplay = verified(scopedCases);
assert.equal(State.snapshot(scopedReplay.state).st[1], -1);
assert.equal(State.readFact(scopedReplay.state, { kind: 'bound', scope: scopedChild.scope, id: 1 }), null);
rejected(scopedCases, p => { p.root.steps[1].rule.cases[0].node.steps[1].rule.from.scope = 'root/step:1/case:1'; });
const reversedCases = clone(cases); reversedCases.root.steps[1].rule.cases.reverse(); verified(reversedCases);
const countCases = { ...base, root: node('root', [source, { kind: 'derive', rule: { type: 'cases', split: { type: 'group', cells: [1, 2] },
  cases: [0, 1, 2].map(value => {
    const scope = 'root/step:1/case:' + value;
    return { value, node: node(scope, value ? [] : [fill], [{ kind: 'count', cells: [1, 2], value }], value
      ? { type: 'conflict', conflict: { type: 'bound-pair-conflict', lower: { kind: 'bound', scope, id: 1 }, upper: rootRef } }
      : { type: 'goal' }, [rootRef]) };
  }) }, conclusions: [{ cell: 0, val: 0 }] }]) };
const countReplay = verified(countCases);
assert.equal(State.snapshot(countReplay.state).st[1], -1);
assert.equal(countReplay.trace.steps[1].children[1].trace.finish.conflict.low, 1);
rejected(countCases, p => { p.root.steps[1].rule.cases[0].node.assumptions[0].cells.reverse(); });
rejected(countCases, p => { p.root.steps[1].rule.cases[1].node.finish.conflict.lower.scope = 'root'; });
const layoutCases = { ...base, rows: ['0..', '?1?', '???'], clues: [{ cell: 0, value: 0 }, { cell: 4, value: 1 }], target: { cell: 2, value: 1 } };
layoutCases.facts = Array.from(Core.parseRows(N, layoutCases.rows));
layoutCases.root = node('root', [{ kind: 'bound', id: 1, bound: { cells: [1, 2], side: 'exact', value: 1 },
  rule: { type: 'source', from: [{ kind: 'clue', cell: 4, value: 1 }] } },
{ kind: 'derive', rule: { type: 'cases', split: { type: 'layout', cells: [1, 2], count: 1 },
  cases: [[1], [2]].map((value, index) => ({ value, node: node('root/step:1/case:' + index, [],
    [1, 2].map(cell => ({ kind: 'cell', cell, val: value.includes(cell) ? 1 : 0 })), index
      ? { type: 'goal' } : { type: 'conflict', conflict: { type: 'clue-conflict', clue: { cell: 0, value: 0 } } }) })) },
  conclusions: [{ cell: 2, val: 1 }] }]);
const layoutReplay = verified(layoutCases);
assert.equal(State.snapshot(layoutReplay.state).st[1], -1);
rejected(layoutCases, p => { p.root.steps[1].rule.cases.pop(); });
rejected(layoutCases, p => { p.root.steps[1].rule.split.count = 2; });
rejected(layoutCases, p => { p.root.steps[1].rule.cases[0].node.assumptions[0].val = 0; });

const conflict = { type: 'clue-conflict', clue };
const nested = { ...base, mode: 'refutation', root: node('root', [], [{ kind: 'cell', cell: 0, val: 1 }],
  { type: 'cases-refuted', split: { type: 'cell', cell: 1 }, cases: [0, 1].map(value => ({ value,
    node: node('root/case:' + value, [], [{ kind: 'cell', cell: 1, val: value }], { type: 'conflict', conflict }) })) }) };
verified(nested);
rejected(nested, p => { p.root.finish.cases[0].node.finish = { type: 'goal' }; });
rejected(nested, p => { p.root.finish.cases[0].node.assumptions = []; });
rejected(nested, p => { p.root.assumptions.push({ kind: 'cell', cell: 2, val: 1 }); });
const allRefuted = { ...base, rows: ['F..', '.0.', '...'], target: { cell: 2, value: 0 } };
allRefuted.facts = Array.from(Core.parseRows(N, allRefuted.rows));
allRefuted.root = node('root', [{ kind: 'derive', rule: { type: 'cases', split: { type: 'cell', cell: 1 },
  cases: [0, 1].map(value => ({ value, node: node('root/step:0/case:' + value, [], [{ kind: 'cell', cell: 1, val: value }],
    { type: 'conflict', conflict }) })) }, conclusions: [{ cell: 2, val: 0 }] }]);
assert(!Certificate.verifyProof(allRefuted).ok, 'all refuted public cases cannot publish an arbitrary assignment');

const legacy = { ...base, version: 1, root: { direct: true, assume: null, steps: [
  { kind: 'derive', rule: { type: 'clue-unit', clue, mode: 'all-safe' }, conclusions: cells.map(cell => ({ cell, val: 0 })) },
] } };
verified(legacy);
const unversioned = clone(legacy); delete unversioned.version; verified(unversioned);
rejected(legacy, p => { p.root.imports = []; });
rejected(legacy, p => { p.root.assumptions = []; });
rejected(legacy, p => { p.root.finish = { type: 'goal' }; });
rejected(legacy, p => { p.root.scope = 'root'; });
rejected(legacy, p => { p.root.steps = [source, fill]; });
const emptyLegacyBound = clone(legacy);
emptyLegacyBound.triple = true;
emptyLegacyBound.root.steps.unshift({ kind: 'bound', id: 1, bound: { cells: [0, 1, 2], side: 'max', value: 2 },
  rule: { type: 'source', from: [{ kind: 'triple', cells: [0, 1, 2] }] }, conclusions: [] });
verified(emptyLegacyBound);
rejected(direct, p => { p.root.steps[0].conclusions = []; });

const oldCases = { ...legacy, triple: true, root: { direct: true, assume: null, steps: [{ kind: 'derive',
  rule: { type: 'cell-count-cases', shared: [0], target, cases: [0, 1].map(count => ({ count,
    steps: [{ kind: 'derive', rule: { type: 'case-count-unit', from: { kind: 'bound', id: 1 } }, conclusions: [{ cell: 0, val: count }] }],
    ...(count ? { conflict: { kind: 'clue', cell: 4 } } : {}) })) }, conclusions: [{ cell: 0, val: 0 }] }] } };
verified(oldCases);
rejected(oldCases, p => { p.root.steps[0].rule.cases[0].steps[0].rule.from.scope = 'root'; });
rejected(oldCases, p => { p.root.steps[0].rule.cases[0].assumptions = [{ kind: 'cell', cell: 1, val: 1 }]; });
rejected(oldCases, p => { p.root.steps[0].rule.cases[0].assume = { cell: 1, val: 1 }; });
rejected(oldCases, p => { p.root.steps[0].rule.cases[1].conflict.cell = 3; });
const canonicalOldCases = clone(oldCases);
canonicalOldCases.root.steps[0].rule.cases[1].conflict = { type: 'clue-conflict', clue };
verified(canonicalOldCases);
const known = Int8Array.from(base.facts); known[0] = 1;
const caseUnit = { kind: 'derive', rule: { type: 'case-count-unit', from: { kind: 'bound', id: 1 } }, conclusions: [{ cell: 1, val: 0 }] };
const overlapCtx = { N, n: 9, adj: Core.buildAdj(N), clues: [], triple: true, target: { cell: 1, value: 0 } };
const overlap = Certificate.verifyOverlapBranch(overlapCtx, known, [0, 1], 1, [caseUnit], overlapCtx.target);
assert(overlap, 'v1 case-count-unit must project the implicit exact count');
assert.equal(overlap.st[1], 0);
assert.deepEqual(overlap.bounds.get(1), { cells: [0, 1], side: 'exact', value: 1 });
overlap.bounds.get(1).cells.pop();
assert.equal(Certificate.verifyOverlapBranch(overlapCtx, known, [0, 1], 1, [caseUnit], overlapCtx.target).bounds.get(1).cells.length, 2);

const ctx = { N, n: 9, adj: Core.buildAdj(N), clues: [clue], target };
const branch = Certificate.createBranch(Int8Array.from(base.facts));
assert(Certificate.verifySteps(ctx, [legacy.root.steps[0], { kind: 'invalid' }], branch));
assert.deepEqual(Array.from(branch.st), base.facts);
assert.equal(Certificate.verifySteps(ctx, legacy.root.steps, branch), null);
assert.equal(branch.st[0], 0);
const internalState = State.createState(ctx, known, { scope: 'root', version: 2 });
const assumeConflict = node('root', [], [{ kind: 'cell', cell: 0, val: 0 }],
  { type: 'conflict', conflict: { type: 'assume-conflict', cell: 0, expected: 1, val: 0, scope: 'root' } });
const authorized = Certificate.replayNode(ctx, assumeConflict, internalState, { type: 'refute' }, assumeConflict.assumptions);
assert.equal(authorized.status, 'refuted');
assert.equal(State.snapshot(internalState).st[0], 1);
assert.equal(Certificate.replayNode(ctx, assumeConflict, internalState, { type: 'refute' }, []).status, 'open');
const continuedConflict = clone(assumeConflict); continuedConflict.steps = [source];
assert.equal(Certificate.replayNode(ctx, continuedConflict, internalState, { type: 'refute' }, assumeConflict.assumptions).status, 'open');
const v2ctx = { ...ctx, version: 2 }, v2branch = Certificate.createBranch(State.createState(v2ctx, base.facts, { scope: 'root', version: 2 }));
assert.equal(Certificate.verifySteps(v2ctx, [source], v2branch), null);
const familyCopy = v2branch.family('bound'); familyCopy.get(1).cells.pop();
assert.equal(v2branch.family('bound').get(1).cells.length, 8);
assert(Certificate.verifySteps(v2ctx, [fill, { kind: 'invalid' }], v2branch));
assert.equal(v2branch.st[0], -1);
assert.equal(Certificate.verifySteps(v2ctx, [fill], v2branch), null);
assert.equal(v2branch.st[0], 0);
const rebasePrefix = { kind: 'bound', id: 1, bound: { cells, side: 'max', value: cells.length },
  rule: { type: 'sum', from: [{ kind: 'capacity', cells }] } };
const rebaseSource = { ...clone(source), rule: { type: 'sum', from: [{ kind: 'clue', cell: 4, side: 'exact' }] } };
const rebaseFill = { kind: 'derive', rule: { type: 'count-fill', from: { kind: 'bound', id: 1 } },
  conclusions: cells.map(cell => ({ cell, val: 0 })) };
const appendBranch = Certificate.createBranch(Int8Array.from(base.facts));
assert.equal(Certificate.verifySteps(ctx, [rebasePrefix], appendBranch), null);
const localSegment = [rebaseSource, rebaseFill], savedSegment = clone(localSegment);
const appendedSegment = appendBranch.rebase(localSegment);
assert.deepEqual(localSegment, savedSegment);
const annotatedSource = { ...clone(rebaseSource), presentation: { type: 'annotation', ref: { kind: 'bound', id: 1 } } };
assert.deepEqual(appendBranch.rebase([annotatedSource])[0].presentation, annotatedSource.presentation);
assert.throws(() => appendBranch.rebase([{ kind: 'derive', rule: { type: 'unregistered' }, conclusions: [{ cell: 0, val: 0 }] }]), /重定位/);
assert.equal(appendedSegment[0].id, 2);
assert.deepEqual(appendedSegment[0].rule.from, rebaseSource.rule.from);
assert.equal(appendedSegment[1].rule.from.id, 2);
assert.equal(appendBranch.family('bound').size, 1);
assert.equal(appendBranch.st[0], -1);
assert(Certificate.verifySteps(ctx, [appendedSegment[1]], appendBranch), 'a deleted producer must not be recovered by rebase');
const forgedSegment = clone(appendedSegment); forgedSegment[1].rule.from.id = 1;
assert(Certificate.verifySteps(ctx, forgedSegment, appendBranch));
assert.equal(appendBranch.family('bound').size, 1);
assert.equal(appendBranch.st[0], -1);
assert.equal(Certificate.verifySteps(ctx, appendedSegment, appendBranch), null);
assert.equal(appendBranch.st[0], 0);
assert.deepEqual(appendBranch.family('bound').get(2), source.bound);
verified({ ...legacy, root: { direct: true, assume: null, steps: [rebasePrefix, ...appendedSegment] } });
const caseAppendBranch = Certificate.createBranch(Int8Array.from(base.facts));
assert.equal(Certificate.verifySteps({ ...ctx, triple: true }, [rebasePrefix], caseAppendBranch), null);
const appendedCases = caseAppendBranch.rebase(oldCases.root.steps);
assert.deepEqual(appendedCases, oldCases.root.steps, 'v1 classification IDs restart within the child node');
assert.equal(Certificate.verifySteps({ ...ctx, triple: true }, appendedCases, caseAppendBranch), null);
const relocationBranch = Certificate.createBranch(Int8Array.from(base.facts));
for (const [kind, field, size] of [['bound', 'bound', 1], ['mine-fact', 'fact', 2], ['weighted-count', 'count', 3],
  ['linear-bound', 'bound', 4], ['weighted-parity', 'parity', 5]])
  for (let id = 1; id <= size; id++) relocationBranch.apply({ kind, id, [field]: {}, rule: { type: 'source' } });
const relocationSteps = [
  { kind: 'mine-fact', id: 2, fact: { type: 'group', cells: [1] }, rule: { type: 'resolve', group: 1, via: [1] } },
  { kind: 'weighted-count', id: 2, count: { cells: [1], value: 0 }, rule: { type: 'weighted-balance', clue: 4, subtract: [1] } },
  { kind: 'linear-bound', id: 2, bound: { terms: [[1, -1]], min: 0 },
    rule: { type: 'linear-combination', from: [{ kind: 'linear', id: 1 }, { kind: 'clue', cell: 4, side: 'max' }] } },
  { kind: 'weighted-parity', id: 2, parity: { cells: [1], value: 0 }, rule: { type: 'parity-transfer', clue: 4, from: 1 } },
  { kind: 'bound', id: 2, bound: { cells: [1], side: 'max', value: 0 }, rule: { type: 'source-cover',
    from: [{ kind: 'bound', id: 1 }], replacements: [{ index: 0, low: 1, high: 2,
      comparison: { lower: { kind: 'bound', id: 1 }, upper: [{ kind: 'bound', id: 1 }] } }] } },
  { kind: 'derive', rule: { type: 'triple-forward-exclusion', from: { kind: 'bound', id: 1 },
    routes: [{ start: 1, trace: [{ ref: { kind: 'bound', id: 1 }, cells: [2], val: 1 }] }] }, conclusions: [{ cell: 0, val: 0 }] },
  { kind: 'derive', rule: { type: 'triple-deficit-cover', from: { kind: 'bound', id: 1 }, parts: [{ kind: 'bound', id: 1 }] },
    conclusions: [{ cell: 0, val: 0 }] },
];
const savedRelocation = clone(relocationSteps), movedRelocation = relocationBranch.rebase(relocationSteps);
assert.deepEqual(relocationSteps, savedRelocation);
assert.deepEqual(movedRelocation.slice(0, 5).map(step => step.id), [4, 5, 6, 7, 3]);
assert.equal(movedRelocation[0].rule.group, 3); assert.deepEqual(movedRelocation[0].rule.via, [3]);
assert.equal(movedRelocation[1].rule.clue, 4); assert.deepEqual(movedRelocation[1].rule.subtract, [4]);
assert.deepEqual(movedRelocation[2].bound.terms, [[1, -1]]); assert.equal(movedRelocation[2].rule.from[0].id, 5);
assert.deepEqual(movedRelocation[2].rule.from[1], relocationSteps[2].rule.from[1]);
assert.equal(movedRelocation[3].rule.from, 6); assert.equal(movedRelocation[3].rule.clue, 4);
assert.equal(movedRelocation[4].rule.replacements[0].index, 0); assert.equal(movedRelocation[4].rule.replacements[0].low, 1);
assert.equal(movedRelocation[4].rule.replacements[0].comparison.lower.id, 2);
assert.equal(movedRelocation[4].rule.replacements[0].comparison.upper[0].id, 2);
assert.equal(movedRelocation[5].rule.from.id, 2); assert.equal(movedRelocation[5].rule.routes[0].trace[0].ref.id, 2);
assert.equal(movedRelocation[6].rule.from.id, 2); assert.equal(movedRelocation[6].rule.parts[0].id, 2);
const pivotStep = { kind: 'derive', rule: { type: 'triple-pivot-cases', from: { kind: 'bound', id: 1 }, pivot: 0,
  cases: [{ value: 1, steps: [{ ...clone(rebaseSource), id: 2, rule: { type: 'sum', from: [{ kind: 'bound', id: 1 }] } }],
    finish: [{ ref: { kind: 'bound', id: 2 }, cells: [1], val: 0 }] }] }, conclusions: [{ cell: 0, val: 0 }] };
const movedPivot = relocationBranch.rebase([pivotStep])[0];
assert.equal(movedPivot.rule.from.id, 2); assert.equal(movedPivot.rule.pivot, 0);
assert.equal(movedPivot.rule.cases[0].steps[0].id, 3);
assert.equal(movedPivot.rule.cases[0].steps[0].rule.from[0].id, 2);
assert.equal(movedPivot.rule.cases[0].finish[0].ref.id, 3);
assert.equal(pivotStep.rule.cases[0].steps[0].id, 2);
const legacyLemma = { kind: 'lemma', cell: 0, val: 0, subproof: { assume: { cell: 0, val: 1 },
  steps: [clone(rebaseSource)], conflict: { type: 'clue-conflict', clue, kind: 'too-many' } } };
assert.deepEqual(relocationBranch.rebase([legacyLemma])[0], legacyLemma);
const foreignRefStep = { ...clone(fill), rule: { ...clone(fill.rule), from: { kind: 'bound', scope: 'another-root', id: 1 } } };
assert.throws(() => Certificate.createBranch(directReplay.state).rebase([foreignRefStep]), /重定位/);
assert.deepEqual(Certificate.proofComplexity(direct), { steps: 2, branches: 0 });
assert.deepEqual(Certificate.proofComplexity(lemma), { steps: 5, branches: 1 });
assert.deepEqual(Certificate.proofComplexity(cases), { steps: 7, branches: 2 });
assert.deepEqual(Certificate.proofComplexity(countCases), { steps: 9, branches: 3 });
assert.deepEqual(Certificate.proofComplexity(layoutCases), { steps: 6, branches: 2 });
assert.deepEqual(Certificate.proofComplexity(nested), { steps: 7, branches: 2 });
assert.equal(Certificate.planProofCards(casesReplay.trace).length, 7);
for (const proof of [direct, lemma, cases, countCases, layoutCases, nested])
  assert.equal(require('./proof_algebra_view.js').unifiedProofCards(proof).cards.length, Certificate.proofComplexity(proof).steps);
function replayEntry(proof) {
  const ctx = { N: proof.N, n: proof.N * proof.N, adj: Core.buildAdj(proof.N), clues: proof.clues, triple: proof.triple === true,
    target: proof.target, version: 2 };
  const state = State.createState(ctx, proof.facts, { scope: 'root', version: 2 });
  const objective = proof.mode === 'direct' ? { type: 'goal', target: proof.target } : { type: 'refute' };
  const expected = proof.mode === 'direct' ? [] : [{ kind: 'cell', cell: proof.target.cell, val: 1 - proof.target.value }];
  return { ctx, state, objective, expected, handle: Certificate.createReplayHandle(ctx, proof.root, state, objective, expected) };
}
function finishReplay(handle, session, work = 3, checks = 1) {
  for (let i = 0; i < 30000; i++) {
    const slice = { workLeft: work, checksLeft: checks }, before = handle.stats();
    const progress = handle.advance(slice, session), after = handle.stats();
    assert.equal(before.work + work - slice.workLeft, after.work);
    assert.equal(before.checks + checks - slice.checksLeft, after.checks);
    assert(after.work - before.work <= work && after.checks - before.checks <= checks);
    if (progress.status === 'done') return progress.result;
    assert.deepEqual(clone(progress), { status: 'paused' });
  }
  assert.fail('replay failed to retain and finish its cursor');
}
for (const proof of [direct, lemma, cases, countCases, layoutCases, nested]) {
  const entry = replayEntry(proof), session = Cases.createSession({ ms: 10000, work: 200000, checks: 1000 });
  const zero = entry.handle.advance({ workLeft: 0, checksLeft: 0 }, session);
  assert.deepEqual(zero, { status: 'paused' });
  assert.equal(entry.handle.stats().work, 0); assert.equal(entry.handle.stats().checks, 0);
  assert.equal(entry.handle.stats().exhausted, false);
  const result = finishReplay(entry.handle, session);
  const synchronous = Certificate.replayNode(entry.ctx, proof.root, entry.state, entry.objective, entry.expected);
  assert.equal(result.status, proof.mode === 'direct' ? 'proved' : 'refuted', result.error);
  assert.deepEqual(result.trace, synchronous.trace);
  assert.deepEqual(State.snapshot(result.state), State.snapshot(synchronous.state));
  assert.deepEqual(State.snapshot(entry.state).st, proof.facts);
  const stats = entry.handle.stats();
  assert(stats.pauses > 2 && stats.maxDispatchWork <= 3);
  assert.equal(stats.atomicCheckPreemption, false);
  assert.equal(stats.exhausted, true); assert.equal(stats.stopReason, 'done');
  assert.equal(200000 - session.workLeft, stats.work);
  assert.equal(1000 - session.checksLeft, stats.checks);
  assert.equal(session.records.length, 1); assert.equal(session.records[0].domain.type, 'replay');
  assert.equal(session.records[0].atomicCheckPreemption, false);
  assert.equal(session.records[0].work, stats.work);
  assert.equal(entry.handle.advance({ workLeft: 0, checksLeft: 0 }, session).result, result);
  entry.handle.close('already-complete'); assert.equal(entry.handle.stats().exhausted, true);
}
{
  const input = clone(direct), entry = replayEntry(input), session = Cases.createSession({ ms: 10000, work: 10000, checks: 10 });
  const paused = entry.handle.advance({ workLeft: 10000, checksLeft: 0 }, session);
  assert.deepEqual(paused, { status: 'paused' });
  assert.equal(entry.handle.stats().checkpoint.type, 'step-inspect');
  assert.equal(entry.handle.stats().checks, 0);
  input.root.steps[1].conclusions[0].val = 1;
  const result = finishReplay(entry.handle, session);
  assert.equal(result.status, 'proved', result.error);
  assert.equal(result.trace.steps[1].step.conclusions[0].val, 0);
}
for (const stop of ['cancelled', 'deadline', 'total-budget', 'consumer-close']) {
  const entry = replayEntry(direct), session = Cases.createSession({ ms: 10000, work: 10000, checks: 10 });
  assert.equal(entry.handle.advance({ workLeft: 1, checksLeft: 1 }, session).status, 'paused');
  if (stop === 'cancelled') session.cancelled = true;
  if (stop === 'deadline') session.deadline = 0;
  if (stop === 'total-budget') session.workLeft = 0;
  if (stop === 'consumer-close') entry.handle.close();
  const progress = entry.handle.advance({ workLeft: 10, checksLeft: 10 }, session);
  assert.equal(progress.status, 'done'); assert.equal(progress.result.status, 'open');
  assert.equal(progress.result.state, entry.state); assert.equal(progress.result.trace, null);
  assert.equal(entry.handle.stats().exhausted, false); assert.equal(entry.handle.stats().stopReason, stop);
}
{
  const entry = replayEntry(direct), session = Cases.createSession({ ms: 10000, work: 10000, checks: 10 });
  entry.handle.advance({ workLeft: 10000, checksLeft: 0 }, session);
  entry.handle.advance({ workLeft: 1, checksLeft: 1 }, session);
  assert.equal(entry.handle.stats().checks, 1);
  assert.equal(entry.handle.stats().checkpoint.type, 'step-commit');
  entry.handle.advance({ workLeft: 10000, checksLeft: 0 }, session);
  assert.equal(entry.handle.stats().checks, 1);
  entry.handle.close('abandoned-after-commit');
  const stopped = entry.handle.advance(undefined, session).result;
  assert.equal(stopped.state, entry.state); assert.equal(stopped.trace, null);
  assert.equal(State.snapshot(entry.state).facts.length, 0);
}
{
  const invalid = clone(cases); invalid.root.steps[1].rule.cases[0].node.scope = 'wrong';
  const entry = replayEntry(invalid), session = Cases.createSession({ ms: 10000, work: 10000, checks: 100 });
  assert.equal(finishReplay(entry.handle, session).status, 'open');
  const oldState = State.createState(ctx, base.facts, { scope: 'root', version: 1 });
  const oldHandle = Certificate.createReplayHandle(ctx, legacy.root, oldState, { type: 'goal', target }, []);
  assert.match(finishReplay(oldHandle, Cases.createSession({ ms: 10000 })).error, /只接受 v2/);
  const cyclic = clone(direct); cyclic.root.loop = cyclic.root;
  const cycleEntry = replayEntry(cyclic);
  assert.equal(finishReplay(cycleEntry.handle, Cases.createSession({ ms: 10000 })).status, 'open');
}
const frozenEvidenceInput = clone(direct), savedEvidenceReplay = verified(frozenEvidenceInput);
frozenEvidenceInput.root.steps[0].bound.cells.pop();
assert.equal(savedEvidenceReplay.trace.steps[0].step.bound.cells.length, cells.length);
{
  const entry = replayEntry(direct), session = Cases.createSession({ ms: 10000, work: 50000, checks: 1000,
    quantum: 16, checkQuantum: 2, maxDepth: 0 });
  const generated = Cases.generateProof(entry.ctx, base.facts, target, { session, avoidRefutation: true },
    { replayNode: Certificate.replayNode, createReplayHandle: Certificate.createReplayHandle });
  assert.equal(generated.status, 'proved');
  verified({ ...base, root: generated.node });
  const records = session.records.filter(record => record.domain.type === 'replay');
  assert(records.length && records.some(record => record.exhausted));
  assert(records.every(record => record.atomicCheckPreemption === false));
  assert.equal(session.synchronousReplay, undefined);
}
const artificialTrace = clone(directReplay.trace);
artificialTrace.steps = [1, 2].map((id, index) => ({ ...clone(directReplay.trace.steps[0]), index,
  step: { kind: 'bound', id, bound: { cells: [index + 1], side: 'max', value: 1 },
    rule: { type: 'source', from: [{ kind: 'capacity', cells: [index + 1] }] } },
  facts: [{ kind: 'bound', scope: 'root', id, content: { cells: [index + 1], side: 'max', value: 1 } }], refs: [] }));
artificialTrace.steps.push({ ...clone(directReplay.trace.steps[0]), index: 2,
  step: { kind: 'bound', id: 3, bound: { cells: [1, 2], side: 'max', value: 2 },
    rule: { type: 'sum', from: [1, 2].map(id => ({ kind: 'bound', scope: 'root', id })) } },
  facts: [{ kind: 'bound', scope: 'root', id: 3, content: { cells: [1, 2], side: 'max', value: 2 } }],
  refs: [1, 2].map(id => ({ kind: 'bound', scope: 'root', id })) });
artificialTrace.steps.push({ ...clone(directReplay.trace.steps[1]), index: 3,
  step: { ...clone(fill), rule: { ...fill.rule, from: { kind: 'bound', scope: 'root', id: 3 } } },
  refs: [{ kind: 'bound', scope: 'root', id: 3 }] });
assert.equal(Certificate.planProofCards(artificialTrace).length, 2);
artificialTrace.finish = { type: 'conflict', conflict: { type: 'bound-conflict', from: rootRef } };
assert.equal(Certificate.planProofCards(artificialTrace).filter(card => card.type === 'step').length, 3);
artificialTrace.finish = { type: 'goal' };
artificialTrace.steps.push({ ...clone(casesReplay.trace.steps[1]), index: 4 });
const protectedPlan = Certificate.planProofCards(artificialTrace);
const sourceCard = protectedPlan.find(card => card.type === 'step' && card.step.id === 1);
assert(sourceCard, 'ancestor imported facts retain a visible producer');
assert.deepEqual(sourceCard.factRefs, [rootRef]);
assert.equal(protectedPlan.find(card => card.type === 'step' && card.step.id === 3).segment.length, 2);
const globals = { HintCountBoundsCore: require('./count_bounds_core.js'), HintMineRules: require('./mine_rules.js'),
  HintLiarCounts: require('./liar_counts.js'), HintProofCore: Core, HintProofRules: require('./proof_rules.js'),
  HintWallCardPlan: require('./wall_card_plan.js'), HintProofCases: require('./proof_cases.js'), HintEngine: require('./engine.js'),
  HintWeightedCounts: require('./weighted_counts.js'), HintLinearBounds: require('./linear_bounds.js') };
globals.self = globals;
const browser = vm.createContext(globals);
for (const name of ['outside_rules.js', 'proof_composition.js', 'proof_state.js', 'proof_operators.js'])
  vm.runInContext(fs.readFileSync(path.join(__dirname, name), 'utf8'), browser, { filename: name });
const browserOperators = browser.HintProofOperators, browserState = browser.HintProofState, rebaseCalls = [];
const actualActions = { inspect: 0, commit: 0, snapshot: 0 };
browser.HintProofState = { ...browserState,
  snapshot(state) { actualActions.snapshot++; return browserState.snapshot(state); },
  commitChecked(state, effect) { actualActions.commit++; return browserState.commitChecked(state, effect); } };
browser.HintProofOperators = { ...browserOperators,
  inspectOperator(...args) { actualActions.inspect++; return browserOperators.inspectOperator(...args); }, rebaseStep(step, offsets) {
  rebaseCalls.push({ step: clone(step), offsets: clone(offsets) });
  return browserOperators.rebaseStep(step, offsets);
} };
vm.runInContext(fs.readFileSync(path.join(__dirname, 'proof_certificate.js'), 'utf8'), browser, { filename: 'proof_certificate.js' });
const browserReplay = browser.HintProofCertificate.verifyProof(clone(cases));
assert(browserReplay.ok, browserReplay.errors.join('\n'));
assert.equal(browser.HintProofCertificate.proofComplexity(clone(cases)).steps, 7);
const browserBranch = browser.HintProofCertificate.createBranch(Int8Array.from(base.facts));
browserBranch.apply(clone(rebasePrefix));
assert.equal(browserBranch.rebase([rebaseSource])[0].id, 2);
assert.deepEqual(rebaseCalls, [{ step: rebaseSource, offsets: { bound: 1 } }]);
{
  const state = browserState.createState(v2ctx, base.facts, { scope: 'root', version: 2 });
  const handle = browser.HintProofCertificate.createReplayHandle(v2ctx, clone(direct.root), state, { type: 'goal', target }, []);
  const session = Cases.createSession({ ms: 10000, work: 20000, checks: 10 });
  Object.assign(actualActions, { inspect: 0, commit: 0, snapshot: 0 });
  assert.equal(handle.advance({ workLeft: 0, checksLeft: 0 }, session).status, 'paused');
  assert.deepEqual(actualActions, { inspect: 0, commit: 0, snapshot: 0 });
  assert.equal(handle.advance({ workLeft: 20000, checksLeft: 0 }, session).status, 'paused');
  assert.equal(actualActions.inspect, 0); assert.equal(actualActions.commit, 0);
  assert.equal(handle.advance({ workLeft: 1, checksLeft: 1 }, session).status, 'paused');
  assert.equal(actualActions.inspect, 1); assert.equal(actualActions.commit, 0);
  assert.equal(handle.advance({ workLeft: 0, checksLeft: 1 }, session).status, 'paused');
  assert.equal(actualActions.inspect, 1); assert.equal(actualActions.commit, 0);
  assert.equal(handle.advance({ workLeft: 1, checksLeft: 0 }, session).status, 'paused');
  assert.equal(actualActions.inspect, 1); assert.equal(actualActions.commit, 1);
  assert.equal(browserState.snapshot(state).facts.length, 0);
  const complete = finishReplay(handle, session);
  assert.equal(complete.status, 'proved');
  assert.equal(actualActions.inspect, 2); assert.equal(actualActions.commit, 2);
  assert.equal(handle.stats().atomicCheckPreemption, false);
}
browser.HintProofState = undefined;
assert.throws(() => vm.runInContext(fs.readFileSync(path.join(__dirname, 'proof_certificate.js'), 'utf8'), browser),
  /Missing proof certificate dependency: State/);
console.log('PASS: strict readers, shared resumable replay, inherited counts, authorized assumptions, metadata rebase and transactional compatibility');
