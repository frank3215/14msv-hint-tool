'use strict';

// Narrow acceptance for the projected [W] wall-chain enumeration View.
// Run: node hint-tool/test_wall_projected_enumeration_view.js

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const P = require('./prover.js');
const Core = require('./proof_core.js');
const E = require('./engine.js');
const Certificate = require('./proof_certificate.js');
const ProofView = require('./proof_view.js');
const View = require('./proof_wall_projected_enumeration_view.js');
const Fixture = require('./pattern_cases/wall-projected-enumeration.js');

const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
const json = value => JSON.stringify(value);
const tableRows = html => [...String(html).matchAll(/<tr[^>]*>([\s\S]*?)<\/tr>/g)]
  .map(match => stripHtml(match[1]).replace(/\s+/g, ' ').trim());
const schemeRow = scheme => `${scheme.number} ` +
  scheme.values.map(item => item.mine ? '雷' : '空').join(' ');

function cellMarkup(html, N, cell) {
  const r = Math.floor(cell / N) + 1, c = cell % N + 1;
  const match = String(html).match(new RegExp(
    `<div class="([^"]*)" style="grid-row:${r};grid-column:${c}[^"]*">([\\s\\S]*?)</div>`));
  return match ? { cls: match[1], inner: match[2] } : null;
}

function mutateRows(input, changes) {
  const rows = input.rows.map(row => [...row]);
  for (const [cell, ch] of changes) {
    rows[Math.floor(cell / input.N)][cell % input.N] = ch;
  }
  return rows.map(row => row.join(''));
}

function mutatedCase(proof, input, changes) {
  const rows = mutateRows(input, changes);
  const before = Array.from(Core.parseRows(input.N, rows, true));
  const nextProof = structuredClone(proof);
  nextProof.rows = rows;
  nextProof.facts = before.slice();
  const nextInput = structuredClone(input);
  nextInput.rows = rows;
  return { proof: nextProof, before, input: nextInput };
}

const CASES = [
  {
    name: 'original',
    input: Fixture.ORIGINAL.input,
    focus: Fixture.ORIGINAL.focus,
    initialCount: Fixture.ORIGINAL.initialCount,
    finalCount: Fixture.ORIGINAL.finalCount,
    finalValues: Fixture.ORIGINAL.finalValues,
    sameSharedCell: 14,
    op0Fact: { cells: [15, 23], kind: 'count', lo: 1, hi: 2 },
    op1Fact: { cells: [15], kind: 'count', lo: 1, hi: 1 },
    op0Title: 'A、C至少一格是雷',
    op0Relations: [
      { type: 'flag-no-single', clue: 8, fact: { cells: [9, 15], kind: 'count', lo: 1, hi: 2 } },
      { type: 'flag-blocked-extension', clue: 17, fact: { cells: [9, 23], kind: 'exclude', mask: 1 } },
    ],
    op1Relations: [
      { type: 'flag-blocked-extension', clue: 22, fact: { cells: [15, 23], kind: 'exclude', mask: 2 } },
    ],
    mutationChecks: [
      { clue: 8, type: 'flag-no-single', change: [16, '?'] },
      { clue: 17, type: 'flag-blocked-extension', change: [10, '.'] },
      { clue: 22, type: 'flag-blocked-extension', change: [30, '.'] },
    ],
    sharedTitle: 'A、B 至少一格是雷',
    relationPhrases: ['至少一格是雷', '独自成 1 格雷段'],
    otherRelationPhrases: ['不允许 B 是雷', '不允许 C 是雷', '读数 1、3'],
    keptTitle: 'A 是雷可以成立，B、C 无需再猜。',
    excludedTitle: 'A 是空行不通：线索 ① 得 B 是雷，线索 ② 得 C 是雷，线索 ③ 又得 A 是雷。',
    excludedSteps: [
      '线索 ① 的读数是 2、3，没有长 1 的雷段。旗 D 环上两侧是 B、A；已知 A 是空，若 B 也空，旗 D 就独自成 1 格雷段，不符合读数，所以 B 是雷',
      '线索 ② 的读数是 1、3，没有长 2 的雷段。旗 D 一侧是 B，另一侧是 C，B 外侧的 E 已翻开、不能放雷；已知 B 是雷，旗 D 与 B 就连成 2 格雷段，B 外侧已安全中断、停不住，只能经旗另一侧的 C 继续延长到读数的长 3 雷段，所以 C 也是雷',
      '线索 ③ 的读数是 1、3，没有长 2 的雷段。旗 D 一侧是 C，另一侧是 A，C 外侧的 F 已翻开、不能放雷；已知 C 是雷，旗 D 与 C 就连成 2 格雷段，C 外侧已安全中断、停不住，只能经旗另一侧的 A 继续延长到读数的长 3 雷段，所以 A 也是雷，与假设 A 是空矛盾',
    ],
    coverageCounts: { kept: 3, 'excluded-chain': 4, 'excluded-relation': 1 },
  },
  {
    name: 'promoted',
    input: Fixture.PROMOTED.input,
    focus: Fixture.PROMOTED.focus,
    initialCount: Fixture.PROMOTED.initialCount,
    finalCount: Fixture.PROMOTED.finalCount,
    finalValues: Fixture.PROMOTED.finalValues,
    sameSharedCell: 22,
    op0Fact: { cells: [17, 31], kind: 'same' },
    op1Fact: { cells: [23], kind: 'count', lo: 1, hi: 1 },
    op0Title: 'B与D同雷同空',
    op0Relations: [
      { type: 'flag-flanks-same', clue: 18, fact: { cells: [17, 25], kind: 'same' } },
      { type: 'flag-flanks-same', clue: 32, fact: { cells: [25, 31], kind: 'same' } },
    ],
    op1Relations: [
      { type: 'flag-no-single', clue: 16, fact: { cells: [17, 23], kind: 'count', lo: 1, hi: 2 } },
      { type: 'flag-blocked-extension', clue: 30, fact: { cells: [23, 31], kind: 'exclude', mask: 2 } },
    ],
    mutationChecks: [
      { clue: 18, type: 'flag-flanks-same', change: [24, '.'] },
      { clue: 18, type: 'flag-flanks-same', change: [10, '.'] },
      { clue: 30, type: 'flag-blocked-extension', change: [38, '.'] },
    ],
    sharedTitle: 'A、B 至少一格是雷',
    relationPhrases: ['至少一格是雷', '独自成 1 格雷段'],
    otherRelationPhrases: ['同雷同空', '连成 2 格雷段', '读数 1、3'],
    keptTitle: 'A 是雷可以成立，B、C、D 无需再猜。',
    excludedTitle: 'A 是空行不通：线索 ① 得 B 是雷，线索 ② 得 C 是雷，线索 ④ 得 D 是雷，线索 ③ 又得 A 是雷。',
    excludedSteps: [
      '线索 ① 的读数是 2、3，没有长 1 的雷段。旗 E 环上两侧是 B、A；已知 A 是空，若 B 也空，旗 E 就独自成 1 格雷段，不符合读数，所以 B 是雷',
      '线索 ② 的读数是 1、3。旗 E 两侧是 C、B，C 外侧的 F 已翻开、不能放雷，B 外侧的 G 已翻开、不能放雷。如果 C、B 都空，旗 E 独自成 1 格雷段；如果都雷，C–E–B 连成 3 格雷段；如果一雷一空，两端外侧已分别被安全格或棋盘外截断，就会形成 2 格雷段，而读数 1、3 里没有 2。因此 C、B 只能同雷同空；已知 B 是雷，所以 C 也是雷',
      '线索 ④ 的读数是 1、3。旗 E 两侧是 D、C，D 外侧的 H 已翻开、不能放雷，C 外侧的 F 已翻开、不能放雷。如果 D、C 都空，旗 E 独自成 1 格雷段；如果都雷，D–E–C 连成 3 格雷段；如果一雷一空，两端外侧已分别被安全格或棋盘外截断，就会形成 2 格雷段，而读数 1、3 里没有 2。因此 D、C 只能同雷同空；已知 C 是雷，所以 D 也是雷',
      '线索 ③ 的读数是 1、3，没有长 2 的雷段。旗 E 一侧是 D，另一侧是 A，D 外侧的 H 已翻开、不能放雷；已知 D 是雷，旗 E 与 D 就连成 2 格雷段，D 外侧已安全中断、停不住，只能经旗另一侧的 A 继续延长到读数的长 3 雷段，所以 A 也是雷，与假设 A 是空矛盾',
    ],
    coverageCounts: { kept: 2, 'excluded-chain': 8, 'excluded-relation': 6 },
  },
];

for (const spec of CASES) {
  const input = structuredClone(spec.input);
  const result = P.proveHint(structuredClone(input));
  assert.equal(result.ok, true, `${spec.name}: production proveHint succeeds`);
  const proof = result.proof;
  assert.equal(proof.version, 1);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.wall, true);
  assert.equal(proof.root.steps.length, 1);
  const step = proof.root.steps[0];
  assert.equal(step.rule.type, 'wall-chain');
  assert.equal(step.rule.ops.length, 2);
  assert.deepEqual(step.rule.ops[0].fact, spec.op0Fact);
  assert.deepEqual(step.rule.ops[1].fact, spec.op1Fact);
  assert.deepEqual(proof.clues, input.evidence
    .filter(item => item.kind === 'clue')
    .map(item => ({ cell: item.cell, value: item.value })));

  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, checked.errors.join(';'));
  const trace = checked.trace;
  const before = Array.from(Core.parseRows(input.N, input.rows, true));
  const snapshots = {
    proof: json(proof),
    step: json(step),
    trace: json(trace),
    before: json(before),
    input: json(input),
  };

  const explained = View.explain(proof, before, step, { input, trace });
  assert.equal(explained.ok, true,
    `${spec.name}: ${explained.code || ''} ${explained.reason || ''}`);
  const analysis = explained.analysis;

  // Classification is explicitly a small enumeration, not a disguised direct proof.
  assert.equal(analysis.mode, 'projected-enumeration');
  assert.equal(analysis.classification, 'small-enumeration-candidate');
  assert.equal(analysis.classification === 'verified-simple-candidate', false);
  assert.equal(analysis.hasImplications, true);
  assert(Array.isArray(analysis.implications) && analysis.implications.length > 0);
  assert.deepEqual(analysis.flags,
    ['explicit-small-enumeration', 'projected-wall-enumeration']);
  assert.equal(analysis.target.cell, input.target.cell);
  assert.equal(analysis.target.value, input.target.value);

  // Focus selection: target + cells seen by >=2 authorized clues and
  // orthogonally adjacent to a known flag; compare other unknown cells.
  assert.deepEqual(analysis.focus, spec.focus);
  assert.deepEqual(analysis.initialSchemes.map(scheme => scheme.mask),
    Array.from({ length: spec.initialCount }, (_, index) => index));
  assert.equal(analysis.initialCount, spec.initialCount);
  assert.equal(analysis.initialSchemes.length, spec.initialCount);
  assert.equal(analysis.finalCount, spec.finalCount);
  assert.equal(analysis.finalSchemes.length, spec.finalCount);
  assert.deepEqual(analysis.finalSchemes.map(scheme => scheme.values),
    spec.finalValues);
  const sameShared = analysis.focusSelection.sameSharedNotSelected
    .find(entry => entry.cell === spec.sameSharedCell);
  assert(sameShared, `${spec.name}: same-score other unknown cell is reported`);
  assert.equal(sameShared.sharedClues.length, 2);
  assert.equal(sameShared.flagNeighbors.length, 0);
  assert.equal(sameShared.qualifies, false);
  assert.equal(analysis.focusSelection.selected.every(entry =>
    entry.isTarget || (entry.sharedClues.length >= 2 && entry.flagNeighbors.length >= 1)),
  true);
  assert.equal(analysis.outsideFocusAssumedSafe, false);
  assert(analysis.outsideFocusUnknown.length > 0);
  assert.equal(analysis.outsideFocusUnknown.some(cell => analysis.focus.includes(cell)), false);
  assert.equal(analysis.focusSelection.budget.mathematicalUpperBound, false);
  assert.equal(analysis.focusSelection.budget.configurable, true);

  // Budgets are configurable search/display limits, with explicit rejection.
  const overFocus = View.explain(proof, before, step, { maxFocus: spec.focus.length - 1 });
  assert.equal(overFocus.ok, false);
  assert.equal(overFocus.code, 'focus-budget-exceeded');
  assert.equal(View.inspect(proof, before, step, { maxFocus: spec.focus.length - 1 }), null);
  const overModels = View.explain(proof, before, step, { maxModels: spec.initialCount - 1 });
  assert.equal(overModels.ok, false);
  assert.equal(overModels.code, 'model-budget-exceeded');
  assert.equal(View.inspect(proof, before, step, { maxModels: spec.initialCount - 1 }), null);
  const overFinal = View.explain(proof, before, step,
    { maxFinalSchemes: spec.finalCount - 1 });
  assert.equal(overFinal.ok, false);
  assert.equal(overFinal.code, 'final-budget-exceeded');
  const raised = View.explain(proof, before, step, { maxFocus: 6, maxModels: 64 });
  assert.equal(raised.ok, true, 'configured larger budget is accepted');

  // Every original op is covered; each op fact holds on every surviving scheme.
  assert.equal(analysis.ops.length, 2);
  assert.equal(analysis.ops[0].afterMasks.length, 4,
    `${spec.name}: first op leaves four schemes`);
  assert.equal(analysis.ops[1].afterMasks.length, spec.finalCount);
  for (const record of analysis.ops) {
    assert.equal(record.factHolds, true);
    assert.equal(record.projectionVerified, true);
    assert(record.relations.length > 0);
    assert.equal(record.factChecks.every(check => check.holds === true), true);
    for (const mask of record.afterMasks) {
      let count = 0, projected = 0;
      for (let i = 0; i < record.fact.cells.length; i++) {
        const index = analysis.focus.indexOf(record.fact.cells[i]);
        assert(index >= 0);
        if ((mask >> index) & 1) { count++; projected |= 1 << i; }
      }
      if (record.fact.kind === 'count')
        assert(count >= record.fact.lo && count <= record.fact.hi);
      else if (record.fact.kind === 'same')
        assert(projected === 0 || projected === 3);
      else if (record.fact.kind === 'exclude')
        assert(projected !== record.fact.mask);
    }
  }
  assert.deepEqual(analysis.ops[0].relations.map(item =>
    ({ type: item.type, clue: item.clue, fact: item.fact })), spec.op0Relations);
  assert.deepEqual(analysis.ops[1].relations.map(item =>
    ({ type: item.type, clue: item.clue, fact: item.fact })), spec.op1Relations);
  const eliminatedNumbers = analysis.ops.flatMap(record =>
    record.eliminations.map(item => item.initialNumber));
  const finalInitialNumbers = analysis.finalSchemes.map(scheme => scheme.initialNumber);
  assert.equal(new Set([...eliminatedNumbers, ...finalInitialNumbers]).size,
    spec.initialCount);
  assert.equal(eliminatedNumbers.length + finalInitialNumbers.length,
    spec.initialCount);
  assert.equal(analysis.finalSchemes.every(scheme =>
    scheme.values.find(item => item.cell === analysis.target.cell).mine ===
      analysis.target.value), true);

  // Readable ring/flag-block relations are found from actual geometry and
  // disappear when the flag or blocking end changes; the View then rejects.
  for (const check of spec.mutationChecks) {
    const originalRelations = View.readableRelations(proof, before, check.clue);
    assert(originalRelations.some(relation =>
      relation.type === check.type && relation.fact), `${spec.name}: relation exists`);
    const mutated = mutatedCase(proof, input, [check.change]);
    const changedRelations = View.readableRelations(
      mutated.proof, mutated.before, check.clue);
    assert.equal(changedRelations.some(relation =>
      relation.type === check.type &&
      json(relation.fact) === json(originalRelations.find(item =>
        item.type === check.type).fact)), false,
    `${spec.name}: changed flag/blocking end removes the readable relation`);
    assert.equal(View.inspect(mutated.proof, mutated.before,
      mutated.proof.root.steps[0], { input: mutated.input }), null,
    `${spec.name}: changed flag/blocking end makes View reject`);
  }

  // Unauthorized clue values and total are never read/used.
  if (spec.name === 'original') {
    const changedRows = mutateRows(input, [[3, 'b'], [29, 'd'], [30, 'b'], [38, '2']]);
    const glyphProof = structuredClone(proof);
    glyphProof.rows = changedRows;
    assert.equal(P.verifyProof(structuredClone(glyphProof)).ok, true);
    const plain = View.inspect(proof, before, step);
    const glyphAnalysis = View.inspect(glyphProof, before, step);
    assert(glyphAnalysis);
    assert.equal(json(glyphAnalysis), json(plain),
      'unauthorized clue values do not affect focus, relations, or enumeration');
  }
  const totalProof = structuredClone(proof);
  totalProof.total = 17;
  assert.equal(P.verifyProof(structuredClone(totalProof)).ok, true);
  assert.equal(json(View.inspect(totalProof, before, step)),
    json(View.inspect(proof, before, step)),
    'total is not read or used');

  // Original input binding and fresh public trace validation.
  assert.equal(View.inspect(proof, before, step, { input, trace }) !== null, true);
  assert.equal(View.inspect(proof, before, step, trace) !== null, true);
  const renderFromTrace = View.render(proof, trace);
  assert(renderFromTrace && renderFromTrace.cards.length === 3);
  const badInput = structuredClone(input);
  badInput.target = { cell: 0, value: 0 };
  assert.equal(View.explain(proof, before, step, { input: badInput }).code,
    'input-mismatch');
  assert.equal(View.inspect(proof, before, step, { input: badInput }), null);
  const badTrace = structuredClone(trace);
  badTrace.steps[0].after[0] = 0;
  assert.equal(View.inspect(proof, before, step, { trace: badTrace }), null);
  const extraFieldTrace = structuredClone(trace);
  extraFieldTrace.extra = true;
  assert.equal(View.inspect(proof, before, step, { trace: extraFieldTrace }), null);
  const openTrace = structuredClone(trace);
  openTrace.status = 'open';
  assert.equal(View.inspect(proof, before, step, { trace: openTrace }), null);
  assert.equal(View.inspect(proof, before, step, { trace: trace.steps }), null);
  const badStatusProof = structuredClone(proof);
  badStatusProof.root.steps[0].rule.ops[0].fact.hi = 1;
  assert.equal(View.inspect(badStatusProof, before,
    badStatusProof.root.steps[0], { trace }), null,
  'a supplied trace cannot bypass fresh public verification');
  const badStep = structuredClone(step);
  badStep.conclusions[0].val = 1 - step.conclusions[0].val;
  assert.equal(View.inspect(proof, before, badStep), null);
  const extraRoot = structuredClone(proof);
  extraRoot.root.steps.push(structuredClone(extraRoot.root.steps[0]));
  assert.equal(View.inspect(extraRoot, before, step), null);

  // Raw deep illegal claims are rejected in proof and supplied trace.
  const claimsProof = structuredClone(proof);
  claimsProof.stats = { nested: { claims: [{ prop: { theory: 'implication' } }] } };
  const claimsResult = View.explain(proof, before, step);
  assert.equal(claimsResult.ok, true);
  assert.equal(View.explain(claimsProof, before, step).code, 'illegal-claims');
  assert.equal(View.inspect(claimsProof, before, step), null);
  const deepClaimsProof = structuredClone(proof);
  deepClaimsProof.root.steps[0].rule.ops[0].claims = [{ id: 1 }];
  assert.equal(View.inspect(deepClaimsProof, before, step), null);
  const claimsTrace = structuredClone(trace);
  claimsTrace.steps[0].claims = [{ id: 1 }];
  assert.equal(View.explain(proof, before, step, { trace: claimsTrace }).code,
    'illegal-claims');
  assert.equal(View.inspect(proof, before, step, { trace: claimsTrace }), null);

  // Raw proof/trace/input/before are not mutated by analysis or rendering.
  assert.equal(json(proof), snapshots.proof);
  assert.equal(json(step), snapshots.step);
  assert.equal(json(trace), snapshots.trace);
  assert.equal(json(before), snapshots.before);
  assert.equal(json(input), snapshots.input);

  // Human presentation: one shared facts card, two independent branch cards
  // (kept first, excluded second) inside open native <details>, and one merged
  // conclusion card.  The old 2^focus truth table and table DOM are gone; the
  // complete scheme enumeration remains in analysis metadata and branchPlan.
  const rendered = View.render(proof, before, step, { first: 1, input, trace });
  assert(rendered, `${spec.name}: render succeeds`);
  assert.equal(rendered.mode, 'projected-enumeration');
  assert.equal(rendered.classification, 'small-enumeration-candidate');
  assert.equal(rendered.cards.length, 3);
  assert.equal(rendered.cardCount, 3);
  assert.equal(View.cardCount(proof, before, step), 3);
  assert.equal(View.handles(step), true);
  assert.equal(View.handles({ kind: 'derive', rule: { type: 'wall-unit' } }), false);
  assert.equal((rendered.html.match(/data-proof-number="/g) || []).length, 3);
  assert(rendered.html.includes('pwall-projected-enumeration'));
  assert(!/<table\b|pwall-proj-table/.test(rendered.html),
    `${spec.name}: no table presentation`);
  assert.equal((rendered.html.match(/class="pfig"/g) || []).length, 5,
    `${spec.name}: three top-level figures plus two independent branch figures`);
  assert.equal((rendered.html.match(/class="pstep /g) || []).length, 3,
    `${spec.name}: branch cards are not counted as top-level pstep cards`);
  assert.equal((rendered.html.match(/data-scenario/g) || []).length, 0,
    `${spec.name}: no old scenario-dot comparison figure`);
  for (const card of rendered.cards) {
    assert(stripHtml(card.title).trim().length > 0);
    assert(card.text.length > 0);
    assert.equal(/[?？]\s*$/.test(stripHtml(card.title)), false);
  }
  assert.equal(stripHtml(rendered.cards[0].title), spec.sharedTitle);
  assert.equal(stripHtml(rendered.cards[1].title), 'A 是空行不通，只剩 A 是雷');
  assert.equal(stripHtml(rendered.cards[2].title), 'A是雷');
  assert.equal(rendered.cards[2].after[analysis.target.cell],
    analysis.target.value);
  const text = rendered.text;
  const normalizedText = text.replace(/\s+/g, ' ');
  assert(!/共有 \d+ 种雷空组合|全部雷空组合|初始第 \d+ 种|(?:^|\s)方案\s+[A-Z]/.test(normalizedText),
    `${spec.name}: no focus truth-table narrative`);
  assert(text.includes('不是整盘完整解'));
  assert(text.includes('焦点外的未知格没有当作空格'));
  assert(!/原证书|预算|maxFocus|maxModels|2\^|逐op|前提核验|逐种核对|本步留下|机器|投影|wallDomain/.test(text),
    `${spec.name}: no implementation or machine wording in human prose`);
  assert.equal(/undefined|NaN/.test(text), false);
  assert.equal(/undefined|NaN/.test(rendered.html), false);
  assert.equal(analysis.focusSelection.budget.maxFocus, 4);
  assert.equal(analysis.focusSelection.budget.maxModels, 16);
  assert.equal(analysis.ops.every(record => record.projectionVerified), true);
  const card1Text = stripHtml(rendered.cards[0].text);
  assert(card1Text.includes('先用线索 ①'));
  assert(card1Text.includes('连在短旗段链两端'));
  assert(card1Text.includes('不用一次猜'));
  assert(card1Text.includes('两类讨论'));
  for (const phrase of spec.relationPhrases)
    assert(card1Text.includes(phrase), `${spec.name}: shared relation explanation has ${phrase}`);
  for (const phrase of spec.otherRelationPhrases)
    assert.equal(card1Text.includes(phrase), false,
      `${spec.name}: shared card does not pre-list later branch relations: ${phrase}`);
  for (const clue of [1, 2, 3, ...(spec.name === 'promoted' ? [4] : [])])
    assert(card1Text.includes(`线索 ${String.fromCharCode(0x2460 + clue - 1)}`),
      `${spec.name}: clue badge ${clue} is used`);
  assert.equal(analysis.usesClassification, true);
  assert.equal(analysis.usesRefutation, true);
  assert.equal(analysis.usesImplications, true);
  assert.deepEqual(analysis.unmet, []);
  assert.equal(rendered.unmet.length, 0);
  const textStyle = 'flex:1 1 800px;max-width:800px;min-width:0;';
  assert.equal((rendered.html.match(
    new RegExp(`class="pstep-text" style="${textStyle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}"`, 'g')) || []).length,
    3, `${spec.name}: every W card constrains its local text width`);

  // Complete metadata coverage: every initial focus scheme is accounted for by
  // one branch; kept schemes are exactly the final schemes.
  const plan = analysis.branchPlan;
  assert(plan, `${spec.name}: short branch plan exists`);
  assert.equal(plan.variable, analysis.target.cell);
  assert.equal(plan.branches.length, 2);
  assert.deepEqual(plan.branches.map(branch => branch.status), ['kept', 'excluded']);
  assert.equal(plan.branches[0].value, analysis.target.value);
  assert.equal(plan.branches[1].value, 1 - analysis.target.value);
  assert.equal(plan.coverage.length, analysis.initialSchemes.length);
  assert.deepEqual(new Set(plan.coverage.map(item => item.mask)),
    new Set(analysis.initialSchemes.map(scheme => scheme.mask)));
  const coverageCounts = {};
  for (const item of plan.coverage)
    coverageCounts[item.status] = (coverageCounts[item.status] || 0) + 1;
  assert.deepEqual(coverageCounts, spec.coverageCounts);
  for (const item of plan.coverage) {
    if (item.status === 'kept')
      assert(analysis.finalSchemes.some(scheme => scheme.mask === item.mask));
    else if (item.status === 'excluded-chain')
      assert.equal(item.branchValue, plan.excludedValue);
    else {
      assert.equal(item.status, 'excluded-relation');
      assert.equal(item.branchValue, plan.keptValue);
      assert(item.failedClues.length > 0);
    }
  }
  assert.equal(plan.coverage.filter(item => item.status === 'kept').length,
    analysis.finalCount);
  assert(plan.chain && plan.chain.edges.length === analysis.focus.length);
  assert.equal(new Set(plan.chain.cells).size, analysis.focus.length);
  assert(plan.chain.cells.includes(analysis.target.cell));
  assert(plan.chain.edges.every(edge => edge.clue && edge.from !== edge.to));

  // Branch details: native details/summary, default open, one independent
  // figure card per branch, assumptions marked assumed (not globally known).
  const branchBlocks = [...rendered.html.matchAll(
    /<details class="proof-branch" open data-proof-branch="([12])" data-branch-status="([^"]+)"[^>]*>([\s\S]*?)<\/details>/g,
  )].map(match => ({
    index: Number(match[1]), status: match[2], html: match[3],
  }));
  assert.equal(branchBlocks.length, 2, `${spec.name}: two independent branches`);
  assert.deepEqual(branchBlocks.map(block => block.index), [1, 2]);
  assert.deepEqual(branchBlocks.map(block => block.status), ['kept', 'excluded']);
  for (const block of branchBlocks) {
    assert(block.html.includes('class="proof-branch-label"'));
    assert(block.html.includes('class="proof-branch-card"'));
    assert(block.html.includes('class="proof-branch-fig"'));
    assert(block.html.includes('class="proof-branch-title"'));
    assert.equal((block.html.match(/class="pfig"/g) || []).length, 1);
    assert.equal((block.html.match(/class="pc /g) || []).length, proof.N * proof.N);
    const cell = cellMarkup(block.html, proof.N, analysis.target.cell);
    assert(cell, `${spec.name}: branch figure has target cell`);
    assert(cell.inner.includes('<span class="pbadge">A</span>'),
      `${spec.name}: target letter A stays fixed across branches`);
    assert(cell.cls.includes('assumed'),
      `${spec.name}: branch assumption marked assumed, not global known`);
    assert(cell.cls.includes('target'));
  }
  const keptBlock = branchBlocks[0], excludedBlock = branchBlocks[1];
  const keptTarget = cellMarkup(keptBlock.html, proof.N, analysis.target.cell);
  assert.match(keptTarget.cls, /\bmine\b/);
  assert.match(keptTarget.cls, /\bassumed\b/);
  assert.equal(/\bnew\b/.test(keptTarget.cls), false);
  assert(keptTarget.inner.includes('雷'));
  const excludedTarget = cellMarkup(excludedBlock.html, proof.N, analysis.target.cell);
  assert.match(excludedTarget.cls, /\bsafe\b/);
  assert.match(excludedTarget.cls, /\bassumed\b/);
  assert.match(excludedTarget.cls, /\bbad\b/);
  assert(excludedTarget.inner.includes('空'));
  for (const item of plan.branches[1].derived) {
    const mark = cellMarkup(excludedBlock.html, proof.N, item.cell);
    assert(mark, `${spec.name}: excluded branch derives cell ${item.cell}`);
    assert.match(mark.cls, /\bmine\b/);
    assert.match(mark.cls, /\bnew\b/);
    assert(mark.inner.includes('雷'));
  }
  const summaries = branchBlocks.map(block => {
    const match = block.html.match(
      /<summary class="proof-branch-label"[^>]*>([\s\S]*?)<\/summary>/);
    return stripHtml(match[1]).trim();
  });
  assert.deepEqual(summaries, ['分支一：假设 A 是雷。', '分支二：假设 A 是空。']);
  const branchTitles = branchBlocks.map(block => {
    const match = block.html.match(
      /<b class="proof-branch-title"[^>]*>([\s\S]*?)<\/b><br>/);
    return stripHtml(match[1]).trim();
  });
  assert.deepEqual(branchTitles, [spec.keptTitle, spec.excludedTitle]);
  const card2Text = stripHtml(rendered.cards[1].text);
  assert(card2Text.includes(spec.keptTitle));
  assert(card2Text.includes(spec.excludedTitle));
  assert(card2Text.includes('这一支已经把目标 A 设为雷，不必再判断其它焦点格；保留这一类'));
  assert.equal(card2Text.includes('其余线索'), false,
    `${spec.name}: kept branch does not assert unshown global feasibility`);
  assert.equal(card2Text.includes('能成立'), false,
    `${spec.name}: kept branch does not claim all other clues hold`);
  assert.equal(/空\/空|空\/雷|雷\/雷|种都保留|B、C 可为|B、C、D 只能/.test(card2Text), false,
    `${spec.name}: legal branch does not enumerate or guess B/C combinations`);
  for (const line of spec.excludedSteps)
    assert(card2Text.includes(line), `${spec.name}: excluded step ${line}`);
  assert(card2Text.includes('排除这一支'));
  assert.equal(card2Text.includes('1 1'), false,
    `${spec.name}: branch text is free of board cell text`);

  // Merged conclusion card: independent final card, no assumption styling.
  const last = rendered.cards[2];
  assert.equal(stripHtml(last.title), 'A是雷');
  assert.equal(last.after[analysis.target.cell], analysis.target.value);
  assert.equal(last.opts.letters.get(analysis.target.cell), 'A');
  const lastCardHtml = rendered.html.slice(
    rendered.html.lastIndexOf('<div data-proof-number="3"'));
  assert(lastCardHtml.length > 0);
  assert.equal((lastCardHtml.match(/class="pfig"/g) || []).length, 1);
  assert.equal(lastCardHtml.includes('assumed'), false);
  const lastTarget = cellMarkup(lastCardHtml, proof.N, analysis.target.cell);
  assert(lastTarget);
  assert.match(lastTarget.cls, /\bmine\b/);
  assert.match(lastTarget.cls, /\bnew\b/);
  assert.match(lastTarget.cls, /\btarget\b/);
  assert(lastTarget.inner.includes('<span class="pbadge">A</span>'));
  assert(lastTarget.inner.includes('雷'));

  // Browser UMD loading uses the same fresh replay and writer output.
  const browser = {
    HintEngine: E,
    HintProofCore: Core,
    HintProofView: require('./proof_view.js'),
    HintProofCertificate: Certificate,
    HintProofUniqueIntersectionChainView: require('./proof_unique_intersection_chain_view.js'),
  };
  browser.self = browser;
  vm.runInNewContext(
    fs.readFileSync(path.join(__dirname,
      'proof_wall_projected_enumeration_view.js'), 'utf8'), browser);
  assert(browser.HintWallProjectedEnumerationView);
  const browserRendered = browser.HintWallProjectedEnumerationView.render(
    proof, before, step, { first: 1, input, trace });
  assert(browserRendered);
  assert.equal(browserRendered.text, rendered.text);
  const forced = P.proveHint(structuredClone(input), {
    preferences: { forceEnumeration: true, avoidImplications: true },
  });
  assert.equal(forced.ok, true, `${spec.name}: complete enumeration meets explicit preference`);
  assert.deepEqual(forced.proof.root, proof.root, 'presentation preserves the raw certificate');
  assert.equal(P.verifyProof(forced.proof).ok, true);
  assert.equal(P.renderProofText(forced.proof, input), rendered.text);
  assert.equal(P.renderProofHtml(forced.proof, input), rendered.html);
  // Honest preference metadata: this presentation classifies cases, refutes
  // the excluded branch, and uses implication relations; it never reports an
  // empty unmet list when the caller asked to avoid those traits.
  assert.deepEqual(forced.proof.selection.unmet, ['avoidImplications']);
  const forcedAnalysis = View.inspect(forced.proof, before, step, { input });
  assert.deepEqual(forcedAnalysis.unmet, ['avoidImplications']);
  assert.equal(forcedAnalysis.usesClassification, true);
  assert.equal(forcedAnalysis.usesRefutation, true);
  assert.equal(forcedAnalysis.usesImplications, true);
  const forcedRendered = View.render(forced.proof, before, step, { first: 1, input });
  assert.deepEqual(forcedRendered.unmet, ['avoidImplications']);
  assert.equal(forcedRendered.selection.unmet[0], 'avoidImplications');
  const forcedAll = P.proveHint(structuredClone(input), {
    preferences: {
      avoidRefutation: true, avoidCases: true, avoidAttention: true,
      avoidImplications: true, avoidArithmetic: true,
      forceEnumeration: true, forceRefutation: false,
    },
  });
  assert.equal(forcedAll.ok, true);
  assert.deepEqual(forcedAll.proof.selection.unmet,
    ['avoidRefutation', 'avoidCases', 'avoidImplications']);
  const audit = require('./scan_proof_audit.js').auditProof(input, forced);
  assert.equal(audit.classification, 'small-enumeration-candidate');
  assert.equal(audit.renderedCardCount, 3);
  const off = P.proveHint(structuredClone(input), {
    preferences: { forceEnumeration: false, avoidImplications: true },
  });
  // Old seed rejects the conditional presentation; the peer preference
  // revision may instead return a real readable alternative.  Never wash a
  // valid proof away by insisting on ok=false: accept it only after public
  // verification and with the unmet avoidImplications trade-off declared.
  if (off.ok) {
    assert.equal(P.verifyProof(off.proof).ok, true,
      `${spec.name}: readable alternative passes public verification`);
    assert.equal(off.proof.selection.preferences.avoidImplications, true);
    assert(off.proof.selection.unmet.includes('avoidImplications'),
      `${spec.name}: valid alternative keeps truthful unmet metadata`);
    assert(P.renderProofText(off.proof, structuredClone(input)).length > 0);
    assert(P.renderProofHtml(off.proof, structuredClone(input)).length > 0);
  } else {
    assert.equal(off.code, 'proof-preference-unmet');
    assert.equal(off.proof, undefined);
  }
  const renamed = structuredClone(forced.proof);
  renamed.selection.presentation.type = 'unverified-label';
  assert.equal(P.renderProofText(renamed, input), '', 'label cannot bypass the complete view');
  assert.equal(P.renderProofHtml(renamed, input), '');
  const arrayClaims = structuredClone(proof);
  arrayClaims.stats = { markers: [] };
  arrayClaims.stats.markers.claims = [];
  assert.equal(View.render(arrayClaims, before, arrayClaims.root.steps[0], { input }), null);
  let metadataReads = 0;
  const getterProof = structuredClone(proof);
  getterProof.stats = {};
  Object.defineProperty(getterProof.stats, 'hidden', {
    enumerable: true, get() { metadataReads++; return {}; },
  });
  assert.equal(View.render(getterProof, before, getterProof.root.steps[0], { input }), null);
  assert.equal(metadataReads, 0, 'reject raw descriptors before invoking metadata getters');

  console.log(`PASS ${spec.name}: focus=${analysis.focus.join(',')} · ` +
    `initial=${analysis.initialCount} · op0=${analysis.ops[0].afterMasks.length} · ` +
    `final=${analysis.finalCount} · cards=${rendered.cards.length} · ` +
    `branches=${plan.branches.length}`);
}

// Valid 1-op wall-chain certificates (including an off-board outer flank)
// must never throw from inspect/render.  The three-card branch layout cannot
// match analysis.cardCount=2 (ops+1), so inspect reports branchPlan=null and
// render returns null cleanly instead of emitting a mismatched card count.
{
  const cases = [
    {
      name: 'onboard-forced-1op',
      input: {
        N: 5, rows: ['F.1F.', '..7..', '.....', '..5..', '.3...'],
        wall: true, target: { cell: 8, value: 1 },
        evidence: [
          { kind: 'clue', cell: 2, value: 1 }, { kind: 'clue', cell: 7, value: 7 },
          { kind: 'clue', cell: 17, value: 5 }, { kind: 'clue', cell: 21, value: 3 },
        ],
      },
    },
    {
      name: 'offboard-outer-1op',
      input: {
        N: 4, rows: ['F5..', '...3', '...7', '.1.F'],
        wall: true, target: { cell: 4, value: 1 },
        evidence: [
          { kind: 'clue', cell: 1, value: 5 }, { kind: 'clue', cell: 7, value: 3 },
          { kind: 'clue', cell: 11, value: 7 }, { kind: 'clue', cell: 13, value: 1 },
        ],
      },
    },
  ];
  for (const spec of cases) {
    const input = structuredClone(spec.input);
    const N = input.N;
    const facts = Array.from(Core.parseRows(N, input.rows, true));
    const clues = input.evidence.map(item => ({ cell: item.cell, value: item.value }));
    const ctx = {
      N, n: N * N, rows: input.rows.slice(), wall: true, clues,
      multi: false, liar: false, cancellation: false, coloring: 'checker',
      cross: false, reach: 2, adj: Core.buildAdj(N), facts,
      target: { ...input.target }, rules: [],
    };
    const chain = Core.WallChain.prove(ctx, facts, { ...input.target });
    assert(chain && chain.rule.type === 'wall-chain' &&
      chain.rule.ops.length === 1, `${spec.name}: one wall-chain op`);
    const proof = {
      version: 1, mode: 'direct', N, rows: input.rows.slice(), wall: true,
      facts, clues, target: { ...input.target }, total: null,
      root: { assume: null, direct: true, steps: [chain] }, verified: true,
    };
    const checked = Certificate.verifyProof(structuredClone(proof));
    assert.equal(checked.ok, true, `${spec.name}: public verifyProof accepts`);
    const before = Array.from(Core.parseRows(N, input.rows, true));
    const inspected = View.inspect(proof, before, chain, { input });
    assert(inspected, `${spec.name}: inspect remains available`);
    assert.equal(inspected.cardCount, 2, `${spec.name}: analysis cardCount=ops+1`);
    assert.equal(inspected.ops.length, 1);
    assert.equal(inspected.branchPlan, null,
      `${spec.name}: unsupported layout does not advertise a renderable branchPlan`);
    assert.equal(View.cardCount(proof, before, chain), 2);
    assert.equal(View.explain(proof, before, chain, { input }).ok, true);
    let rendered;
    assert.doesNotThrow(() => {
      rendered = View.render(proof, before, chain, { first: 1, input });
    }, `${spec.name}: render never throws`);
    assert.equal(rendered, null, `${spec.name}: clean unsupported return`);
  }
}

// Same geometry under all eight board symmetries: the ring/flag-block finder
// uses actual ring indices and blocking ends, never fixed example coordinates.
{
  const transform = (input, sym) => {
    const N = input.N, n = N * N;
    const map = cell => {
      let row = Math.floor(cell / N), column = cell % N;
      if (sym & 4) column = N - 1 - column;
      for (let turn = 0; turn < (sym & 3); turn++)
        [row, column] = [column, N - 1 - row];
      return N * row + column;
    };
    const board = [];
    [...input.rows.join('')].forEach((ch, cell) => { board[map(cell)] = ch; });
    return {
      N,
      rows: board.join('').match(new RegExp(`.{${N}}`, 'g')),
      target: { cell: map(input.target.cell), value: input.target.value },
      wall: true,
      evidence: input.evidence.map(item => ({
        ...item, cell: map(item.cell),
      })),
    };
  };
  for (const spec of CASES) {
    for (let sym = 0; sym < 8; sym++) {
      const input = transform(spec.input, sym);
      const result = P.proveHint(structuredClone(input));
      assert.equal(result.ok, true, `${spec.name} sym${sym}: proveHint`);
      assert.equal(result.proof.root.steps[0].rule.type, 'wall-chain');
      const checked = P.verifyProof(structuredClone(result.proof));
      assert.equal(checked.ok, true, `${spec.name} sym${sym}: verifyProof`);
      const before = Array.from(Core.parseRows(input.N, input.rows, true));
      const explained = View.explain(result.proof, before,
        result.proof.root.steps[0], { input, trace: checked.trace });
      assert.equal(explained.ok, true,
        `${spec.name} sym${sym}: ${explained.code || ''} ${explained.reason || ''}`);
      assert.equal(explained.analysis.focus[0], input.target.cell);
      assert.equal(explained.analysis.finalCount, spec.finalCount);
      assert.equal(explained.analysis.initialCount,
        2 ** explained.analysis.focus.length);
      const rendered = View.render(result.proof, before,
        result.proof.root.steps[0], { input, trace: checked.trace });
      assert(rendered && rendered.cards.length === 3,
        `${spec.name} sym${sym}: render`);
      assert.equal(explained.analysis.branchPlan?.branches?.length, 2,
        `${spec.name} sym${sym}: two structural branches`);
      assert.equal((rendered.html.match(/<details class="proof-branch" open/g) || []).length,
        2, `${spec.name} sym${sym}: two open branch cards`);
      assert.equal(/<table\b/.test(rendered.html), false,
        `${spec.name} sym${sym}: no table fallback`);
    }
  }
  console.log('PASS all 8 symmetries: ring/flag-block relations and projected enumeration generalize');
}

// Promoted four-clue certificate really uses all four clues, and deleting any
// one of them makes the production entry unable to prove the target.
{
  const promoted = Fixture.PROMOTED.input;
  const result = P.proveHint(structuredClone(promoted));
  assert.equal(result.ok, true);
  const used = new Set(result.proof.root.steps[0].rule.ops
    .flatMap(op => op.clues));
  assert.deepEqual([...used].sort((a, b) => a - b), [16, 18, 30, 32]);
  for (let index = 0; index < promoted.evidence.length; index++) {
    const cut = structuredClone(promoted);
    cut.evidence.splice(index, 1);
    const attempt = P.proveHint(cut);
    assert.equal(attempt.ok, false,
      `promoted evidence deletion ${promoted.evidence[index].cell} must not prove`);
    assert.equal(attempt.proof, undefined);
  }
}

console.log('PASS: projected wall-chain view narrow acceptance');
