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
    relationPhrases: ['没有长 1 的雷段', '没有长 2 的雷段'],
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
    relationPhrases: ['没有长 1 的雷段', '没有长 2 的雷段', '只能同雷同空'],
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

  // Common ProofWriter output: three concise cards, fact titles, compact
  // tables, explicit filter reasons, RGB dots only on focus, one-sentence
  // scope note, and diagnostics kept out of the human prose.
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
  for (const card of rendered.cards) {
    assert(stripHtml(card.title).trim().length > 0);
    assert(card.text.length > 0);
    assert.equal(/[?？]\s*$/.test(stripHtml(card.title)), false);
  }
  assert(stripHtml(rendered.cards[0].title).includes(
    `共有 ${spec.initialCount} 种雷空组合`));
  assert.equal(stripHtml(rendered.cards[1].title), spec.op0Title);
  assert.equal(stripHtml(rendered.cards[2].title), 'A是雷');
  assert.equal(rendered.cards[2].after[analysis.target.cell],
    analysis.target.value);
  const text = rendered.text;
  const normalizedText = text.replace(/\s+/g, ' ');
  const initialRows = tableRows(rendered.cards[0].text);
  assert.equal(initialRows.length, spec.initialCount + 1,
    `${spec.name}: compact initial table has header plus all schemes`);
  assert.equal(initialRows[0],
    `方案 ${spec.focus.map((_, index) => String.fromCharCode(65 + index)).join(' ')}`);
  for (const scheme of analysis.initialSchemes) {
    const expected = schemeRow(scheme);
    assert(initialRows.includes(expected),
      `${spec.name}: initial table row ${scheme.number}`);
    assert(normalizedText.includes(expected),
      `${spec.name}: text table row ${scheme.number}`);
  }
  assert.equal((rendered.html.match(/class="pwall-proj-table"/g) || []).length, 3,
    `${spec.name}: initial, first-op and final compact tables`);
  const tableStyles = [...rendered.html.matchAll(
    /<table class="pwall-proj-table" style="([^"]*)"/g)];
  assert.equal(tableStyles.length, 3);
  assert(tableStyles.every(match =>
    match[1].includes('font:600 14px/1.5') && !match[1].includes('12px')),
    `${spec.name}: projected tables use the local 14px font`);
  const textStyle = 'flex:1 1 800px;max-width:800px;min-width:0;';
  assert.equal((rendered.html.match(
    new RegExp(`class="pstep-text" style="${textStyle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}"`, 'g')) || []).length,
    3, `${spec.name}: every W card constrains its local text width`);
  for (const record of analysis.ops) {
    const groups = new Map();
    for (const item of record.eliminations) {
      if (!groups.has(item.conditionIndex)) groups.set(item.conditionIndex, []);
      groups.get(item.conditionIndex).push(item.initialNumber);
    }
    for (const numbers of groups.values())
      assert(text.includes(`排除第 ${numbers.join('、')} 种`),
        `${spec.name}: grouped elimination ${numbers.join('、')} is listed`);
  }
  const survivorRows = tableRows(rendered.cards[1].text);
  assert.equal(survivorRows.length, 5);
  for (const scheme of analysis.initialSchemes) {
    if (!analysis.ops[0].afterMasks.includes(scheme.mask)) continue;
    assert(survivorRows.includes(schemeRow(scheme)),
      `${spec.name}: first-op survivor row ${scheme.number}`);
  }
  const finalRows = tableRows(rendered.cards[2].text);
  assert.equal(finalRows.length, spec.finalCount + 1);
  for (const scheme of analysis.finalSchemes)
    assert(finalRows.includes(schemeRow(scheme)),
      `${spec.name}: final scheme row ${scheme.number}`);
  assert(text.includes(`分别对应初始第 ` +
    `${analysis.finalSchemes.map(scheme => scheme.initialNumber).join('、')} 种。`));
  assert(text.includes('不是整盘完整解'));
  assert(text.includes('圆点只标在焦点'));
  assert(text.includes('焦点外未枚举的未知格没有画点，不能当作空格'));
  assert(!/原证书|预算|maxFocus|maxModels|2\^|逐op|前提核验|逐种核对|本步留下|机器|投影|wallDomain/.test(text),
    `${spec.name}: no implementation or machine wording in human prose`);
  assert(!/初始第 1 种：/.test(text),
    `${spec.name}: no repeated per-scheme sentence list`);
  assert(text.includes('不是整盘完整解'));
  for (const phrase of spec.relationPhrases)
    assert(text.includes(phrase), `${spec.name}: relation explanation has ${phrase}`);
  for (const clue of [1, 2, 3, ...(spec.name === 'promoted' ? [4] : [])])
    assert(text.includes(`线索 ${String.fromCharCode(0x2460 + clue - 1)}`),
      `${spec.name}: clue badge ${clue} is used`);
  assert.equal(/undefined|NaN/.test(text), false);
  assert.equal(/undefined|NaN/.test(rendered.html), false);
  assert.equal(analysis.focusSelection.budget.maxFocus, 4);
  assert.equal(analysis.focusSelection.budget.maxModels, 16);
  assert.equal(analysis.ops.every(record => record.projectionVerified), true);

  const last = rendered.cards[2];
  assert.equal(last.opts.scenarioOnly, true);
  assert.deepEqual(last.opts.scenarioMines,
    analysis.finalSchemes.map(scheme => scheme.mines));
  assert.equal(last.opts.scenarioDots.labels.length, spec.finalCount);
  assert.equal(last.opts.scenarioDots.caption, '');
  assert(stripHtml(last.text).includes('圆点只标在焦点'));
  assert(stripHtml(last.text).includes('表示对应方案在该格有雷'));
  assert(stripHtml(last.text).includes(
    '焦点外未枚举的未知格没有画点，不能当作空格'));
  assert(rendered.html.includes(`data-scenario-count="${spec.finalCount}"`));
  assert(rendered.html.includes('pscenario-legend'));
  for (let number = 1; number <= spec.finalCount; number++)
    assert(rendered.html.includes(`data-scenario-legend="${number}"`));
  const lastCardHtml = rendered.html.slice(rendered.html.lastIndexOf('<div data-proof-number="3"'));
  assert(lastCardHtml.length > 0);
  assert.equal((rendered.html.match(/class="pfig"/g) || []).length, 3,
    `${spec.name}: every card has exactly one board figure`);
  assert.equal((lastCardHtml.match(/class="pfig"/g) || []).length, 1,
    `${spec.name}: scenarioOnly final card merges into one board`);
  assert.equal(lastCardHtml.includes('pscenario-original'), false);
  assert.equal(lastCardHtml.includes('pscenario-single'), true);
  for (const cell of analysis.focus) {
    const letter = last.opts.letters.get(cell);
    assert(letter, `${spec.name}: focus cell ${cell} keeps its letter`);
    assert(lastCardHtml.includes(`<span class="pbadge">${letter}</span>`),
      `${spec.name}: merged final card keeps focus letter ${letter}`);
  }
  const targetLetter = last.opts.letters.get(analysis.target.cell);
  assert(lastCardHtml.includes(
    `<span class="pbadge">${targetLetter}</span>${analysis.target.value ? '雷' : '空'}`),
    `${spec.name}: merged final card keeps target letter and result`);
  const dots = [...rendered.html.matchAll(
    /class="pscenario-dot" data-scenario="(\d+)" data-cell="(\d+)"/g)];
  assert(dots.length > 0);
  assert.equal(dots.some(match => Number(match[2]) === analysis.target.cell), false,
    `${spec.name}: fixed target shows mine/empty without a dot`);
  const scenarioColors = [
    { key: 'red', hex: '#ff453a' },
    { key: 'green', hex: '#30d158' },
    { key: 'blue', hex: '#0a84ff' },
  ];
  for (const number of Array.from({ length: spec.finalCount }, (_, i) => i + 1)) {
    const color = scenarioColors[number - 1];
    assert(lastCardHtml.includes(`data-scenario-legend="${number}"`));
    assert(lastCardHtml.includes(`background:${color.hex}`));
    assert(lastCardHtml.includes(`>方案${number}<`));
    const dotPattern = new RegExp(
      `class="pscenario-dot" data-scenario="${number}" data-cell="(\\d+)" ` +
      `data-scenario-color="${color.key}" aria-label="[^"]*方案${number}[^"]*"[^>]*background:${color.hex}`);
    const schemeDots = [...lastCardHtml.matchAll(new RegExp(dotPattern.source, 'g'))];
    for (const match of schemeDots) {
      const cell = Number(match[1]);
      assert(analysis.focus.includes(cell));
      assert(analysis.finalSchemes[number - 1].mines.includes(cell),
        `${spec.name}: dot label/color/cell matches scheme ${number}`);
    }
  }
  for (const match of dots) {
    const cell = Number(match[2]);
    assert(analysis.focus.includes(cell),
      `${spec.name}: scenario dot only on enumerated focus cell`);
  }
  for (const scheme of analysis.finalSchemes) {
    for (const cell of analysis.focus) {
      if (last.after[cell] !== -1) continue; // fixed target shown directly as 雷/空
      const hasDot = dots.some(match =>
        Number(match[1]) === scheme.number && Number(match[2]) === cell);
      assert.equal(hasDot, scheme.mines.includes(cell),
        `${spec.name}: dot matches scheme ${scheme.number} at cell ${cell}`);
    }
  }

  // Minimal probe: default renderFigure output unchanged; explicit
  // scenarioOnly merges only single-board plans while preserving letters,
  // clueBadges and target; multi-board plans keep legacy behavior.
  const { scenarioOnly, ...legacyOpts } = last.opts;
  const defaultFigure = ProofView.renderFigure(proof, last.after, legacyOpts);
  const explicitFalseFigure = ProofView.renderFigure(proof, last.after,
    { ...legacyOpts, scenarioOnly: false });
  assert.equal(defaultFigure, explicitFalseFigure,
    `${spec.name}: scenarioOnly defaults to legacy figure behavior`);
  assert(defaultFigure.includes('data-scenario-role="original"'));
  assert.equal((defaultFigure.match(/class="pfig"/g) || []).length, 2);
  const singleFigure = ProofView.renderFigure(proof, last.after,
    { ...legacyOpts, scenarioOnly: true });
  assert.equal((singleFigure.match(/class="pfig"/g) || []).length, 1);
  assert.equal(singleFigure.includes('pscenario-original'), false);
  const probeOpts = {
    ...legacyOpts,
    scenarioOnly: true,
    letters: new Map([[analysis.target.cell, 'A'], [analysis.focus[1], 'B']]),
    clueBadges: new Map([[proof.clues[0].cell, '①']]),
  };
  const probeMerged = ProofView.renderFigure(proof, last.after, probeOpts);
  assert(probeMerged.includes('<span class="pbadge">A</span>'));
  assert(probeMerged.includes('<span class="pbadge">B</span>'));
  assert(probeMerged.includes('>①<'));
  assert(/class="[^"]*\btarget\b/.test(probeMerged));
  assert.equal(probeMerged.includes('pscenario-original'), false);
  const probeCell = analysis.focus[1];
  const probeCellMatch = probeMerged.match(new RegExp(
    `<div class="[^"]*" style="grid-row:${Math.floor(probeCell / proof.N) + 1};` +
    `grid-column:${probeCell % proof.N + 1}[^"]*">([\\s\\S]*?)</div>`));
  assert(probeCellMatch, `${spec.name}: merged figure keeps focus cell markup`);
  const probeCellInner = probeCellMatch[1];
  assert(probeCellInner.includes('<span class="pbadge">B</span>'));
  const dotStart = probeCellInner.indexOf('<span class="pscenario-dots"');
  assert(dotStart >= 0, `${spec.name}: merged figure keeps scenario dots on focus cell`);
  assert(probeCellInner.slice(dotStart).includes('pscenario-dot'));
  assert.equal(probeCellInner.slice(dotStart).includes('pbadge'), false,
    `${spec.name}: letter badges stay outside dot containers`);
  const outsideUnknown = analysis.outsideFocusUnknown.find(cell =>
    last.after[cell] === -1 &&
    proof.rows[Math.floor(cell / proof.N)][cell % proof.N] === '.');
  assert.notEqual(outsideUnknown, undefined);
  const multiFigure = ProofView.renderFigure(proof, last.after, {
    ...probeOpts,
    scenarioMines: [[outsideUnknown], [outsideUnknown], [outsideUnknown], [outsideUnknown]],
    scenarioDots: { labels: ['方案1', '方案2', '方案3', '方案4'], caption: '' },
  });
  assert(multiFigure.includes('data-scenario-boards="2"'));
  assert(multiFigure.includes('data-scenario-role="original"'));
  assert.equal((multiFigure.match(/class="pfig"/g) || []).length, 3,
    `${spec.name}: multi-board plans keep legacy original plus scenario boards`);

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
  const audit = require('./scan_proof_audit.js').auditProof(input, forced);
  assert.equal(audit.classification, 'small-enumeration-candidate');
  assert.equal(audit.renderedCardCount, 3);
  assert.deepEqual(audit.unmet, []);
  const off = P.proveHint(structuredClone(input), {
    preferences: { forceEnumeration: false, avoidImplications: true },
  });
  assert.equal(off.ok, false, 'ordinary conditional representation remains excluded');
  assert.equal(off.code, 'proof-preference-unmet');
  assert.equal(off.proof, undefined);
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
    `final=${analysis.finalCount} · cards=${rendered.cards.length} · dots=${dots.length}`);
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
