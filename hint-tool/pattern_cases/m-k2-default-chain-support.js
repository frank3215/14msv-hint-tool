'use strict';

// A focused regression for the real default certificate, not a search recipe.
// Mathematical operators and the shared queue are unchanged.
const assert = require('node:assert/strict');
const Certificate = require('../proof_certificate.js');
const Prover = require('../prover.js');
const Audit = require('../scan_proof_audit.js');
const WeightedView = require('../proof_weighted_group_bounds_view.js');
const Old = require('./m-weighted-group-bounds-support.js');

const K2 = structuredClone(Old.K2_BOARD);
const PROMOTED = structuredClone(K2);
// Cell 22 is now unknown. The first five-reading must account for TWO
// count-once cells (10 and 22), rather than the original single cell 10.
PROMOTED.rows[3] = '?..2???';
const cache = new Map();
let completed;

function defaultResult(board) {
  const input = Old.inputOf(board), key = JSON.stringify(input);
  if (!cache.has(key)) {
    const result = Prover.proveHint(structuredClone(input));
    assert.equal(result.ok, true, result.error);
    assert.equal(result.proof.verified, true);
    cache.set(key, result);
  }
  return structuredClone(cache.get(key));
}

function publicReplay(id, input, result, expectedCards) {
  const proof = result.proof;
  const checked = Certificate.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, id + ': ' + checked.errors?.join('; '));
  const trace = checked.trace;
  assert.deepEqual(proof.clues, input.evidence.map(({ cell, value }) => ({ cell, value })));
  assert(proof.total == null);
  const rendered = WeightedView.render(proof, trace);
  const analysis = WeightedView.inspect(proof, trace);
  assert.equal(rendered.cards.length, expectedCards, id + ' actual cards');
  assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices),
    trace.steps.map(entry => entry.index), id + ' every primitive exactly once');
  for (const card of rendered.cards) {
    const last = card.recordIndices.at(-1);
    assert.deepEqual(Array.from(card.after), Array.from(trace.steps[last].after),
      id + ' after equals last covered primitive');
    assert(card.recordIndices.every(index => trace.steps[index].scope === 'root'));
  }
  for (const entry of trace.steps.slice(0, -1))
    assert.deepEqual(entry.after, entry.before, id + ' count facts do not fill early');
  const html = Prover.renderProofHtml(structuredClone(proof));
  const text = Prover.renderProofText(structuredClone(proof));
  const esc = value => String(value).replace(/&/g, '&amp;')
    .replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  const body = rendered.cards.map(card => {
    const attrs = ` data-proof-scope="${esc(card.scope)}"` +
      ` data-proof-title="${esc(card.title.replace(/<[^>]*>/g, ''))}"` +
      ` data-proof-tone="${card.role.endsWith('-end') ? 'result' : ''}"`;
    return rendered.writer.html(proof, [card]).replace(/^<div\b/, '$&' + attrs);
  }).join('');
  const conclusion = `目标必${proof.target.value ? '为雷' : '为空'}。`;
  assert.equal(html, `<div class="phtml"><div class="ptheorem">定理：${conclusion}</div>` +
    body + `<div class="pconclude">综上，${conclusion}</div></div>`,
  id + ' actual public HTML uses every complete M card');
  assert.equal(text, `定理：${conclusion}\n${rendered.text}\n综上，${conclusion}`,
    id + ' actual public text uses every complete M card');
  const audit = Audit.auditProof(structuredClone(input), structuredClone(result));
  assert.equal(audit.classification, 'verified-simple-candidate', id + ' ' + audit.reason);
  assert.deepEqual(audit.unmet, []);
  assert.equal(audit.renderedCardCount, expectedCards);
  assert.doesNotMatch(text, /反证|假设|枚举|名额|容量|联立|[=+×÷−≤≥]/u);
  assert.match(text, /计两次/u);
  assert.match(text, /只计一次/u);
  console.log(`PASS ${id} · ${trace.steps.length} primitive -> ${expectedCards} cards · ` +
    `recordIndices ${JSON.stringify(rendered.cards.map(card => card.recordIndices))} · public HTML/text/Audit`);
  return { id, input, result, proof, trace, actualCards: expectedCards,
    recordIndices: rendered.cards.map(card => card.recordIndices),
    html, text, audit, chain: rendered.chain, analysis };
}

function checkNewChain(row, expectedRest) {
  const { analysis, trace, recordIndices, text } = row;
  assert.deepEqual(recordIndices, [[0], [1], [2, 3], [4, 5]]);
  const whole = analysis.records.find(record =>
    record.kind === 'squeeze' && record.clue === 16);
  assert(whole);
  assert.deepEqual(whole.rest, expectedRest);
  assert.equal(whole.count, 2);
  for (const cell of expectedRest)
    assert(trace.steps[whole.index].reads.some(read => read.cell === cell && read.val === -1));
  const partition = analysis.records.find(record => record.kind === 'partition');
  assert(partition);
  assert.equal(partition.premiseRecords.length, 3);
  assert.deepEqual(partition.caps.map(body => body.side), ['exact', 'max']);
  assert.equal(partition.ref.kind, 'bound');
  assert.equal(analysis.lastFinish.premiseRecords[0], partition);
  assert.match(text, /互不重叠/u);
  assert.match(text, /至多(?:有)?一颗/u);
  assert.match(text, /互不重叠/u);
  const citedClues = new Set(trace.steps.flatMap(entry =>
    entry.step.args?.clue === undefined ? [] : [entry.step.args.clue]));
  assert.deepEqual([...citedClues].sort((a, b) => a - b), [8, 16, 24]);
}

// Historical default proof, frozen from m-weighted-final-parent-public.json.
// Only the NEW original/promotion above claim default search selection.
function oldDefaultProof() {
  const proof = structuredClone(defaultResult(K2).proof);
  const reference = id => ({ kind: 'prop', scope: 'root', id });
  const group = (id, clue, cells, side, value, from) => ({
    kind: 'operator', op: 'weighted.group-bounds',
    premises: from === undefined ? [] : [reference(from)],
    args: { clue, group: cells },
    claims: [{ id, prop: { theory: 'count', body: { cells, side, value } } }],
    children: [],
  });
  proof.root.steps = [
    group(1, 8, [9, 15], 'exact', 1),
    group(2, 16, [17, 23], 'min', 1, 1),
    group(3, 24, [18, 30], 'exact', 0, 2),
    { kind: 'derive', rule: { type: 'count-fill', from: reference(3) },
      conclusions: [{ cell: 18, val: 0 }, { cell: 30, val: 0 }] },
  ];
  return proof;
}

function checkStrict(row) {
  const proof = row.proof, trace = row.trace;
  const raw = [
    ['top-extra', p => { p.extra = true; }],
    ['flag-junk', p => { p.snake = 'junk'; }],
    ['root-extra', p => { p.root.children = undefined; }],
    ['imports-date', p => { p.root.imports = new Date(0); }],
    ['imports-array-extra', p => { p.root.imports.extra = true; }],
    ['assumptions-map', p => { p.root.assumptions = new Map(); }],
    ['root-prototype', p => { Object.setPrototypeOf(p.root, { custom: true }); }],
    ['bound-step-prototype', p => { Object.setPrototypeOf(p.root.steps[3], { custom: true }); }],
    ['bound-descriptor', p => {
      Object.defineProperty(p.root.steps[3].bound, 'value', { writable: false });
    }],
    ['partition-from-extra', p => { p.root.steps[3].rule.from.extra = true; }],
    ['empty-args-date', p => { p.root.steps[5].rule.extra = new Date(0); }],
    ['safe-negative-zero', p => { p.facts[0] = -0; }],
    ['steps-symbol', p => { p.root.steps[Symbol('extra')] = 1; }],
    ['steps-hole', p => { delete p.root.steps[1]; }],
    ['root-finish-accessor', p => {
      Object.defineProperty(p.root.finish, 'type', { get: () => 'goal' });
    }],
  ];
  const evidence = [];
  for (const [name, change] of raw) {
    const mutated = structuredClone(proof);
    change(mutated);
    let checked;
    try { checked = Certificate.verifyProof(structuredClone(mutated)); } catch (_) {}
    // Use its own actual canonical trace when C passes. The raw View still
    // rejects data that a clone can erase or normalize.
    const supplied = checked?.ok ? checked.trace : structuredClone(trace);
    for (const entry of [WeightedView.inspect, WeightedView.render])
      assert.throws(() => entry(mutated, supplied), name);
    evidence.push({ name, certificateAcceptsClone: checked?.ok === true, viewRejected: true });
  }
  const changes = [
    ['partial', t => { t.steps.shift(); }],
    ['extra', t => { t.steps.push(structuredClone(t.steps.at(-1))); }],
    ['before-fill-mine', t => { t.steps[4].after[18] = 1; }],
    ['bound-value', t => { t.steps[3].facts[0].content.value = 0; }],
    ['index', t => { t.steps[3].index = 2; }],
    ['scope', t => { t.steps[3].scope = 'other'; }],
    ['prototype', t => { Object.setPrototypeOf(t.steps[3].step, { custom: true }); }],
    ['descriptor', t => { Object.defineProperty(t.steps[3], 'index', { writable: false }); }],
    ['negative-zero', t => { t.before[0] = -0; }],
    ['typed-array', t => { t.steps[3].before = Int8Array.from(t.steps[3].before); }],
    ['imports-date', t => { t.imports = new Date(0); }],
    ['array-extra', t => { t.steps.extra = true; }],
  ];
  for (const [name, change] of changes) {
    const supplied = structuredClone(trace); change(supplied);
    for (const entry of [WeightedView.inspect, WeightedView.render])
      assert.throws(() => entry(structuredClone(proof), supplied), 'trace-' + name);
  }
  const readerGuards = [];
  for (const [name, p, input] of [
    ['unsupported-wide', Old.buildUnsupportedGroupProof(), Old.inputOf(Old.UNSAFE_GROUP_BOARD)],
    ['unused-source', Old.buildExtraSourceProof(), Old.inputOf(Old.ORIGINAL_BOARD)],
  ]) {
    const checked = Certificate.verifyProof(structuredClone(p));
    assert.equal(checked.ok, true);
    assert.throws(() => WeightedView.render(p, checked.trace), name);
    const audit = Audit.auditProof(input, { ok: true, proof: p });
    assert.notEqual(audit.classification, 'verified-simple-candidate', name);
    readerGuards.push({ name, certificateAccepts: true, viewRejected: true,
      auditClassification: audit.classification });
  }
  console.log(`PASS strict full-chain · ${raw.length} raw + ${changes.length} supplied trace + ` +
    `${readerGuards.length} C-valid unsupported/unused guards · no relaxed mathematical bounds`);
  return { raw: evidence, traceRejected: changes.map(([name]) => name), readerGuards };
}

function runOnce() {
  if (completed) return completed;
  const original = publicReplay('original', Old.inputOf(Old.ORIGINAL_BOARD),
    defaultResult(Old.ORIGINAL_BOARD), 2);
  const k2 = publicReplay('default-k2', Old.inputOf(K2), defaultResult(K2), 4);
  const promoted = publicReplay('variable-light-k2', Old.inputOf(PROMOTED),
    defaultResult(PROMOTED), 4);
  checkNewChain(k2, [10]);
  checkNewChain(promoted, [10, 22]);
  const oldDefault = publicReplay('frozen-old-default-k2', Old.inputOf(K2),
    { ok: true, proof: oldDefaultProof() }, 3);
  const oldStrong = publicReplay('frozen-strong-k2', Old.inputOf(K2),
    { ok: true, proof: Old.buildManualK2Proof() }, 4);
  const guards = checkStrict(k2);
  completed = { cases: [original, k2, promoted, oldDefault, oldStrong], guards };
  return completed;
}

module.exports = { K2, PROMOTED, defaultResult, runOnce };
