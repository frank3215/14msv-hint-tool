'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const P = require('./prover');
const Certificate = require('./proof_certificate');
const Core = require('./proof_core');
const Composition = require('./proof_composition');
const CrossSource = require('./proof_cross_count_source');
const XView = require('./proof_x_overlap_tight_view');
const UniqueView = require('./proof_unique_intersection_chain_view');

const DATA = '/home/cgf/文档/GitHub/14msv-proof-scan-data';
const OUT = path.join(DATA, 'dsh-basic-x-unique-source-public');
fs.mkdirSync(OUT, { recursive: true });
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const jsonText = value => JSON.stringify(value, null, 2) + '\n';
const sorted = cells => [...cells].sort((a, b) => a - b);
const same = (a, b) => Array.isArray(a) && Array.isArray(b) &&
  a.length === b.length && a.every((value, index) => value === b[index]);
const plainText = value => String(value).replace(/<[^>]*>/g, '');
const fixtures = ['original', 'promoted'].map(name => ({
  name,
  fixture: JSON.parse(fs.readFileSync(path.join(__dirname, 'pattern_cases',
    `basic-x-unique-source-${name}.json`), 'utf8')),
}));
const expectedByName = {
  original: {
    firstClue: 3, firstCells: [1, 2, 4, 8, 13],
    secondClue: 18, secondCells: [8, 13, 16, 17, 23],
    shared: [8, 13], exclusive1: [1, 2, 4], exclusive2: [16, 17, 23],
    boundValue: 3, uniqueClaims: [[1, 0], [2, 0], [4, 0]],
    target: 1, firstNeed: 1, secondNeed: 4,
    firstKnownSafe: [], secondKnownSafe: [19],
    inputSha256: '26fce690604d560290b43770f491950fbf8edd54a8fa0793ad9c43d9f7cb2f98',
  },
  promoted: {
    firstClue: 8, firstCells: [2, 6, 7, 9, 10, 14, 20],
    secondClue: 15, secondCells: [3, 9, 13, 14, 16, 17, 21, 27],
    shared: [9, 14], exclusive1: [2, 6, 7, 10, 20],
    exclusive2: [3, 13, 16, 17, 21, 27],
    boundValue: 6, uniqueClaims: [[2, 0], [6, 0], [7, 0], [10, 0], [20, 0]],
    target: 2, firstNeed: 1, secondNeed: 7,
    firstKnownSafe: [], secondKnownSafe: [],
    inputSha256: null,
  },
};
const manifest = { generatedAt: new Date().toISOString(), fixtures: {}, rejections: [] };

function canonicalSource(proof, input, clue) {
  const initial = Array.from(Core.parseRows(proof.N, proof.rows, false));
  const ctx = {
    ...proof, N: proof.N, n: proof.N * proof.N, rows: proof.rows.slice(),
    facts: initial, clues: proof.clues.map(item => ({ ...item })),
    cross: true, reach: 2, version: 2,
    multi: false, liar: false, wall: false, cancellation: false,
  };
  const info = CrossSource.analyze(ctx, { st: initial.slice(), version: 2 },
    { cell: clue.cell, value: clue.value });
  assert(info, 'canonical X source analyze failed');
  return {
    ...info,
    knownSafe: info.all.filter(cell => cell !== info.clue.cell &&
      initial[cell] === Core.SAFE).sort((a, b) => a - b),
  };
}

function checkFixture(name, fixture) {
  const input = structuredClone(fixture.input);
  const expected = expectedByName[name];
  assert.equal(input.cross, true);
  assert.equal(input.reach, 2);
  assert.equal(input.evidence.length, 2);
  assert(input.evidence.every(item =>
    item.kind === 'clue' && item.cross === true && item.reach === 2));
  const hashBefore = sha256(JSON.stringify(input));
  if (expected.inputSha256) assert.equal(hashBefore, expected.inputSha256);
  const proveResult = P.proveHint(structuredClone(input));
  assert.equal(proveResult.ok, true, proveResult.error);
  const proof = proveResult.proof;
  assert(proof && proof.mode === 'direct' && proof.cross === true &&
    proof.reach === 2 && proof.total === null);
  assert.deepEqual(proof.target, input.target);
  assert.deepEqual(proof.clues.map(clue => ({
    cell: clue.cell, value: clue.value, cross: clue.cross, reach: clue.reach,
  })), input.evidence.map(item => ({
    cell: item.cell, value: item.value, cross: item.cross, reach: item.reach,
  })));
  const hashAfterProve = sha256(JSON.stringify(input));
  assert.equal(hashAfterProve, hashBefore);

  const checkedP = P.verifyProof(structuredClone(proof));
  assert.equal(checkedP.ok, true, (checkedP.errors || []).join('；'));
  assert.deepEqual(checkedP.errors || [], []);
  const checkedC = Certificate.verifyProof(structuredClone(proof));
  assert.equal(checkedC.ok, true, (checkedC.errors || []).join('；'));
  assert.equal(checkedC.trace.status, 'proved');
  const trace = checkedC.trace;
  assert.equal(trace.steps.length, 4);
  assert.deepEqual(trace.steps.map(entry => entry.step.kind === 'bound'
    ? `bound:${entry.step.rule.type}` : entry.step.op),
  ['x.count-source', 'x.count-source', 'bound:remainder', 'bool.unique-intersection']);

  const source1 = canonicalSource(proof, input, input.evidence[0]);
  const source2 = canonicalSource(proof, input, input.evidence[1]);
  assert.equal(source1.clue.cell, expected.firstClue);
  assert.equal(source1.clue.value, 1);
  assert.equal(source1.need, expected.firstNeed);
  assert(same(sorted(source1.cells), expected.firstCells));
  assert.equal(source2.clue.cell, expected.secondClue);
  assert.equal(source2.clue.value, expected.secondNeed);
  assert.equal(source2.need, expected.secondNeed);
  assert(same(sorted(source2.cells), expected.secondCells));
  assert(same(source1.flags, []));
  assert(same(source2.flags, []));
  assert.deepEqual(source1.knownSafe, expected.firstKnownSafe);
  assert.deepEqual(source2.knownSafe, expected.secondKnownSafe);
  const trace0 = trace.steps[0], trace1 = trace.steps[1];
  const trace2 = trace.steps[2], trace3 = trace.steps[3];
  assert.deepEqual(trace0.reads, source1.reads);
  assert.deepEqual(trace1.reads, source2.reads);
  assert.deepEqual(trace0.step.claims[0].prop.body, {
    cells: source1.cells, side: 'exact', value: source1.need,
  });
  assert.deepEqual(trace1.step.claims[0].prop.body, {
    cells: source2.cells, side: 'exact', value: source2.need,
  });
  assert.equal(trace2.step.kind, 'bound');
  assert.equal(trace2.step.rule.type, 'remainder');
  assert.deepEqual(trace2.step.bound, {
    cells: expected.exclusive2, side: 'min', value: expected.boundValue,
  });
  assert.deepEqual(trace2.step.conclusions,
    expected.exclusive2.map(cell => ({ cell, val: 1 })));
  assert.deepEqual(trace2.step.rule.from, [
    { kind: 'prop', scope: 'root', id: trace1.step.claims[0].id },
    { kind: 'prop', scope: 'root', id: trace0.step.claims[0].id },
  ]);
  assert.equal(trace3.step.op, 'bool.unique-intersection');
  assert.equal(trace3.step.args.val, 1);
  assert.deepEqual(trace3.step.premises, [
    { kind: 'prop', scope: 'root', id: trace0.step.claims[0].id },
    { kind: 'prop', scope: 'root', id: trace1.step.claims[0].id },
  ]);
  assert.deepEqual(trace3.step.claims.map(claim => [
    claim.prop.body.cell, claim.prop.body.val,
  ]), expected.uniqueClaims);
  const targetClaim = trace3.step.claims.find(claim =>
    claim.prop.body.cell === expected.target);
  assert(targetClaim && targetClaim.prop.body.val === 0);
  assert(trace3.premises.every(premise => premise.ref.kind === 'prop'));
  assert(trace3.premises.every(premise => !same(premise.ref,
    { kind: 'bound', scope: 'root', id: trace2.step.id })));
  assert(expected.exclusive2.every(cell =>
    trace3.before[cell] === 1 &&
    trace3.reads.some(read => read.cell === cell && read.val === 1)));
  const rawFacts = trace3.premises.map(premise => ({
    cells: premise.fact.cells.slice(),
    side: premise.fact.side,
    value: premise.fact.value,
  }));
  const reducedFacts = rawFacts.map(fact => {
    const known = fact.cells.filter(cell => trace3.before[cell] === 1).length;
    return {
      cells: fact.cells.filter(cell => trace3.before[cell] === -1),
      side: fact.side, value: fact.value - known,
    };
  });
  const reduced = Composition.uniqueIntersection(reducedFacts, 1);
  const raw = Composition.uniqueIntersection(rawFacts, 1);
  assert(reduced && reduced.items.every(item => item.val === 0));
  assert(!raw || JSON.stringify(raw) !== JSON.stringify(reduced),
    'remainder known mines must participate in unique-intersection');

  const text = P.renderProofText(structuredClone(proof), input);
  const html = P.renderProofHtml(structuredClone(proof), input);
  assert(typeof text === 'string' && text.length > 0 && !/undefined|NaN/.test(text));
  assert(typeof html === 'string' && html.length > 0 && !/undefined|NaN/.test(html));
  assert.equal(sha256(JSON.stringify(input)), hashBefore);
  const rendered = XView.render(structuredClone(proof), trace);
  assert(rendered && rendered.cards.length === 4);
  const cards = rendered.cards;
  assert.deepEqual(cards.map(card => card.recordIndices),
    [[0], [1], [2], [3]]);
  for (const card of cards) {
    assert.equal(card.scope, 'root');
    assert.equal(card.role, 'derive');
    const cardText = plainText(card.title + ' ' + card.text);
    assert(!/(假设|反证|分类讨论|枚举|矛盾|名额|容量|份雷|=|≤|≥|\+|−)/.test(cardText));
    assert(!/(?:\(\s*\d+\s*[,，]\s*\d+\s*\)|第\s*\d+\s*[行列])/.test(cardText));
  }
  assert.equal(plainText(cards[0].title), `${plainText(cards[0].title)}`);
  assert(plainText(cards[2].title).endsWith('全是雷'));
  assert(plainText(cards[3].title).endsWith('全为空'));
  assert(same(sorted(cards[2].opts.newCells), expected.exclusive2));
  assert(same(sorted(cards[3].opts.newCells), expected.exclusive1));
  assert(cards[3].opts.letters.has(expected.target));
  assert(cards[2].references.clues.includes(expected.firstClue));
  assert(cards[2].references.clues.includes(expected.secondClue));
  assert(cards[3].references.clues.includes(expected.firstClue));
  assert(cards[3].references.clues.includes(expected.secondClue));
  const declared = new Set([...expected.firstCells, ...expected.secondCells]);
  for (const card of cards.slice(2))
    for (const cell of card.opts.regionColors.keys())
      assert(declared.has(cell));
  const boundText = plainText(cards[2].text);
  const uniqueText = plainText(cards[3].text);
  const boundGroupColor = cards[2].opts.regionColors.get(expected.exclusive2[0]);
  const uniqueGroupColor = cards[3].opts.regionColors.get(expected.exclusive2[0]);
  assert(expected.exclusive2.every(cell =>
    cards[2].opts.regionColors.get(cell) === boundGroupColor &&
    cards[3].opts.regionColors.get(cell) === uniqueGroupColor));
  const previousWord = (boundText.match(/([\u4e00-\u9fff]区)全是雷/) || [])[1];
  const currentWord = (uniqueText.match(
    /第二组独有的这 \d+ 格全是雷；它们在本图标作([\u4e00-\u9fff]区)/) || [])[1];
  assert(previousWord, '卡3应说明独有雷组的当前颜色');
  assert(currentWord, '卡4应明确独有雷组在当前图的颜色');
  const crossCardSentence =
    `前一张卡已经说明，第二组独有的这 ${expected.exclusive2.length} 格全是雷；` +
    `它们在本图标作${currentWord}。`;
  assert(uniqueText.includes(crossCardSentence));
  assert(!uniqueText.includes(`前一张卡已经说明，${currentWord}全是雷。`));
  assert(uniqueText.includes(`${currentWord}已经占了 ${expected.exclusive2.length} 颗`));

  const sourceReads = {
    name,
    inputSha256Before: hashBefore,
    inputSha256After: hashAfterProve,
    inputUnchanged: hashAfterProve === hashBefore,
    input: structuredClone(input),
    conditions: {
      firstClue: expected.firstClue, firstNeed: expected.firstNeed,
      firstCells: expected.firstCells, firstFlags: source1.flags,
      firstKnownSafe: source1.knownSafe,
      secondClue: expected.secondClue, secondNeed: expected.secondNeed,
      secondCells: expected.secondCells, secondFlags: source2.flags,
      secondKnownSafe: source2.knownSafe,
      shared: expected.shared, exclusive1: expected.exclusive1,
      exclusive2: expected.exclusive2, boundValue: expected.boundValue,
      target: expected.target,
    },
    crossCardColorCheck: {
      groupCells: expected.exclusive2,
      boundCardColor: boundGroupColor,
      uniqueCardColor: uniqueGroupColor,
      boundCardColorWord: previousWord,
      uniqueCardColorWord: currentWord,
      uniqueCardSentence: crossCardSentence,
    },
    actual: {
      ops: trace.steps.map(entry => entry.step.op || entry.step.rule?.type),
      steps: trace.steps.map(entry => ({
        index: entry.index,
        kind: entry.step.kind,
        op: entry.step.op || null,
        ruleType: entry.step.rule?.type || null,
        premises: entry.step.premises || entry.step.rule?.from || [],
        claims: entry.step.claims || null,
        bound: entry.step.bound || null,
        conclusions: entry.step.conclusions || null,
        reads: entry.reads,
        before: entry.before,
        after: entry.after,
        facts: entry.facts,
      })),
      uniquePremises: trace3.step.premises,
      uniqueEntryReads: trace3.reads,
      uniqueBeforeKnownMines: expected.exclusive2.map(cell => ({
        cell, val: trace3.before[cell],
      })),
      remainderConsumption: {
        directBoundPremise: false,
        mode: 'known-mine snapshot/reads consumed by bool.unique-intersection',
        boundRef: { kind: 'bound', scope: 'root', id: trace2.step.id },
        uniquePremises: trace3.step.premises,
        uniqueReads: trace3.reads,
        rawUniqueIntersection: raw,
        reducedUniqueIntersection: reduced,
      },
      cards: cards.map(card => ({
        number: card.number,
        recordIndices: card.recordIndices,
        title: plainText(card.title),
        text: plainText(card.text),
        references: card.references,
        regionColors: [...card.opts.regionColors],
        letters: [...card.opts.letters],
        newCells: card.opts.newCells ? [...card.opts.newCells] : [],
      })),
      publicTextLength: text.length,
      publicHtmlLength: html.length,
      traceStatus: trace.status,
    },
  };
  const files = {
    [`${name}.input.json`]: jsonText(input),
    [`${name}.proof.json`]: jsonText(proof),
    [`${name}.trace.json`]: jsonText(trace),
    [`${name}.txt`]: text,
    [`${name}.html`]: html,
    [`${name}.source-reads.json`]: jsonText(sourceReads),
  };
  manifest.fixtures[name] = { files: {} };
  for (const [file, content] of Object.entries(files)) {
    fs.writeFileSync(path.join(OUT, file), content);
    manifest.fixtures[name].files[file] = sha256(content);
  }
  manifest.fixtures[name].inputSha256 = hashBefore;
  manifest.fixtures[name].proofSha256 = sha256(files[`${name}.proof.json`]);
  manifest.fixtures[name].traceSha256 = sha256(files[`${name}.trace.json`]);
  manifest.fixtures[name].conditions = sourceReads.conditions;
  return { input, proof, trace };
}

function expectReject(label, fn) {
  let message = null;
  try {
    fn();
  } catch (error) {
    message = error?.message || String(error);
  }
  assert(message, `expected rejection: ${label}`);
  manifest.rejections.push({ label, message });
}

const original = checkFixture('original', fixtures[0].fixture);
const promoted = checkFixture('promoted', fixtures[1].fixture);

// Rejection coverage for X evidence/reach/source/raw-shape/claims/target boundaries.
expectReject('proof reach 3', () => {
  const bad = structuredClone(original.proof);
  bad.reach = 3;
  P.renderProofText(bad, original.input);
});
expectReject('evidence reach 3', () => {
  const badInput = structuredClone(original.input);
  badInput.evidence[0].reach = 3;
  P.renderProofText(structuredClone(original.proof), badInput);
});
expectReject('evidence missing reach', () => {
  const badInput = structuredClone(original.input);
  delete badInput.evidence[1].reach;
  P.renderProofText(structuredClone(original.proof), badInput);
});
expectReject('evidence cross false', () => {
  const badInput = structuredClone(original.input);
  badInput.evidence[0].cross = false;
  P.renderProofText(structuredClone(original.proof), badInput);
});
expectReject('extra clue evidence', () => {
  const badInput = structuredClone(original.input);
  badInput.evidence.push({ kind: 'clue', cell: 19, value: 2, cross: true, reach: 2 });
  P.renderProofText(structuredClone(original.proof), badInput);
});
expectReject('missing evidence', () => {
  const badInput = structuredClone(original.input);
  badInput.evidence.pop();
  P.renderProofText(structuredClone(original.proof), badInput);
});
expectReject('extra total evidence', () => {
  const badInput = structuredClone(original.input);
  badInput.evidence.push({ kind: 'total', value: 5 });
  P.renderProofText(structuredClone(original.proof), badInput);
});
expectReject('proof clue ordinary shape', () => {
  const bad = structuredClone(original.proof);
  delete bad.clues[0].cross;
  P.renderProofText(bad, original.input);
});
expectReject('proof cross false with X clues', () => {
  const bad = structuredClone(original.proof);
  bad.cross = false;
  P.renderProofText(bad, original.input);
});
expectReject('raw symbol key', () => {
  const bad = structuredClone(original.proof);
  bad[Symbol('raw')] = 1;
  P.renderProofText(bad, original.input);
});
expectReject('raw getter property', () => {
  const bad = structuredClone(original.proof);
  Object.defineProperty(bad, 'stats', {
    enumerable: true, configurable: true, get() { return {}; },
  });
  P.renderProofText(bad, original.input);
});
expectReject('extra claims container', () => {
  const bad = structuredClone(original.proof);
  bad.stats = { claims: [] };
  P.renderProofText(bad, original.input);
});
expectReject('wrong target', () => {
  const bad = structuredClone(original.proof);
  bad.target = { cell: 2, value: 0 };
  P.renderProofText(bad, original.input);
});
expectReject('unique directly adds bound premise', () => {
  const bad = structuredClone(original.proof);
  bad.root.steps[3].premises.push({ kind: 'bound', scope: 'root', id: 1 });
  P.renderProofText(bad, original.input);
});
expectReject('tampered trace reads', () => {
  const badTrace = structuredClone(original.trace);
  badTrace.steps[3].reads = [];
  UniqueView.validateChain(original.proof, badTrace, { input: original.input });
});

// Existing ordinary single-step Unique representative (no X metadata).
const ordinaryRows = ['.....', '.F4?1', '?F?22', '?22FF', 'F11?2'];
const ordinaryEvidence = [
  { kind: 'clue', cell: 7, value: 4 },
  { kind: 'clue', cell: 9, value: 1 },
  { kind: 'total', value: 10 },
];
const ordinaryInput = {
  N: 5, rows: ordinaryRows, evidence: ordinaryEvidence,
  target: { cell: 0, value: 1 },
};
const ordinaryProve = P.proveHint(structuredClone(ordinaryInput));
assert.equal(ordinaryProve.ok, true, ordinaryProve.error);
assert.equal(ordinaryProve.proof.root.steps[0].op, 'bool.unique-intersection');
assert.equal(P.verifyProof(structuredClone(ordinaryProve.proof)).ok, true);
const ordinaryText = P.renderProofText(structuredClone(ordinaryProve.proof), ordinaryInput);
const ordinaryHtml = P.renderProofHtml(structuredClone(ordinaryProve.proof), ordinaryInput);
assert(typeof ordinaryText === 'string' && ordinaryText.length > 0);
assert(typeof ordinaryHtml === 'string' && ordinaryHtml.length > 0);
manifest.ordinaryUniqueRepresentative = {
  input: ordinaryInput,
  proveOk: true,
  renderTextLength: ordinaryText.length,
  renderHtmlLength: ordinaryHtml.length,
};
manifest.rejectionsCount = manifest.rejections.length;
fs.writeFileSync(path.join(OUT, 'manifest.json'), jsonText(manifest));
console.log('PASS: original/promoted X-source -> remainder -> unique-intersection; ' +
  'cards=4+4, ordinaryUnique=1, rejections=' + manifest.rejections.length);
