'use strict';

// One-command acceptance for the narrow [M] input-binding / flagged-full /
// mixed-rest corner supplement.
// - Original 4 saved certificates replay the public new API without re-search.
// - The two new inputs exercise the real public default proveHint entry and
//   must reproduce their saved fresh-probe proof/trace.
// - Public Prover.renderProofText/Html must reject bad target/evidence instead
//   of swallowing the error and falling back to an unbound card.
// - Existing rawguard / representative checks stay in the same runner.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const Prover = require('./prover.js');
const Certificate = require('./proof_certificate.js');
const View = require('./proof_weighted_group_bounds_view.js');
const Audit = require('./scan_proof_audit.js');

const clone = value => structuredClone(value);
const sha256 = value => crypto.createHash('sha256')
  .update(Buffer.isBuffer(value) ? value : Buffer.from(value, 'utf8'))
  .digest('hex');

const FIXTURE_PATH = path.join(__dirname, 'pattern_cases',
  'm-direct-fill-inputs.json');
const EXTRA_PATH = path.join(__dirname, 'pattern_cases',
  'm-direct-fill-extra-inputs.json');
const OLD_PUBLIC = path.resolve(__dirname, '..', '..',
  'dsh-basic-m-direct-fill-public');

const fixture = JSON.parse(fs.readFileSync(FIXTURE_PATH, 'utf8'));
assert.equal(fixture.schema, 'basic-m-direct-fill-inputs-v1');
assert.deepEqual(fixture.cases.map(item => item.key), ['N6', 'N7', 'N8']);
assert.equal(sha256(fs.readFileSync(FIXTURE_PATH)),
  '3c33ca346b84bac8624eae5dfae0c6a939e5a31f13c780229ac5f8ce72e3cd40',
  'original fixture bytes must stay untouched');
for (const forbidden of ['truth', 'encoded', 'solution'])
  assert.equal(JSON.stringify(fixture).includes('"' + forbidden + '"'), false,
    'fixture must contain only original public inputs, no ' + forbidden);

const extraRaw = fs.readFileSync(EXTRA_PATH, 'utf8');
assert.doesNotMatch(extraRaw, /[\u2018\u2019\u201c\u201d]/u,
  'extra fixture JSON must use plain ASCII quotes');
const extra = JSON.parse(extraRaw);
assert.equal(extra.schema, 'basic-m-direct-fill-extra-inputs-v1');
assert.deepEqual(extra.cases.map(item => item.key), ['N7-flag', 'N5']);

const EXPECTED = Object.freeze({
  N6: Object.freeze({
    inputSha256: 'fa4044374f8ba2c3468c4bc2ed7d3192d2de9ef807f8c1be026052ce3ae575ae',
    proofFileSha256: '0783b30d620a09de1ce36d8103c9c9361866c1b27b85a581c1391869a087b91d',
    traceFileSha256: '08edb8af416795d28df243874c6c4e97b549de17a7733f917873cb7eb9088511',
    proofCanonicalSha256: 'a68275c417c042d2aabbf16b6f4ea81fcd45584ffb35741963c48f72d5a2d64e',
    traceCanonicalSha256: '35d51d7594af10358e307cc0b7c0dd012bf5423fdf90c1aaa86217848a3f38e9',
    textSha256: '10ba621f57374447ead94a43a608521b2a046f5b7fd7c43231c7edc3fb5609d9',
    htmlSha256: '6df3d07fbf15686043e4622a0a73cb37d30f154f0b124ccd1f8854d4c9d8e962',
    htmlLength: 10320,
    kind: 'squeeze', chain: 'squeeze+fill', title: 'A是雷',
    clue: 6, clueValue: 4, targetCell: 1, targetValue: 1,
    patterns: [
      /A是重格/u, /线索\s*①的读数是 4/u, /蓝区只有三格/u,
      /全放雷也最多计到 3/u, /仍不够读数 4/u,
      /还要靠A的雷来补/u, /所以A是雷/u,
    ],
  }),
  N7: Object.freeze({
    inputSha256: '5d030c318d437522bdbc6b374ff5c22981e611006bc5286de17ccae14a1e2e4a',
    proofFileSha256: 'eedcab9a908f687ad73f4850fcd84da51db2948c9fbe14c46565672c8003395b',
    traceFileSha256: '01ad9cb583ca465d2795206e0b8faf238f0557e191a61c560b83c40e12860c61',
    proofCanonicalSha256: 'a2e5b28e91d4ace1f9ccc4668a38cb918673537765abecd1b0feaa377a75ccbd',
    traceCanonicalSha256: '534d806c56248492988616c86ab04f82e00bbba5e87516b43844c105dde5b47f',
    textSha256: 'f962d45128937171e91682fb77bb5aa04a3bdb55971c5161ccfb1ecfc9dde879',
    htmlSha256: 'b9507c0c85745648b87caec4b4a2af4be3f2123f3eaa58dc1979e026908bee55',
    htmlLength: 13040,
    kind: 'saturated-full', chain: 'saturated-full+fill', title: 'A是雷',
    clue: 5, clueValue: 7, targetCell: 4, targetValue: 1,
    patterns: [
      /线索\s*①的读数是 7/u, /普通格每颗只计一次/u, /重格每颗计两次/u,
      /周围全部未定格就是蓝区和A，只有它们全是雷，才正好达到读数 7/u,
      /所以A是雷/u,
    ],
  }),
  N8: Object.freeze({
    inputSha256: 'a40012976f4443e1bdb3cae85f932d44b07ced65e7c8932e57898014e8af06ee',
    proofFileSha256: '8d38151f20171c883d234512ae7bc829fe59f3f3ac80d4aa37880658ec2d0ecd',
    traceFileSha256: 'e93c33e1bcf93ad98b665bc03b824764d8845a0cb6a4a04891162382d48888a0',
    proofCanonicalSha256: '1c61728a1df467707b9ee9068003488e5c12eb27ce72d74340b11504ff383b4b',
    traceCanonicalSha256: 'a9280fc44a3acb7d0da4889399c8d8b060608ec3eeef49335a3aed26688f398f',
    textSha256: 'ba8f9496c006504d324daf5cf75e7061c44cc2e524a65e12b99d183a50eb4a5a',
    htmlSha256: 'dfae37f1c8488ddcd159718a55a5a98c56f9e6dbcc47616ae2b45f2581a413f3',
    htmlLength: 16689,
    kind: 'saturated-empty', chain: 'saturated-empty+fill', title: 'A为空',
    clue: 58, clueValue: 1, targetCell: 50, targetValue: 0,
    patterns: [
      /旗 B 是普通格/u, /线索\s*①的读数是 1/u, /余下读数是 0/u,
      /旗 B 已经满足线索\s*①的读数/u, /所以A为空/u,
    ],
  }),
  combo: Object.freeze({
    inputSha256: '3e4797d03865940e2cb61d52aa669018ae19765410993e470b4b8340966a8dd7',
    proofFileSha256: 'edcfb99a708f0f0ea98d9f499d21e72ef2bea42405c7220cecc5d818938511b1',
    traceFileSha256: '47ea39c549c184c86c96ac9fd380f3cd49c040d145033832705de9392b30584c',
    proofCanonicalSha256: 'd009b4906e0f523d1cd71e8b1c6f62a6faa5ba0b30fcef248b8d66f8088eb673',
    traceCanonicalSha256: '35415793aa136e1daca9e42bfae8a761c5f56034c7c00036af47cbd7f62a2809',
    textSha256: '2bd7d580f412364ebe7e72c24f7e42fcdb16381035b4d70d6e2bf2023eb10127',
    htmlSha256: '1202bf6639d4669d7fafcc7e03022c96d8640ec6719509b379b2562f0b59c5c6',
    htmlLength: 20161,
  }),
});

const EXTRA_EXPECTED = Object.freeze({
  'N7-flag': Object.freeze({
    inputSha256: 'c7c2e96f276294f368b9c7189474e515adf0596c6543954276b72cba72399f0f',
    proofCanonicalSha256: 'af21f86c36f8d3f543cdc8e2b2292981736b8d6ebc783e73428280089fb98dc8',
    traceCanonicalSha256: '19f9407e3395e5778335a9b405b1e412a0e1e8eeab53e062663e4935a6025d24',
    kind: 'saturated-full', chain: 'saturated-full+fill',
    clue: 5, clueValue: 7, targetCell: 4, targetValue: 1,
    knownFlags: [{ cell: 6, weight: 1 }], knownScore: 1, residual: 6,
    group: [4], rest: [11, 12, 13],
    textSha256: 'b232e6b10f8793fdc6ecfe1ab2974eb28ee194560810d38fa18a371adf9dccc0',
    htmlSha256: '2f7a42da0d3fe7babc334ca80d9a0b639fad7fa3278d7ad3c253413f46e32fd9',
    htmlLength: 13120,
    patterns: [
      /旗 B 是普通格，在线索\s*①中计一次/u,
      /线索\s*①的读数是 7，扣去旗 B 计到的 1 次后，余下读数是 6/u,
      /周围全部未定格就是蓝区和A，只有它们全是雷，才正好达到余下读数 6/u,
      /所以A是雷/u,
    ],
  }),
  N5: Object.freeze({
    inputSha256: 'c75585d03e3af03b81b46c3d977952011e009485934022fefef5112597e4297c',
    proofCanonicalSha256: '8195e4dfdf52431e2b6378d5911289f10e87acc833ec2169a8ede689c077aca2',
    traceCanonicalSha256: 'bd7cc42a58729bba8c0ff9e35d1f66e7106d58bc8803acc9ab463791525a19b3',
    kind: 'rest-short', chain: 'rest-short+fill',
    clue: 0, clueValue: 4, targetCell: 1, targetValue: 1,
    knownFlags: [], knownScore: 0, residual: 4,
    group: [1], rest: [5, 6], restMax: 3, restHeavy: 1, restLight: 1,
    lowMax: 3,
    textSha256: '5f72a4936664765a36d8b0fc77b06b2014bee277719cb44e1f694a59ee708fa0',
    htmlSha256: '3f6cbd9e6fa07333c4aca3a66ac502ca519dbc135d9b4150b5c5f736e77abafc',
    htmlLength: 7614,
    patterns: [
      /线索\s*①的读数是 4/u,
      /A是重格，每颗雷在线索\s*①中计两次/u,
      /其余未定格蓝区里有带 ×2 的重格一格、没有角标的普通格一格/u,
      /最多也只计到 3 次/u,
      /只靠蓝区仍不够读数 4/u,
      /所以A是雷/u,
    ],
  }),
});

function plain(value) {
  return String(value || '').replace(/<br>/g, ' ')
    .replace(/<[^>]*>/g, '');
}

function cellHtml(html, N, cell) {
  const row = Math.floor(cell / N) + 1, col = cell % N + 1;
  const pattern = new RegExp(
    `<div class="([^"]*)" style="grid-row:${row};grid-column:${col}(?:;[^"]*)?"[^>]*>([\\s\\S]*?)<\\/div>`);
  const match = pattern.exec(html);
  assert(match, `格 ${cell} 未出现在图中`);
  return { classes: match[1], inner: match[2] };
}

function heavyCount(N) {
  let count = 0;
  for (let row = 0; row < N; row++)
    for (let col = 0; col < N; col++)
      if ((row + col) % 2 === 1) count++;
  return count;
}

function weightAt(N, cell) {
  const row = Math.floor(cell / N), col = cell % N;
  return (row + col) % 2 === 1 ? 2 : 1;
}

function neighborsOf(N, cell) {
  const row = Math.floor(cell / N), col = cell % N;
  const out = [];
  for (let dr = -1; dr <= 1; dr++)
    for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = row + dr, c = col + dc;
      if (r >= 0 && r < N && c >= 0 && c < N) out.push(r * N + c);
    }
  return out.sort((a, b) => a - b);
}

function boardChar(input, cell) {
  const N = input.N;
  return input.rows[Math.floor(cell / N)][cell % N];
}

function checkBoundaryGuard(input, proof, trace, inspected, expected, record) {
  const N = input.N;
  assert.equal(record.clue, expected.clue);
  assert.equal(record.clueReading, expected.clueValue);
  assert.equal(proof.total, null);
  assert.equal(Object.prototype.hasOwnProperty.call(input, 'total') &&
    input.total !== null && input.total !== undefined, false);
  assert.deepEqual(proof.clues,
    input.evidence.map(item => ({ cell: item.cell, value: item.value })));
  const evidenceCells = input.evidence.map(item => item.cell)
    .sort((a, b) => a - b);
  assert.deepEqual([...inspected.usedClues].sort((a, b) => a - b),
    evidenceCells, 'only original evidence clues are used');
  const neighbors = neighborsOf(N, record.clue);
  const unknown = neighbors.filter(cell => boardChar(input, cell) === '.');
  const group = record.group.slice().sort((a, b) => a - b);
  const rest = record.rest.slice().sort((a, b) => a - b);
  assert.deepEqual([...group, ...rest].sort((a, b) => a - b), unknown,
    'group+rest must cover every unknown neighbour of the clue');
  assert(group.every(cell => boardChar(input, cell) === '.'));
  assert(rest.every(cell => boardChar(input, cell) === '.'));
  assert.equal(record.weight, weightAt(N, group[0]));
  assert(group.every(cell => weightAt(N, cell) === record.weight));
  const flags = neighbors.filter(cell => boardChar(input, cell) === 'F');
  assert.deepEqual((record.knownFlags || []).map(item => item.cell)
    .sort((a, b) => a - b), flags);
  const flagScore = (record.knownFlags || []).reduce((sum, item) => {
    assert.equal(item.weight, weightAt(N, item.cell));
    return sum + item.weight;
  }, 0);
  assert.equal(record.knownScore, flagScore);
  assert.equal(record.residual, record.clueReading - record.knownScore);
  const fullMax = record.weight * group.length +
    rest.reduce((sum, cell) => sum + weightAt(N, cell), 0);
  if (expected.kind === 'saturated-empty') {
    assert.equal(record.residual, 0);
    assert.equal(record.knownScore, record.clueReading);
    assert.equal(record.count, 0);
    assert.equal(record.minGroup, 0);
    assert.equal(record.maxGroup, 0);
    assert.equal(record.fillable, true);
    assert(fullMax > 0 && record.residual !== fullMax);
  } else if (expected.kind === 'saturated-full') {
    assert.equal(record.residual, fullMax);
    assert.equal(record.count, record.group.length);
    assert.equal(record.minGroup, record.group.length);
    assert.equal(record.maxGroup, record.group.length);
    assert.equal(record.fillable, true);
  } else if (expected.kind === 'squeeze') {
    assert.equal(record.kind, 'squeeze');
    assert.equal(record.count, record.group.length);
    assert.equal(record.fillable, true);
    assert.notEqual(record.residual, fullMax);
  } else if (expected.kind === 'light-source') {
    assert.equal(record.kind, 'light-source');
    assert.equal(record.residual, 1);
    assert.equal(record.claimBodies.length, 1);
    assert.equal(record.claimBodies[0].side, 'exact');
    assert.equal(record.claimBodies[0].value, 1);
    assert.notEqual(record.residual, fullMax);
  }
  for (const entry of trace.steps) {
    const step = entry.step;
    if (step.op !== 'weighted.group-bounds') continue;
    assert.deepEqual(entry.reads.map(read => read.cell).sort((a, b) => a - b),
      neighborsOf(N, step.args.clue),
      'group-bounds trace must read the clue neighbourhood');
  }
}

function checkPublicBindingRejections(label, proof, trace, input) {
  const verified = Prover.verifyProof(clone(proof));
  assert.equal(verified.ok, true,
    label + ' original proof verify must still hold');
  assert.deepEqual(verified.errors, []);
  const certificate = Certificate.verifyProof(clone(proof));
  assert.equal(certificate.ok, true, label + ' certificate replay');

  const badTarget = clone(input);
  badTarget.target.value = 1 - input.target.value;
  const badEvidence = clone(input);
  badEvidence.evidence[0].value += 1;
  const cases = [
    ['target', badTarget, label === 'combo'
      ? /证明目标与实际 Audit 输入不一致/u
      : /证明目标与原始输入不一致/u],
    ['evidence', badEvidence, label === 'combo'
      ? /证明授权线索与实际 Audit 输入最小 evidence 不一致/u
      : /证明授权线索与原始输入最小 evidence 不一致/u],
  ];
  for (const [kind, bad, pattern] of cases) {
    let textError = null, htmlError = null;
    try {
      Prover.renderProofText(clone(proof), clone(bad));
    } catch (error) { textError = error; }
    try {
      Prover.renderProofHtml(clone(proof), clone(bad));
    } catch (error) { htmlError = error; }
    assert(textError, `${label} public Text must reject bad ${kind}`);
    assert(htmlError, `${label} public HTML must reject bad ${kind}`);
    assert.match(textError.message, pattern,
      `${label} public Text bad ${kind} must surface binding error`);
    assert.match(htmlError.message, pattern,
      `${label} public HTML bad ${kind} must surface binding error`);
    assert.doesNotMatch(textError.message, /尚未支持|图卡引用没有可见/u,
      `${label} bad ${kind} must not fall back to an unbound card`);
    assert.throws(
      () => View.render(clone(proof), clone(trace), { input: clone(bad) }),
      pattern, `${label} View bad ${kind}`);
  }
  if (label === 'N6') {
    const extraEvidence = clone(input);
    extraEvidence.evidence.push({ kind: 'clue', cell: 0, value: 0 });
    assert.throws(
      () => Prover.renderProofText(clone(proof), clone(extraEvidence)),
      /证明授权线索与原始输入最小 evidence 不一致/u,
      'N6 public Text must reject extra evidence');
    assert.throws(
      () => Prover.renderProofHtml(clone(proof), clone(extraEvidence)),
      /证明授权线索与原始输入最小 evidence 不一致/u,
      'N6 public HTML must reject extra evidence');
    const changedRows = clone(input);
    changedRows.rows[0] = changedRows.rows[0].replace('.', '?');
    assert.throws(
      () => Prover.renderProofText(clone(proof), clone(changedRows)),
      /证明盘面与原始输入不一致/u,
      'N6 public Text must reject changed rows');
  }
  // Legacy direct View API without input keeps its no-input semantics.
  const directNoInput = View.render(clone(proof), clone(trace));
  assert(directNoInput.cards.length > 0,
    label + ' direct View without input must still render');
}

function checkOriginalCase(item) {
  const expected = EXPECTED[item.key];
  assert(expected, 'unexpected case ' + item.key);
  const input = clone(item.input);
  const inputBefore = JSON.stringify(input);
  assert.equal(sha256(inputBefore), expected.inputSha256,
    item.key + ' original input bytes hash');
  assert.equal(sha256(inputBefore), item.sourceInputSha256,
    item.key + ' fixture source hash');
  assert.equal(input.N, 6 + ['N6', 'N7', 'N8'].indexOf(item.key));
  assert.equal(input.multi, true);
  assert.deepEqual(input.target,
    { cell: expected.targetCell, value: expected.targetValue });
  assert.equal(input.evidence.length, 1);
  assert.deepEqual(input.evidence[0],
    { kind: 'clue', cell: expected.clue, value: expected.clueValue });

  // Saved original certificate replay only: no proveHint / no re-search here.
  const proofBytes = fs.readFileSync(path.join(OLD_PUBLIC, item.key + '.proof.json'));
  const traceBytes = fs.readFileSync(path.join(OLD_PUBLIC, item.key + '.trace.json'));
  assert.equal(sha256(proofBytes), expected.proofFileSha256,
    item.key + ' saved proof bytes');
  assert.equal(sha256(traceBytes), expected.traceFileSha256,
    item.key + ' saved trace bytes');
  const proof = JSON.parse(proofBytes.toString('utf8'));
  const savedTrace = JSON.parse(traceBytes.toString('utf8'));
  assert.equal(sha256(JSON.stringify(proof)), expected.proofCanonicalSha256,
    item.key + ' saved proof canonical hash');
  assert.equal(sha256(JSON.stringify(savedTrace)), expected.traceCanonicalSha256,
    item.key + ' saved trace canonical hash');

  const checked = Prover.verifyProof(clone(proof));
  assert.equal(checked.ok, true, item.key + ' public verifyProof failed: ' +
    JSON.stringify(checked.errors));
  assert.deepEqual(checked.errors, []);
  const certificate = Certificate.verifyProof(clone(proof));
  assert.equal(certificate.ok, true, item.key + ' certificate replay');
  const trace = certificate.trace;
  assert.deepEqual(trace, savedTrace,
    item.key + ' saved complete trace must replay exactly');
  assert.equal(proof.multi, true);
  const steps = proof.root.steps;
  assert.equal(steps.length, 2, item.key + ' proof step count');
  const stepOps = steps.map(step => step.op || step.rule?.type);
  assert.deepEqual(stepOps, ['weighted.group-bounds', 'count-fill'],
    item.key + ' selected operators');
  const groupStep = steps[0], fillStep = steps[1];
  assert.equal(groupStep.premises.length, 0);
  assert.deepEqual(groupStep.args, { clue: expected.clue, group: [expected.targetCell] });
  assert.equal(groupStep.claims.length, 1);
  assert.equal(groupStep.claims[0].prop.theory, 'count');
  assert.deepEqual(groupStep.claims[0].prop.body, {
    cells: [expected.targetCell],
    side: 'exact',
    value: expected.targetValue,
  });
  assert.equal(fillStep.kind, 'derive');
  assert.equal(fillStep.rule?.type, 'count-fill');
  assert.deepEqual(fillStep.rule.from, {
    kind: 'prop', scope: 'root', id: groupStep.claims[0].id,
  });
  assert.deepEqual(fillStep.conclusions, [{
    cell: expected.targetCell, val: expected.targetValue,
  }]);
  assert.equal(trace.steps.length, 2);
  assert.deepEqual(trace.steps.map(entry =>
    entry.step.op || entry.step.rule?.type),
  ['weighted.group-bounds', 'count-fill']);
  assert.deepEqual(trace.steps[0].step, groupStep);
  assert.deepEqual(trace.steps[1].step, fillStep);
  assert.equal(trace.steps[0].before[expected.targetCell], -1);
  assert.equal(trace.steps[1].before[expected.targetCell], -1);
  assert.equal(trace.after[expected.targetCell], expected.targetValue);
  assert(trace.steps[0].reads.some(read =>
    read.cell === expected.targetCell), item.key + ' target read by group step');

  const inspected = View.inspect(clone(proof), clone(trace), {
    input: clone(input),
  });
  assert.equal(inspected.records.length, 1);
  const record = inspected.records[0];
  assert.equal(record.kind, expected.kind);
  assert.deepEqual(record.group, [expected.targetCell]);
  assert.equal(record.fillable, true);
  assert.equal(record.count, expected.targetValue);
  assert.equal(record.entry.before[expected.targetCell], -1);
  assert.equal(inspected.fill.source, record);
  assert.deepEqual(inspected.fill.cells, [expected.targetCell]);
  assert.equal(inspected.fill.val, expected.targetValue);
  assert.equal(inspected.fill.entry.before[expected.targetCell], -1);
  assert.equal(inspected.fill.index, 1);
  checkBoundaryGuard(input, proof, trace, inspected, expected, record);

  const rendered = View.render(clone(proof), clone(trace), {
    input: clone(input),
  });
  assert.equal(rendered.cards.length, 1, item.key + ' card count');
  assert.deepEqual(rendered.chain, [expected.chain], item.key + ' chain');
  const card = rendered.cards[0];
  assert.deepEqual(card.recordIndices, [0, 1],
    item.key + ' merged two records coverage');
  assert.equal(plain(card.title), expected.title);
  assert.equal(card.after[expected.targetCell], expected.targetValue);
  assert(card.references.singles.includes(expected.targetCell));
  assert.equal(card.opts.letters.get(expected.targetCell), 'A');
  assert.deepEqual(card.references.clues, [expected.clue]);
  assert.equal(card.opts.clueBadges.has(expected.clue), true);
  const rest = record.rest;
  assert(Array.isArray(rest) && rest.length >= 2);
  assert(card.references.groups.some(group =>
    JSON.stringify(group) === JSON.stringify(rest)),
  item.key + ' rest group referenced');
  for (const cell of rest)
    assert.equal(card.opts.regionColors.has(cell), true,
      item.key + ' rest group cell ' + cell + ' colored');

  const N = input.N;
  const heavy = heavyCount(N);
  const renderedHtml = rendered.writer.html(clone(proof), [card]);
  assert.equal((renderedHtml.match(/data-weight-badge="2"/g) || []).length,
    heavy, item.key + ' card heavy ×2 badges');
  assert.equal((renderedHtml.match(/data-weight-legend="1"/g) || []).length,
    1, item.key + ' card weight legend');
  const targetMarkup = cellHtml(renderedHtml, N, expected.targetCell);
  assert.match(targetMarkup.classes,
    expected.targetValue === 1 ? /\bmine\b/ : /\bsafe\b/);
  assert(targetMarkup.inner.includes('A'));
  assert(targetMarkup.inner.includes(expected.targetValue === 1 ? '雷' : '空'));

  const direct = View.render(clone(proof), clone(trace));
  assert.equal(direct.cards.length, rendered.cards.length,
    item.key + ' direct View no-input legacy card count');
  assert.equal(direct.text, rendered.text,
    item.key + ' direct View no-input legacy text');

  const text = Prover.renderProofText(clone(proof), clone(input));
  const html = Prover.renderProofHtml(clone(proof), clone(input));
  assert.equal(sha256(text), expected.textSha256,
    item.key + ' public Text bytes unchanged');
  assert.equal(sha256(html), expected.htmlSha256,
    item.key + ' public HTML bytes unchanged');
  assert.equal(html.length, expected.htmlLength,
    item.key + ' public HTML length');
  const cardText = plain(card.text);
  for (const pattern of expected.patterns) {
    assert.match(cardText, pattern, item.key + ' card text');
    assert.match(text, pattern, item.key + ' public Text');
  }
  assert.doesNotMatch(text, /全部用满/u, item.key + ' 不再使用“全部用满”');
  assert.doesNotMatch(text, /绿框|假设|反证|反设|分类|枚举|矛盾|名额|容量|轻格|undefined|NaN/u);
  assert.doesNotMatch(text, /线索的读数是/u);
  assert.match(text, /第 1 步：/u);
  assert.match(html, /data-weight-badge="2"/u);
  assert.equal((html.match(/data-weight-badge="2"/g) || []).length, heavy);
  assert.equal((html.match(/data-weight-legend="1"/g) || []).length, 1);
  assert.match(html, /①/u);
  const publicTarget = cellHtml(html, N, expected.targetCell);
  assert(publicTarget.inner.includes('A'));
  assert(publicTarget.inner.includes(expected.targetValue === 1 ? '雷' : '空'));
  checkPublicBindingRejections(item.key, proof, trace, input);
  assert.equal(JSON.stringify(input), inputBefore,
    item.key + ' original input unchanged');

  console.log(
    `PASS ${item.key} · saved-certificate public replay no re-search · ` +
    `${stepOps.join('→')} · exact${expected.targetValue} claim ` +
    `[${expected.targetCell}] · trace ${trace.steps.length} steps · ` +
    `cards 1 (${expected.chain}) · Text ${text.length} · HTML ${html.length} · ` +
    `input sha256 ${expected.inputSha256}`,
  );
}

function checkBoundaryCombo() {
  const combo = fixture.boundaryCombo;
  assert(combo && combo.key === 'boundary-combo');
  const input = clone(combo.input);
  const inputBefore = JSON.stringify(input);
  const expected = EXPECTED.combo;
  assert.equal(sha256(inputBefore), expected.inputSha256);
  assert.equal(sha256(inputBefore), combo.sourceInputSha256);
  assert.equal(combo.findInfo.inputSha256, combo.sourceInputSha256);
  assert.equal(sha256(JSON.stringify(combo.proof)),
    combo.findInfo.proofCanonicalSha256);
  assert.equal(sha256(JSON.stringify(combo.trace)),
    combo.findInfo.traceCanonicalSha256);
  assert.equal(sha256(JSON.stringify(combo.proof)),
    expected.proofCanonicalSha256);
  assert.equal(sha256(JSON.stringify(combo.trace)),
    expected.traceCanonicalSha256);
  assert.deepEqual(input.target, { cell: 8, value: 0 });
  assert.deepEqual(input.evidence, [
    { kind: 'clue', cell: 1, value: 4 },
    { kind: 'clue', cell: 7, value: 1 },
  ]);

  // Replay the saved single actual public proveHint result; no re-search here.
  const proof = clone(combo.proof), savedTrace = clone(combo.trace);
  const checked = Prover.verifyProof(clone(proof));
  assert.equal(checked.ok, true, 'combo public verifyProof failed: ' +
    JSON.stringify(checked.errors));
  assert.deepEqual(checked.errors, []);
  const trace = Certificate.verifyProof(clone(proof)).trace;
  assert.deepEqual(trace, savedTrace, 'saved complete trace must replay exactly');
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, [
    { cell: 1, value: 4 }, { cell: 7, value: 1 },
  ]);
  const steps = proof.root.steps;
  assert.equal(steps.length, 3);
  const stepOps = steps.map(step => step.op || step.rule?.type);
  assert.deepEqual(stepOps, [
    'weighted.group-bounds', 'weighted.group-bounds', 'bool.unique-intersection',
  ]);
  const [s0, s1, s2] = steps;
  assert.deepEqual(s0.args, { clue: 1, group: [2] });
  assert.deepEqual(s0.claims, [{
    id: 1,
    prop: { theory: 'count', body: { cells: [2], side: 'exact', value: 1 } },
  }]);
  assert.deepEqual(s1.args, { clue: 7, group: [2, 8] });
  assert.deepEqual(s1.claims, [{
    id: 2,
    prop: { theory: 'count', body: { cells: [2, 8], side: 'exact', value: 1 } },
  }]);
  assert.equal(s2.args.val, 1);
  assert.deepEqual(s2.premises, [
    { kind: 'prop', scope: 'root', id: 2 },
    { kind: 'prop', scope: 'root', id: 1 },
  ]);
  assert.deepEqual(s2.claims, [
    { id: 3, prop: { theory: 'bool', body: { cell: 2, val: 1 } } },
    { id: 4, prop: { theory: 'bool', body: { cell: 8, val: 0 } } },
  ]);
  assert.equal(trace.steps.length, 3);
  assert.deepEqual(trace.steps[0].step, s0);
  assert.deepEqual(trace.steps[1].step, s1);
  assert.deepEqual(trace.steps[2].step, s2);
  assert.deepEqual(trace.steps[0].reads.map(read => read.cell)
    .sort((a, b) => a - b), neighborsOf(input.N, 1));
  assert.deepEqual(trace.steps[1].reads.map(read => read.cell)
    .sort((a, b) => a - b), neighborsOf(input.N, 7));
  assert.deepEqual(trace.steps[2].reads, []);
  assert.deepEqual(trace.steps[2].refs, [
    { kind: 'prop', scope: 'root', id: 2 },
    { kind: 'prop', scope: 'root', id: 1 },
  ]);
  assert.equal(trace.before[2], -1);
  assert.equal(trace.before[8], -1);
  assert.equal(trace.after[2], 1);
  assert.equal(trace.after[8], 0);

  const inspected = View.inspect(clone(proof), clone(trace), {
    input: clone(input),
  });
  assert.deepEqual(inspected.records.map(record => record.kind),
    ['saturated-full', 'light-source', 'unique-intersection']);
  assert.deepEqual([...inspected.usedClues].sort((a, b) => a - b), [1, 7]);
  const fullSource = inspected.records[0];
  const secondSource = inspected.records[1];
  const unique = inspected.records[2];
  assert.equal(fullSource.clue, 1);
  assert.equal(secondSource.clue, 7);
  checkBoundaryGuard(input, proof, trace, inspected, {
    kind: 'saturated-full', clue: 1, clueValue: 4,
  }, fullSource);
  checkBoundaryGuard(input, proof, trace, inspected, {
    kind: 'light-source', clue: 7, clueValue: 1,
  }, secondSource);
  assert.deepEqual(unique.premiseRecords.map(record => record.kind),
    ['light-source', 'saturated-full']);
  assert.deepEqual(unique.premiseRecords.map(record => record.ref.id)
    .sort((a, b) => a - b), [1, 2]);
  assert.deepEqual(unique.conclusions, [
    { cell: 2, val: 1 }, { cell: 8, val: 0 },
  ]);
  assert.equal(unique.whole.cells.join(','), '2,8');
  assert.equal(unique.parts[0].cells.join(','), '2');
  assert.equal(unique.common.join(','), '2');

  const rendered = View.render(clone(proof), clone(trace), {
    input: clone(input),
  });
  assert.equal(rendered.cards.length, 3);
  assert.deepEqual(rendered.chain, [
    'saturated-full', 'light-source', 'unique-intersection',
  ]);
  assert.deepEqual(rendered.cards.map(card => plain(card.title)), [
    'B是雷', '橙区恰有一颗雷', 'B是雷，A为空',
  ]);
  assert.deepEqual(rendered.cards.map(card => card.recordIndices),
    [[0], [1], [2]]);
  const [card1, card2, card3] = rendered.cards;
  assert.equal(card3.after[2], 1);
  assert.equal(card3.after[8], 0);
  assert.equal(card3.opts.letters.get(8), 'A');
  assert.equal(card1.opts.clueBadges.get(1), '①');
  assert.equal(card2.opts.clueBadges.get(7), '②');
  assert(card1.references.groups.some(group =>
    JSON.stringify(group) === JSON.stringify([0, 5])));
  assert(card1.references.singles.includes(2));
  assert.deepEqual(card1.references.clues, [1]);
  assert(card2.references.groups.some(group =>
    JSON.stringify(group) === JSON.stringify([2, 8])));
  assert.deepEqual(card2.references.clues, [7]);
  assert(card3.references.groups.some(group =>
    JSON.stringify(group) === JSON.stringify([2, 8])));
  assert(card3.references.singles.includes(2));
  assert(card3.references.singles.includes(8));
  const finalCardHtml = rendered.writer.html(clone(proof), [card3]);
  const finalTarget = cellHtml(finalCardHtml, input.N, 8);
  assert.match(finalTarget.classes, /\bsafe\b/);
  assert(finalTarget.inner.includes('A') && finalTarget.inner.includes('空'));

  const direct = View.render(clone(proof), clone(trace));
  assert.equal(direct.cards.length, rendered.cards.length,
    'combo direct View no-input legacy card count');
  assert.equal(direct.text, rendered.text,
    'combo direct View no-input legacy text');

  const text = Prover.renderProofText(clone(proof), clone(input));
  const html = Prover.renderProofHtml(clone(proof), clone(input));
  assert.equal(sha256(text), expected.textSha256,
    'combo public Text bytes unchanged');
  assert.equal(sha256(html), expected.htmlSha256,
    'combo public HTML bytes unchanged');
  assert.equal(html.length, expected.htmlLength,
    'combo public HTML length');
  for (const pattern of [
    /线索\s*①的读数是 4/u,
    /周围全部未定格就是蓝区和B，只有它们全是雷，才正好达到读数 4/u,
    /所以B是雷/u, /第1张卡已推出B是雷/u,
    /线索\s*②的读数是 1/u, /橙区恰有一颗雷/u,
    /B是雷，A为空/u, /A 不能为雷/u,
  ]) assert.match(text, pattern, 'combo public Text');
  assert.doesNotMatch(text, /全部用满|B里|其中B共/u,
    'combo 不再使用“全部用满”或“B里/其中B共 1 格”');
  assert.doesNotMatch(text,
    /绿框|假设|反证|反设|分类|枚举|矛盾|名额|容量|轻格|undefined|NaN/u);
  assert.doesNotMatch(text, /线索的读数是/u);
  assert.doesNotMatch(text, /线索\s*[③④⑤⑥⑦⑧⑨]/u);
  assert.doesNotMatch(text, /总雷|total/iu);
  for (const number of [1, 2, 3])
    assert.equal((html.match(new RegExp(`data-proof-number="${number}"`, 'g')) || []).length,
      1, `combo card ${number}`);
  assert.equal((html.match(/data-weight-badge="2"/g) || []).length,
    heavyCount(input.N) * 3);
  assert.equal((html.match(/data-weight-legend="1"/g) || []).length, 1);
  assert(html.includes('①') && html.includes('②'));
  checkPublicBindingRejections('combo', proof, trace, input);
  assert.equal(JSON.stringify(input), inputBefore);

  console.log(
    `PASS boundary-combo · saved-certificate public replay no re-search · ` +
    `${stepOps.join('→')} · claims id1 exact1 [2], ` +
    `id2 exact1 [2,8] → unique val1 [2,8] · reads clue1 5 / clue7 8 · ` +
    `cards 3 (saturated-full/light-source/unique-intersection) · ` +
    `target A为空 · Text ${text.length} · HTML ${html.length} · ` +
    `input sha256 ${combo.sourceInputSha256}`,
  );
}

function checkExtraCase(item) {
  const expected = EXTRA_EXPECTED[item.key];
  assert(expected, 'unexpected extra case ' + item.key);
  const input = clone(item.input);
  const inputBefore = JSON.stringify(input);
  assert.equal(sha256(inputBefore), expected.inputSha256,
    item.key + ' input bytes hash');
  assert.equal(sha256(inputBefore), item.sourceInputSha256,
    item.key + ' fixture source hash');
  assert.equal(input.multi, true);
  assert.deepEqual(input.target,
    { cell: expected.targetCell, value: expected.targetValue });
  assert.equal(input.evidence.length, 1);
  assert.deepEqual(input.evidence[0],
    { kind: 'clue', cell: expected.clue, value: expected.clueValue });
  if (item.key === 'N7-flag') {
    assert.deepEqual(input.rows, [
      '.....7F', '.......', '.......', '.......',
      '.4.....', '.7...43', '.......',
    ]);
    const originalN7 = fixture.cases.find(entry => entry.key === 'N7').input;
    assert.equal(originalN7.rows[0], '.....7.',
      'original N7 fixture row must stay unchanged');
    assert.equal(sha256(JSON.stringify(originalN7)),
      '5d030c318d437522bdbc6b374ff5c22981e611006bc5286de17ccae14a1e2e4a',
      'original N7 fixture input hash unchanged');
  } else {
    assert.deepEqual(input.rows,
      ['4.???', '..???', '?????', '?????', '?????']);
  }

  // Saved fresh-probe real certificate (one default public proveHint call).
  const savedProof = clone(item.proof), savedTrace = clone(item.trace);
  assert.equal(sha256(JSON.stringify(savedProof)),
    expected.proofCanonicalSha256, item.key + ' saved proof canonical hash');
  assert.equal(sha256(JSON.stringify(savedTrace)),
    expected.traceCanonicalSha256, item.key + ' saved trace canonical hash');
  assert.equal(item.findInfo.inputSha256, expected.inputSha256);
  assert.equal(item.findInfo.proofCanonicalSha256,
    expected.proofCanonicalSha256);
  assert.equal(item.findInfo.traceCanonicalSha256,
    expected.traceCanonicalSha256);
  const savedChecked = Prover.verifyProof(clone(savedProof));
  assert.equal(savedChecked.ok, true, item.key + ' saved proof verify');
  assert.deepEqual(savedChecked.errors, []);

  // Real public default entry once; must reproduce the saved fresh certificate.
  const result = Prover.proveHint(clone(input));
  assert.equal(result.ok, true,
    item.key + ' public proveHint failed: ' + result.error);
  const checked = Prover.verifyProof(clone(result.proof));
  assert.equal(checked.ok, true, item.key + ' public verifyProof failed: ' +
    JSON.stringify(checked.errors));
  assert.deepEqual(checked.errors, []);
  const trace = Certificate.verifyProof(clone(result.proof)).trace;
  assert.deepEqual(trace, savedTrace,
    item.key + ' fresh public trace must equal saved fresh-probe trace');
  const stripStats = proof => {
    const copy = clone(proof);
    delete copy.stats;
    return copy;
  };
  assert.equal(sha256(JSON.stringify(stripStats(result.proof))),
    sha256(JSON.stringify(stripStats(savedProof))),
    item.key + ' fresh public proof (without runtime stats) matches saved probe');
  assert.equal(result.proof.total, null);
  assert.deepEqual(result.proof.clues,
    input.evidence.map(entry => ({ cell: entry.cell, value: entry.value })));
  assert.deepEqual(result.proof.target, input.target);
  const steps = result.proof.root.steps;
  assert.equal(steps.length, 2);
  const stepOps = steps.map(step => step.op || step.rule?.type);
  assert.deepEqual(stepOps, ['weighted.group-bounds', 'count-fill']);
  const groupStep = steps[0], fillStep = steps[1];
  assert.equal(groupStep.premises.length, 0);
  assert.deepEqual(groupStep.args,
    { clue: expected.clue, group: expected.group });
  assert.deepEqual(groupStep.claims, [{
    id: 1,
    prop: {
      theory: 'count',
      body: {
        cells: expected.group, side: 'exact', value: expected.targetValue,
      },
    },
  }]);
  assert.equal(fillStep.kind, 'derive');
  assert.equal(fillStep.rule?.type, 'count-fill');
  assert.deepEqual(fillStep.conclusions, [{
    cell: expected.targetCell, val: expected.targetValue,
  }]);
  assert.equal(trace.steps.length, 2);
  assert.deepEqual(trace.steps[0].step, groupStep);
  assert.deepEqual(trace.steps[1].step, fillStep);
  assert.deepEqual(trace.steps[0].reads.map(read => read.cell)
    .sort((a, b) => a - b), neighborsOf(input.N, expected.clue),
  item.key + ' group step must read clue neighbourhood');
  assert(trace.steps[0].reads.some(read =>
    read.cell === expected.targetCell), item.key + ' target read by group step');
  assert.equal(trace.before[expected.targetCell], -1);
  assert.equal(trace.after[expected.targetCell], expected.targetValue);

  const inspected = View.inspect(clone(result.proof), clone(trace), {
    input: clone(input),
  });
  assert.equal(inspected.records.length, 1);
  const record = inspected.records[0];
  assert.equal(record.kind, expected.kind);
  assert.equal(record.clue, expected.clue);
  assert.equal(record.clueReading, expected.clueValue);
  assert.equal(record.knownScore, expected.knownScore);
  assert.equal(record.residual, expected.residual);
  assert.equal(record.weight, weightAt(input.N, expected.group[0]));
  assert.deepEqual(record.group, expected.group);
  assert.deepEqual(record.rest, expected.rest);
  assert.deepEqual((record.knownFlags || []).map(flag => ({
    cell: flag.cell, weight: flag.weight,
  })), expected.knownFlags);
  assert.equal(record.fillable, true);
  assert.equal(record.count, expected.group.length);
  assert.equal(record.minGroup, expected.group.length);
  assert.equal(record.maxGroup, expected.group.length);
  assert.equal(inspected.fill.source, record);
  assert.deepEqual(inspected.fill.cells, expected.group);
  assert.equal(inspected.fill.val, 1);
  assert.equal(inspected.fill.index, 1);
  assert.equal(record.entry.before[expected.targetCell], -1);
  checkBoundaryGuard(input, result.proof, trace, inspected, expected, record);
  if (item.key === 'N5') {
    assert.equal(record.kind, 'rest-short');
    assert.equal(record.restMax, expected.restMax);
    assert.equal(record.restHeavy, expected.restHeavy);
    assert.equal(record.restLight, expected.restLight);
    assert.equal(record.lowMax, expected.lowMax);
    const restWeights = record.rest.map(cell => weightAt(input.N, cell));
    assert.deepEqual(restWeights, [2, 1],
      'N5 rest must mix one heavy and one ordinary cell from the board');
    assert.equal(record.restMax,
      restWeights.reduce((sum, weight) => sum + weight, 0),
      'restMax must equal actual rest weight sum');
    assert.equal(record.restHeavy,
      restWeights.filter(weight => weight === 2).length);
    assert.equal(record.restLight,
      restWeights.filter(weight => weight === 1).length);
    assert.equal(record.lowMax,
      record.restMax + record.weight * (record.group.length - 1));
    assert(record.restMax + record.weight * (record.group.length - 1) <
      record.residual, 'rest all mines still falls short of residual');
    assert(record.minGroup === record.maxGroup &&
      record.minGroup === record.group.length,
    'math certificate forces the whole group full');
  }
  if (item.key === 'N7-flag') {
    assert.equal(record.kind, 'saturated-full');
    assert.equal(record.knownFlags.length, 1);
    assert.equal(record.knownFlags[0].cell, 6);
    assert.equal(record.knownFlags[0].weight, 1);
    assert.equal(record.clueReading - record.knownScore, record.residual);
  }

  const rendered = View.render(clone(result.proof), clone(trace), {
    input: clone(input),
  });
  assert.equal(rendered.cards.length, 1, item.key + ' card count');
  assert.deepEqual(rendered.chain, [expected.chain], item.key + ' chain');
  const card = rendered.cards[0];
  assert.deepEqual(card.recordIndices, [0, 1]);
  assert.equal(plain(card.title), 'A是雷');
  assert.equal(card.after[expected.targetCell], expected.targetValue);
  assert(card.references.singles.includes(expected.targetCell));
  assert.equal(card.opts.letters.get(expected.targetCell), 'A');
  assert.deepEqual(card.references.clues, [expected.clue]);
  assert.equal(card.opts.clueBadges.has(expected.clue), true);
  assert(card.references.groups.some(group =>
    JSON.stringify(group) === JSON.stringify(expected.rest)),
  item.key + ' rest group referenced');
  for (const cell of expected.rest)
    assert.equal(card.opts.regionColors.has(cell), true,
      item.key + ' rest cell ' + cell + ' colored');

  const N = input.N;
  const heavy = heavyCount(N);
  const renderedHtml = rendered.writer.html(clone(result.proof), [card]);
  assert.equal((renderedHtml.match(/data-weight-badge="2"/g) || []).length,
    heavy, item.key + ' card heavy ×2 badges');
  assert.equal((renderedHtml.match(/data-weight-legend="1"/g) || []).length,
    1, item.key + ' card weight legend');
  const targetMarkup = cellHtml(renderedHtml, N, expected.targetCell);
  assert.match(targetMarkup.classes, /\bmine\b/);
  assert(targetMarkup.inner.includes('A'));
  assert(targetMarkup.inner.includes('雷'));
  if (item.key === 'N5') {
    assert.match(targetMarkup.classes, /\bweight-two\b/);
    assert(targetMarkup.inner.includes('pweight-badge') &&
      targetMarkup.inner.includes('×2'));
    const heavyRest = cellHtml(renderedHtml, N, 5);
    assert.match(heavyRest.classes, /\bweight-two\b/);
    assert(heavyRest.inner.includes('pweight-badge'));
    const lightRest = cellHtml(renderedHtml, N, 6);
    assert.doesNotMatch(lightRest.classes, /\bweight-two\b/);
    assert(!lightRest.inner.includes('pweight-badge'));
  } else {
    assert.doesNotMatch(targetMarkup.classes, /\bweight-two\b/);
    assert(!targetMarkup.inner.includes('pweight-badge'));
    const flagCell = cellHtml(renderedHtml, N, 6);
    assert.match(flagCell.classes, /\bflag\b/);
    assert.doesNotMatch(flagCell.classes, /\bweight-two\b/);
    assert(!flagCell.inner.includes('pweight-badge'));
    assert(flagCell.inner.includes('⚑') && flagCell.inner.includes('B'));
  }

  const direct = View.render(clone(result.proof), clone(trace));
  assert.equal(direct.cards.length, rendered.cards.length,
    item.key + ' direct View no-input legacy card count');
  assert.equal(direct.text, rendered.text,
    item.key + ' direct View no-input legacy text');

  const text = Prover.renderProofText(clone(result.proof), clone(input));
  const html = Prover.renderProofHtml(clone(result.proof), clone(input));
  assert(text.length > 0 && html.length > 0);
  assert.equal(sha256(text), expected.textSha256,
    item.key + ' public Text bytes');
  assert.equal(sha256(html), expected.htmlSha256,
    item.key + ' public HTML bytes');
  assert.equal(html.length, expected.htmlLength,
    item.key + ' public HTML length');
  for (const pattern of expected.patterns) {
    assert.match(plain(card.text), pattern, item.key + ' card text');
    assert.match(text, pattern, item.key + ' public Text');
  }
  assert.doesNotMatch(text, /全部用满/u, item.key + ' 不再使用“全部用满”');
  assert.doesNotMatch(text,
    /绿框|假设|反证|反设|分类|枚举|矛盾|名额|容量|轻格|undefined|NaN/u);
  assert.doesNotMatch(text, /线索的读数是/u);
  assert.match(text, /第 1 步：/u);
  assert.doesNotMatch(plain(card.text).replace(/×2/g, ''),
    /[=+÷−≤≥]/u, item.key + ' card prose must not be an arithmetic chain');
  if (item.key === 'N7-flag') {
    assert.doesNotMatch(text, /才正好达到读数 6/u,
      'flagged saturated-full must say 余下读数 6');
    assert.match(text, /旗 B 是普通格，在线索\s*①中计一次/u);
    assert.match(text, /余下读数是 6/u);
    assert.match(text, /才正好达到余下读数 6/u);
  } else {
    assert.match(text, /带 ×2 的重格一格、没有角标的普通格一格/u);
    assert.match(text, /最多也只计到 3 次/u);
    assert.match(text, /只靠蓝区仍不够读数 4/u);
    assert.doesNotMatch(text, /达不到|少于/u);
  }
  assert.match(html, /data-weight-badge="2"/u);
  assert.equal((html.match(/data-weight-badge="2"/g) || []).length, heavy);
  assert.equal((html.match(/data-weight-legend="1"/g) || []).length, 1);
  assert.match(html, /①/u);
  const publicTarget = cellHtml(html, N, expected.targetCell);
  assert(publicTarget.inner.includes('A') &&
    publicTarget.inner.includes('雷'));
  const audit = Audit.auditProof(clone(input), {
    ok: true, proof: clone(result.proof),
  });
  assert.equal(audit.classification, 'verified-simple-candidate',
    item.key + ' Audit classification');
  assert.deepEqual(audit.unmet, [], item.key + ' Audit unmet');
  assert.equal(audit.renderedCardCount, 1, item.key + ' Audit card count');
  checkPublicBindingRejections(item.key, result.proof, trace, input);
  assert.equal(JSON.stringify(input), inputBefore,
    item.key + ' input unchanged');

  console.log(
    `PASS ${item.key} · fresh public default entry + saved-trace match · ` +
    `${stepOps.join('→')} · exact${expected.targetValue} claim ` +
    `[${expected.targetCell}] · trace ${trace.steps.length} steps · ` +
    `cards 1 (${expected.chain}) · Text ${text.length} · HTML ${html.length} · ` +
    `Audit ${audit.classification} · input sha256 ${expected.inputSha256}`,
  );
}

for (const item of fixture.cases) checkOriginalCase(item);
checkBoundaryCombo();
for (const item of extra.cases) checkExtraCase(item);

// Same runner: invoke the existing M representative and rawguard checks once.
require('./test_m_weighted_group_bounds_view_rawguard.js');
require('./test_m_current_readable.js');
console.log('PASS basic-m-direct-fill runner · 4 saved-certificate public replays (no re-search) + 2 fresh real public entries + public bad target/evidence rejection + existing M representative + rawguard once');
