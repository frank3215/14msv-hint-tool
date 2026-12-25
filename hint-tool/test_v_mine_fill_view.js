'use strict';

// One-command acceptance for the general sum/remainder mine-fill card.
// The original and promoted cases are found by the public default proveHint
// entry, replayed by the public verifier, and rendered by the public Text/HTML
// entry with the original input.  The remaining checks are structural View
// boundaries and representative old-relay regression reuse; no search budget,
// math verifier, writer, or ranking code is modified here.

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const Prover = require('./prover.js');
const RelayView = require('./proof_count_relay_view.js');
const Core = require('./proof_core.js');
const Engine = require('./engine.js');
const Audit = require('./scan_proof_audit.js');
const OldRelaySupport = require('./pattern_cases/b7-8503-r5-long-default-support.js');

const clone = value => structuredClone(value);
const sha256 = value => crypto.createHash('sha256')
  .update(Buffer.isBuffer(value) ? value : Buffer.from(value, 'utf8')).digest('hex');
const plain = value => String(value).replace(/<[^>]*>/g, '');
const BANNED = /名额|容量|份雷|扣除|扣减|算式|计数扣减|联立|反证|分类|假设|枚举|坐标|undefined|NaN|\u0001|\u0002/;
const FORMULA = /[=＋−≤≥+×÷]/;
const COORDINATES = /\(\s*\d+\s*,\s*\d+\s*\)/;

const ORIGINAL_FIXTURE = path.join(__dirname, 'pattern_cases', 'v-mine-fill-original.json');
const PROMOTED_FIXTURE = path.join(__dirname, 'pattern_cases', 'v-mine-fill-promoted.json');
const ORIGINAL_HASH = '899ed93b577686a2fc2dae2d4445b3d99ae3bdb484ca01fec4ce21b1aefc1ea0';
const PROMOTED_HASH = 'f2c52635ea4a9c420bc60b3416bc35e63b2ffc647ee5f0ad677de0a5adbfa5a4';

function readFixture(file, expectedHash) {
  const raw = fs.readFileSync(file);
  assert.equal(sha256(raw), expectedHash, path.basename(file) + ' fixture bytes');
  const input = JSON.parse(raw.toString('utf8'));
  assert.deepEqual(Object.keys(input).sort(), ['N', 'evidence', 'rows', 'target'],
    'fixture must contain only the minimal public input');
  assert.equal(JSON.stringify(input).includes('"proof"'), false);
  assert.equal(JSON.stringify(input).includes('"stats"'), false);
  return input;
}

function modelCounts(input, evidence, targetValue) {
  const N = input.N;
  const fixed = Array.from(Core.parseRows(N, input.rows, false));
  const adj = Core.buildAdj(N);
  const relevant = new Set([input.target.cell]);
  for (const item of evidence)
    for (const cell of adj[item.cell])
      if (fixed[cell] === Core.UNK) relevant.add(cell);
  const variables = [...relevant].filter(cell => fixed[cell] === Core.UNK)
    .sort((a, b) => a - b);
  const base = fixed.map(value => value === Core.UNK ? Core.SAFE : value);
  let count = 0;
  for (let mask = 0; mask < 2 ** variables.length; mask++) {
    const model = base.slice();
    for (let index = 0; index < variables.length; index++)
      if (Math.floor(mask / 2 ** index) % 2) model[variables[index]] = Core.MINE;
    if (model[input.target.cell] !== targetValue) continue;
    if (!evidence.every(item => Engine.checkConstraint(
      { kind: 'clue', cell: item.cell, value: item.value }, model, N))) continue;
    count++;
  }
  return count;
}

function assertAllSourcesNecessary(label, input) {
  const fullMine = modelCounts(input, input.evidence, Core.MINE);
  const fullSafe = modelCounts(input, input.evidence, Core.SAFE);
  assert(fullMine > 0, label + ' full evidence must allow target mine');
  assert.equal(fullSafe, 0, label + ' full evidence must forbid target safe');
  const omissions = [];
  for (let index = 0; index < input.evidence.length; index++) {
    const omitted = input.evidence[index];
    const remaining = input.evidence.filter((_, other) => other !== index);
    const mine = modelCounts(input, remaining, Core.MINE);
    const safe = modelCounts(input, remaining, Core.SAFE);
    assert(mine > 0 && safe > 0,
      `${label}: omitting clue ${omitted.cell} must leave target variable`);
    omissions.push({ omitted: omitted.cell, mine, safe });
  }
  return { fullMine, fullSafe, omissions };
}

function cellClasses(html, N) {
  const classes = new Map();
  const pattern = /<div class="([^"]*)" style="grid-row:(\d+);grid-column:(\d+)/g;
  for (const match of html.matchAll(pattern)) {
    const row = Number(match[2]) - 1, col = Number(match[3]) - 1;
    classes.set(row * N + col, match[1].split(/\s+/));
  }
  return classes;
}

function assertPlainCard(label, view, expectedCards) {
  assert.equal(view.cards.length, expectedCards, label + ' card count');
  for (const card of view.cards) {
    const title = plain(card.title), text = plain(card.text), caption = plain(card.figureCaption || '');
    const all = title + '\n' + text + '\n' + caption;
    assert.doesNotMatch(all, BANNED, label + ' banned wording');
    assert.doesNotMatch(all, FORMULA, label + ' formula characters');
    assert.doesNotMatch(all, COORDINATES, label + ' coordinates');
    assert.doesNotMatch(title, /[?？]\s*$/u, label + ' title must be a conclusion');
    assert(card.figureCaption && card.figureCaption.length > 0, label + ' needs figure legend');
  }
}

function assertNewCard(caseInfo) {
  const { label, input, proof, verified, view, text, html } = caseInfo;
  const analysis = view.analysis;
  assert.equal(analysis.kind, 'mine-fill', label + ' new view must hit');
  assert.equal(view.cards.length, 1, label + ' should be one card');
  const card = view.cards[0];
  assert.equal(card.before[proof.target.cell], Core.UNK,
    label + ' starting state must not pre-fill target');
  assert.equal(card.after[proof.target.cell], Core.MINE,
    label + ' derived target must be mine');
  assert.equal(card.opts.letters.get(proof.target.cell), 'A',
    label + ' target letter must be A');
  assert.deepEqual(card.after, analysis.expected);
  assert.equal(analysis.rest.cells.includes(proof.target.cell), true,
    label + ' green target must be in conclusion cells');
  assert.equal(analysis.whole.value,
    analysis.groups.reduce((sum, group) => sum + group.value, 0) + analysis.rest.cells.length,
    label + ' group facts + rest must reach the whole clue reading');
  assert.equal(analysis.rest.value, analysis.rest.cells.length);
  for (const group of analysis.groups) {
    assert.equal(group.exact, true, label + ' clue groups must be exact');
    assert.equal(group.clueCell !== undefined, true);
    assert(card.opts.clueBadges.has(group.clueCell),
      label + ' group clue badge must be shown');
  }
  assert(card.opts.clueBadges.has(analysis.whole.clueCell),
    label + ' whole clue badge must be shown');
  for (const group of analysis.groups) {
    if (group.cells.length < 2) continue;
    for (const cell of group.cells)
      assert.equal(card.opts.regionColors.get(cell), group.color,
        label + ' group color must match reserved color');
  }
  if (analysis.rest.cells.length >= 2)
    for (const cell of analysis.rest.cells)
      assert.equal(card.opts.regionColors.get(cell), analysis.rest.color,
        label + ' rest color must match reserved color');
  const classes = cellClasses(html, proof.N);
  const targetClass = classes.get(proof.target.cell) || [];
  assert(targetClass.includes('target'), label + ' target cell must be green-framed');
  assert(targetClass.includes('new'), label + ' target must be marked as derived');
  assert.equal(targetClass.includes('flag'), false,
    label + ' derived target must not pretend to be a known flag');
  for (const cell of analysis.rest.cells)
    assert((classes.get(cell) || []).includes('new'),
      label + ' derived rest cells must be marked as new');
  const flagCells = [];
  for (let cell = 0; cell < proof.N * proof.N; cell++)
    if (proof.rows[Math.floor(cell / proof.N)][cell % proof.N] === 'F') flagCells.push(cell);
  assert(flagCells.length > 0, label + ' fixture needs visible known flags');
  for (const cell of flagCells) {
    const cls = classes.get(cell) || [];
    assert(cls.includes('flag'), label + ' known flag must stay a flag');
    assert.equal(cls.includes('new'), false, label + ' known flag must not be a derived mark');
  }
  assertPlainCard(label, view, 1);
  assert.equal(plain(card.title), caseInfo.expectedTitle, label + ' title');
  assert.equal(text, view.text, label + ' public Text must equal View Text');
  assert.equal(html, view.html, label + ' public HTML must equal View HTML');
  assert.doesNotMatch(plain(html), BANNED, label + ' HTML banned wording');
  assert.doesNotMatch(plain(html), FORMULA, label + ' HTML formula');
  assert.doesNotMatch(plain(html), COORDINATES, label + ' HTML coordinates');
  assert.match(html, /pfig-caption/, label + ' HTML figure legend');
  for (const pattern of caseInfo.patterns)
    assert.match(text, pattern, label + ' text pattern ' + pattern);
  for (const pattern of caseInfo.captionPatterns)
    assert.match(plain(card.figureCaption), pattern, label + ' caption pattern ' + pattern);
  assert.equal(Audit.measureRenderedCards(clone(proof), { html }).renderedCardCount, 1,
    label + ' rendered card count must be 1');
  const complexity = Prover.proofComplexity(clone(proof));
  assert(complexity.steps <= 2, label + ' complexity steps <= 2');
  assert.equal(complexity.branches, 0, label + ' complexity branches');
  assert.equal(verified.trace.status, 'proved');
  assert.equal(verified.trace.steps.length, proof.root.steps.length);
}

function proveCase(label, input, expected) {
  const inputBefore = JSON.stringify(input);
  const result = Prover.proveHint(clone(input));
  assert.equal(JSON.stringify(input), inputBefore, label + ' proveHint must not mutate input');
  assert.equal(result.ok, true, label + ' default proveHint: ' + result.error);
  assert.equal(result.proof.version, 1);
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.root.direct, true);
  assert.deepEqual(result.proof.root.steps.map(step => step.rule.type), expected.ruleTypes,
    label + ' production step chain');
  assert.deepEqual(result.proof.clues, input.evidence.map(({ cell, value }) => ({ cell, value })),
    label + ' proof must use only the minimal evidence clues');
  const verified = Prover.verifyProof(clone(result.proof));
  assert.equal(verified.ok, true, label + ' public verify: ' + verified.errors.join('; '));
  assert.deepEqual(verified.errors, []);
  const view = RelayView.render(clone(result.proof), clone(verified.trace),
    { input: clone(input) });
  assert(view, label + ' new View must render');
  const text = Prover.renderProofText(clone(result.proof), clone(input));
  const html = Prover.renderProofHtml(clone(result.proof), clone(input));
  assert.equal(Prover.renderProofText(clone(result.proof)), text,
    label + ' no-input public Text must keep the same new card');
  assert.equal(Prover.renderProofHtml(clone(result.proof)), html,
    label + ' no-input public HTML must keep the same new card');
  const caseInfo = { label, input, result, proof: result.proof, verified, view, text, html,
    expectedTitle: expected.title, patterns: expected.patterns,
    captionPatterns: expected.captionPatterns };
  assertNewCard(caseInfo);
  return caseInfo;
}

function refuse(label, proof, trace, mutate) {
  const nextProof = clone(proof), nextTrace = clone(trace);
  mutate(nextProof, nextTrace);
  assert.equal(RelayView.render(nextProof, nextTrace), null, label);
}

function syncStep(proof, trace, index) {
  trace.steps[index].step = clone(proof.root.steps[index]);
  trace.steps[index].refs = clone(proof.root.steps[index].rule.from);
  trace.steps[index].facts = [{
    kind: 'bound', id: proof.root.steps[index].id, scope: 'root',
    content: clone(proof.root.steps[index].bound),
  }];
}

function expectBindingError(label, fn, pattern) {
  let error = null;
  try { fn(); } catch (caught) { error = caught; }
  assert(error, label + ' must throw');
  assert.match(error.message, pattern, label + ' error message');
  assert.doesNotMatch(error.message, /尚未支持|图卡引用没有可见/,
    label + ' must not fall back to an unbound card');
  assert.equal(error.inputBinding, true, label + ' must surface input-binding error');
}

function assertBindingRejections(label, caseInfo) {
  const { proof, verified, input } = caseInfo;
  const trace = verified.trace;
  const badInputs = [
    ['null input', null, /原始输入不是普通对象/],
    ['array input', [], /原始输入不是普通对象/],
    ['changed rows', (() => { const bad = clone(input);
      bad.rows[0] = bad.rows[0].includes('.') ? bad.rows[0].replace('.', '?') : bad.rows[0].replace('?', '.');
      return bad; })(),
      /证明盘面与原始输入不一致/],
    ['changed N', (() => { const bad = clone(input); bad.N += 1; return bad; })(),
      /证明盘面与原始输入不一致/],
    ['bad target cell', (() => { const bad = clone(input); bad.target.cell = (bad.target.cell + 1) % (bad.N * bad.N); return bad; })(),
      /证明目标与原始输入不一致/],
    ['bad target value', (() => { const bad = clone(input); bad.target.value = 1 - bad.target.value; return bad; })(),
      /证明目标与原始输入不一致/],
    ['missing evidence', (() => { const bad = clone(input); delete bad.evidence; return bad; })(),
      /原始输入缺少最小 evidence/],
    ['empty evidence', (() => { const bad = clone(input); bad.evidence = []; return bad; })(),
      /证明授权线索与原始输入最小 evidence 不一致/],
    ['changed clue value', (() => { const bad = clone(input); bad.evidence[0].value += 1; return bad; })(),
      /证明授权线索与原始输入最小 evidence 不一致/],
    ['extra clue', (() => { const bad = clone(input); bad.evidence.push({ kind: 'clue', cell: 0, value: 0 }); return bad; })(),
      /证明授权线索与原始输入最小 evidence 不一致/],
    ['duplicate clue', (() => { const bad = clone(input); bad.evidence.push({ ...bad.evidence[0] }); return bad; })(),
      /evidence 只接受不重复的线索/],
    ['non-clue evidence', (() => { const bad = clone(input); bad.evidence.push({ kind: 'conn' }); return bad; })(),
      /evidence 只接受不重复的线索/],
    ['evidence flag field', (() => { const bad = clone(input); bad.evidence[0].cross = true; return bad; })(),
      /evidence 只接受不重复的线索/],
    ['input multi flag', (() => { const bad = clone(input); bad.multi = true; return bad; })(),
      /原始输入启用了未使用规则：multi/],
    ['input cross flag', (() => { const bad = clone(input); bad.cross = true; return bad; })(),
      /原始输入启用了未使用规则：cross/],
    ['input total', (() => { const bad = clone(input); bad.total = 7; return bad; })(),
      /原始输入不得携带未使用总雷数/],
  ];
  for (const [name, bad, pattern] of badInputs) {
    const label2 = `${label} bad input ${name}`;
    expectBindingError(label2 + ' public Text',
      () => Prover.renderProofText(clone(proof), clone(bad)), pattern);
    expectBindingError(label2 + ' public HTML',
      () => Prover.renderProofHtml(clone(proof), clone(bad)), pattern);
    expectBindingError(label2 + ' View',
      () => RelayView.render(clone(proof), clone(trace), { input: clone(bad) }), pattern);
  }
  // A valid input remains accepted by both the View and the public API.
  const validView = RelayView.render(clone(proof), clone(trace), { input: clone(input) });
  assert(validView && validView.cards.length === 1, label + ' valid input must render');
  // Direct View without input keeps its legacy no-input semantics.
  const direct = RelayView.render(clone(proof), clone(trace));
  assert(direct && direct.text === validView.text, label + ' direct no-input View');
}

function assertStructuralRejections(caseInfo) {
  const { proof, verified } = caseInfo;
  const trace = verified.trace;
  const last = proof.root.steps.length - 1;
  let refused = 0;
  const reject = (label, mutate) => { refuse(label, proof, trace, mutate); refused++; };

  // Non-ordinary V modes must not be accepted by this new View.
  for (const flag of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e',
    'snake', 'balance', 'conn', 'outside', 'quad', 'triple', 'domino']) {
    reject(`non-ordinary V proof.${flag}`, p => { p[flag] = true; });
  }
  reject('total clue mode', p => { p.total = 7; });
  reject('clue extra field', p => { p.clues[0].cross = true; });
  reject('refutation mode', p => { p.mode = 'refutation'; });
  reject('proof version 2', p => { p.version = 2; });
  reject('root assume present', p => { p.root.assume = { cell: p.target.cell, val: 0 }; });
  reject('target safe', p => { p.target.value = 0; });

  // Forged trace envelope and step records.
  reject('trace status open', (p, t) => { t.status = 'open'; });
  reject('trace target altered', (p, t) => { t.target = { cell: p.target.cell, value: 0 }; });
  reject('trace before altered', (p, t) => { t.before[p.target.cell] = 0; });
  reject('trace assumed altered', (p, t) => { t.assumed[p.target.cell] = 0; });
  reject('trace after altered', (p, t) => { t.after[p.target.cell] = 0; });
  reject('trace finish not goal', (p, t) => { t.finish = { type: 'conflict' }; });
  reject('trace imports nonempty', (p, t) => { t.imports = [{ kind: 'bound', scope: 'root', id: 1 }]; });
  reject('trace assumptions nonempty', (p, t) => { t.assumptions = [{ kind: 'cell', cell: p.target.cell, val: 0 }]; });
  reject('trace step missing', (p, t) => { t.steps.pop(); });
  reject('trace step index wrong', (p, t) => { t.steps[0].index = 1; });
  reject('trace step version wrong', (p, t) => { t.steps[0].version = 2; });
  reject('trace step scope wrong', (p, t) => { t.steps[0].scope = 'case'; });
  reject('trace step children', (p, t) => { t.steps[0].children = [{}]; });
  reject('trace step object differs', (p, t) => { t.steps[0].step.id = 9; });
  reject('trace step before altered', (p, t) => { t.steps[last].before[p.target.cell] = 0; });
  reject('trace step after altered', (p, t) => { t.steps[0].after[p.target.cell] = 1; });
  reject('trace facts missing', (p, t) => { t.steps[0].facts = []; });
  reject('trace fact content altered', (p, t) => { t.steps[0].facts[0].content.value = 1; });
  reject('trace refs altered', (p, t) => { t.steps[0].refs = []; });
  reject('trace premises missing', (p, t) => { t.steps[0].premises = []; });
  reject('trace premise ref altered', (p, t) => { t.steps[0].premises[0].ref = { kind: 'clue', cell: 16, side: 'max' }; });
  reject('trace premise source value altered', (p, t) => { t.steps[0].premises[0].source.value += 1; });
  reject('trace premise source cells altered', (p, t) => { t.steps[0].premises[0].source.cells = [t.steps[0].premises[0].source.cells[0]]; });
  reject('trace premise source side altered', (p, t) => { t.steps[0].premises[0].source.side = 'max'; });
  reject('trace premise source known altered', (p, t) => { t.steps[0].premises[0].source.known += 1; });
  reject('trace premise source all altered', (p, t) => { t.steps[0].premises[0].source.all = t.steps[0].premises[0].source.all.slice(0, -1); });
  reject('trace premise source clue altered', (p, t) => { t.steps[0].premises[0].source.clue.value += 1; });
  reject('trace premise fact value altered', (p, t) => { t.steps[0].premises[0].fact.value += 1; });
  reject('trace premise fact cells altered', (p, t) => { t.steps[0].premises[0].fact.cells = [t.steps[0].premises[0].fact.cells[0]]; });
  reject('trace premise fact side altered', (p, t) => { t.steps[0].premises[0].fact.side = 'exact'; });
  reject('trace premise extra field', (p, t) => { t.steps[0].premises[0].extra = 1; });
  reject('trace reads altered', (p, t) => { t.steps[0].reads[0].val = 0; });
  reject('trace reads missing', (p, t) => { t.steps[0].reads.pop(); });
  reject('proof facts altered', p => { p.facts[0] = 1; });
  reject('proof rows altered', p => {
    p.rows[0] = p.rows[0].includes('.') ? p.rows[0].replace('.', '?') : p.rows[0].replace('?', '.');
  });
  reject('proof clue value altered', p => { p.clues[0].value += 1; });

  // Overlapping groups and rest/group overlap.
  reject('overlapping clue groups', (p, t) => {
    const step = p.root.steps[0];
    step.rule.from[1] = { kind: 'clue', cell: 25, side: 'max' };
    step.bound = { cells: [17, 24], side: 'max', value: 2 };
    syncStep(p, t, 0);
    t.steps[0].premises[1] = clone(t.steps[0].premises[0]);
    t.steps[0].reads = [
      { cell: 17, val: -1 }, { cell: 24, val: -1 },
      { cell: 18, val: 1 }, { cell: 19, val: 1 }, { cell: 26, val: 0 },
      { cell: 31, val: 0 }, { cell: 32, val: 1 }, { cell: 33, val: 0 },
    ];
  });
  reject('rest overlaps group', (p, t) => {
    const step = p.root.steps[last];
    step.bound = { cells: [8, 9, 15, 22, 23], side: 'min', value: 5 };
    step.conclusions = [8, 9, 15, 22, 23].map(cell => ({ cell, val: 1 }));
    syncStep(p, t, last);
    for (const cell of [8, 9, 15, 22, 23]) t.after[cell] = 1;
    t.steps[last].after = clone(t.after);
  });

  // Remainder count, cells, conclusions and whole-clue count mismatches.
  reject('remainder bound value mismatch', (p, t) => {
    p.root.steps[last].bound.value -= 1;
    syncStep(p, t, last);
  });
  reject('remainder conclusion missing', (p, t) => {
    p.root.steps[last].conclusions.pop();
    syncStep(p, t, last);
  });
  reject('remainder conclusion not mine', (p, t) => {
    p.root.steps[last].conclusions[0].val = 0;
    syncStep(p, t, last);
  });
  reject('remainder cells miss target', (p, t) => {
    const step = p.root.steps[last];
    step.bound.cells = step.bound.cells.map(cell => cell === p.target.cell ? 9 : cell)
      .sort((a, b) => a - b);
    step.conclusions = step.conclusions.map(item =>
      item.cell === p.target.cell ? { cell: 9, val: 1 } : item);
    syncStep(p, t, last);
  });
  reject('whole clue count mismatch', (p, t) => {
    const basePremise = t.steps[last].premises[0];
    basePremise.source.value -= 1;
    basePremise.fact.value -= 1;
  });
  reject('unused intermediate sum step', (p, t) => {
    const step = p.root.steps[last];
    step.rule.from[1] = { kind: 'clue', cell: 3, side: 'max' };
    syncStep(p, t, last);
    t.steps[last].premises[1] = clone(t.steps[0].premises[1]);
    t.steps[last].reads = [
      { cell: 8, val: -1 }, { cell: 9, val: -1 }, { cell: 10, val: -1 },
      { cell: 15, val: -1 }, { cell: 17, val: -1 }, { cell: 22, val: -1 },
      { cell: 23, val: -1 }, { cell: 24, val: -1 },
    ];
  });
  reject('hidden derive step', (p, t) => {
    p.root.steps[0].rule.type = 'remainder';
    syncStep(p, t, 0);
  });
  reject('sum step conclusions', (p, t) => {
    p.root.steps[0].conclusions = [{ cell: 8, val: 1 }];
    syncStep(p, t, 0);
  });

  // Removing one key source must break recognition (read-chain check).
  reject('missing whole clue source', p => {
    p.clues = p.clues.filter(clue => clue.cell !== caseInfo.view.analysis.whole.clueCell);
  });
  for (const group of caseInfo.view.analysis.groups) {
    reject(`missing clue source ${group.clueCell}`, p => {
      p.clues = p.clues.filter(clue => clue.cell !== group.clueCell);
    });
    reject(`altered trace source for clue ${group.clueCell}`, (p, t) => {
      for (const entry of t.steps)
        for (const premise of entry.premises)
          if (premise.ref.kind === 'clue' && premise.ref.cell === group.clueCell)
            premise.source.value += 1;
    });
  }
  if (caseInfo.view.analysis.sumSteps.length > 1) {
    const intermediate = caseInfo.view.analysis.sumSteps[1];
    reject('intermediate bound trace fact altered', (p, t) => {
      const index = intermediate.index;
      t.steps[index].facts[0].content.value += 1;
    });
    reject('intermediate bound cells altered', (p, t) => {
      const index = intermediate.index;
      p.root.steps[index].bound.cells = p.root.steps[index].bound.cells.slice(0, -1);
      syncStep(p, t, index);
    });
  }
  return refused;
}

function buildCapacityCase(groups) {
  const N = 3, rows = ['...', '.8.', '...'];
  const facts = Array.from(Core.parseRows(N, rows, false));
  const groupCells = groups.flatMap(group => group);
  const restCells = Array.from({ length: N * N }, (_, cell) => cell)
    .filter(cell => cell !== 4 && !groupCells.includes(cell));
  const sumFrom = groups.map(cells => ({ kind: 'capacity', cells: cells.slice() }));
  const steps = [];
  if (sumFrom.length > 1 || groups.length > 1) {
    steps.push({
      kind: 'bound', id: 1,
      bound: { cells: groupCells.slice().sort((a, b) => a - b), side: 'max', value: groupCells.length },
      rule: { type: 'sum', from: sumFrom },
    });
  } else {
    steps.push({
      kind: 'bound', id: 1,
      bound: { cells: groupCells.slice(), side: 'max', value: groupCells.length },
      rule: { type: 'sum', from: sumFrom },
    });
  }
  const boundRef = { kind: 'bound', id: 1 };
  steps.push({
    kind: 'bound', id: 2,
    bound: { cells: restCells.slice(), side: 'min', value: restCells.length },
    rule: { type: 'remainder', from: [{ kind: 'clue', cell: 4, side: 'min' }, boundRef] },
    conclusions: restCells.map(cell => ({ cell, val: 1 })),
  });
  const proof = {
    version: 1, mode: 'direct', N, rows, facts,
    clues: [{ cell: 4, value: 8 }],
    conn: false, outside: false, quad: false, triple: false,
    multi: false, domino: false, total: null,
    target: { cell: 8, value: 1 },
    root: { direct: true, assume: null, steps },
  };
  const input = {
    N, rows, target: { cell: 8, value: 1 },
    evidence: [{ kind: 'clue', cell: 4, value: 8 }],
  };
  return { proof, input };
}

function assertCapacityBoundary() {
  const cases = [
    { label: 'capacity 1 group', groups: [[0, 1]], expectedGroups: 1 },
    { label: 'capacity 4 groups', groups: [[0], [1], [2], [3]], expectedGroups: 4 },
  ];
  const out = [];
  for (const item of cases) {
    const { proof, input } = buildCapacityCase(item.groups);
    const verified = Prover.verifyProof(clone(proof));
    assert.equal(verified.ok, true, item.label + ' public verify: ' + verified.errors.join('; '));
    const view = RelayView.render(clone(proof), clone(verified.trace), { input: clone(input) });
    assert(view, item.label + ' View must render');
    assert.equal(view.analysis.kind, 'mine-fill');
    assert.equal(view.analysis.groups.length, item.expectedGroups,
      item.label + ' variable group count');
    assert.equal(view.analysis.groups.every(group =>
      group.kind === 'capacity' && group.exact === false), true,
      item.label + ' max-only groups');
    const text = Prover.renderProofText(clone(proof), clone(input));
    const html = Prover.renderProofHtml(clone(proof), clone(input));
    assert.equal(text, view.text);
    assert.equal(html, view.html);
    assert.match(text, /至多有/);
    assert.doesNotMatch(text, /恰有/, item.label + ' max facts must not say exact');
    assert.doesNotMatch(plain(text), BANNED);
    assert.doesNotMatch(plain(text), FORMULA);
    assert.doesNotMatch(plain(html), BANNED);
    assert.doesNotMatch(plain(html), FORMULA);
    assert.match(plain(view.cards[0].title), /A是雷/);
    const badProof = clone(proof), badTrace = clone(verified.trace);
    const badStep = badProof.root.steps[0];
    badStep.rule.from[0].cells = [4, ...badStep.rule.from[0].cells.slice(1)];
    badTrace.steps[0].step = clone(badStep);
    badTrace.steps[0].refs = clone(badStep.rule.from);
    badTrace.steps[0].premises[0].ref = clone(badStep.rule.from[0]);
    badTrace.steps[0].premises[0].fact.cells = clone(badStep.rule.from[0].cells);
    assert.equal(RelayView.render(badProof, badTrace), null,
      item.label + ' capacity group must contain only unknown cells');
    out.push({
      label: item.label, groups: view.analysis.groups.length,
      title: plain(view.cards[0].title), textLength: text.length,
    });
  }
  return out;
}

function assertOldRelayUnchanged() {
  const original = OldRelaySupport.proveDefault();
  const promoted = OldRelaySupport.provePromoted();
  const plainTitle = card => plain(card.title);
  assert.deepEqual(original.view.cards.map(plainTitle),
    Array.from(OldRelaySupport.CASES.original.expected.titles));
  assert.deepEqual(promoted.view.cards.map(plainTitle),
    Array.from(OldRelaySupport.CASES.promoted.expected.titles));
  assert.equal(original.view.cards.length, 3);
  assert.equal(promoted.view.cards.length, 3);
  assert.equal(RelayView.analyze(clone(original.proof), clone(original.checked.trace)).kind,
    undefined, 'old relay analysis keeps its legacy shape');
  assert.equal(RelayView.analyze(clone(promoted.proof), clone(promoted.checked.trace)).kind,
    undefined, 'old relay promoted analysis keeps its legacy shape');
  const originalInput = OldRelaySupport.publicInput(OldRelaySupport.CASES.original);
  assert.equal(Prover.renderProofText(clone(original.proof), clone(originalInput)),
    original.text, 'old relay public Text with valid input stays unchanged');
  assert.equal(Prover.renderProofHtml(clone(original.proof), clone(originalInput)),
    original.html, 'old relay public HTML with valid input stays unchanged');
  const badInput = clone(originalInput);
  badInput.target.value = 1 - badInput.target.value;
  expectBindingError('old relay bad input',
    () => Prover.renderProofText(clone(original.proof), clone(badInput)),
    /证明目标与原始输入不一致/);
  // The legacy relay keeps accepting its whole-board rule markers in input.
  const globalProof = clone(original.proof);
  globalProof.conn = true;
  const globalInput = clone(originalInput);
  globalInput.evidence.push({ kind: 'conn' });
  assert.equal(Prover.renderProofText(clone(globalProof), clone(globalInput)),
    original.text, 'old relay global-rule input remains accepted');
  return {
    originalTitles: original.view.cards.map(plainTitle),
    promotedTitles: promoted.view.cards.map(plainTitle),
    originalTextLength: original.text.length,
    promotedTextLength: promoted.text.length,
  };
}

function main() {
  const started = Date.now();
  const originalInput = readFixture(ORIGINAL_FIXTURE, ORIGINAL_HASH);
  const promotedInput = readFixture(PROMOTED_FIXTURE, PROMOTED_HASH);

  const original = proveCase('original', originalInput, {
    ruleTypes: ['sum', 'remainder'],
    title: '蓝区全是雷，A是雷',
    patterns: [
      /线索\s*②的读数是 6，周围没有已知旗，未翻开的 8 格要放 6 颗雷/,
      /这 8 格分成紫区、橙区和蓝区/,
      /线索\s*③的读数是 4，周围已有 3 颗已知旗，未翻开的紫区恰有 1 颗雷/,
      /线索\s*①的读数是 2，周围已有 1 颗已知旗，未翻开的橙区恰有 1 颗雷/,
      /剩下的蓝区必须全部放雷，才够线索\s*②的 6 颗雷/,
      /所以蓝区全是雷，绿框 A 是雷/,
    ],
    captionPatterns: [
      /紫区恰有 1 颗雷（线索\s*③）/,
      /橙区恰有 1 颗雷（线索\s*①）/,
      /蓝区：剩下的 4 格必须全是雷/,
      /⚑ 是盘面已知旗；黄框的雷是本卡推出的结论；绿框是目标格/,
    ],
  });
  assert.deepEqual(original.view.analysis.groups.map(group => ({
    clue: group.clueCell, cells: group.cells, value: group.value,
    exact: group.exact, color: group.color,
  })), [
    { clue: 25, cells: [17, 24], value: 1, exact: true, color: 'violet' },
    { clue: 3, cells: [9, 10], value: 1, exact: true, color: 'orange' },
  ]);
  assert.deepEqual(original.view.analysis.rest.cells, [8, 15, 22, 23]);
  assert.equal(original.view.analysis.rest.color, 'blue');
  assert.deepEqual(original.view.analysis.sumSteps.map(step => ({
    id: step.id, cells: step.cells, value: step.value, side: step.side,
  })), [{ id: 1, cells: [9, 10, 17, 24], value: 2, side: 'max' }]);
  assert.deepEqual(original.view.analysis.whole.cells,
    [8, 9, 10, 15, 17, 22, 23, 24]);
  assert.equal(original.view.analysis.whole.clueCell, 16);
  assert.equal(original.view.analysis.whole.value, 6);
  for (const color of ['wr-violet', 'wr-orange', 'wr-blue'])
    assert.match(original.html, new RegExp(color), 'original HTML color ' + color);

  const promoted = proveCase('promoted', promotedInput, {
    ruleTypes: ['sum', 'sum', 'remainder'],
    title: '蓝区全是雷，A是雷',
    patterns: [
      /线索\s*④的读数是 5，周围没有已知旗，未翻开的 8 格要放 5 颗雷/,
      /这 8 格分成紫区、橙区、粉区和蓝区/,
      /线索\s*③的读数是 2，周围已有 1 颗已知旗，未翻开的紫区恰有 1 颗雷/,
      /线索\s*②的读数是 2，周围已有 1 颗已知旗，未翻开的橙区恰有 1 颗雷/,
      /线索\s*①的读数是 2，周围已有 1 颗已知旗，未翻开的粉区恰有 1 颗雷/,
      /剩下的蓝区必须全部放雷，才够线索\s*④的 5 颗雷/,
      /所以蓝区全是雷，绿框 A 是雷/,
    ],
    captionPatterns: [
      /紫区恰有 1 颗雷（线索\s*③）/,
      /橙区恰有 1 颗雷（线索\s*②）/,
      /粉区恰有 1 颗雷（线索\s*①）/,
      /蓝区：剩下的 2 格必须全是雷/,
      /⚑ 是盘面已知旗；黄框的雷是本卡推出的结论；绿框是目标格/,
    ],
  });
  assert.deepEqual(promoted.view.analysis.groups.map(group => ({
    clue: group.clueCell, cells: group.cells, value: group.value,
    exact: group.exact, color: group.color,
  })), [
    { clue: 33, cells: [26, 34], value: 1, exact: true, color: 'violet' },
    { clue: 21, cells: [20, 28], value: 1, exact: true, color: 'orange' },
    { clue: 10, cells: [18, 19], value: 1, exact: true, color: 'rose' },
  ]);
  assert.deepEqual(promoted.view.analysis.rest.cells, [35, 36]);
  assert.equal(promoted.view.analysis.rest.color, 'blue');
  assert.deepEqual(promoted.view.analysis.sumSteps.map(step => ({
    id: step.id, cells: step.cells, value: step.value, side: step.side,
  })), [
    { id: 1, cells: [18, 19, 20, 28], value: 2, side: 'max' },
    { id: 2, cells: [18, 19, 20, 26, 28, 34], value: 3, side: 'max' },
  ]);
  assert.deepEqual(promoted.view.analysis.sumSteps[1].from,
    [{ kind: 'clue', cell: 33, side: 'max' }, { kind: 'bound', id: 1 }],
    'second sum must actually read the intermediate bound');
  assert.equal(promoted.view.analysis.usedSteps.length, 2);
  assert.deepEqual(promoted.view.analysis.whole.cells,
    [18, 19, 20, 26, 28, 34, 35, 36]);
  assert.equal(promoted.view.analysis.whole.clueCell, 27);
  assert.equal(promoted.view.analysis.whole.value, 5);
  for (const color of ['wr-violet', 'wr-orange', 'wr-rose', 'wr-blue'])
    assert.match(promoted.html, new RegExp(color), 'promoted HTML color ' + color);

  const originalNecessity = assertAllSourcesNecessary('original', originalInput);
  const promotedNecessity = assertAllSourcesNecessary('promoted', promotedInput);

  const originalRefused = assertStructuralRejections(original);
  const promotedRefused = assertStructuralRejections(promoted);
  assertBindingRejections('original', original);
  assertBindingRejections('promoted', promoted);

  const capacityBoundary = assertCapacityBoundary();
  const oldRelay = assertOldRelayUnchanged();

  const summary = {
    schemaVersion: 1,
    command: 'node hint-tool/test_v_mine_fill_view.js',
    passed: true,
    elapsedMs: Date.now() - started,
    fixtures: {
      original: { path: ORIGINAL_FIXTURE, sha256: ORIGINAL_HASH },
      promoted: { path: PROMOTED_FIXTURE, sha256: PROMOTED_HASH },
    },
    original: {
      proofStepTypes: original.proof.root.steps.map(step => step.rule.type),
      groups: original.view.analysis.groups.length,
      sumSteps: original.view.analysis.sumSteps.length,
      textLength: original.text.length,
      htmlLength: original.html.length,
      title: plain(original.view.cards[0].title),
      necessity: originalNecessity,
      structuralRejected: originalRefused,
    },
    promoted: {
      proofStepTypes: promoted.proof.root.steps.map(step => step.rule.type),
      groups: promoted.view.analysis.groups.length,
      sumSteps: promoted.view.analysis.sumSteps.length,
      textLength: promoted.text.length,
      htmlLength: promoted.html.length,
      title: plain(promoted.view.cards[0].title),
      necessity: promotedNecessity,
      structuralRejected: promotedRefused,
    },
    capacityBoundary,
    oldRelay,
  };
  console.log('PASS v-mine-fill-view: original/promoted public search+replay+new View, rejection guards, capacity max wording, old relay regression');
  console.log(JSON.stringify(summary, null, 2));
}

main();
