'use strict';

// Narrow acceptance for the [W] forced-enumeration preference.
// Run: node hint-tool/test_force_enumeration.js

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const P = require('./prover.js');
const Audit = require('./scan_proof_audit.js');
const Core = require('./proof_core.js');
const Wall = require('./proof_wall_enumeration_view.js');

const sha = value => crypto.createHash('sha256').update(value).digest('hex');
const clone = value => structuredClone(value);
const typeOf = proof => (proof.root?.steps || []).map(step => step.rule?.type || step.op || step.kind);
const keyOf = list => list.map(item => `${item.cell}:${item.val}`).sort().join(',');
const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
const claimCount = (value, seen = new Set()) => {
  if (!value || typeof value !== 'object' || seen.has(value)) return 0;
  seen.add(value);
  let count = Array.isArray(value.claims) ? value.claims.length : 0;
  for (const [key, child] of Object.entries(value)) {
    if (key === 'claims') continue;
    count += claimCount(child, seen);
  }
  return count;
};

const UI_PREFS_OFF = Object.freeze({
  avoidRefutation: true, avoidArithmetic: true, avoidCases: true,
  avoidImplications: true, avoidAttention: true, excludeMisc: false,
  forceRefutation: false, forceEnumeration: false,
});
const UI_PREFS_ON = Object.freeze({ ...UI_PREFS_OFF, forceEnumeration: true });

const fixtures = {
  A: {
    input: {
      N: 5, rows: ['....?', '....a', '.....', '.c...', '.2...'],
      target: { cell: 10, value: 1 },
      evidence: [{ kind: 'clue', cell: 16, value: 13 }, { kind: 'clue', cell: 21, value: 2 }],
      wall: true,
    },
    defaultType: 'wall-unit',
  },
  B: {
    input: {
      N: 5, rows: ['.2...', '.....', '.i...', '.....', '.....'],
      target: { cell: 16, value: 1 },
      evidence: [{ kind: 'clue', cell: 1, value: 2 }, { kind: 'clue', cell: 11, value: 33 }],
      wall: true,
    },
    defaultType: 'wall-unit',
  },
  B0: {
    input: {
      N: 5, rows: ['.2...', '.....', '.i...', '.....', '.....'],
      target: { cell: 0, value: 0 },
      evidence: [{ kind: 'clue', cell: 1, value: 2 }, { kind: 'clue', cell: 11, value: 33 }],
      wall: true,
    },
    defaultType: 'wall-unit',
  },
  flag6: {
    input: {
      N: 6, rows: ['......', '...b..', '...bFF', '...jk?', '.jkF5F', '?F?FFF'],
      target: { cell: 4, value: 0 },
      evidence: [{ kind: 'clue', cell: 9, value: 12 }, { kind: 'clue', cell: 15, value: 12 }],
      wall: true,
    },
    defaultType: 'wall-unit',
  },
};

// Default OFF semantics captured from the reviewed W candidate snapshot
// (f78 + dsh-w-readable-card2.patch) before adding the toggle.
const OFF_GOLDEN = {
  A: {
    root: 'bc2117ff8d744bdf6672ce88178ac56acaea94881bc9a7f5e975ddb2e74dfae7',
    target: '00538bad59fc228094484806c0793cd04338c33df74c1683d5fb6cc0972f98b9',
    txt: '7b9bd38d3ef1969c384f18c7246a7a8370bbee5230a418f673f9096b9f422080',
    html: 'd4bbb9f6adb312cfd6813aa8697ad42c3a4cb85d57930b48b6ece4028a7685db',
  },
  B: {
    root: 'decfa20ec2aceda4df73139527562cc0fe3dd399e8865305c3ab87fbb6dc1765',
    target: 'bb9373485b73b17a3652ff4886b3a1e01bb9cca5ae90b2ba5a2cbb317179068e',
    txt: '0269902436858728b188e63cdc8b7a888d9a96cf9d1064fb8a8d953e45d5e36e',
    html: 'afc2bae35f88f4ca729ea2bef8f08945d4e7871cecd7d8870d42c3df1e9c8b4d',
  },
  B0: {
    root: 'cf74888c1dcc40667f8bfd318a1d4b6d985366bc73a284ff61d9c45a77bec9c9',
    target: 'fa67f3df4bc6f2144c5dc5b199350c3a8a458c5a1a39822b8a5b9475a16aa663',
    txt: 'c7188aeb23dc64b4ea6a4b09a6f89b0a890b045b5e6952cfebd9bb858ee02c61',
    html: 'd44569b8c065634db9b65d9c7b47d4632d85c4ea40837a8f698dc3a51a8dfc77',
  },
  flag6: {
    root: '82bbf55a4f96bf369db4420296ac9e5e68be18ca195db83697e12effec166bae',
    target: '1cb15039605801b73ef7b971f24e741c8f9134a8ad8a93e5298c22d2748ddbe6',
    txt: '8ef65430bcb83a76242eb2b5f0d9e3e6f095cb6840708ad9de50fd5c7e5bcdaa',
    html: '1fc8435c3f89faaf9dbec0e1922e1805f41eb05ed3ddb88f5f2a0b5d478312c7',
  },
};

// 1. OFF represents the original default for every representative hint.
for (const [name, fixture] of Object.entries(fixtures)) {
  const input = fixture.input;
  const raw = P.proveHint(clone(input));
  const off = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_OFF } });
  assert.equal(raw.ok, true, `${name}: default no-options proof succeeds`);
  assert.equal(off.ok, true, `${name}: OFF UI preferences proof succeeds`);
  assert.deepEqual(raw.proof.target, off.proof.target, `${name}: OFF keeps target`);
  assert.equal(JSON.stringify(raw.proof.root), JSON.stringify(off.proof.root), `${name}: OFF keeps proof choice`);
  assert.deepEqual(typeOf(off.proof), [fixture.defaultType], `${name}: OFF keeps default method`);
  const inputClone = clone(input);
  const txt = P.renderProofText(off.proof, inputClone);
  const html = P.renderProofHtml(off.proof, inputClone);
  assert.equal(sha(JSON.stringify(off.proof.root)), OFF_GOLDEN[name].root, `${name}: OFF root matches W candidate`);
  assert.equal(sha(JSON.stringify(off.proof.target)), OFF_GOLDEN[name].target, `${name}: OFF target matches W candidate`);
  assert.equal(sha(txt), OFF_GOLDEN[name].txt, `${name}: OFF text matches W candidate`);
  assert.equal(sha(html), OFF_GOLDEN[name].html, `${name}: OFF html matches W candidate`);
  assert.equal(off.proof.selection.preferences.forceEnumeration, false, `${name}: OFF preference saved as false`);
}

// 2. ON selects the complete readable small enumeration for A, B and B0.
for (const name of ['A', 'B', 'B0']) {
  const input = fixtures[name].input;
  const off = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_OFF } });
  const on = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_ON } });
  assert.equal(on.ok, true, `${name}: ON proof succeeds`);
  assert.deepEqual(on.alternatives, [], `${name}: forced mode offers no non-enumeration fallback`);
  assert.deepEqual(on.proof.target, input.target, `${name}: ON keeps original target`);
  assert.deepEqual(on.proof.rows, input.rows, `${name}: ON keeps board rows`);
  assert.deepEqual(on.proof.clues, input.evidence.map(({ cell, value }) => ({ cell, value })),
    `${name}: ON keeps original minimal clues`);
  assert.equal(on.proof.total, null, `${name}: ON adds no total`);
  assert.deepEqual(on.proof.facts, off.proof.facts, `${name}: ON keeps parsed board facts`);
  assert.equal(on.proof.version, 1, `${name}: v1 wall certificate`);
  assert.equal(on.proof.mode, 'direct', `${name}: direct certificate`);
  assert.equal(on.proof.wall, true, `${name}: [W] certificate`);
  assert.deepEqual(Object.keys(on.proof.root).sort(), ['assume', 'direct', 'steps'],
    `${name}: single direct root only`);
  assert.equal(on.proof.root.assume, null);
  assert.equal(on.proof.root.direct, true);
  assert.equal(on.proof.root.steps.length, 1, `${name}: single wall-unit step`);
  const step = on.proof.root.steps[0];
  assert.deepEqual(Object.keys(step).sort(), ['conclusions', 'kind', 'rule'], `${name}: no extra step fields or claims`);
  assert.deepEqual(Object.keys(step.rule).sort(), ['cells', 'type'], `${name}: plain wall-unit rule`);
  assert.equal(step.kind, 'derive');
  assert.equal(step.rule.type, 'wall-unit');
  assert.equal(step.rule.cells.length, 2);
  assert.equal(new Set(step.rule.cells).size, 2);
  assert.equal(on.proof.selection.preferences.forceEnumeration, true, `${name}: ON preference recorded`);
  assert.equal(on.proof.selection.preferences.forceRefutation, false, `${name}: ON clears conflicting forceRefutation`);
  for (const key of ['avoidRefutation', 'avoidArithmetic', 'avoidCases', 'avoidImplications', 'avoidAttention'])
    assert.equal(on.proof.selection.preferences[key], true, `${name}: ON does not disable ${key}`);
  if (name === 'A' || name === 'B')
    assert.deepEqual(on.proof.root, off.proof.root, `${name}: already-enumerated default keeps the same proof`);

  const checked = P.verifyProof(on.proof);
  assert.equal(checked.ok, true, `${name}: public Certificate verifies`);
  const trace = checked.trace;
  assert.equal(trace.steps.length, 1, `${name}: trace covers the single selected step`);
  assert.equal(trace.children?.length || 0, 0, `${name}: no hidden trace children`);
  assert.deepEqual(trace.imports, [], `${name}: no extra imports`);
  assert.deepEqual(trace.assumptions, [], `${name}: no assumptions`);
  assert.deepEqual(trace.target, on.proof.target, `${name}: trace keeps target`);
  assert.equal(trace.steps[0].children.length, 0, `${name}: no step children`);
  assert.deepEqual(trace.steps[0].step.conclusions, step.conclusions, `${name}: trace covers all conclusions`);
  assert.deepEqual(trace.steps[0].step.rule, step.rule, `${name}: trace covers the rule`);
  assert.equal(claimCount(on.proof), 0, `${name}: proof carries zero claims`);
  assert.equal(claimCount(trace), 0, `${name}: trace carries zero claims`);

  const before = Array.from(Core.parseRows(input.N, input.rows, true));
  assert.deepEqual(Array.from(on.proof.facts), before, `${name}: before is the initial parsed wall state`);
  const inspected = Core.inspectWall({ N: input.N, wall: true, clues: on.proof.clues }, before, step.rule);
  assert(inspected && inspected.layouts.every(layout => layout.masks.length), `${name}: certificate recomputes`);
  const fullConclusions = Core.wallConclusions(before, inspected.layouts);
  assert.equal(keyOf(step.conclusions), keyOf(fullConclusions), `${name}: all root conclusions are present`);

  const analysis = Wall.inspect(on.proof, before, step);
  assert(analysis, `${name}: complete WallEnumeration View exists`);
  assert.equal(analysis.mode, 'compact-window-min-gap', `${name}: readable compact view`);
  assert.equal(analysis.models.length, 2, `${name}: exactly two final complete schemes`);
  assert.equal(keyOf(analysis.conclusions), keyOf(step.conclusions), `${name}: View covers all conclusions`);
  assert.deepEqual(analysis.target, on.proof.target, `${name}: View keeps original target`);
  assert.equal(analysis.evidence.length, 2, `${name}: View uses only authorized clues`);
  for (const item of analysis.evidence) {
    assert.equal(item.kind, 'clue');
    assert(on.proof.clues.some(clue => clue.cell === item.cell && clue.value === item.value),
      `${name}: View clue is in minimal evidence`);
  }
  for (const cell of step.rule.cells)
    assert(analysis.evidence.some(item => item.cell === cell), `${name}: View covers rule clues`);
  for (const model of analysis.models) {
    for (const item of fullConclusions) {
      const holds = item.val === Core.MINE
        ? model.fullMines.includes(item.cell)
        : !model.fullMines.includes(item.cell);
      assert.equal(holds, true, `${name}: every final scheme satisfies every conclusion`);
    }
  }

  const rendered = Wall.render(on.proof, before, { ...step, kind: 'derive' }, { first: 1 });
  assert.equal(rendered.cards.length, 3, `${name}: three real writer cards`);
  const publicText = P.renderProofText(on.proof, clone(input));
  const publicHtml = P.renderProofHtml(on.proof, clone(input));
  assert.equal(publicText, rendered.text, `${name}: public text is the View text`);
  assert.equal((publicHtml.match(/data-proof-number="/g) || []).length, 3, `${name}: public HTML has three writer cards`);
  assert.equal(rendered.cards.every(card => stripHtml(card.title).length > 0 && card.text.length > 0), true,
    `${name}: every card has a title and body`);
  assert.equal(rendered.cards[2].text.includes(`完整方案只有下面${analysis.models.length}种`), true,
    `${name}: final card lists all complete schemes`);
  assert.equal(rendered.cards[2].text.includes('在每种完整方案里都是'), true,
    `${name}: final card checks the conclusions across all schemes`);
  if (name === 'A') {
    assert.equal(sha(publicText), '7b9bd38d3ef1969c384f18c7246a7a8370bbee5230a418f673f9096b9f422080',
      'A: ON public text equals reviewed W candidate text');
    assert.equal(sha(publicHtml), 'd4bbb9f6adb312cfd6813aa8697ad42c3a4cb85d57930b48b6ece4028a7685db',
      'A: ON public HTML equals reviewed W candidate HTML');
  }
  if (name === 'B') {
    assert.equal(sha(publicText), '0269902436858728b188e63cdc8b7a888d9a96cf9d1064fb8a8d953e45d5e36e',
      'B: ON public text equals reviewed W candidate text');
    assert.equal(sha(publicHtml), 'afc2bae35f88f4ca729ea2bef8f08945d4e7871cecd7d8870d42c3df1e9c8b4d',
      'B: ON public HTML equals reviewed W candidate HTML');
  }

  const audit = Audit.auditProof(input, on);
  assert.equal(audit.classification, 'small-enumeration-candidate',
    `${name}: Audit keeps small enumeration in its own class`);
  assert.notEqual(audit.classification, 'verified-simple-candidate');
  assert.equal(audit.renderedCardCount, 3, `${name}: Audit measures three cards`);
  assert.equal(audit.needsHumanReview, true, `${name}: review flag remains`);
  assert.deepEqual(audit.unmet, [], `${name}: no unmet avoidance preference`);
  assert(audit.flags.includes('explicit-small-enumeration'), `${name}: explicit small enumeration flag`);
}

// 3. B0 keeps its readable wall-unit enumeration in OFF and ON: the truthful
// arithmetic trait of the old overlap card ranks the clean enumeration first.
{
  const input = fixtures.B0.input;
  const off = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_OFF } });
  const on = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_ON } });
  const offStep = off.proof.root.steps[0];
  assert.equal(offStep.rule.type, 'wall-unit', 'B0 OFF selects the readable wall-unit enumeration');
  const offAnalysis = Wall.inspect(off.proof, Array.from(off.proof.facts), offStep);
  assert(offAnalysis, 'B0 OFF has the complete WallEnumeration View');
  assert.equal(offAnalysis.mode, 'compact-window-min-gap');
  assert.deepEqual(on.proof.target, off.proof.target, 'B0 OFF/ON keep the same target');
  assert.deepEqual(on.proof.clues, off.proof.clues, 'B0 OFF/ON keep the same minimal clues');
  assert.deepEqual(on.proof.facts, off.proof.facts, 'B0 OFF/ON keep the same facts');
  assert.deepEqual(on.proof.root, off.proof.root, 'B0 ON keeps the same readable enumeration');
  assert.equal(on.proof.root.steps[0].rule.type, 'wall-unit');
  assert.equal(Wall.inspect(on.proof, Array.from(on.proof.facts), on.proof.root.steps[0])?.mode,
    'compact-window-min-gap');
}

// 4. Unsupported real W hint returns an explicit failure, never a fallback.
{
  const input = fixtures.flag6.input;
  const on = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_ON } });
  assert.equal(on.ok, false, 'flag6 ON fails explicitly');
  assert.match(on.error, /^当前提示尚不支持该证法/, 'flag6 ON reports unsupported method');
  assert.equal('proof' in on, false, 'flag6 ON returns no proof');
  assert.equal('alternatives' in on, false, 'flag6 ON returns no fallback alternatives');
  const loose = P.proveHint(clone(input), { alternatives: true, preferences: {
    avoidRefutation: false, avoidCases: false, avoidArithmetic: false,
    forceEnumeration: true, forceRefutation: false,
  } });
  assert.equal(loose.ok, false, 'flag6 ON still fails with avoidance preferences off');
  assert.match(loose.error, /当前提示尚不支持该证法/);
}

// 5. Non-W hints keep their hint/proof when the [W] switch is ON.
{
  const nonWallFixtures = [
    {
      name: 'nonW-quad',
      input: {
        N: 5, rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
        evidence: [{ kind: 'quad' }, ...[
          [21, 2], [9, 4], [5, 3], [11, 6],
        ].map(([cell, value]) => ({ kind: 'clue', cell, value }))],
        target: { cell: 1, value: 0 },
      },
    },
    {
      name: 'nonW-conn',
      input: {
        N: 8, rows: ['........', '3...3.FF', '....3.42', '....3.?0', '......?1', '......F2', '.....4F?', '........'],
        evidence: [{ kind: 'clue', cell: 12, value: 3 }, { kind: 'clue', cell: 28, value: 3 }, { kind: 'conn' }],
        target: { cell: 19, value: 0 },
      },
    },
  ];
  for (const { name, input } of nonWallFixtures) {
    const off = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_OFF } });
    const on = P.proveHint(clone(input), { alternatives: true, preferences: { ...UI_PREFS_ON } });
    assert.equal(off.ok, true, `${name}: OFF proves`);
    assert.equal(on.ok, true, `${name}: ON proves`);
    assert.deepEqual(on.proof.target, off.proof.target, `${name}: ON keeps target`);
    assert.deepEqual(on.proof.root, off.proof.root, `${name}: ON keeps proof choice`);
    assert.equal(on.method, off.method, `${name}: ON keeps method`);
    assert.equal(P.renderProofText(on.proof, clone(input)), P.renderProofText(off.proof, clone(input)),
      `${name}: ON keeps public text`);
    assert.equal(P.renderProofHtml(on.proof, clone(input)), P.renderProofHtml(off.proof, clone(input)),
      `${name}: ON keeps public HTML`);
    for (const key of ['avoidRefutation', 'avoidArithmetic', 'avoidCases', 'avoidImplications', 'avoidAttention'])
      assert.equal(on.proof.selection.preferences[key], true, `${name}: ON does not disable ${key}`);
  }
}

// 6. Backend normalization: forceEnumeration and forceRefutation are exclusive.
{
  const { input } = fixtures.A;
  const both = P.proveHint(clone(input), { alternatives: true, preferences: {
    ...UI_PREFS_ON, forceRefutation: true, avoidRefutation: true,
  } });
  assert.equal(both.ok, true, 'both flags true is deterministic');
  assert.equal(both.proof.root.steps[0].rule.type, 'wall-unit', 'forceEnumeration wins deterministic conflict');
  assert.equal(both.proof.selection.preferences.forceEnumeration, true);
  assert.equal(both.proof.selection.preferences.forceRefutation, false);
  assert.equal(both.proof.selection.preferences.avoidRefutation, true,
    'forceEnumeration does not disable avoidRefutation');

  const refInput = {
    N: 5, rows: ['F....', '3...4', '.6...', '.....', '.2?..'],
    evidence: [{ kind: 'quad' }, ...[
      [21, 2], [9, 4], [5, 3], [11, 6],
    ].map(([cell, value]) => ({ kind: 'clue', cell, value }))],
    target: { cell: 1, value: 0 },
  };
  const forcedRef = P.proveHint(clone(refInput), { alternatives: true, preferences: {
    ...UI_PREFS_OFF, forceRefutation: true, forceEnumeration: false, avoidRefutation: true,
  } });
  assert.equal(forcedRef.ok, true, 'forceRefutation alone still succeeds');
  assert.equal(forcedRef.proof.mode, 'refutation', 'forceRefutation alone still forces refutation');
  assert.equal(forcedRef.proof.selection.preferences.forceRefutation, true);
  assert.equal(forcedRef.proof.selection.preferences.forceEnumeration, false);
  assert.equal(forcedRef.proof.selection.preferences.avoidRefutation, false);

  const legacyRef = P.proveHint(clone(refInput), { alternatives: true, preferences: {
    avoidRefutation: true, avoidCases: true, avoidAttention: true, forceRefutation: true,
  } });
  assert.equal(legacyRef.ok, true, 'legacy forceRefutation call succeeds');
  assert.equal(legacyRef.proof.selection.preferences.forceRefutation, true);
  assert.equal(legacyRef.proof.selection.preferences.avoidRefutation, false);
  assert.equal('forceEnumeration' in legacyRef.proof.selection.preferences, false,
    'legacy metadata without forceEnumeration is not rewritten with a new key');
}

// 7. Both real pages expose the real preference, default OFF, and mutual click clearing.
{
  const required = [
    "['forceEnumeration', '强制枚举证明（[W]）', '用少量完整方案解释[W]子结构']",
    "!['forceRefutation','forceEnumeration','excludeMisc'].includes(key)",
    "if (proofPreferences.forceEnumeration) proofPreferences.forceRefutation = false;",
    "const clear = key === 'forceEnumeration' ? ['forceRefutation']",
    "key === 'forceRefutation' ? ['forceEnumeration', 'avoidRefutation']",
    "key === 'avoidRefutation' ? ['forceRefutation']",
    "const proofPreferenceKey = '14msv-proof-preferences';",
    "options.className = 'proof-preferences'",
    "/当前提示尚不支持该证法/.test(error || '')",
  ];
  for (const file of ['index.html', 'index-friendly.html']) {
    const html = fs.readFileSync(path.join(__dirname, file), 'utf8');
    for (const needle of required)
      assert(html.includes(needle), `${file}: missing real preference wiring: ${needle}`);
    assert(html.includes('src="proof_wall_enumeration_view.js'), `${file}: View script loaded`);
    assert(html.includes('src="proof_search.js'), `${file}: Search script loaded`);
  }
}

console.log('PASS: forceEnumeration OFF default / ON A+B+B0 compact 3-card / B0 OFF==ON wall-unit enumeration / unsupported flag6 / non-W unchanged / mutex+UI wiring');
