'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');

const P = require('./prover.js');
const Audit = require('./scan_proof_audit.js');
const WallEnum = require('./proof_wall_enumeration_view.js');
const Core = require('./proof_core.js');
const Engine = require('./engine.js');

const { SAFE, MINE, UNK } = Core;
const COMPACT_MODE = 'compact-window-min-gap';
const MAX_CARD_TEXT = 600;
const MAX_PUBLIC_TEXT = 950;

const sorted = cells => cells.slice().sort((left, right) => left - right);
const sameNumbers = (left, right) =>
  left.length === right.length && left.every((value, index) => value === right[index]);
const stripHtml = value => String(value).replace(/<[^>]*>/g, '');
const countWord = count =>
  ['零', '一', '两', '三', '四', '五', '六', '七', '八'][count] || String(count);
function requiredWords(segments) {
  const counts = new Map();
  for (const length of segments)
    counts.set(length, (counts.get(length) || 0) + 1);
  const parts = [...counts].sort((a, b) => a[0] - b[0]).map(([length, count]) =>
    count === 1
      ? `一段${countWord(length)}格的雷`
      : `${countWord(count)}段各${countWord(length)}格的雷`);
  const runs = parts.join('、');
  const gaps = segments.length - 1;
  if (gaps <= 0) return runs;
  return `${runs}和${gaps === 1 ? '中间一格空' : `段间共${countWord(gaps)}格空`}`;
}

function cutArcs(ring, state) {
  const cut = ring.findIndex(cell => cell < 0 || state[cell] === SAFE);
  if (cut < 0) return [ring.slice()];
  const result = [];
  let arc = [];
  for (let step = 1; step <= ring.length; step++) {
    const cell = ring[(cut + step) % ring.length];
    if (cell >= 0 && state[cell] !== SAFE) arc.push(cell);
    else if (arc.length) {
      result.push(arc);
      arc = [];
    }
  }
  return result;
}

function listWindows(ring, arcs, length) {
  const windows = [];
  arcs.forEach((arc, arcIndex) => {
    if (arc.length < length) return;
    for (let start = 0; start + length <= arc.length; start++) {
      const cells = arc.slice(start, start + length);
      const wanted = new Set(cells);
      const mask = ring.reduce((value, cell, index) =>
        value | (cell >= 0 && wanted.has(cell) ? 1 << index : 0), 0);
      windows.push({ length, cells, mask, arcIndex, start });
    }
  });
  return windows;
}

function distinctOrders(values) {
  const counts = new Map();
  for (const value of values) counts.set(value, (counts.get(value) || 0) + 1);
  const keys = [...counts.keys()].sort((a, b) => a - b);
  const result = [], current = [];
  const visit = () => {
    if (current.length === values.length) {
      result.push(current.slice());
      return;
    }
    for (const key of keys) {
      if (!counts.get(key)) continue;
      counts.set(key, counts.get(key) - 1);
      current.push(key);
      visit();
      current.pop();
      counts.set(key, counts.get(key) + 1);
    }
  };
  visit();
  return result;
}

function maskFor(ring, cells) {
  const wanted = new Set(cells);
  return ring.reduce((value, cell, index) =>
    value | (cell >= 0 && wanted.has(cell) ? 1 << index : 0), 0);
}

function placeOrder(ring, arc, fixedMines, fixedEmpty, order) {
  const segments = [], gaps = [], mines = [];
  let position = 0;
  for (let index = 0; index < order.length; index++) {
    const length = order[index];
    const cells = arc.slice(position, position + length);
    if (cells.length !== length) return null;
    segments.push({ length, cells });
    mines.push(...cells);
    position += length;
    if (index < order.length - 1) {
      gaps.push(arc[position]);
      position++;
    }
  }
  if (position !== arc.length) return null;
  const mineSet = new Set(mines);
  const missedMines = sorted(fixedMines.filter(cell => !mineSet.has(cell)));
  const blockedSegments = segments.map((segment, index) => {
    const cells = segment.cells.filter(cell => fixedEmpty.includes(cell));
    return cells.length ? { index: index + 1, length: segment.length, cells } : null;
  }).filter(Boolean);
  const blockedCells = sorted([...new Set(
    blockedSegments.flatMap(segment => segment.cells))]);
  const status = blockedSegments.length ? 'fixed-empty'
    : missedMines.length ? 'missed-mines' : 'kept';
  return {
    order: order.slice(),
    segments: segments.map(segment => ({
      length: segment.length, cells: segment.cells.slice(),
    })),
    gapCells: gaps.slice(),
    mineCells: sorted(mines),
    mask: maskFor(ring, mines),
    status, missedMines, blockedSegments, blockedCells,
  };
}

function compactOracle(input, before, anchorCell, receiverCell) {
  const valueOf = new Map(input.evidence.map(item => [item.cell, item.value]));
  const anchorValue = valueOf.get(anchorCell);
  const receiverValue = valueOf.get(receiverCell);
  const ringA = Engine.wallRing(input.N, input.N, anchorCell);
  const ringB = Engine.wallRing(input.N, input.N, receiverCell);
  const localA = {
    clue: { cell: anchorCell, value: anchorValue }, ring: ringA,
    masks: Engine.wallDomain(ringA, anchorValue, before),
  };
  const localB = {
    clue: { cell: receiverCell, value: receiverValue }, ring: ringB,
    masks: Engine.wallDomain(ringB, receiverValue, before),
  };
  const anchorDigits = [...String(anchorValue)].map(Number);
  const receiverDigits = [...String(receiverValue)].map(Number);
  const anchorHasCut = ringA.some(cell =>
    cell < 0 || (cell >= 0 && before[cell] === SAFE));
  const anchorArcs = cutArcs(ringA, before);
  const anchorWindows = anchorDigits.length === 1
    ? listWindows(ringA, anchorArcs, anchorDigits[0]) : [];
  const shared = sorted(ringA.filter(cell =>
    cell >= 0 && before[cell] === UNK && ringB.includes(cell)));
  const required = receiverDigits.reduce((sum, length) => sum + length, 0) +
    receiverDigits.length - 1;
  const rows = anchorWindows.map(window => {
    const after = before.slice();
    const anchorSet = new Set(window.cells);
    for (const cell of shared)
      after[cell] = anchorSet.has(cell) ? MINE : SAFE;
    const sharedMines = sorted(shared.filter(cell => anchorSet.has(cell)));
    const sharedEmpty = sorted(shared.filter(cell => !anchorSet.has(cell)));
    const receiverBaseSafe = sorted(ringB.filter(cell =>
      cell >= 0 && before[cell] === SAFE));
    const fixedMines = sorted(ringB.filter(cell =>
      cell >= 0 && after[cell] === MINE));
    const fixedEmpty = sorted(ringB.filter(cell =>
      cell >= 0 && after[cell] === SAFE));
    const arcs = cutArcs(ringB, after);
    const rowMasks = sorted(Engine.wallDomain(ringB, receiverValue, after));
    if (arcs.length !== 1) {
      return {
        window, after, sharedMines, sharedEmpty, receiverBaseSafe,
        fixedMines, fixedEmpty, arcs, rowMasks, required,
        status: 'reject-multi-arc', arc: null, arcLength: null, orders: [],
        keptOrders: [],
      };
    }
    const arc = arcs[0];
    const arcLength = arc.length;
    let status, orders = [];
    if (arcLength < required) {
      status = 'short';
    } else if (arcLength > required) {
      status = 'reject-extra-space';
    } else {
      status = 'exact';
      orders = distinctOrders(receiverDigits).map(order =>
        placeOrder(ringB, arc, fixedMines, fixedEmpty, order));
      if (orders.some(order => !order)) return null;
    }
    const keptOrders = orders.filter(order => order.status === 'kept');
    return {
      window, after, sharedMines, sharedEmpty, receiverBaseSafe,
      fixedMines, fixedEmpty, arcs, arc, arcLength, required,
      status, orders, keptOrders, rowMasks,
    };
  });
  return {
    anchorCell, receiverCell, anchorValue, receiverValue,
    localA, localB, anchorDigits, receiverDigits,
    anchorHasCut, anchorArcs, anchorWindows, shared, required, rows,
  };
}

function findCompactAnchor(input, before) {
  const found = [];
  for (let index = 0; index < input.evidence.length; index++) {
    const item = input.evidence[index];
    const other = input.evidence[input.evidence.length - 1 - index];
    const data = compactOracle(input, before, item.cell, other.cell);
    const masksMatch = sameNumbers(
      sorted(data.anchorWindows.map(window => window.mask)),
      sorted(data.localA.masks));
    if (data.anchorDigits.length === 1 && data.anchorHasCut &&
        data.anchorWindows.length > 0 && data.anchorWindows.length <= 4 &&
        masksMatch) found.push(data);
  }
  return found;
}

function sameConclusionSet(left, right) {
  const key = list => list.map(item => `${item.cell}:${item.val}`).sort().join(',');
  return key(left) === key(right);
}

function syntheticInspect(input, cells) {
  const before = Array.from(Core.parseRows(input.N, input.rows, true));
  const values = new Map(input.evidence.map(item => [item.cell, item.value]));
  const locals = cells.map(cell => {
    const value = values.get(cell);
    const ring = Engine.wallRing(input.N, input.N, cell);
    return {
      clue: { cell, value }, ring,
      masks: Engine.wallDomain(ring, value, before),
    };
  });
  const joint = Core.wallPair(before, locals[0], locals[1]);
  const conclusions = joint ? Core.wallConclusions(before, joint.layouts) : [];
  const target = conclusions.length
    ? { cell: conclusions[0].cell, value: conclusions[0].val }
    : { cell: before.findIndex(value => value === UNK), value: SAFE };
  const proof = {
    N: input.N, rows: input.rows.slice(), target, wall: true,
    evidence: input.evidence.map(item => ({ ...item })),
    clues: input.evidence.map(item => ({ cell: item.cell, value: item.value })),
  };
  const step = {
    kind: 'derive',
    rule: { type: 'wall-unit', cells: cells.slice() },
    conclusions: conclusions.map(item => ({ ...item })),
  };
  return {
    before, proof, step, conclusions,
    analysis: WallEnum.inspect(proof, before, step),
  };
}

function assertNotCompact(result, label) {
  assert(!result || result.mode !== COMPACT_MODE,
    `${label}: compact mode must not accept`);
  assert(!result || result.mode !== 'visible-window-pairs',
    `${label}: old dense visible-window-pairs must not return`);
}

const cases = [
  {
    id: 'A',
    input: {
      N: 5, rows: ['....?', '....a', '.....', '.c...', '.2...'],
      target: { cell: 10, value: 1 },
      evidence: [
        { kind: 'clue', cell: 16, value: 13 },
        { kind: 'clue', cell: 21, value: 2 },
      ],
      wall: true,
    },
    conclusions: 3,
    models: 2,
  },
  {
    id: 'B',
    input: {
      N: 5, rows: ['.2...', '.....', '.i...', '.....', '.....'],
      target: { cell: 16, value: 1 },
      evidence: [
        { kind: 'clue', cell: 1, value: 2 },
        { kind: 'clue', cell: 11, value: 33 },
      ],
      wall: true,
    },
    conclusions: 6,
    models: 2,
  },
];

const evidence = {};

for (const testCase of cases) {
  const input = testCase.input;
  const result = P.proveHint(input);
  assert.equal(result.ok, true, `${testCase.id}: default no-options proveHint succeeds`);
  assert.equal(P.verifyProof(result.proof).ok, true, `${testCase.id}: proof verifies`);
  assert.equal(result.proof.root.steps.length, 1, `${testCase.id}: single root step`);
  const step = result.proof.root.steps[0];
  assert.equal(step.rule.type, 'wall-unit', `${testCase.id}: wall-unit root`);
  assert.equal(step.conclusions.length, testCase.conclusions,
    `${testCase.id}: full root conclusion count`);
  const audit = Audit.auditProof(input, result);
  assert.equal(audit.classification, 'small-enumeration-candidate',
    `${testCase.id}: audit classification`);
  assert.equal(audit.needsHumanReview, true, `${testCase.id}: human review remains`);

  const before = Array.from(result.proof.facts);
  assert.deepEqual(before, Array.from(Core.parseRows(input.N, input.rows, true)),
    `${testCase.id}: before is parsed initial wall state`);

  const analysis = WallEnum.inspect(result.proof, before, step);
  assert(analysis, `${testCase.id}: compact analysis exists`);
  assert.equal(analysis.mode, COMPACT_MODE, `${testCase.id}: compact mode`);
  assert.equal(analysis.models.length, testCase.models,
    `${testCase.id}: exact number of final complete schemes`);

  const candidates = findCompactAnchor(input, before);
  assert.equal(candidates.length, 1, `${testCase.id}: exactly one compact anchor clue`);
  const oracle = candidates[0];
  assert.equal(analysis.anchor.cell, oracle.anchorCell, `${testCase.id}: anchor cell`);
  assert.equal(analysis.receiver.cell, oracle.receiverCell, `${testCase.id}: receiver cell`);
  assert.equal(analysis.anchorLength, oracle.anchorDigits[0],
    `${testCase.id}: anchor length`);
  assert.equal(oracle.anchorWindows.length, testCase.id === 'A' ? 2 : 4,
    `${testCase.id}: anchor window count`);
  assert.deepEqual(
    analysis.anchorWindows.map(window => ({
      length: window.length, cells: sorted(window.cells), mask: window.mask,
    })).sort((a, b) => a.mask - b.mask),
    oracle.anchorWindows.map(window => ({
      length: window.length, cells: sorted(window.cells), mask: window.mask,
    })).sort((a, b) => a.mask - b.mask),
    `${testCase.id}: anchor windows match independent cuts`,
  );
  assert.deepEqual(sorted(analysis.anchorMasks), sorted(oracle.localA.masks),
    `${testCase.id}: anchor masks equal Engine.wallDomain`);
  assert.deepEqual(sorted(analysis.receiverMasks), sorted(oracle.localB.masks),
    `${testCase.id}: receiver masks equal Engine.wallDomain`);
  assert.deepEqual(analysis.shared, oracle.shared, `${testCase.id}: shared unknown cells`);

  assert.equal(analysis.rows.length, oracle.rows.length,
    `${testCase.id}: one compact row per anchor window`);
  assert.equal(oracle.rows.every(row =>
    (row.status === 'short' || row.status === 'exact') &&
    row.arcs.length === 1), true,
  `${testCase.id}: compact rows have only short or exact single-arc forms`);

  if (testCase.id === 'A') {
    assert.deepEqual(analysis.rows.map(row => row.status), ['exact', 'exact']);
    assert.deepEqual(analysis.rows.map(row => row.arcLength), [5, 5]);
    assert.deepEqual(analysis.rows.map(row => row.required), [5, 5]);
    assert.deepEqual(analysis.rows.map(row => row.orders.length), [2, 2]);
    assert.deepEqual(analysis.rows.map(row => row.keptOrders.length), [1, 1]);
    for (const row of analysis.rows) {
      const orders = row.orders.map(order => order.order.join('|')).sort();
      assert.deepEqual(orders, ['1|3', '3|1'],
        'A: exactly two distinct length orders per anchor window');
      const missed = row.orders.filter(order => order.status === 'missed-mines');
      assert.equal(missed.length, 1, 'A: one order eliminated per anchor window');
      assert.equal(missed[0].missedMines.length > 0, true,
        'A: eliminated order records the fixed mine it misses');
      const kept = row.orders.filter(order => order.status === 'kept');
      assert.equal(kept.length, 1, 'A: one kept order per anchor window');
    }
  } else {
    assert.deepEqual(analysis.rows.map(row => row.status),
      ['short', 'exact', 'exact', 'short']);
    assert.deepEqual(analysis.rows.map(row => row.arcLength), [6, 7, 7, 6]);
    assert.deepEqual(analysis.rows.map(row => row.required), [7, 7, 7, 7]);
    assert.deepEqual(analysis.rows.map(row => row.orders.length), [0, 1, 1, 0]);
    assert.deepEqual(analysis.rows.map(row => row.keptOrders.length), [0, 1, 1, 0]);
    for (const row of analysis.rows.filter(item => item.status === 'short')) {
      assert.equal(row.arcLength < row.required, true,
        'B: endpoint arc is genuinely shorter than the required run-plus-gap span');
      assert.equal(row.orders.length, 0, 'B: short row has no length orders');
    }
    for (const row of analysis.rows.filter(item => item.status === 'exact')) {
      assert.deepEqual(row.orders.map(order => order.order), [[3, 3]],
        'B: two equal-length runs produce one distinct order');
      assert.equal(row.keptOrders.length, 1, 'B: middle window keeps its one order');
    }
  }

  for (const oracleRow of oracle.rows) {
    const row = analysis.rows.find(item => item.anchorMask === oracleRow.window.mask);
    assert(row, `${testCase.id}: compact row exists for anchor window`);
    assert.deepEqual(sorted(row.anchorCells), sorted(oracleRow.window.cells));
    assert.deepEqual(row.sharedMines, oracleRow.sharedMines);
    assert.deepEqual(row.sharedEmpty, oracleRow.sharedEmpty);
    assert.deepEqual(row.receiverBaseSafe, oracleRow.receiverBaseSafe);
    assert.deepEqual(row.fixedMines, oracleRow.fixedMines);
    assert.deepEqual(row.fixedEmpty, oracleRow.fixedEmpty);
    assert.equal(row.receiverArcs.length, 1, `${testCase.id}: receiver has exactly one arc`);
    assert.deepEqual(row.receiverArcs[0], oracleRow.arc,
      `${testCase.id}: receiver arc matches independent cut`);
    assert.deepEqual(row.receiverArc, oracleRow.arc);
    assert.equal(row.arcLength, oracleRow.arcLength);
    assert.deepEqual(row.segments, oracle.receiverDigits,
      `${testCase.id}: receiver segment lengths come from the reading`);
    assert.equal(row.required, oracle.required, `${testCase.id}: minimum span checker`);
    assert.equal(row.status, oracleRow.status, `${testCase.id}: row status`);
    assert.deepEqual(sorted(row.rowMasks), oracleRow.rowMasks,
      `${testCase.id}: row masks equal Engine.wallDomain`);
    assert.equal('rawPairs' in row, false, `${testCase.id}: no hidden raw pair list`);
    assert.equal(row.orders.length, oracleRow.orders.length,
      `${testCase.id}: all distinct length orders generated`);
    for (const oracleOrder of oracleRow.orders) {
      const order = row.orders.find(item =>
        item.order.join('|') === oracleOrder.order.join('|'));
      assert(order, `${testCase.id}: order exists`);
      assert.deepEqual(order.segments, oracleOrder.segments,
        `${testCase.id}: order segment cells`);
      assert.deepEqual(order.gapCells, oracleOrder.gapCells,
        `${testCase.id}: order gap cells`);
      assert.deepEqual(order.mineCells, oracleOrder.mineCells);
      assert.equal(order.mask, oracleOrder.mask);
      assert.equal(order.status, oracleOrder.status);
      assert.deepEqual(order.missedMines, oracleOrder.missedMines);
      assert.deepEqual(order.blockedSegments, oracleOrder.blockedSegments);
      assert.deepEqual(order.blockedCells, oracleOrder.blockedCells);
      assert.deepEqual(sorted([...order.segments.flatMap(segment => segment.cells),
        ...order.gapCells]), sorted(oracleRow.arc),
      `${testCase.id}: segments plus gaps reconstruct the whole arc`);
      const segmentCells = new Set(order.segments.flatMap(segment => segment.cells));
      if (order.status === 'kept') {
        assert(oracleRow.fixedMines.every(cell => segmentCells.has(cell)),
          `${testCase.id}: kept order covers every fixed mine`);
        assert(oracleRow.fixedEmpty.every(cell => !segmentCells.has(cell)),
          `${testCase.id}: kept order avoids every fixed empty`);
        assert.deepEqual(order.missedMines, []);
        assert.deepEqual(order.blockedSegments, []);
      } else if (order.status === 'missed-mines') {
        assert.equal(order.missedMines.length > 0, true);
        assert.deepEqual(order.missedMines, sorted(oracleRow.fixedMines.filter(cell =>
          !segmentCells.has(cell))), `${testCase.id}: missed fixed mines recorded`);
      } else {
        assert.equal(order.blockedSegments.length > 0, true);
        assert.deepEqual(order.blockedCells, sorted(oracleRow.fixedEmpty.filter(cell =>
          segmentCells.has(cell))), `${testCase.id}: fixed-empty conflicts recorded`);
      }
    }
    const expectedKeptMasks = sorted(oracleRow.keptOrders.map(order => order.mask));
    assert.deepEqual(expectedKeptMasks, oracleRow.rowMasks,
      `${testCase.id}: kept orders equal the complete Engine.wallDomain`);
  }

  const joint = Core.wallPair(before, oracle.localA, oracle.localB);
  assert(joint && joint.agreement.length, `${testCase.id}: Core.wallPair is nonempty`);
  const viableRows = oracle.rows.filter(row => row.keptOrders.length);
  const liveA = sorted([...new Set(viableRows.map(row => row.window.mask))]);
  const liveB = sorted([...new Set(viableRows.flatMap(row =>
    row.keptOrders.map(order => order.mask)))]);
  assert.deepEqual(liveA, joint.layouts[0].masks.slice().sort((a, b) => a - b),
    `${testCase.id}: surviving anchor masks equal Core.wallPair`);
  assert.deepEqual(liveB, joint.layouts[1].masks.slice().sort((a, b) => a - b),
    `${testCase.id}: surviving receiver masks equal Core.wallPair`);
  assert.deepEqual(sorted([...new Set(analysis.models.map(model => model.anchorMask))]),
    joint.layouts[0].masks.slice().sort((a, b) => a - b),
    `${testCase.id}: analysis model anchors equal Core.wallPair`);
  assert.deepEqual(sorted([...new Set(analysis.models.map(model => model.receiverMask))]),
    joint.layouts[1].masks.slice().sort((a, b) => a - b),
    `${testCase.id}: analysis model receivers equal Core.wallPair`);

  const expectedConclusions = Core.wallConclusions(before, joint.layouts);
  assert.equal(expectedConclusions.length, testCase.conclusions,
    `${testCase.id}: full recomputed conclusion count`);
  assert(sameConclusionSet(step.conclusions, expectedConclusions),
    `${testCase.id}: step carries all recomputed conclusions`);
  assert(sameConclusionSet(analysis.conclusions, expectedConclusions),
    `${testCase.id}: analysis carries all recomputed conclusions`);
  assert(expectedConclusions.some(item =>
    item.cell === input.target.cell && item.val === input.target.value),
  `${testCase.id}: target is one of the full conclusions`);
  for (const model of analysis.models) {
    for (const item of expectedConclusions) {
      const holds = item.val === MINE
        ? model.fullMines.includes(item.cell)
        : !model.fullMines.includes(item.cell);
      assert.equal(holds, true, `${testCase.id}: every final scheme satisfies all conclusions`);
    }
    assert.deepEqual(sorted([...new Set([
      ...model.anchorCells,
      ...model.receiverSegments.flatMap(segment => segment.cells),
    ])]), model.fullMines, `${testCase.id}: final scheme mines reconstruct from anchor and receiver`);
  }

  const rendered = WallEnum.render(result.proof, before, step);
  assert(rendered, `${testCase.id}: view renders`);
  assert.equal(rendered.analysis.mode, COMPACT_MODE, `${testCase.id}: rendered compact mode`);
  assert.equal(rendered.cards.length >= 2 && rendered.cards.length <= 3, true,
    `${testCase.id}: two or three native writer cards`);
  assert.equal(rendered.cards.length, 3, `${testCase.id}: compact view uses three cards`);
  const card1Text = stripHtml(rendered.cards[0].text);
  const card2Text = stripHtml(rendered.cards[1].text);
  const card3Text = stripHtml(rendered.cards[2].text);
  assert.equal(card1Text.length <= MAX_CARD_TEXT, true,
    `${testCase.id}: card 1 prose stays short`);
  assert.equal(card2Text.length <= MAX_CARD_TEXT, true,
    `${testCase.id}: card 2 prose stays short`);
  assert.equal(card3Text.length <= MAX_CARD_TEXT, true,
    `${testCase.id}: card 3 prose stays short`);
  assert.equal(stripHtml(rendered.text).length <= MAX_PUBLIC_TEXT, true,
    `${testCase.id}: whole writer text stays short`);

  const firstTitle = stripHtml(rendered.cards[0].title);
  const firstClueBadge = rendered.cards[0].opts.clueBadges.get(analysis.anchor.cell);
  assert.equal(firstTitle,
    `线索 ${firstClueBadge}的${countWord(oracle.anchorDigits[0])}颗雷只可能在这${countWord(oracle.anchorWindows.length)}处`,
    `${testCase.id}: first title is the dynamic candidate conclusion`);
  assert.equal(stripHtml(rendered.cards[1].title),
    `只剩${countWord(analysis.models.length)}种完整方案`,
    `${testCase.id}: second title is the dynamic reduced candidate conclusion`);
  assert.equal(card1Text.includes('一段连续的雷可能占哪些格'), true,
    `${testCase.id}: card 1 introduces where one contiguous run of mines can lie`);
  assert.equal(/锚窗口|窗口|容量|名额|从左到右/.test(
    rendered.cards.map(card => `${stripHtml(card.title)}${stripHtml(card.text)}`).join('\n')), false,
  `${testCase.id}: card faces avoid anchor-window, capacity and left-to-right wording`);
  const firstLetters = rendered.cards[0].opts.letters;
  analysis.anchorWindows.forEach((window, index) => {
    const listed = window.cells.map(cell => firstLetters.get(cell)).join('、');
    assert(card1Text.includes(`第${index + 1}处：${listed}`),
      `${testCase.id}: card 1 lists anchor candidate ${index + 1}`);
  });
  const letters = rendered.cards[2].opts.letters;
  const titleMines = analysis.conclusionsTargetFirst.filter(item => item.val === MINE)
    .map(item => item.cell);
  const titleSafes = analysis.conclusionsTargetFirst.filter(item => item.val === SAFE)
    .map(item => item.cell);
  const titleParts = [];
  if (titleMines.length)
    titleParts.push(`${titleMines.map(cell => letters.get(cell)).join('、')}` +
      (titleMines.length === 1 ? '是雷' : '都是雷'));
  if (titleSafes.length)
    titleParts.push(`${titleSafes.map(cell => letters.get(cell)).join('、')}` +
      (titleSafes.length === 1 ? '是空' : '都是空'));
  assert.equal(stripHtml(rendered.cards[2].title), titleParts.join('；'),
    `${testCase.id}: final card title covers every root conclusion`);

  const expectedAfter = before.slice();
  for (const conclusion of step.conclusions)
    expectedAfter[conclusion.cell] = conclusion.val;
  assert.deepEqual(Array.from(rendered.cards[0].after), before,
    `${testCase.id}: first card adds no conclusion`);
  assert.deepEqual(Array.from(rendered.cards[1].after), before,
    `${testCase.id}: second card adds no conclusion`);
  assert.deepEqual(Array.from(rendered.cards[2].after), expectedAfter,
    `${testCase.id}: final card after writes every root conclusion`);

  const publicText = P.renderProofText(result.proof);
  const publicHtml = P.renderProofHtml(result.proof);
  assert.equal(typeof publicText, 'string');
  assert.equal(publicText.length > 0, true);
  assert.equal(publicHtml.length > 0, true);
  assert.equal(publicText, rendered.text,
    `${testCase.id}: public text is the native writer text`);
  const coordinatePattern = /\(\d+\s*,\s*\d+\)|（\d+\s*,\s*\d+）/;
  const forbiddenOld = /定理：|故 \(/;
  assert.equal(coordinatePattern.test(publicText), false,
    `${testCase.id}: public text has no coordinates`);
  assert.equal(coordinatePattern.test(publicHtml), false,
    `${testCase.id}: public html has no coordinate notation`);
  assert.equal(forbiddenOld.test(publicText), false,
    `${testCase.id}: public text omits old theorem/coordinate tail`);
  assert.equal(/共\d+对|逐对看/.test(publicText), false,
    `${testCase.id}: no dense raw-pair listing`);
  assert.equal(/段分配|预算|机器过滤|后台模型/.test(publicText), false,
    `${testCase.id}: no internal method words in prose`);
  assert.equal(/[=+×÷∑]/.test(publicText), false,
    `${testCase.id}: no arithmetic formula symbols`);
  assert.equal(publicText.includes('从左到右'), false,
    `${testCase.id}: arc direction never uses left-to-right wording`);
  assert.equal(publicText.includes('沿弧从'), true,
    `${testCase.id}: arc direction starts at its real endpoint letter`);
  assert.equal(publicHtml.includes('若有字母，按本步图中的标记读'), false,
    `${testCase.id}: compact prelude omits the repeated letter sentence`);
  assert.equal(publicHtml.includes('算式中有雷为 1'), false,
    `${testCase.id}: compact prelude omits the unused arithmetic legend`);
  assert.equal(publicHtml.includes('字母按本步图中的标记读取'), true,
    `${testCase.id}: compact prelude keeps the graph legend`);
  assert.equal(publicHtml.includes('proof-wiki.html#w-exact-gap-single-arc'), true,
    `${testCase.id}: card links the exact-gap Wiki entry anchor`);
  assert.equal(publicHtml.includes('雷段恰好排满时，雷位由段长次序确定'), true,
    `${testCase.id}: card wiki link uses the Wiki entry title`);
  assert.equal((publicHtml.match(/data-proof-number="/g) || []).length === 3, true,
    `${testCase.id}: html carries the native writer cards`);

  const secondLetters = rendered.cards[1].opts.letters;
  const card2Html = String(rendered.cards[1].text);
  const blockParts = card2Html
    .split(/(?=<div class="pl-sub pwall-candidate")/)
    .filter(part => part.startsWith('<div class="pl-sub pwall-candidate"'));
  assert.equal(blockParts.length, analysis.rows.length,
    `${testCase.id}: every anchor candidate is its own text block`);
  assert.equal((card2Html.match(/class="pl-sub pwall-candidate" style="margin-top:8px"/g) || []).length,
    analysis.rows.length,
    `${testCase.id}: candidate blocks carry local paragraph spacing`);
  assert.equal((card2Html.match(/<span class="pwall-candidate-title"/g) || []).length,
    analysis.rows.length,
    `${testCase.id}: each candidate block has its own subheading`);
  assert.equal(/整支|已定雷|淘汰/.test(card2Text), false,
    `${testCase.id}: card 2 uses concrete conflict wording instead of legacy labels`);
  assert.equal(rendered.cards[1].references.groups.every(group => group.length > 1), true,
    `${testCase.id}: second card uses groups only for contiguous multi-cell segments`);
  assert.equal(rendered.cards[1].references.groups.some(group => group.length === 3), true,
    `${testCase.id}: second card uses colored groups for three-cell segments`);
  analysis.rows.forEach((row, rowIndex) => {
    const from = secondLetters.get(row.receiverArc[0]);
    const to = secondLetters.get(row.receiverArc[row.receiverArc.length - 1]);
    assert(from && to, `${testCase.id}: receiver arc endpoints carry letters`);
    const anchorLetters = row.anchorCells.map(cell => secondLetters.get(cell)).join('、');
    const emptyLetters = row.sharedEmpty.map(cell => secondLetters.get(cell)).join('、');
    const blockTitle = `本处${anchorLetters}是雷` +
      (row.sharedEmpty.length ? `，同时${emptyLetters}为空` : '');
    const blockText = stripHtml(blockParts[rowIndex]);
    assert(blockText.startsWith(blockTitle),
      `${testCase.id}: block ${rowIndex + 1} starts with its concrete mine subheading`);
    assert(blockText.includes(row.receiverArc.map(cell => secondLetters.get(cell)).join('、')),
      `${testCase.id}: block ${rowIndex + 1} keeps the cut remaining arc`);
    if (row.status === 'short') {
      assert(card2Text.includes(`只有${row.arcLength}格`),
        `${testCase.id}: short branch states its actual arc length`);
      assert(card2Text.includes(`至少需要${row.required}格`),
        `${testCase.id}: short branch states why it is dead`);
      assert(card2Text.includes(
        `这${countWord(row.arcLength)}格放不下${requiredWords(row.segments)}`),
      `${testCase.id}: short branch names the concrete cells and required runs`);
      assert(card2Text.includes('所以排除这一处'),
        `${testCase.id}: short branch excludes this candidate concretely`);
    } else {
      assert(card2Text.includes(`沿弧从${from}到${to}依次排满`),
        `${testCase.id}: exact branch names both real arc endpoints`);
      assert(card2Text.includes(`正好${row.arcLength}格`),
        `${testCase.id}: exact branch states the tight arc length`);
      assert(card2Text.includes('段间只隔一格空'),
        `${testCase.id}: exact branch states the forced one-cell gap`);
      for (const order of row.orders) {
        if (order.status === 'kept') {
          if (row.fixedMines.length) {
            const fixed = row.fixedMines.map(cell => secondLetters.get(cell)).join('、');
            assert(card2Text.includes(row.fixedMines.length === 1
              ? `本处规定的雷${fixed}在雷段内，所以留下`
              : `本处规定的雷${fixed}都在雷段内，所以留下`),
            `${testCase.id}: kept order keeps its completeness reason`);
          } else {
            assert(card2Text.includes('没有漏掉本处规定的雷，所以留下'),
              `${testCase.id}: kept order keeps its completeness reason`);
          }
        } else if (order.status === 'fixed-empty') {
          const blocked = order.blockedCells.map(cell => secondLetters.get(cell)).join('、');
          assert(card2Text.includes(
            `本处${blocked}为空，这个排法却把${blocked}当成雷`) &&
            card2Text.includes('所以排除'),
            `${testCase.id}: blocked order keeps its fixed-empty elimination`);
        } else {
          const missed = order.missedMines.map(cell => secondLetters.get(cell)).join('、');
          assert(card2Text.includes(
            `本处${missed}是雷，这个排法却把${missed}留为空，所以排除`),
          `${testCase.id}: missed-mine order keeps its elimination reason`);
        }
      }
      if (row.orders.length > 1) {
        assert(card2Text.includes(`可能的长度次序只有${row.orders.length === 2 ? '两' : row.orders.length}种`),
          `${testCase.id}: multi-order row states its small order count`);
      } else if (row.segments.length > 1) {
        assert(card2Text.includes('两段同长，只有一种排法'),
          `${testCase.id}: equal-length segments are deduplicated on the card`);
      }
    }
  });
  assert(card2Text.includes(`至少要占${analysis.rows[0].required}格`),
    `${testCase.id}: prose states the minimum span once`);
  assert(card3Text.includes(`完整方案只有下面${analysis.models.length}种`),
    `${testCase.id}: prose lists only the small final scheme count`);
  assert.equal(/第[12]段|窗口/.test(card3Text), false,
    `${testCase.id}: final schemes do not repeat segmentation or window cases`);
  assert.equal(card3Text.includes('其余环格为空'), true,
    `${testCase.id}: every final scheme marks the remaining ring cells empty`);
  assert.equal(rendered.cards[2].opts.scenarioDots?.labels.length, analysis.models.length,
    `${testCase.id}: final card carries the RGB scheme dots`);
  if (titleMines.length)
    assert(card3Text.includes(
      `${titleMines.map(cell => letters.get(cell)).join('、')}在每种完整方案里都是雷`),
    `${testCase.id}: final prose checks every mine conclusion`);
  if (titleSafes.length)
    assert(card3Text.includes(
      `${titleSafes.map(cell => letters.get(cell)).join('、')}在每种完整方案里都是空`),
    `${testCase.id}: final prose checks every safe conclusion`);

  const extraCell = before.findIndex((value, cell) =>
    value === UNK && !step.conclusions.some(item => item.cell === cell));
  assert(extraCell >= 0);
  const badSteps = [
    { ...step, conclusions: step.conclusions.slice(1) },
    { ...step, conclusions: step.conclusions.map((item, index) =>
      index === 0 ? { cell: item.cell, val: 1 - item.val } : item) },
    { ...step, conclusions: [...step.conclusions, { cell: extraCell, val: SAFE }] },
    { ...step, conclusions: [...step.conclusions, { ...step.conclusions[0] }] },
  ];
  for (const badStep of badSteps) {
    assert.equal(WallEnum.inspect(result.proof, before, badStep), null,
      `${testCase.id}: tampered conclusions are rejected`);
  }
  assert.equal(WallEnum.inspect({
    ...result.proof, evidence: input.evidence.slice(1),
  }, before, step), null, `${testCase.id}: missing evidence rejected`);
  assert.equal(WallEnum.inspect({
    ...result.proof,
    evidence: input.evidence.map((item, index) =>
      index === 0 ? { ...item, value: item.value + 1 } : { ...item }),
  }, before, step), null, `${testCase.id}: wrong evidence rejected`);
  const settled = before.slice();
  settled[input.target.cell] = input.target.value;
  assert.equal(WallEnum.inspect(result.proof, settled, step), null,
    `${testCase.id}: already-settled target rejected`);
  const ringCell = Engine.wallRing(input.N, input.N, oracle.anchorCell)
    .find(cell => cell >= 0 && before[cell] === UNK);
  const ringMine = before.slice();
  ringMine[ringCell] = MINE;
  assert.equal(WallEnum.inspect(result.proof, ringMine, step), null,
    `${testCase.id}: tampered ring mask state rejected`);

  evidence[testCase.id] = {
    titles: rendered.cards.map(card => stripHtml(card.title)),
    cardCount: rendered.cards.length,
    cardTextLengths: rendered.cards.map(card => stripHtml(card.text).length),
    renderProofText: publicText,
    analysisSummary: {
      mode: analysis.mode,
      anchor: analysis.anchor,
      receiver: analysis.receiver,
      shared: analysis.shared,
      anchorWindowCount: analysis.anchorWindows.length,
      modelCount: analysis.models.length,
      conclusions: analysis.conclusions,
      rows: analysis.rows.map(row => ({
        status: row.status,
        anchorCells: row.anchorCells,
        sharedMines: row.sharedMines,
        sharedEmpty: row.sharedEmpty,
        fixedMines: row.fixedMines,
        fixedEmpty: row.fixedEmpty,
        arcLength: row.arcLength,
        required: row.required,
        segments: row.segments,
        orders: row.orders.map(order => ({
          order: order.order,
          status: order.status,
          missedMines: order.missedMines,
          blockedSegments: order.blockedSegments,
        })),
        rowMasks: row.rowMasks,
      })),
      models: analysis.models,
    },
  };
}

// Critical precondition rejections use valid synthetic wall-unit step recomputations.
{
  const uncut = {
    N: 5, rows: ['.....', '.8...', '.....', '...8.', '.....'],
    evidence: [
      { kind: 'clue', cell: 6, value: 8 },
      { kind: 'clue', cell: 18, value: 8 },
    ],
    wall: true,
  };
  const before = Array.from(Core.parseRows(uncut.N, uncut.rows, true));
  for (const item of uncut.evidence) {
    const ring = Engine.wallRing(uncut.N, uncut.N, item.cell);
    assert.equal(ring.some(cell => cell < 0 || before[cell] === SAFE), false,
      'uncut full-ring synth has no real cut');
  }
  const synth = syntheticInspect(uncut, [6, 18]);
  assert(synth.conclusions.length > 0, 'uncut synth has a valid wall-unit step recomputation');
  assertNotCompact(synth.analysis, 'uncut full ring reading 8');
}

{
  const multiArc = {
    N: 5, rows: ['....?', '....a', '.?...', '.c...', '.2...'],
    evidence: [
      { kind: 'clue', cell: 16, value: 13 },
      { kind: 'clue', cell: 21, value: 2 },
    ],
    wall: true,
  };
  const synth = syntheticInspect(multiArc, [16, 21]);
  assert(synth.conclusions.length > 0, 'multi-arc synth has a valid wall-unit step recomputation');
  assertNotCompact(synth.analysis, 'receiver ring cut into multiple arcs');
}

{
  const extraSpace = {
    N: 5, rows: ['.2...', '1....', '.....', '.....', '.....'],
    evidence: [
      { kind: 'clue', cell: 1, value: 2 },
      { kind: 'clue', cell: 5, value: 1 },
    ],
    wall: true,
  };
  const synth = syntheticInspect(extraSpace, [1, 5]);
  assert(synth.conclusions.length > 0, 'extra-space synth has a valid wall-unit step recomputation');
  assertNotCompact(synth.analysis, 'receiver arc longer than the minimum required span');
}

{
  const tooManyOrders = {
    N: 5, rows: ['.2...', '..k..', '.....', '.....', '.....'],
    evidence: [
      { kind: 'clue', cell: 1, value: 2 },
      { kind: 'clue', cell: 7, value: 112 },
    ],
    wall: true,
  };
  assert.equal(distinctOrders([1, 1, 2]).length, 3,
    'reading 112 has three distinct length orders');
  const synth = syntheticInspect(tooManyOrders, [1, 7]);
  assert(synth.conclusions.length > 0, 'too-many-orders synth has a valid wall-unit step recomputation');
  assertNotCompact(synth.analysis, 'too many distinct length orders for the compact cap');
}

// Legacy branches still work: old readable arc view and old joint-models fallback.
{
  const readableInput = {
    N: 6, rows: ['......', '......', '..j...', '.2a...', '..a...', '......'],
    target: { cell: 27, value: 0 },
    evidence: [
      { kind: 'clue', cell: 14, value: 111 },
      { kind: 'clue', cell: 20, value: 11 },
    ],
    wall: true,
  };
  const result = P.proveHint(readableInput);
  assert.equal(result.ok, true, 'legacy readable case still proves');
  const step = result.proof.root.steps[0];
  const analysis = WallEnum.inspect(result.proof, result.proof.facts, step);
  assert(analysis, 'legacy readable analysis remains available');
  assert.notEqual(analysis.mode, COMPACT_MODE, 'legacy readable case is not compact');
  assert.equal(WallEnum.render(result.proof, result.proof.facts, step).cards.length, 2);
  assert.equal(P.renderProofHtml(result.proof).includes('若有字母，按本步图中的标记读'), true,
    'non-compact branches keep the public prelude unchanged');
  const readableAudit = Audit.auditProof(readableInput, result);
  assert.equal(readableAudit.classification, 'small-enumeration-candidate',
    'clean legacy readable single step remains a small-enumeration candidate');
  assert.deepEqual(readableAudit.unmet, [],
    'clean legacy readable single step has no unmet preference');
  assert.equal(readableAudit.renderedCardCount, 2);
}

for (const legacy of [
  {
    N: 5, rows: ['1.b..', '1....', '?a3..', '.....', '.....'],
    target: { cell: 1, value: 1 },
    evidence: [
      { kind: 'clue', cell: 2, value: 12 },
      { kind: 'clue', cell: 12, value: 3 },
    ],
    wall: true,
  },
  {
    N: 6, rows: ['.....1', '......', '......', '.2c...', '......', '......'],
    target: { cell: 15, value: 1 },
    evidence: [
      { kind: 'clue', cell: 19, value: 2 },
      { kind: 'clue', cell: 20, value: 13 },
    ],
    wall: true,
  },
]) {
  const result = P.proveHint(legacy);
  assert.equal(result.ok, true, 'legacy joint case still proves');
  const before = Array.from(result.proof.facts);
  const step = result.proof.root.steps[0];
  const analysis = WallEnum.inspect(result.proof, before, step);
  assert(analysis, 'legacy joint analysis remains available');
  assert.equal(analysis.mode, 'joint-models', 'legacy joint-models branch does not regress');
  assert.equal(WallEnum.render(result.proof, before, step).cards.length, 2);
  assert.equal(P.verifyProof(result.proof).ok, true);
  const jointAudit = Audit.auditProof(legacy, result);
  assert.equal(jointAudit.classification, 'small-enumeration-candidate',
    'clean legacy joint single step remains a small-enumeration candidate');
  assert.deepEqual(jointAudit.unmet, [],
    'clean legacy joint single step has no unmet preference');
  assert.equal(jointAudit.renderedCardCount, 2);
}

// Independent counter regressions: F1 uncut receiver, F2 step claims, F3
// incomplete trace coverage.  Each proof is replayed through the public
// verifier before its public trace and Audit result are inspected.
{
  const N = 5;
  const rows = ['.....', '.....', '4.8..', '.....', '.....'];
  const evidence = [
    { kind: 'clue', cell: 10, value: 4 },
    { kind: 'clue', cell: 12, value: 8 },
  ];
  const facts = Array.from(Core.parseRows(N, rows, true));
  const clues = evidence.map(item => ({ cell: item.cell, value: item.value }));
  const locals = clues.map(clue => {
    const ring = Engine.wallRing(N, N, clue.cell);
    return { clue, ring, masks: Engine.wallDomain(ring, clue.value, facts) };
  });
  const joint = Core.wallPair(facts, locals[0], locals[1]);
  const conclusions = Core.wallConclusions(facts, joint.layouts);
  const target = { cell: conclusions[0].cell, value: conclusions[0].val };
  const input = { N, rows, evidence, wall: true, target };
  const proof = {
    version: 1, mode: 'direct', N, rows: rows.slice(),
    facts: Array.from(facts), clues,
    conn: false, outside: false, quad: false, triple: false,
    multi: false, domino: false, wall: true, total: null,
    target,
    root: {
      assume: null, direct: true,
      steps: [{
        kind: 'derive',
        rule: { type: 'wall-unit', cells: [10, 12] },
        conclusions: conclusions.map(item => ({ ...item })),
      }],
    },
  };
  const receiverRing = Engine.wallRing(N, N, 12);
  assert.equal(receiverRing.some(cell => cell < 0 || facts[cell] === SAFE), false,
    'F1: receiver ring starts without a real cut');
  const checked = P.verifyProof(proof);
  assert.equal(checked.ok, true, 'F1: native Core conclusions verify');
  assert.equal(checked.trace.steps.length, 1, 'F1: public trace has one real step');
  assert.equal(WallEnum.inspect(proof, facts, proof.root.steps[0]), null,
    'F1: compact view rejects an uncut receiver ring');
  const audit = Audit.auditProof(input, { ok: true, proof });
  assert.notEqual(audit.classification, 'small-enumeration-candidate',
    'F1: Audit does not claim compact small enumeration for an uncut receiver');
  assert.equal(audit.flags.includes('explicit-small-enumeration'), false,
    'F1: compact enumeration flag is absent');
  assert.equal(audit.classification, 'unreviewed',
    'F1: an unsupported compact W attempt cannot fall through by operator name');
  assert.equal(audit.flags.includes('compact-w-wall-strict-shape-required'), true,
    'F1: Audit records that the compact W prerequisites did not hold');
}

{
  const input = cases[0].input;
  const base = P.proveHint(input);
  const proof = JSON.parse(JSON.stringify(base.proof));
  proof.root.steps[0].claims = [{
    id: 999,
    prop: { theory: 'implication', body: { kind: 'cell', cell: 10, val: 1 } },
  }];
  const checked = P.verifyProof(proof);
  assert.equal(checked.ok, true, 'F2: proof with step claims still formally verifies');
  assert.equal(checked.trace.steps.length, 1, 'F2: public trace retains the step');
  assert.equal(checked.trace.steps[0].step.claims.length, 1,
    'F2: public trace really carries the attached implication claim');
  const audit = Audit.auditProof(input, { ok: true, proof });
  assert.equal(audit.classification, 'implication/attention unmet',
    'F2: implication claims are not bypassed by compact small enumeration');
  assert(audit.unmet.includes('avoidImplications'),
    'F2: Audit records the unmet implication restriction');
  assert(audit.flags.includes('implication:wall-unit'),
    'F2: Audit records the implication flag');
}

{
  const input = cases[0].input;
  const base = P.proveHint(input);
  const proof = JSON.parse(JSON.stringify(base.proof));
  proof.root.steps[0].claims = [{
    id: 998,
    prop: { theory: 'other', body: { kind: 'cell', cell: 10, val: 1 } },
  }];
  const checked = P.verifyProof(proof);
  assert.equal(checked.ok, true, 'F2b: non-implication step claims still formally verify');
  assert.equal(checked.trace.steps[0].step.claims.length, 1,
    'F2b: public trace carries the non-implication step claim');
  const audit = Audit.auditProof(input, { ok: true, proof });
  assert.equal(audit.classification, 'unreviewed',
    'F2b: any selected-step claim blocks compact small-enumeration classification');
  assert.equal(audit.flags.includes('compact-w-wall-strict-shape-required'), true,
    'F2b: strict shape records the unapproved claim field');
  assert.equal(audit.flags.includes('explicit-small-enumeration'), false,
    'F2b: no small-enumeration flag with an attached claim');
}

{
  const input = JSON.parse(JSON.stringify(cases[0].input));
  const base = P.proveHint(input);
  input.rows[0] = '3...?';
  input.evidence.push({ kind: 'clue', cell: 0, value: 3 });
  const proof = JSON.parse(JSON.stringify(base.proof));
  proof.rows = input.rows.slice();
  proof.facts = Array.from(Core.parseRows(5, proof.rows, true));
  proof.clues = [
    { cell: 16, value: 13 },
    { cell: 21, value: 2 },
    { cell: 0, value: 3 },
  ];
  const afterFirst = proof.facts.slice();
  for (const conclusion of proof.root.steps[0].conclusions)
    afterFirst[conclusion.cell] = conclusion.val;
  const info = Core.inspectWall(
    { N: 5, wall: true, clues: [{ cell: 0, value: 3 }] },
    afterFirst,
    { type: 'wall-unit', cells: [0] },
  );
  const conclusions = Core.wallConclusions(afterFirst, info.layouts);
  assert(conclusions.length > 0, 'F3: Core produces real second-step conclusions');
  proof.root.steps.push({
    kind: 'derive',
    rule: { type: 'wall-unit', cells: [0] },
    conclusions: conclusions.map(item => ({ ...item })),
  });
  const checked = P.verifyProof(proof);
  assert.equal(checked.ok, true, 'F3: two-step proof verifies');
  assert.equal(checked.trace.steps.length, 2, 'F3: public trace has both real steps');
  const audit = Audit.auditProof(input, { ok: true, proof });
  assert.notEqual(audit.classification, 'small-enumeration-candidate',
    'F3: incomplete selected coverage cannot claim compact small enumeration');
  assert.equal(audit.classification, 'unreviewed',
    'F3: two-step compact-like proof stays for human review');
  assert(audit.flags.includes('compact-w-wall-strict-shape-required'),
    'F3: Audit exposes the strict single-step shape requirement');

  const withClaims = JSON.parse(JSON.stringify(proof));
  withClaims.root.steps[1].claims = [{
    id: 1000,
    prop: { theory: 'implication', body: { kind: 'cell', cell: 1, val: 1 } },
  }];
  const checkedClaims = P.verifyProof(withClaims);
  assert.equal(checkedClaims.ok, true, 'F3 claims: two-step proof still verifies');
  assert.equal(checkedClaims.trace.steps.length, 2,
    'F3 claims: public trace keeps both steps');
  assert.equal(checkedClaims.trace.steps[1].step.claims.length, 1,
    'F3 claims: the second trace step really carries its implication claim');
  const auditClaims = Audit.auditProof(input, { ok: true, proof: withClaims });
  assert.notEqual(auditClaims.classification, 'small-enumeration-candidate',
    'F3 claims: a claim on the unselected second step cannot be hidden');
  assert(auditClaims.flags.includes('implication:wall-unit'),
    'F3 claims: second-step implication is reported');
  assert(auditClaims.unmet.includes('avoidImplications'),
    'F3 claims: second-step implication is recorded as unmet');
}

{
  const input = cases[0].input;
  const base = P.proveHint(input);
  const forgedBefore = JSON.parse(JSON.stringify(base.proof));
  forgedBefore.root.steps[0].before = [1, 2, 3];
  assert.equal(P.verifyProof(forgedBefore).ok, true,
    'shape regression: verifier still ignores the extra step before field');
  const beforeAudit = Audit.auditProof(input, { ok: true, proof: forgedBefore });
  assert.notEqual(beforeAudit.classification, 'small-enumeration-candidate',
    'shape regression: extra root-step field cannot claim compact small enumeration');
  assert.equal(beforeAudit.classification, 'unreviewed',
    'shape regression: forged step shape stays for human review');

  const proofClaims = JSON.parse(JSON.stringify(base.proof));
  proofClaims.claims = [{
    id: 1001,
    prop: { theory: 'implication', body: { kind: 'cell', cell: 10, val: 1 } },
  }];
  assert.equal(P.verifyProof(proofClaims).ok, true,
    'shape regression: verifier ignores proof-level claims');
  const claimsAudit = Audit.auditProof(input, { ok: true, proof: proofClaims });
  assert.notEqual(claimsAudit.classification, 'small-enumeration-candidate',
    'shape regression: proof-level claims cannot claim compact small enumeration');
  assert.equal(claimsAudit.classification, 'implication/attention unmet',
    'shape regression: hidden proof-level implication is reported as unmet');
  assert(claimsAudit.unmet.includes('avoidImplications'),
    'shape regression: proof-level implication adds the implication restriction');
  assert(claimsAudit.flags.includes('implication:wall-unit'),
    'shape regression: proof-level implication records the wall-unit implication flag');
}

// Hardened W Audit regressions: no operator-name waiver, complete raw/root/trace
// coverage, uncut rings, and every nested claim location.
{
  const N = 5;
  const rows = ['2....', '.....', '4.8..', '.....', '.....'];
  const evidence = [
    { kind: 'clue', cell: 10, value: 4 },
    { kind: 'clue', cell: 12, value: 8 },
    { kind: 'clue', cell: 0, value: 2 },
  ];
  const target = { cell: 6, value: 1 };
  const facts = Array.from(Core.parseRows(N, rows, true));
  const stepClues = [{ cell: 10, value: 4 }, { cell: 12, value: 8 }];
  const locals = stepClues.map(clue => {
    const ring = Engine.wallRing(N, N, clue.cell);
    return { clue, ring, masks: Engine.wallDomain(ring, clue.value, facts) };
  });
  const joint = Core.wallPair(facts, locals[0], locals[1]);
  const conclusions = Core.wallConclusions(facts, joint.layouts);
  const proof = {
    version: 1, mode: 'direct', N, rows: rows.slice(), facts: Array.from(facts),
    clues: evidence.map(item => ({ cell: item.cell, value: item.value })),
    conn: false, outside: false, quad: false, triple: false,
    multi: false, domino: false, wall: true, total: null, target,
    root: {
      assume: null, direct: true,
      steps: [{
        kind: 'derive',
        rule: { type: 'wall-unit', cells: [10, 12] },
        conclusions: conclusions.map(item => ({ ...item })),
      }],
    },
  };
  const input = { N, rows, evidence, target, wall: true };
  assert.equal(P.verifyProof(proof).ok, true, 'F1 residual: extra clue proof verifies');
  const audit = Audit.auditProof(input, { ok: true, proof });
  assert.equal(audit.classification, 'unreviewed',
    'F1 residual: uncut receiver with an extra authorized clue is not simple-candidate');
  assert(audit.flags.includes('compact-w-wall-strict-shape-required'),
    'F1 residual: strict shape flag is present');
  assert(!audit.flags.includes('explicit-small-enumeration'),
    'F1 residual: no small-enumeration flag');
}

{
  const input = {
    N: 5, rows: ['.....', '.8...', '.....', '...8.', '.....'],
    evidence: [
      { kind: 'clue', cell: 6, value: 8 },
      { kind: 'clue', cell: 18, value: 8 },
    ],
    wall: true, target: { cell: 0, value: 1 },
  };
  const result = P.proveHint(input);
  assert.equal(result.ok, true, 'F1 residual: both-uncut input proves');
  const audit = Audit.auditProof(input, result);
  assert.equal(audit.classification, 'unreviewed',
    'F1 residual: both clue rings without cuts stay unreviewed');
  assert(audit.flags.includes('compact-w-wall-strict-shape-required'),
    'F1 residual: both-uncut strict shape flag');
  assert(!audit.flags.includes('explicit-small-enumeration'),
    'F1 residual: no small-enumeration flag for both-uncut');
}

{
  const jointInput = {
    N: 5, rows: ['1.b..', '1....', '?a3..', '.....', '.....'],
    target: { cell: 1, value: 1 },
    evidence: [
      { kind: 'clue', cell: 2, value: 12 },
      { kind: 'clue', cell: 12, value: 3 },
    ],
    wall: true,
  };
  const base = P.proveHint(jointInput);
  assert.equal(base.ok, true, 'legacy joint W proves');
  assert.equal(Audit.auditProof(jointInput, base).classification,
    'small-enumeration-candidate', 'clean single-step legacy joint remains small-enum');
  for (const where of ['step', 'rule']) {
    const proof = JSON.parse(JSON.stringify(base.proof));
    const claim = {
      id: 999,
      prop: { theory: 'implication', body: { kind: 'cell', cell: 1, val: 1 } },
    };
    if (where === 'step') proof.root.steps[0].claims = [claim];
    else proof.root.steps[0].rule.claims = [claim];
    assert.equal(P.verifyProof(proof).ok, true,
      `legacy joint ${where}.claims verifies`);
    const audit = Audit.auditProof(jointInput, { ok: true, proof });
    assert.equal(audit.classification, 'implication/attention unmet',
      `legacy joint ${where}.claims cannot stay small-enum`);
    assert(audit.unmet.includes('avoidImplications'),
      `legacy joint ${where}.claims records avoidImplications`);
    assert(audit.flags.includes('implication:wall-unit'),
      `legacy joint ${where}.claims records implication flag`);
  }

  const multiInput = JSON.parse(JSON.stringify(jointInput));
  multiInput.rows[4] = '....0';
  multiInput.evidence.push({ kind: 'clue', cell: 24, value: 0 });
  const multiProof = JSON.parse(JSON.stringify(base.proof));
  multiProof.rows = multiInput.rows.slice();
  multiProof.facts = Array.from(Core.parseRows(5, multiProof.rows, true));
  multiProof.clues = multiInput.evidence.map(item => ({
    cell: item.cell, value: item.value,
  }));
  const afterFirst = multiProof.facts.slice();
  for (const item of multiProof.root.steps[0].conclusions)
    afterFirst[item.cell] = item.val;
  const info = Core.inspectWall(
    { N: 5, wall: true, clues: [{ cell: 24, value: 0 }] },
    afterFirst,
    { type: 'wall-unit', cells: [24] },
  );
  const extraConclusions = Core.wallConclusions(afterFirst, info.layouts);
  multiProof.root.steps.push({
    kind: 'derive',
    rule: { type: 'wall-unit', cells: [24] },
    conclusions: extraConclusions.map(item => ({ cell: item.cell, val: item.val })),
  });
  assert.equal(P.verifyProof(multiProof).ok, true,
    'legacy joint hidden-step proof verifies');
  assert.equal(Audit.auditProof(multiInput, { ok: true, proof: multiProof }).classification,
    'unreviewed', 'legacy joint hidden real step cannot stay small-enum');
  const hiddenClaims = JSON.parse(JSON.stringify(multiProof));
  hiddenClaims.root.steps[1].claims = [{
    id: 1000,
    prop: { theory: 'implication', body: { kind: 'cell', cell: 1, val: 1 } },
  }];
  assert.equal(P.verifyProof(hiddenClaims).ok, true,
    'legacy joint hidden-step claim proof verifies');
  const hiddenAudit = Audit.auditProof(multiInput, { ok: true, proof: hiddenClaims });
  assert.equal(hiddenAudit.classification, 'implication/attention unmet',
    'hidden second-step implication cannot stay small-enum');
  assert(hiddenAudit.unmet.includes('avoidImplications') &&
    hiddenAudit.flags.includes('implication:wall-unit'),
  'hidden second-step implication is recorded in unmet and flags');
}

{
  const input = JSON.parse(JSON.stringify(cases[0].input));
  const base = P.proveHint(input);
  for (const where of ['rule', 'root', 'proof', 'selection']) {
    const proof = JSON.parse(JSON.stringify(base.proof));
    const claim = {
      id: 999,
      prop: { theory: 'implication', body: { kind: 'cell', cell: 10, val: 1 } },
    };
    if (where === 'rule') proof.root.steps[0].rule.claims = [claim];
    else if (where === 'root') proof.root.claims = [claim];
    else if (where === 'proof') proof.claims = [claim];
    else {
      proof.selection = proof.selection || {};
      proof.selection.claims = [claim];
    }
    assert.equal(P.verifyProof(proof).ok, true,
      `nested ${where}.claims compact proof verifies`);
    const audit = Audit.auditProof(input, { ok: true, proof });
    assert.equal(audit.classification, 'implication/attention unmet',
      `nested ${where}.claims cannot stay small-enum`);
    assert(audit.unmet.includes('avoidImplications') &&
      audit.flags.includes('implication:wall-unit'),
    `nested ${where}.claims records implication`);
  }
}

{
  const N = 5;
  const rows = ['3...?', '....a', '.....', '.c...', '.2...'];
  const evidence = [
    { kind: 'clue', cell: 16, value: 13 },
    { kind: 'clue', cell: 21, value: 2 },
    { kind: 'clue', cell: 0, value: 3 },
  ];
  const target = { cell: 10, value: 1 };
  const facts = Array.from(Core.parseRows(N, rows, true));
  const clues = evidence.map(item => ({ cell: item.cell, value: item.value }));
  const stepFor = (before, cells) => {
    const selectedClues = clues.filter(clue => cells.includes(clue.cell));
    const info = Core.inspectWall(
      { N, wall: true, clues: selectedClues }, before,
      { type: 'wall-unit', cells });
    const conclusions = Core.wallConclusions(before, info.layouts);
    return {
      kind: 'derive',
      rule: { type: 'wall-unit', cells },
      conclusions: conclusions.map(item => ({ cell: item.cell, val: item.val })),
    };
  };
  const first = stepFor(facts, [0]);
  const afterFirst = facts.slice();
  for (const item of first.conclusions) afterFirst[item.cell] = item.val;
  const second = stepFor(afterFirst, [16, 21]);
  const proof = {
    version: 1, mode: 'direct', N, rows: rows.slice(), facts: Array.from(facts),
    clues, conn: false, outside: false, quad: false, triple: false,
    multi: false, domino: false, wall: true, total: null, target,
    root: { assume: null, direct: true, steps: [first, second] },
  };
  const input = { N, rows, evidence, target, wall: true };
  assert.equal(P.verifyProof(proof).ok, true,
    'extra valid step before target verifies');
  const audit = Audit.auditProof(input, { ok: true, proof });
  assert.equal(audit.classification, 'unreviewed',
    'extra selected step before target cannot fall back to simple candidate');
  assert(audit.flags.includes('compact-w-wall-strict-shape-required'),
    'extra step before target carries strict shape flag');
  const nested = JSON.parse(JSON.stringify(proof));
  nested.root.steps[0].rule.claims = [{
    id: 999,
    prop: { theory: 'implication', body: { kind: 'cell', cell: 10, val: 1 } },
  }];
  assert.equal(P.verifyProof(nested).ok, true,
    'extra step with nested implication verifies');
  const nestedAudit = Audit.auditProof(input, { ok: true, proof: nested });
  assert.equal(nestedAudit.classification, 'implication/attention unmet',
    'nested implication on extra earlier step is reported');
  assert(nestedAudit.unmet.includes('avoidImplications') &&
    nestedAudit.flags.includes('implication:wall-unit'),
  'nested implication on extra earlier step records unmet and flag');
}

// R4: no wall-unit operator-name fallback. Unsupported wall-unit proofs without
// a complete WallEnumeration View stay unreviewed, while arithmetic negatives
// keep their stricter failure classification.
{
  const slackInput = {
    N: 5, rows: ['.2...', '1....', '.....', '.....', '.....'],
    target: { cell: 0, value: 0 },
    evidence: [
      { kind: 'clue', cell: 1, value: 2 },
      { kind: 'clue', cell: 5, value: 1 },
    ],
    wall: true,
  };
  const slackResult = P.proveHint(JSON.parse(JSON.stringify(slackInput)));
  assert.equal(slackResult.ok, true, 'R4 slack default proves');
  assert.deepEqual(slackResult.proof.root.steps[0].rule.cells, [1],
    'R4 slack default certificate is the single-clue wall-unit [1]');
  assert.equal(WallEnum.inspect(
    slackResult.proof, slackResult.proof.facts, slackResult.proof.root.steps[0]), null,
    'R4 slack default has no WallEnumeration View');
  const slackAudit = Audit.auditProof(slackInput, slackResult);
  assert.equal(slackAudit.classification, 'unreviewed',
    'R4 slack default is unreviewed, not verified-simple-candidate');
  assert.deepEqual(slackAudit.unmet, []);
  assert(!slackAudit.flags.includes('simple-direct-candidate'));
  assert(!slackAudit.flags.includes('explicit-small-enumeration'));

  const N = 5;
  const rows = ['.2...', '1....', '.....', '.....', '.....'];
  const evidence = [
    { kind: 'clue', cell: 1, value: 2 },
    { kind: 'clue', cell: 5, value: 1 },
  ];
  const target = { cell: 0, value: 0 };
  const facts = Array.from(Core.parseRows(N, rows, true));
  const clues = evidence.map(item => ({ cell: item.cell, value: item.value }));
  const inspect = Core.inspectWall(
    { N, wall: true, clues }, facts, { type: 'wall-unit', cells: [1, 5] });
  const conclusions = Core.wallConclusions(facts, inspect.layouts);
  const slackTwoProof = {
    version: 1, mode: 'direct', N, rows: rows.slice(), facts: Array.from(facts),
    clues, conn: false, outside: false, quad: false, triple: false,
    multi: false, domino: false, wall: true, total: null, target,
    root: {
      assume: null, direct: true,
      steps: [{
        kind: 'derive',
        rule: { type: 'wall-unit', cells: [1, 5] },
        conclusions: conclusions.map(item => ({ ...item })),
      }],
    },
  };
  const slackTwoInput = { N, rows, evidence, target, wall: true };
  assert.equal(P.verifyProof(slackTwoProof).ok, true, 'R4 slack two-clue proof verifies');
  assert.equal(WallEnum.inspect(
    slackTwoProof, facts, slackTwoProof.root.steps[0]), null,
    'R4 slack two-clue proof has no WallEnumeration View');
  const slackTwoAudit = Audit.auditProof(slackTwoInput, { ok: true, proof: slackTwoProof });
  assert.equal(slackTwoAudit.classification, 'unreviewed',
    'R4 slack two-clue proof is unreviewed');
  assert(!slackTwoAudit.flags.includes('simple-direct-candidate'));
}

{
  const f1DefaultInput = {
    N: 5, rows: ['.....', '.....', '4.8..', '.....', '.....'],
    target: { cell: 6, value: 1 },
    evidence: [
      { kind: 'clue', cell: 10, value: 4 },
      { kind: 'clue', cell: 12, value: 8 },
    ],
    wall: true,
  };
  const result = P.proveHint(JSON.parse(JSON.stringify(f1DefaultInput)));
  assert.equal(result.ok, true, 'R4 F1 default target 6 proves');
  assert.deepEqual(result.proof.root.steps[0].rule.cells, [10],
    'R4 F1 default certificate is single-clue wall-unit [10]');
  assert.equal(WallEnum.inspect(
    result.proof, result.proof.facts, result.proof.root.steps[0]), null,
    'R4 F1 default target 6 has no WallEnumeration View');
  const audit = Audit.auditProof(f1DefaultInput, result);
  assert.equal(audit.classification, 'unreviewed',
    'R4 F1 default target 6 is unreviewed');
  assert(!audit.flags.includes('simple-direct-candidate'));
  assert(!audit.flags.includes('explicit-small-enumeration'));
}

const resultPayload = {
  A: evidence.A,
  B: evidence.B,
};
fs.writeFileSync('/tmp/w-compact-result.json', JSON.stringify(resultPayload, null, 2));
fs.writeFileSync('/tmp/w-compact-public.txt',
  `=== A ===\n${evidence.A.renderProofText}\n\n=== B ===\n${evidence.B.renderProofText}\n`);

console.log('PASS A · compact-window-min-gap · 3 cards · 3 conclusions · 2 final schemes');
console.log('PASS B · compact-window-min-gap · 3 cards · 6 conclusions · 2 final schemes');
