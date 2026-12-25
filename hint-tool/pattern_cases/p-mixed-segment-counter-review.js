'use strict';

/*
 * Independent counter-review for [P] mixed known-mine/unknown segments.
 *
 * This is a research probe, not a production operator check. It does not import
 * the prover, proof operators, or the production P analyzer, so unfinished
 * worker code cannot affect the result. The checks target the changed premise
 * (known mines inside a bounded segment), variable lengths beyond the original
 * research sample, and inputs that an accepting checker must reject.
 */

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');

const SOURCE_JSONL =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/P-5/hints.jsonl';
const RING_CELLS = Object.freeze([13, 14, -1, -1, -1, 24, 23, 18]);
const EXPECTED = Object.freeze({
  4: Object.freeze({
    id: 'normal:P:5x5/[P]5x5-10-8092@r3',
    inputSha256: '437e356daa0fde862cd616f0bf00ebeece4f566944323a24ecdbea7243bc691c',
    rows: Object.freeze(['...11', '1.2..', '.2.2F', '...F3', '1....']),
    target: Object.freeze({ cell: 23, value: 0 }),
  }),
  5: Object.freeze({
    id: 'normal:P:5x5/[P]5x5-10-8092@r4',
    inputSha256: '06bb2da31ea3161ee0f01f12091a6190c2faf8c75a3169c638660ab70484ef22',
    rows: Object.freeze(['...11', '1.2..', '.2.2F', '...F3', '1..?.']),
    target: Object.freeze({ cell: 24, value: 1 }),
  }),
});
const EVIDENCE_SHA256 =
  '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691';

function sha256(value) {
  return crypto.createHash('sha256').update(JSON.stringify(value)).digest('hex');
}

function readFrozenInput(line) {
  const raw = fs.readFileSync(SOURCE_JSONL, 'utf8').split(/\r?\n/)[line - 1];
  assert.ok(raw, `冻结输入缺少第 ${line} 行`);
  const record = JSON.parse(raw);
  assert.equal(record.id, EXPECTED[line].id);
  const input = record.proverInput;
  assert.deepEqual(Object.keys(input).sort(), ['N', 'evidence', 'p', 'rows', 'target']);
  assert.equal(input.p, true);
  assert.equal(Object.hasOwn(input, 'total'), false);
  assert.deepEqual(input.rows, EXPECTED[line].rows);
  assert.deepEqual(input.target, EXPECTED[line].target);
  assert.equal(input.evidence.length, 1);
  assert.deepEqual(input.evidence[0],
    { kind: 'clue', cell: 19, value: 3, p: true });
  assert.equal(sha256(input), EXPECTED[line].inputSha256);
  assert.equal(sha256(input.evidence), EVIDENCE_SHA256);
  return input;
}

/*
 * Exact dynamic program for one linear segment bounded by safe cells.
 * It maximizes the number of contiguous mine groups over all unknown choices
 * while respecting every known mine, and counts assignments attaining the max.
 * Only the best count for each previous-cell state is kept because a smaller
 * count with the same previous state can never catch up later.
 */
function exactSegment(length, flagPositions) {
  assert.ok(Number.isSafeInteger(length) && length > 0);
  const flags = [...flagPositions];
  assert.ok(flags.every(position =>
    Number.isSafeInteger(position) && position >= 1 && position <= length));
  assert.equal(new Set(flags).size, flags.length);
  const forced = new Set(flags);
  let best = [{ groups: 0, ways: 1 }, null];
  for (let position = 1; position <= length; position++) {
    const next = [null, null];
    const choices = forced.has(position) ? [1] : [0, 1];
    for (let previous = 0; previous <= 1; previous++) {
      const state = best[previous];
      if (!state) continue;
      for (const bit of choices) {
        const candidate = {
          groups: state.groups + (bit === 1 && previous === 0 ? 1 : 0),
          ways: state.ways,
        };
        const current = next[bit];
        if (!current || candidate.groups > current.groups) next[bit] = candidate;
        else if (candidate.groups === current.groups)
          current.ways += candidate.ways;
      }
    }
    best = next;
  }
  let maxGroups = -1;
  let ways = 0;
  for (const state of best) {
    if (!state) continue;
    if (state.groups > maxGroups) {
      maxGroups = state.groups;
      ways = state.ways;
    } else if (state.groups === maxGroups) {
      ways += state.ways;
    }
  }
  return { maxGroups, ways };
}

/*
 * Closed-form review rule. Positions are 1-based inside the bounded segment.
 * An all-known-mine segment is fixed at one group. Otherwise the length bound
 * is ceil(L/2), refined exactly by the flag positions.
 */
function closedForm(length, flagPositions) {
  if (flagPositions.length === length) {
    return { kind: 'fixed', upper: 1, attainable: true, maxWays: 1 };
  }
  const upper = Math.ceil(length / 2);
  if (length % 2 === 1) {
    const attainable = flagPositions.every(position => position % 2 === 1);
    return {
      kind: 'bounded',
      upper,
      attainable,
      maxWays: attainable ? 1 : null,
    };
  }
  const lastOddFlag = Math.max(0,
    ...flagPositions.filter(position => position % 2 === 1));
  const firstEvenFlag = Math.min(length + 1,
    ...flagPositions.filter(position => position % 2 === 0));
  const attainable = lastOddFlag < firstEvenFlag;
  return {
    kind: 'bounded',
    upper,
    attainable,
    lastOddFlag,
    firstEvenFlag,
    maxWays: attainable ? firstEvenFlag - lastOddFlag : null,
  };
}

function positions(count) {
  return Array.from({ length: count }, (_, index) => index + 1);
}

const segmentCases = new Map();
function addSegmentCase(length, flags) {
  const sorted = [...new Set(flags)].sort((a, b) => a - b);
  segmentCases.set(`${length}:${sorted.join(',')}`, { length, flags: sorted });
}

/*
 * These are selected structural families at lengths beyond the old scan, not
 * an exhaustive subset run: empty and all-flag segments, one parity only, a
 * few switch positions for even lengths, and explicit compatible/incompatible
 * mixed flag pairs.
 */
const selectedLengths = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 31, 32, 63, 64];
for (const length of selectedLengths) {
  const all = positions(length);
  const odd = all.filter(position => position % 2 === 1);
  const even = all.filter(position => position % 2 === 0);
  addSegmentCase(length, []);
  addSegmentCase(length, all);
  addSegmentCase(length, odd);
  addSegmentCase(length, even);
  if (length % 2 === 1) {
    if (length >= 3) addSegmentCase(length, even);
    if (length >= 5) addSegmentCase(length, [3, 1, length]);
  } else {
    const switchPositions = [...new Set([
      0, 1, Math.floor(length / 2), length - 1, length,
    ])].sort((a, b) => a - b);
    for (const split of switchPositions) {
      const thresholdPattern = all.filter(position =>
        position <= split ? position % 2 === 1 : position % 2 === 0);
      addSegmentCase(length, thresholdPattern);
    }
    if (length >= 4) {
      addSegmentCase(length, [1, 2]);
      addSegmentCase(length, [2, 3]);
      addSegmentCase(length, [length - 1, length]);
    }
    if (length >= 6) addSegmentCase(length, [2, length - 1]);
  }
}

let fixedCases = 0;
let attainableCases = 0;
let incompatibleCases = 0;
for (const { length, flags } of segmentCases.values()) {
  const formula = closedForm(length, flags);
  const exact = exactSegment(length, flags);
  if (formula.kind === 'fixed') {
    assert.equal(exact.maxGroups, 1, `全旗段长度 ${length}`);
    assert.equal(exact.ways, 1, `全旗段应只有一个全雷排法：长度 ${length}`);
    fixedCases++;
    continue;
  }
  if (!formula.attainable) {
    assert.ok(exact.maxGroups < formula.upper,
      `不兼容旗位不应达到上限：L=${length}, flags=${flags}`);
    incompatibleCases++;
    continue;
  }
  assert.equal(exact.maxGroups, formula.upper,
    `兼容旗位应达到上限：L=${length}, flags=${flags}`);
  assert.equal(exact.ways, formula.maxWays,
    `最大排法数应由切换区间给出：L=${length}, flags=${flags}`);
  if (length % 2 === 1) {
    assert.equal(exact.ways, 1, `奇数段达到上限应唯一交替：L=${length}`);
  }
  attainableCases++;
}

// All-flag segments must be classified before applying ceil(L/2).
assert.deepEqual(exactSegment(3, [1, 2, 3]), { maxGroups: 1, ways: 1 });
assert.deepEqual(exactSegment(4, [1, 2, 3, 4]), { maxGroups: 1, ways: 1 });
assert.ok(closedForm(3, [1, 2, 3]).upper === 1);
assert.ok(closedForm(4, [1, 2, 3, 4]).upper === 1);

// An even segment can still determine unknowns even though this operator does
// not emit even-segment conclusions. L=6 with flags at positions 1 and 2 has
// the unique maximum completion 110101.
const forcedEven = exactSegment(6, [1, 2]);
assert.deepEqual(forcedEven, { maxGroups: 3, ways: 1 });

function boardState(input) {
  assert.equal(input.rows.length, input.N);
  assert.ok(input.rows.every(row =>
    row.length === input.N && /^[.?F0-8]+$/.test(row)));
  return [...input.rows.join('')].map(character =>
    character === '.' ? -1 : character === 'F' ? 1 : 0);
}

function circularGroups(bits) {
  if (bits.every(bit => bit === 1)) return 1;
  return bits.reduce((sum, bit, index) =>
    sum + (bit === 1 && bits[(index + 7) % 8] === 0 ? 1 : 0), 0);
}

function splitRing(states) {
  assert.equal(states.length, 8);
  assert.ok(states.every(state => [-1, 0, 1].includes(state)));
  const cut = states.indexOf(0);
  if (cut < 0) return null;
  const segments = [];
  for (let offset = 1; offset < 8;) {
    const slot = (cut + offset) % 8;
    if (states[slot] === 0) {
      offset++;
      continue;
    }
    const slots = [];
    while (offset < 8 && states[(cut + offset) % 8] !== 0) {
      slots.push((cut + offset) % 8);
      offset++;
    }
    segments.push(slots);
  }
  return segments;
}

function exactRingModels(states, reading) {
  const knownMask = states.reduce((mask, state, slot) =>
    state === 1 ? mask | (1 << slot) : mask, 0);
  const unknownSlots = states.flatMap((state, slot) => state === -1 ? [slot] : []);
  const models = [];
  for (let choices = 0; choices < 2 ** unknownSlots.length; choices++) {
    let mask = knownMask;
    unknownSlots.forEach((slot, index) => {
      if ((choices >> index) & 1) mask |= 1 << slot;
    });
    const bits = Array.from({ length: 8 }, (_, slot) => (mask >> slot) & 1);
    if (circularGroups(bits) === reading) models.push(mask);
  }
  return models;
}

function reviewRing(states, reading) {
  const rawSegments = splitRing(states);
  if (!rawSegments) {
    return { accepted: false, reason: 'no-safe-cut', claims: [], modelCount: null };
  }
  const segments = rawSegments.map(slots => {
    const flags = slots.flatMap((slot, index) =>
      states[slot] === 1 ? [index + 1] : []);
    const fixed = slots.every(slot => states[slot] === 1);
    const form = closedForm(slots.length, flags);
    return { slots, flags, fixed, ...form };
  });
  const upper = segments.reduce((sum, segment) => sum + segment.upper, 0);
  if (reading !== upper) {
    return { accepted: false, reason: 'reading-mismatch', upper, claims: [], modelCount: null };
  }
  if (segments.some(segment => !segment.attainable)) {
    return {
      accepted: false,
      reason: 'flags-block-maximum',
      upper,
      claims: [],
      modelCount: exactRingModels(states, reading).length,
    };
  }
  const claims = segments.flatMap(segment => {
    if (segment.fixed || segment.slots.length % 2 === 0) return [];
    return segment.slots.flatMap((slot, index) =>
      states[slot] === -1 ?
        [{ slot, value: index % 2 === 0 ? 1 : 0 }] : []);
  });
  const models = exactRingModels(states, reading);
  assert.ok(models.length > 0, '兼容且达到总上限时应有局部模型');
  for (const model of models) {
    for (const claim of claims)
      assert.equal((model >> claim.slot) & 1, claim.value);
  }
  return { accepted: claims.length > 0, reason: claims.length ? 'proved' : 'no-claims',
    upper, segments, claims, modelCount: models.length };
}

function ringStates(input) {
  const state = boardState(input);
  return RING_CELLS.map(cell => cell < 0 ? 0 : state[cell]);
}

function cellClaims(result) {
  return result.claims.map(claim => ({
    cell: RING_CELLS[claim.slot],
    value: claim.value,
  })).sort((a, b) => a.cell - b.cell);
}

const frozen4 = readFrozenInput(4);
const frozen5 = readFrozenInput(5);

const line4States = ringStates(frozen4);
assert.deepEqual(line4States, [0, 1, 0, 0, 0, -1, -1, 1]);
const line4 = reviewRing(line4States, frozen4.evidence[0].value);
assert.equal(line4.reason, 'proved');
assert.equal(line4.upper, 3);
assert.equal(line4.modelCount, 1);
assert.deepEqual(line4.segments.map(segment => segment.slots),
  [[1], [5, 6, 7]]);
assert.deepEqual(line4.segments[1].flags, [3]);
assert.deepEqual(cellClaims(line4), [
  { cell: 23, value: 0 },
  { cell: 24, value: 1 },
]);
assert.ok(cellClaims(line4).every(claim => claim.cell !== 18),
  '已知旗 18 不能作为新定格输出');

const line5States = ringStates(frozen5);
assert.deepEqual(line5States, [0, 1, 0, 0, 0, -1, 0, 1]);
const line5 = reviewRing(line5States, frozen5.evidence[0].value);
assert.equal(line5.reason, 'proved');
assert.equal(line5.upper, 3);
assert.equal(line5.modelCount, 1);
assert.deepEqual(line5.segments.map(segment => segment.slots),
  [[1], [5], [7]]);
assert.deepEqual(cellClaims(line5), [{ cell: 24, value: 1 }]);

// Reading below the sum of segment maxima does not saturate the segments.
const lowerReading = reviewRing(line4States, 2);
assert.equal(lowerReading.reason, 'reading-mismatch');
assert.deepEqual(lowerReading.claims, []);

// An incompatible even segment must poison the entire proof, even though an
// isolated one-cell odd segment would otherwise look forced.
const blockedRing = [0, -1, 1, 1, -1, 0, -1, 0];
const blocked = reviewRing(blockedRing, 3);
assert.equal(blocked.reason, 'flags-block-maximum');
assert.equal(blocked.modelCount, 0);
assert.deepEqual(blocked.claims, []);

// Changing the fourth-segment flag position restores attainability. The odd
// one-cell segment is forced, while the compatible even segment has two
// maximum completions and emits no individual claim.
const repairedRing = [0, -1, 1, -1, -1, 0, -1, 0];
const repaired = reviewRing(repairedRing, 3);
assert.equal(repaired.reason, 'proved');
assert.equal(repaired.modelCount, 2);
assert.deepEqual(repaired.claims, [{ slot: 6, value: 1 }]);

// Without a safe/off-board cut the ring is outside the two-ended segment
// theorem. The all-unknown ring also has two alternating maximum patterns, so
// choosing an arbitrary start cannot force one cell.
const noCutStates = Array(8).fill(-1);
assert.equal(reviewRing(noCutStates, 4).reason, 'no-safe-cut');
assert.equal(exactRingModels(noCutStates, 4).length, 2);

console.log(JSON.stringify({
  review: 'p-mixed-segment-counter-review',
  frozen: {
    line4: {
      inputSha256: EXPECTED[4].inputSha256,
      ringStates: line4States,
      result: cellClaims(line4),
      modelCount: line4.modelCount,
    },
    line5: {
      inputSha256: EXPECTED[5].inputSha256,
      ringStates: line5States,
      result: cellClaims(line5),
      modelCount: line5.modelCount,
    },
  },
  selectedSegmentCases: {
    total: segmentCases.size,
    lengths: selectedLengths,
    fixedCases,
    attainableCases,
    incompatibleCases,
    exhaustiveSubsetScan: false,
  },
  rejectionProbes: {
    allFlagsLength3Maximum: exactSegment(3, [1, 2, 3]).maxGroups,
    allFlagsLength4Maximum: exactSegment(4, [1, 2, 3, 4]).maxGroups,
    incompatibleEvenRingModels: blocked.modelCount,
    compatibleEvenRingModels: repaired.modelCount,
    noCutMaximumModels: exactRingModels(noCutStates, 4).length,
  },
  forcedEvenWithoutClaim: {
    length: 6,
    flags: [1, 2],
    maxGroups: forcedEven.maxGroups,
    maximumCompletions: forcedEven.ways,
  },
}, null, 2));
