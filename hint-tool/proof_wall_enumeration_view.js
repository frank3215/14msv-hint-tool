/* Human-readable display for small complete [W] wall-unit enumerations.
 * The existing wall-unit rule remains the mathematical certificate. This
 * module reconstructs both rings' allowed masks from the replayed state and
 * writes two cards, either for the special readable arc shapes or for a small
 * complete list of joint ring placements. It has no dependency on proof
 * search, certificate replay, or the shared renderer. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine'), require('./proof_core'), require('./proof_view'));
  else root.HintWallEnumerationView = factory(
    root.HintEngine, root.HintProofCore, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (E, Core, View) {
  'use strict';

  const { SAFE, MINE, UNK } = Core;
  const MAX_LAYOUTS = 4; // presentation budget on complete anchor layouts
  const MAX_JOINT_MODELS = 4; // complete two-ring models shown as a small enumeration
  const MAX_VISIBLE_RAW_PAIRS = 16; // raw window pairings shown for one anchor window
  const MAX_COMPACT_ORDERS = 2; // distinct length orders shown for one receiver arc
  const MAX_COMPACT_MODELS = MAX_LAYOUTS; // complete final schemes shown by the compact view
  const PAIR_BUDGET = 64; // separate budget on unordered authorized pairs
  const NON_WALL_FLAGS = [
    'multi', 'liar', 'cross', 'cancellation', 'signed',
    'domino', 'snake', 'conn', 'outside', 'quad', 'triple',
  ];
  const COLORS = ['blue', 'orange', 'violet', 'mint'];

  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const isTargetObject = value => Boolean(value) && typeof value === 'object' &&
    Number.isInteger(value.cell) && (value.value === SAFE || value.value === MINE);
  const isStepLike = value => Boolean(value) && typeof value === 'object' &&
    (value.kind === 'derive' || Boolean(value.rule));

  function sameConclusions(left, right) {
    if (!Array.isArray(left) || !Array.isArray(right) || left.length !== right.length)
      return false;
    const key = item => item?.cell * 2 + item?.val;
    const a = left.map(key).sort((x, y) => x - y);
    const b = right.map(key).sort((x, y) => x - y);
    return a.every((value, index) => value === b[index]);
  }

  function sameNumbers(left, right) {
    return left.length === right.length && left.every((value, index) => value === right[index]);
  }

  function layoutKey(cells) {
    return sorted(cells).join(',');
  }

  function sameLayoutSet(left, right) {
    const a = left.map(layoutKey).sort();
    const b = right.map(layoutKey).sort();
    return sameNumbers(a, b);
  }

  function adjacentRingPositions(left, right) {
    return (left + 1) % 8 === right || (right + 1) % 8 === left;
  }

  function receiverState(base, localB, shared, row) {
    const sharedSet = new Set(shared);
    const rowMines = new Set(row.sharedCells);
    return localB.ring.map(cell => {
      if (cell < 0) return SAFE;
      if (base.before[cell] === SAFE || base.before[cell] === MINE)
        return base.before[cell];
      if (sharedSet.has(cell)) return rowMines.has(cell) ? MINE : SAFE;
      return UNK;
    });
  }

  function ringArcs(ring, before) {
    const cut = ring.findIndex(cell => cell < 0 || before[cell] === SAFE);
    if (cut < 0) return [ring.slice()];
    const result = [];
    let arc = [];
    for (let step = 1; step <= ring.length; step++) {
      const cell = ring[(cut + step) % ring.length];
      if (cell >= 0 && before[cell] !== SAFE) arc.push(cell);
      else if (arc.length) {
        result.push(arc);
        arc = [];
      }
    }
    return result;
  }

  function maskOf(local, cells) {
    const wanted = new Set(cells);
    return local.ring.reduce((mask, cell, index) =>
      mask | (wanted.has(cell) ? 1 << index : 0), 0);
  }

  function maskCells(local, mask) {
    return local.ring
      .filter((cell, index) => cell >= 0 && Boolean(mask & (1 << index)))
      .sort((a, b) => a - b);
  }

  function sameMaskSet(expected, actual) {
    const left = expected.slice().sort((a, b) => a - b);
    const right = actual.slice().sort((a, b) => a - b);
    return sameNumbers(left, right);
  }

  function explainableDomain(local, before, limit = MAX_LAYOUTS) {
    if (!local || !local.clue || !Array.isArray(local.ring) || !Array.isArray(local.masks) ||
        local.ring.length !== 8) return null;
    if (local.ring.some(cell => cell >= 0 && before[cell] === MINE)) return null;
    const arcs = ringArcs(local.ring, before);
    if (arcs.length !== 1) return null;
    const arc = arcs[0];
    if (!arc.length || arc.some(cell => before[cell] !== UNK)) return null;
    const lengths = [...String(local.clue.value)].map(Number);
    if (!lengths.length || lengths.some(length => !Number.isInteger(length) || length < 1))
      return null;

    // One consecutive run on one open arc: its starting cell can be any
    // position that leaves enough room inside the arc, and each start fixes
    // the whole run. These windows are therefore the complete source list.
    if (lengths.length === 1) {
      const length = lengths[0];
      if (length < 2 || length >= arc.length) return null;
      const candidates = [];
      for (let start = 0; start + length <= arc.length; start++)
        candidates.push({ cells: arc.slice(start, start + length), start });
      if (candidates.length < 2 || candidates.length > limit ||
          !sameMaskSet(candidates.map(candidate => maskOf(local, candidate.cells)), local.masks))
        return null;
      return {
        kind: 'window', arc: arc.slice(), length, starts: candidates.length,
        candidates, lengths,
      };
    }

    // k isolated single mines on a 2k-cell open arc. Pair adjacent cells along
    // the arc from one end to the other: each pair holds at most one mine and
    // all k pairs must contain one. Choosing the later cell of a pair forbids
    // the earlier cell of the next pair, so the only choices switch once from
    // early cells to later cells (or take all early/all later).
    if (lengths.every(length => length === 1) && arc.length === 2 * lengths.length) {
      const k = lengths.length;
      const pairs = Array.from({ length: k }, (_, index) => [arc[2 * index], arc[2 * index + 1]]);
      const candidates = [];
      for (let leftCount = k; leftCount >= 0; leftCount--) {
        const cells = pairs.map((pair, index) => pair[index < leftCount ? 0 : 1]);
        candidates.push({ cells, leftCount });
      }
      if (candidates.length < 2 || candidates.length > limit ||
          !sameMaskSet(candidates.map(candidate => maskOf(local, candidate.cells)), local.masks))
        return null;
      return {
        kind: 'paired-single', arc: arc.slice(), pairs, candidates, lengths,
      };
    }
    return null;
  }

  // Only the shared-cell membership key matters for joining two local rings.
  function sharedKey(local, shared, mask) {
    return shared.map(cell => {
      const index = local.ring.indexOf(cell);
      return String(Number(index >= 0 && Boolean(mask & (1 << index))));
    }).join('');
  }

  function explainIsolatedRow(base, localB, shared, row, total) {
    const ring = localB.ring;
    const state = receiverState(base, localB, shared, row);
    const sharedMines = sorted(row.sharedCells);
    const sharedEmpty = sorted(shared.filter(cell => !row.sharedCells.includes(cell)));
    const mineIdx = [];
    const unknownIdx = [];
    state.forEach((value, index) => {
      if (value === MINE) mineIdx.push(index);
      else if (value === UNK) unknownIdx.push(index);
    });
    const mines = sorted(mineIdx.map(index => ring[index]));
    const actual = row.matches.map(match => match.cells.slice());
    const baseReason = { total, mines, sharedMines, sharedEmpty };

    for (let i = 0; i < mineIdx.length; i++) {
      for (let j = i + 1; j < mineIdx.length; j++) {
        if (!adjacentRingPositions(mineIdx[i], mineIdx[j])) continue;
        if (actual.length) return null;
        return {
          ...baseReason, kind: 'isolated-impossible-adjacent-mines',
          adjacentPair: sorted([ring[mineIdx[i]], ring[mineIdx[j]]]),
        };
      }
    }
    if (mines.length > total) {
      if (actual.length) return null;
      return { ...baseReason, kind: 'isolated-impossible-too-many' };
    }
    if (total === 0) {
      if (!sameLayoutSet([[]], actual)) return null;
      return { ...baseReason, kind: 'isolated-zero' };
    }

    const blockedIdx = new Set();
    for (const index of mineIdx) {
      for (const neighbor of [(index + 7) % 8, (index + 1) % 8]) {
        if (state[neighbor] === UNK) blockedIdx.add(neighbor);
      }
    }
    const candidateIdx = unknownIdx.filter(index => !blockedIdx.has(index));
    const blocked = sorted([...blockedIdx].map(index => ring[index]));
    const candidates = sorted(candidateIdx.map(index => ring[index]));
    const withCandidates = { ...baseReason, blocked, candidates };

    if (mines.length === total) {
      if (!sameLayoutSet([mines], actual)) return null;
      return { ...withCandidates, kind: 'isolated-full' };
    }

    const needed = total - mines.length;
    if (candidateIdx.length < needed) {
      if (actual.length) return null;
      return { ...withCandidates, kind: 'isolated-impossible-short', needed };
    }

    const expected = [];
    const candidateCount = candidateIdx.length;
    for (let bits = 0; bits < (1 << candidateCount); bits++) {
      const chosenIdx = [];
      for (let index = 0; index < candidateCount; index++)
        if (bits & (1 << index)) chosenIdx.push(candidateIdx[index]);
      if (chosenIdx.length !== needed) continue;
      let independent = true;
      for (let i = 0; i < chosenIdx.length && independent; i++)
        for (let j = i + 1; j < chosenIdx.length; j++)
          if (adjacentRingPositions(chosenIdx[i], chosenIdx[j])) {
            independent = false;
            break;
          }
      if (independent)
        expected.push(sorted([...mineIdx, ...chosenIdx].map(index => ring[index])));
    }
    if (!expected.length) {
      if (actual.length) return null;
      if (candidateIdx.length === needed) {
        for (let i = 0; i < candidateIdx.length; i++) {
          for (let j = i + 1; j < candidateIdx.length; j++) {
            if (!adjacentRingPositions(candidateIdx[i], candidateIdx[j])) continue;
            return {
              ...withCandidates, kind: 'isolated-impossible-adjacent-candidates', needed,
              adjacentPair: sorted([ring[candidateIdx[i]], ring[candidateIdx[j]]]),
            };
          }
        }
      }
      return null;
    }
    if (!sameLayoutSet(expected, actual)) return null;
    if (expected.length === 1) {
      const chosen = expected[0];
      const allCandidatesChosen = candidates.length === needed &&
        candidates.every(cell => chosen.includes(cell));
      return {
        ...withCandidates, kind: allCandidatesChosen ? 'isolated-forced' : 'isolated-unique',
        needed, chosen,
      };
    }
    return { ...withCandidates, kind: 'isolated-residual', needed };
  }

  function explainWindowRow(base, localB, shared, row, length) {
    const ring = localB.ring;
    const state = receiverState(base, localB, shared, row);
    const sharedMines = sorted(row.sharedCells);
    const sharedEmpty = sorted(shared.filter(cell => !row.sharedCells.includes(cell)));
    const mineIdx = [];
    state.forEach((value, index) => {
      if (value === MINE) mineIdx.push(index);
    });
    const mines = sorted(mineIdx.map(index => ring[index]));
    const actual = row.matches.map(match => match.cells.slice());
    const baseReason = {
      runLength: length, mines, sharedMines, sharedEmpty,
    };

    const byMask = new Map();
    for (let start = 0; start < 8; start++) {
      const indexes = [];
      let possible = true;
      for (let step = 0; step < length; step++) {
        const index = (start + step) % 8;
        indexes.push(index);
        if (state[index] !== UNK && state[index] !== MINE) possible = false;
      }
      if (!possible || !mineIdx.every(index => indexes.includes(index))) continue;
      const mask = indexes.reduce((value, index) => value | (1 << index), 0);
      if (!byMask.has(mask))
        byMask.set(mask, sorted(indexes.map(index => ring[index]).filter(cell => cell >= 0)));
    }
    const predicted = [...byMask.values()];
    if (!sameLayoutSet(predicted, actual)) return null;

    if (!predicted.length) {
      if (mines.length > length)
        return { ...baseReason, kind: 'window-impossible-too-many' };
      if (mines.length === 1 && length === 2) {
        const index = mineIdx[0];
        const neighbors = [(index + 7) % 8, (index + 1) % 8];
        if (neighbors.every(neighbor => state[neighbor] === SAFE)) {
          return {
            ...baseReason, kind: 'window-impossible-single', mine: ring[index],
            neighbors: neighbors.map(neighbor => ({
              offboard: ring[neighbor] < 0,
              cell: ring[neighbor],
            })),
          };
        }
      }
      if (!mines.length) {
        let maxRun = 0;
        for (let start = 0; start < 8; start++) {
          if (state[start] === SAFE) continue;
          let run = 0;
          while (run < 8 && state[(start + run) % 8] !== SAFE) run++;
          if (run > maxRun) maxRun = run;
        }
        return { ...baseReason, kind: 'window-impossible-stretch', maxRun };
      }
      return { ...baseReason, kind: 'window-impossible-contains-mines' };
    }
    if (predicted.length === 1) {
      const layout = predicted[0];
      if (mines.length === length && sameLayoutSet([mines], [layout]))
        return { ...baseReason, kind: 'window-full', layout };
      return { ...baseReason, kind: 'window-forced', layout };
    }
    return { ...baseReason, kind: 'window-multiple', count: predicted.length };
  }

  function explainReceiverRow(base, localB, shared, row) {
    const lengths = [...String(localB.clue.value)].map(Number);
    const sharedMines = sorted(row.sharedCells);
    const sharedEmpty = sorted(shared.filter(cell => !row.sharedCells.includes(cell)));
    if (lengths.length === 1 && lengths[0] === 0) {
      const actual = row.matches.map(match => match.cells.slice());
      if (!sameLayoutSet([[]], actual)) return null;
      return {
        kind: 'isolated-zero', total: 0, mines: [], sharedMines, sharedEmpty,
        blocked: [], candidates: [],
      };
    }
    if (!lengths.length || lengths.some(value => !Number.isInteger(value) || value < 1))
      return null;
    if (lengths.every(value => value === 1))
      return explainIsolatedRow(base, localB, shared, row, lengths.length);
    if (lengths.length === 1)
      return explainWindowRow(base, localB, shared, row, lengths[0]);
    return null;
  }

  function baseContext(proof, before) {
    if (!proof || typeof proof !== 'object' || Array.isArray(proof) || proof.wall !== true)
      return null;
    for (const flag of NON_WALL_FLAGS) if (proof[flag]) return null;
    const N = proof.N;
    if (!Number.isInteger(N) || N < 1) return null;
    const rows = proof.rows;
    if (!Core.validRows(N, rows, true)) return null;
    const n = N * N;
    if ((!Array.isArray(before) && !ArrayBuffer.isView(before)) || before.length !== n)
      return null;
    const state = Array.from(before);
    if (state.some(value => value !== UNK && value !== SAFE && value !== MINE)) return null;
    const initial = Core.parseRows(N, rows, true);
    for (let cell = 0; cell < n; cell++)
      if (initial[cell] !== UNK && state[cell] !== initial[cell]) return null;
    if (!Array.isArray(proof.clues)) return null;

    // Keep the authorized catalog lazy: only .cell is read here, so the
    // readings of unused clues and their getters are never copied or scanned.
    const catalog = [];
    const seen = new Set();
    for (let index = 0; index < proof.clues.length; index++) {
      const clue = proof.clues[index];
      if (!clue || typeof clue !== 'object') return null;
      let cell;
      try { cell = clue.cell; } catch (_) { return null; }
      if (!Number.isInteger(cell) || cell < 0 || cell >= n || seen.has(cell)) return null;
      seen.add(cell);
      catalog.push({ index, cell, ref: clue });
    }
    if (catalog.length < 2) return null;
    if (proof.evidence !== undefined && !Array.isArray(proof.evidence)) return null;
    return {
      N, n, rows: rows.slice(), before: state, catalog,
      evidence: proof.evidence,
    };
  }

  function entryFor(base, cell) {
    return base.catalog.find(entry => entry.cell === cell) || null;
  }

  function materializeClue(entry) {
    if (!entry) return null;
    let value;
    try { value = entry.ref.value; } catch (_) { return null; }
    // W readings are canonical nonnegative wall values. Signed variants and
    // non-numeric/signed readings are outside this presentation.
    if (typeof value !== 'number' || !Number.isInteger(value) || value < 0 ||
        !E.WALL_VALUES.includes(value)) return null;
    return { cell: entry.cell, value };
  }

  function evidenceAuthorizes(base, clues) {
    if (base.evidence === undefined) return true;
    for (const clue of clues) {
      let found = false;
      for (const item of base.evidence) {
        if (!item || item.kind !== 'clue' || item.cell !== clue.cell) continue;
        let value;
        try { value = item.value; } catch (_) { return false; }
        if (value !== clue.value) return false;
        found = true;
      }
      if (!found) return false;
    }
    return true;
  }

  function authorizeClues(base, clues) {
    if (!clues || clues.some(clue => !clue)) return false;
    if (!evidenceAuthorizes(base, clues)) return false;
    return !Core.clueEvidenceError(
      base.N, base.rows, base.before, clues, false, false, true);
  }

  function localDomain(N, before, clue) {
    const ring = E.wallRing(N, N, clue.cell);
    return {
      clue: { cell: clue.cell, value: clue.value },
      ring: ring.slice(),
      masks: E.wallDomain(ring, clue.value, before).slice(),
    };
  }

  function projectionKey(local, shared, mask) {
    return shared.map(cell => {
      const index = local.ring.indexOf(cell);
      return index >= 0 && Boolean(mask & (1 << index)) ? '1' : '0';
    }).join('');
  }

  function groupedByShared(local, shared) {
    const groups = new Map();
    for (const mask of local.masks) {
      const key = projectionKey(local, shared, mask);
      if (!groups.has(key)) groups.set(key, []);
      groups.get(key).push(mask);
    }
    return groups;
  }


  function runDigits(value) {
    const digits = [...String(value)].map(Number);
    return digits.length && digits.every(length =>
      Number.isInteger(length) && length >= 1) ? digits : null;
  }

  function ringMask(ring, cells) {
    const wanted = new Set(cells);
    return ring.reduce((mask, cell, index) =>
      mask | (cell >= 0 && wanted.has(cell) ? 1 << index : 0), 0);
  }

  function ringAdjacentCells(ring, left, right) {
    const a = ring.indexOf(left), b = ring.indexOf(right);
    return a >= 0 && b >= 0 && adjacentRingPositions(a, b);
  }

  function listArcWindows(ring, arcs, length) {
    const windows = [];
    arcs.forEach((arc, arcIndex) => {
      if (arc.length < length) return;
      for (let start = 0; start + length <= arc.length; start++) {
        const cells = arc.slice(start, start + length);
        windows.push({
          length, cells, mask: ringMask(ring, cells), arcIndex, start,
        });
      }
    });
    return windows;
  }

  function chooseWindowSets(windows, count, limit) {
    if (!Number.isInteger(count) || count < 1) return null;
    if (windows.length < count) return [];
    const result = [], chosen = [];
    const visit = start => {
      if (result.length > limit) return;
      if (chosen.length === count) {
        result.push(chosen.slice());
        return;
      }
      const need = count - chosen.length;
      for (let index = start; index <= windows.length - need; index++) {
        chosen.push(windows[index]);
        visit(index + 1);
        chosen.pop();
        if (result.length > limit) return;
      }
    };
    visit(0);
    return result.length > limit ? null : result;
  }

  function anchorWindowDomain(local, before) {
    if (!local || !local.clue || !Array.isArray(local.ring) ||
        local.ring.length !== 8 || !Array.isArray(local.masks) ||
        !local.masks.length) return null;
    if (local.ring.some(cell => cell >= 0 && before[cell] === MINE)) return null;
    if (!local.ring.some(cell =>
      cell < 0 || (cell >= 0 && before[cell] === SAFE))) return null;
    const digits = runDigits(local.clue.value);
    if (!digits || digits.length !== 1) return null;
    const length = digits[0];
    const arcs = ringArcs(local.ring, before);
    const windows = listArcWindows(local.ring, arcs, length);
    if (!windows.length || windows.length > MAX_LAYOUTS) return null;
    if (windows.some(window => window.cells.some(cell => before[cell] !== UNK)))
      return null;
    if (!sameMaskSet(windows.map(window => window.mask), local.masks)) return null;
    return {
      length, arcs, windows,
      safe: sorted(local.ring.filter(cell => cell >= 0 && before[cell] === SAFE)),
      outside: local.ring.filter(cell => cell < 0).length,
    };
  }

  function classifyReceiverPair(ring, windows, fixedMines, fixedEmpty) {
    for (let i = 0; i < windows.length; i++) {
      for (let j = i + 1; j < windows.length; j++) {
        const overlap = windows[i].cells.filter(cell =>
          windows[j].cells.includes(cell));
        if (overlap.length)
          return { status: 'touching', kind: 'overlap', cells: sorted(overlap) };
        let adjacent = null;
        for (const left of windows[i].cells) {
          for (const right of windows[j].cells) {
            if (ringAdjacentCells(ring, left, right)) {
              adjacent = sorted([left, right]);
              break;
            }
          }
          if (adjacent) break;
        }
        if (adjacent)
          return { status: 'touching', kind: 'adjacent', pair: adjacent };
      }
    }
    const unionSet = new Set();
    for (const window of windows)
      for (const cell of window.cells) unionSet.add(cell);
    const union = sorted([...unionSet]);
    if (union.some(cell => fixedEmpty.includes(cell))) return null;
    const missing = fixedMines.filter(cell => !unionSet.has(cell));
    if (missing.length) return { status: 'missing-mines', missing };
    return { status: 'legal', cells: union, mask: ringMask(ring, union) };
  }

  function analyzeVisibleRow(base, localB, receiver, shared, anchorWindow, receiverDigits) {
    const after = base.before.slice();
    const anchorSet = new Set(anchorWindow.cells);
    for (const cell of shared)
      after[cell] = anchorSet.has(cell) ? MINE : SAFE;
    const sharedMines = sorted(shared.filter(cell => anchorSet.has(cell)));
    const sharedEmpty = sorted(shared.filter(cell => !anchorSet.has(cell)));
    const baseSafe = sorted(localB.ring.filter(cell =>
      cell >= 0 && base.before[cell] === SAFE));
    const fixedEmpty = sorted(localB.ring.filter(cell =>
      cell >= 0 && after[cell] === SAFE));
    const fixedMines = sorted(localB.ring.filter(cell =>
      cell >= 0 && after[cell] === MINE));
    const arcs = ringArcs(localB.ring, after);
    const counts = new Map();
    for (const length of receiverDigits)
      counts.set(length, (counts.get(length) || 0) + 1);
    const groups = [...counts].sort((a, b) => a[0] - b[0]).map(([length, count]) => ({
      length, count, windows: listArcWindows(localB.ring, arcs, length),
    }));
    let rawPairs = [[]];
    for (const group of groups) {
      const selections = chooseWindowSets(
        group.windows, group.count, MAX_VISIBLE_RAW_PAIRS);
      if (!selections) return null;
      if (!selections.length) {
        rawPairs = [];
        break;
      }
      const next = [];
      for (const prefix of rawPairs) {
        for (const selection of selections) {
          next.push([...prefix, ...selection]);
          if (next.length > MAX_VISIBLE_RAW_PAIRS) return null;
        }
      }
      rawPairs = next;
    }
    if (rawPairs.length > MAX_VISIBLE_RAW_PAIRS) return null;
    const pairs = [], legal = [];
    for (const combo of rawPairs) {
      const classified = classifyReceiverPair(
        localB.ring, combo, fixedMines, fixedEmpty);
      if (!classified) return null;
      pairs.push({
        segments: combo.map(window => ({
          length: window.length, cells: window.cells.slice(),
        })),
        ...classified,
      });
      if (classified.status === 'legal')
        legal.push({ cells: classified.cells.slice(), mask: classified.mask });
    }
    if (legal.length > 1) return null;
    const rowMasks = E.wallDomain(localB.ring, receiver.value, after);
    const predictedMasks = legal.map(item => item.mask).sort((a, b) => a - b);
    const actualMasks = rowMasks.slice().sort((a, b) => a - b);
    if (!sameNumbers(predictedMasks, actualMasks)) return null;
    const legalLayout = legal[0] || null;
    const fullMines = legalLayout
      ? sorted([...new Set([...anchorWindow.cells, ...legalLayout.cells])]) : null;
    return {
      anchorCells: anchorWindow.cells.slice(),
      anchorMask: anchorWindow.mask,
      sharedMines, sharedEmpty,
      baseSafe, fixedEmpty, fixedMines,
      arcs, groups, rawPairs: pairs, legal: legalLayout,
      rowMasks, fullMines,
    };
  }

  function buildVisibleAnalysis(base, anchor, receiver, localA, localB, checked,
      target, expectedConclusions) {
    if (!localA.masks.length || !localB.masks.length) return null;
    if (localA.ring.some(cell => cell >= 0 && base.before[cell] === MINE) ||
        localB.ring.some(cell => cell >= 0 && base.before[cell] === MINE)) return null;
    const anchorInfo = anchorWindowDomain(localA, base.before);
    if (!anchorInfo) return null;
    const receiverDigits = runDigits(receiver.value);
    if (!receiverDigits) return null;

    const shared = sorted(checked.shared || []);
    if (!shared.length || shared.some(cell =>
      !localA.ring.includes(cell) || !localB.ring.includes(cell) ||
      base.before[cell] !== UNK)) return null;
    if (!localA.ring.includes(target.cell) && !localB.ring.includes(target.cell))
      return null;

    const rows = anchorInfo.windows.map(window =>
      analyzeVisibleRow(base, localB, receiver, shared, window, receiverDigits));
    if (rows.some(row => !row)) return null;
    const viableRows = rows.filter(row => row.legal);
    if (!viableRows.length) return null;
    for (const row of viableRows) {
      for (const item of expectedConclusions) {
        const holds = item.val === MINE
          ? row.fullMines.includes(item.cell)
          : !row.fullMines.includes(item.cell);
        if (!holds) return null;
      }
    }

    const joint = Core.wallPair(base.before, localA, localB);
    if (!joint || !joint.agreement.length ||
        !sameNumbers(shared, sorted(joint.shared || []))) return null;
    const predictedA = sorted([...new Set(viableRows.map(row => row.anchorMask))]);
    const predictedB = sorted([...new Set(viableRows.map(row => row.legal.mask))]);
    const actualA = joint.layouts[0].masks.slice().sort((a, b) => a - b);
    const actualB = joint.layouts[1].masks.slice().sort((a, b) => a - b);
    if (!sameNumbers(predictedA, actualA) ||
        !sameNumbers(predictedB, actualB)) return null;
    const jointConclusions = Core.wallConclusions(base.before, joint.layouts);
    if (!sameConclusions(jointConclusions, expectedConclusions)) return null;

    return {
      mode: 'visible-window-pairs',
      anchor: { ...anchor },
      receiver: { ...receiver },
      clues: [{ ...anchor }, { ...receiver }],
      refs: { source: anchor.cell, receiver: receiver.cell },
      evidence: [
        { kind: 'clue', ...anchor },
        { kind: 'clue', ...receiver },
      ],
      anchorRing: localA.ring.slice(),
      receiverRing: localB.ring.slice(),
      anchorMasks: localA.masks.slice(),
      receiverMasks: localB.masks.slice(),
      anchorLength: anchorInfo.length,
      anchorSafe: anchorInfo.safe.slice(),
      anchorOutside: anchorInfo.outside,
      anchorArcs: anchorInfo.arcs.map(arc => arc.slice()),
      anchorWindows: anchorInfo.windows.map(window => ({
        length: window.length, cells: window.cells.slice(), mask: window.mask,
      })),
      receiverOutside: localB.ring.filter(cell => cell < 0).length,
      shared,
      rows: rows.map(row => ({
        anchorCells: row.anchorCells.slice(),
        anchorMask: row.anchorMask,
        sharedMines: row.sharedMines.slice(),
        sharedEmpty: row.sharedEmpty.slice(),
        receiverBaseSafe: row.baseSafe.slice(),
        receiverFixedEmpty: row.fixedEmpty.slice(),
        receiverFixedMines: row.fixedMines.slice(),
        receiverArcs: row.arcs.map(arc => arc.slice()),
        windowGroups: row.groups.map(group => ({
          length: group.length,
          count: group.count,
          windows: group.windows.map(window => ({
            length: window.length, cells: window.cells.slice(), mask: window.mask,
          })),
        })),
        rawPairs: row.rawPairs.map(pair => ({
          segments: pair.segments.map(segment => ({
            length: segment.length, cells: segment.cells.slice(),
          })),
          status: pair.status,
          ...(pair.kind ? { kind: pair.kind } : {}),
          ...(pair.cells ? { cells: pair.cells.slice() } : {}),
          ...(pair.pair ? { pair: pair.pair.slice() } : {}),
          ...(pair.missing ? { missing: pair.missing.slice() } : {}),
          ...(pair.mask !== undefined ? { mask: pair.mask } : {}),
        })),
        legal: row.legal
          ? { cells: row.legal.cells.slice(), mask: row.legal.mask } : null,
        receiverMasks: row.rowMasks.slice(),
        fullMines: row.fullMines ? row.fullMines.slice() : null,
      })),
      conclusions: expectedConclusions.map(item => ({ cell: item.cell, val: item.val })),
      conclusionsTargetFirst: [
        ...expectedConclusions.filter(item =>
          item.cell === target.cell && item.val === target.value),
        ...expectedConclusions.filter(item =>
          !(item.cell === target.cell && item.val === target.value))
          .sort((left, right) => left.cell - right.cell),
      ].map(item => ({ cell: item.cell, val: item.val })),
      target: { ...target },
      targetInA: localA.ring.includes(target.cell),
      targetInB: localB.ring.includes(target.cell),
    };
  }


  function distinctPermutations(values, limit) {
    const counts = new Map();
    for (const value of values) counts.set(value, (counts.get(value) || 0) + 1);
    const keys = [...counts.keys()].sort((a, b) => a - b);
    const result = [], current = [];
    const visit = () => {
      if (result.length > limit) return;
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
        if (result.length > limit) return;
      }
    };
    visit();
    return result.length > limit ? null : result;
  }

  function placeCompactOrder(ring, arc, fixedMines, fixedEmpty, order) {
    const segments = [], gapCells = [], mineCells = [];
    let position = 0;
    for (let index = 0; index < order.length; index++) {
      const length = order[index];
      const cells = arc.slice(position, position + length);
      if (cells.length !== length) return null;
      segments.push({ length, cells });
      mineCells.push(...cells);
      position += length;
      if (index < order.length - 1) {
        gapCells.push(arc[position]);
        position++;
      }
    }
    if (position !== arc.length) return null;
    const mineSet = new Set(mineCells);
    const missedMines = sorted(fixedMines.filter(cell => !mineSet.has(cell)));
    const blockedSegments = [];
    segments.forEach((segment, index) => {
      const blockedCells = segment.cells.filter(cell => fixedEmpty.includes(cell));
      if (blockedCells.length)
        blockedSegments.push({
          index: index + 1, length: segment.length,
          cells: blockedCells,
        });
    });
    const blockedCells = sorted([...new Set(
      blockedSegments.flatMap(segment => segment.cells))]);
    const status = blockedSegments.length ? 'fixed-empty'
      : missedMines.length ? 'missed-mines' : 'kept';
    return {
      order: order.slice(),
      segments: segments.map(segment => ({
        length: segment.length, cells: segment.cells.slice(),
      })),
      gapCells: gapCells.slice(),
      mineCells: sorted(mineCells),
      mask: ringMask(ring, mineCells),
      status,
      missedMines,
      blockedSegments,
      blockedCells,
    };
  }

  function analyzeCompactRow(base, localB, receiver, shared, window, receiverDigits) {
    const after = base.before.slice();
    const anchorSet = new Set(window.cells);
    for (const cell of shared)
      after[cell] = anchorSet.has(cell) ? MINE : SAFE;
    const sharedMines = sorted(shared.filter(cell => anchorSet.has(cell)));
    const sharedEmpty = sorted(shared.filter(cell => !anchorSet.has(cell)));
    const receiverBaseSafe = sorted(localB.ring.filter(cell =>
      cell >= 0 && base.before[cell] === SAFE));
    if (!localB.ring.some(cell => cell < 0 || after[cell] === SAFE)) return null;
    const fixedMines = sorted(localB.ring.filter(cell =>
      cell >= 0 && after[cell] === MINE));
    const fixedEmpty = sorted(localB.ring.filter(cell =>
      cell >= 0 && after[cell] === SAFE));
    const arcs = ringArcs(localB.ring, after);
    if (arcs.length !== 1) return null;
    const arc = arcs[0];
    if (!arc.length) return null;
    const arcLength = arc.length;
    const required = receiverDigits.reduce((sum, length) => sum + length, 0) +
      receiverDigits.length - 1;
    if (arcLength > required) return null;
    const rowMasks = sorted(E.wallDomain(localB.ring, receiver.value, after));
    const baseRow = {
      anchorCells: window.cells.slice(),
      anchorMask: window.mask,
      sharedMines, sharedEmpty, receiverBaseSafe, fixedMines, fixedEmpty,
      arcs: [arc.slice()], arc: arc.slice(), arcLength,
      segments: receiverDigits.slice(), required,
    };
    if (arcLength < required) {
      if (rowMasks.length) return null;
      return {
        ...baseRow, status: 'short', orders: [], keptOrders: [],
        rowMasks, elimination: { kind: 'arc-too-short' },
      };
    }
    const permutations = distinctPermutations(receiverDigits, MAX_COMPACT_ORDERS);
    if (!permutations) return null;
    const orders = [];
    for (const permutation of permutations) {
      const order = placeCompactOrder(
        localB.ring, arc, fixedMines, fixedEmpty, permutation);
      if (!order) return null;
      orders.push(order);
    }
    const keptOrders = orders.filter(order => order.status === 'kept');
    const predictedMasks = sorted(keptOrders.map(order => order.mask));
    if (!sameNumbers(predictedMasks, rowMasks)) return null;
    if (orders.some(order => order.status !== 'kept' && rowMasks.includes(order.mask)))
      return null;
    return {
      ...baseRow, status: 'exact', orders,
      keptOrders: keptOrders.map(order => ({ ...order })),
      rowMasks,
    };
  }

  function buildCompactAnalysis(base, anchor, receiver, localA, localB, checked,
      target, expectedConclusions) {
    if (!localA.masks.length || !localB.masks.length) return null;
    if (localA.ring.some(cell => cell >= 0 && base.before[cell] === MINE) ||
        localB.ring.some(cell => cell >= 0 && base.before[cell] === MINE)) return null;
    const anchorInfo = anchorWindowDomain(localA, base.before);
    if (!anchorInfo) return null;
    const receiverDigits = runDigits(receiver.value);
    if (!receiverDigits) return null;
    const shared = sorted(checked.shared || []);
    if (!shared.length || shared.some(cell =>
      !localA.ring.includes(cell) || !localB.ring.includes(cell) ||
      base.before[cell] !== UNK)) return null;
    if (!localA.ring.includes(target.cell) && !localB.ring.includes(target.cell))
      return null;

    const rows = [];
    for (const window of anchorInfo.windows) {
      const row = analyzeCompactRow(
        base, localB, receiver, shared, window, receiverDigits);
      if (!row) return null;
      rows.push(row);
    }
    const viable = [];
    rows.forEach((row, rowIndex) => {
      row.keptOrders.forEach((order, orderIndex) => {
        viable.push({
          rowIndex, orderIndex,
          anchorCells: row.anchorCells.slice(),
          anchorMask: row.anchorMask,
          receiverOrder: order.order.slice(),
          receiverCells: order.mineCells.slice(),
          receiverMask: order.mask,
          receiverSegments: order.segments.map(segment => ({
            length: segment.length, cells: segment.cells.slice(),
          })),
          receiverGaps: order.gapCells.slice(),
          fullMines: sorted([...new Set([...row.anchorCells, ...order.mineCells])]),
        });
      });
    });
    if (!viable.length || viable.length > MAX_COMPACT_MODELS) return null;

    const joint = Core.wallPair(base.before, localA, localB);
    if (!joint || !joint.agreement.length ||
        !sameNumbers(shared, sorted(joint.shared || []))) return null;
    const predictedA = sorted([...new Set(viable.map(model => model.anchorMask))]);
    const predictedB = sorted([...new Set(viable.map(model => model.receiverMask))]);
    const actualA = joint.layouts[0].masks.slice().sort((a, b) => a - b);
    const actualB = joint.layouts[1].masks.slice().sort((a, b) => a - b);
    if (!sameNumbers(predictedA, actualA) ||
        !sameNumbers(predictedB, actualB)) return null;
    const jointConclusions = Core.wallConclusions(base.before, joint.layouts);
    if (!sameConclusions(jointConclusions, expectedConclusions)) return null;
    for (const model of viable) {
      for (const item of expectedConclusions) {
        const holds = item.val === MINE
          ? model.fullMines.includes(item.cell)
          : !model.fullMines.includes(item.cell);
        if (!holds) return null;
      }
    }

    return {
      mode: 'compact-window-min-gap',
      anchor: { ...anchor },
      receiver: { ...receiver },
      clues: [{ ...anchor }, { ...receiver }],
      refs: { source: anchor.cell, receiver: receiver.cell },
      evidence: [
        { kind: 'clue', ...anchor },
        { kind: 'clue', ...receiver },
      ],
      anchorRing: localA.ring.slice(),
      receiverRing: localB.ring.slice(),
      anchorMasks: localA.masks.slice(),
      receiverMasks: localB.masks.slice(),
      anchorLength: anchorInfo.length,
      anchorSafe: anchorInfo.safe.slice(),
      anchorOutside: anchorInfo.outside,
      anchorArcs: anchorInfo.arcs.map(arc => arc.slice()),
      anchorWindows: anchorInfo.windows.map(window => ({
        length: window.length, cells: window.cells.slice(), mask: window.mask,
      })),
      receiverOutside: localB.ring.filter(cell => cell < 0).length,
      shared,
      rows: rows.map(row => ({
        anchorCells: row.anchorCells.slice(),
        anchorMask: row.anchorMask,
        sharedMines: row.sharedMines.slice(),
        sharedEmpty: row.sharedEmpty.slice(),
        receiverBaseSafe: row.receiverBaseSafe.slice(),
        fixedMines: row.fixedMines.slice(),
        fixedEmpty: row.fixedEmpty.slice(),
        receiverArcs: row.arcs.map(arc => arc.slice()),
        receiverArc: row.arc.slice(),
        arcLength: row.arcLength,
        segments: row.segments.slice(),
        required: row.required,
        status: row.status,
        elimination: row.elimination ? { ...row.elimination } : null,
        orders: row.orders.map(order => ({
          order: order.order.slice(),
          segments: order.segments.map(segment => ({
            length: segment.length, cells: segment.cells.slice(),
          })),
          gapCells: order.gapCells.slice(),
          mineCells: order.mineCells.slice(),
          mask: order.mask,
          status: order.status,
          missedMines: order.missedMines.slice(),
          blockedSegments: order.blockedSegments.map(segment => ({
            index: segment.index, length: segment.length,
            cells: segment.cells.slice(),
          })),
          blockedCells: order.blockedCells.slice(),
        })),
        keptOrders: row.keptOrders.map(order => order.order.slice()),
        rowMasks: row.rowMasks.slice(),
      })),
      models: viable,
      conclusions: expectedConclusions.map(item => ({ cell: item.cell, val: item.val })),
      conclusionsTargetFirst: [
        ...expectedConclusions.filter(item =>
          item.cell === target.cell && item.val === target.value),
        ...expectedConclusions.filter(item =>
          !(item.cell === target.cell && item.val === target.value))
          .sort((left, right) => left.cell - right.cell),
      ].map(item => ({ cell: item.cell, val: item.val })),
      target: { ...target },
      targetInA: localA.ring.includes(target.cell),
      targetInB: localB.ring.includes(target.cell),
    };
  }

  function analyzeCompactWindowMinGap(base, proof, step, target, options = {}) {
    if (options.refs !== null && options.refs !== undefined) return null;
    if (!isStepLike(step) || step.kind !== 'derive' ||
        step.rule?.type !== 'wall-unit' ||
        !Array.isArray(step.rule.cells) || step.rule.cells.length !== 2 ||
        new Set(step.rule.cells).size !== 2 ||
        !Array.isArray(step.conclusions) || !step.conclusions.length) return null;
    const conclusionKeys = new Set();
    for (const item of step.conclusions) {
      if (!Core.validTarget({ cell: item?.cell, value: item?.val }, base.n) ||
          conclusionKeys.has(item.cell * 2 + item.val)) return null;
      conclusionKeys.add(item.cell * 2 + item.val);
    }
    if (!step.conclusions.some(item =>
      item.cell === target.cell && item.val === target.value)) return null;

    const entries = step.rule.cells.map(cell => entryFor(base, cell));
    if (entries.some(entry => !entry)) return null;
    const clues = entries.map(materializeClue);
    if (clues.some(clue => !clue) || !authorizeClues(base, clues)) return null;
    const checked = Core.inspectWall(
      { N: base.N, wall: true, clues }, base.before, step.rule);
    if (!checked || checked.layouts.some(layout => !layout.masks.length)) return null;
    if (!sameConclusions(Core.wallConclusions(base.before, checked.layouts),
      step.conclusions)) return null;

    const localA = localDomain(base.N, base.before, clues[0]);
    const localB = localDomain(base.N, base.before, clues[1]);
    let best = null;
    for (const [anchor, receiver, anchorLocal, receiverLocal, rank] of [
      [clues[0], clues[1], localA, localB, entries[0].index],
      [clues[1], clues[0], localB, localA, entries[1].index],
    ]) {
      const analysis = buildCompactAnalysis(
        base, anchor, receiver, anchorLocal, receiverLocal, checked,
        target, step.conclusions);
      if (!analysis) continue;
      if (!best ||
          analysis.models.length < best.analysis.models.length ||
          (analysis.models.length === best.analysis.models.length && rank < best.rank))
        best = { analysis, rank };
    }
    return best ? best.analysis : null;
  }

  function analyzeVisibleWindowPairs(base, proof, step, target, options = {}) {
    if (options.refs !== null && options.refs !== undefined) return null;
    if (!isStepLike(step) || step.kind !== 'derive' ||
        step.rule?.type !== 'wall-unit' ||
        !Array.isArray(step.rule.cells) || step.rule.cells.length !== 2 ||
        new Set(step.rule.cells).size !== 2 ||
        !Array.isArray(step.conclusions) || !step.conclusions.length) return null;
    const conclusionKeys = new Set();
    for (const item of step.conclusions) {
      if (!Core.validTarget({ cell: item?.cell, value: item?.val }, base.n) ||
          conclusionKeys.has(item.cell * 2 + item.val)) return null;
      conclusionKeys.add(item.cell * 2 + item.val);
    }
    if (!step.conclusions.some(item =>
      item.cell === target.cell && item.val === target.value)) return null;

    const entries = step.rule.cells.map(cell => entryFor(base, cell));
    if (entries.some(entry => !entry)) return null;
    const clues = entries.map(materializeClue);
    if (clues.some(clue => !clue) || !authorizeClues(base, clues)) return null;
    const checked = Core.inspectWall(
      { N: base.N, wall: true, clues }, base.before, step.rule);
    if (!checked || checked.layouts.some(layout => !layout.masks.length)) return null;
    if (!sameConclusions(Core.wallConclusions(base.before, checked.layouts),
      step.conclusions)) return null;

    const localA = localDomain(base.N, base.before, clues[0]);
    const localB = localDomain(base.N, base.before, clues[1]);
    let best = null;
    for (const [anchor, receiver, anchorLocal, receiverLocal, rank] of [
      [clues[0], clues[1], localA, localB, entries[0].index],
      [clues[1], clues[0], localB, localA, entries[1].index],
    ]) {
      const analysis = buildVisibleAnalysis(
        base, anchor, receiver, anchorLocal, receiverLocal, checked,
        target, step.conclusions);
      if (!analysis) continue;
      if (!best ||
          analysis.anchorWindows.length < best.analysis.anchorWindows.length ||
          (analysis.anchorWindows.length === best.analysis.anchorWindows.length &&
            rank < best.rank)) best = { analysis, rank };
    }
    return best ? best.analysis : null;
  }

  // Both rings are completely listed when, after projecting each legal local
  // placement onto their shared unknown cells, every common projection has
  // exactly one full placement on each side. Then the small list is a full
  // model enumeration rather than a partial witness table.
  function analyzeJointModels(base, proof, step, target, options = {}) {
    if (options.refs !== null && options.refs !== undefined) return null;
    if (!isStepLike(step) || step.kind !== 'derive' ||
        step.rule?.type !== 'wall-unit' ||
        !Array.isArray(step.rule.cells) || step.rule.cells.length !== 2 ||
        new Set(step.rule.cells).size !== 2 ||
        !Array.isArray(step.conclusions) || !step.conclusions.length) return null;
    const conclusionKeys = new Set();
    for (const item of step.conclusions) {
      if (!Core.validTarget({ cell: item?.cell, value: item?.val }, base.n) ||
          conclusionKeys.has(item.cell * 2 + item.val)) return null;
      conclusionKeys.add(item.cell * 2 + item.val);
    }
    if (!step.conclusions.some(item =>
      item.cell === target.cell && item.val === target.value)) return null;

    const entries = step.rule.cells.map(cell => entryFor(base, cell));
    if (entries.some(entry => !entry)) return null;
    const clues = entries.map(materializeClue);
    if (clues.some(clue => !clue) || !authorizeClues(base, clues)) return null;
    const localA = localDomain(base.N, base.before, clues[0]);
    const localB = localDomain(base.N, base.before, clues[1]);
    if (!localA.masks.length || !localB.masks.length) return null;
    if (localA.ring.some(cell => cell >= 0 && base.before[cell] === MINE) ||
        localB.ring.some(cell => cell >= 0 && base.before[cell] === MINE)) return null;

    const checked = Core.inspectWall(
      { N: base.N, wall: true, clues },
      base.before,
      step.rule,
    );
    if (!checked || checked.layouts.some(layout => !layout.masks.length)) return null;
    const conclusions = Core.wallConclusions(base.before, checked.layouts);
    if (!sameConclusions(conclusions, step.conclusions)) return null;

    const shared = sorted(checked.shared || []);
    if (!shared.length) return null;
    const groupsA = groupedByShared(localA, shared);
    const groupsB = groupedByShared(localB, shared);
    const commonKeys = [...groupsA.keys()]
      .filter(key => groupsB.has(key))
      .sort();
    if (commonKeys.length < 2 || commonKeys.length > MAX_JOINT_MODELS) return null;
    if (commonKeys.some(key =>
      groupsA.get(key).length !== 1 || groupsB.get(key).length !== 1)) return null;

    const predictedA = sorted(commonKeys.map(key => groupsA.get(key)[0]));
    const predictedB = sorted(commonKeys.map(key => groupsB.get(key)[0]));
    const joint = Core.wallPair(base.before, localA, localB);
    if (!joint || !joint.agreement.length ||
        joint.agreement.length !== commonKeys.length ||
        !sameNumbers(predictedA, sorted(joint.layouts[0].masks)) ||
        !sameNumbers(predictedB, sorted(joint.layouts[1].masks))) return null;

    const models = commonKeys.map(key => {
      const maskA = groupsA.get(key)[0];
      const maskB = groupsB.get(key)[0];
      const cellsA = maskCells(localA, maskA);
      const cellsB = maskCells(localB, maskB);
      const sharedMines = shared.filter((_, index) => key[index] === '1');
      return {
        key,
        sharedMines,
        cellsA,
        cellsB,
        union: sorted([...new Set([...cellsA, ...cellsB])]),
      };
    }).sort((left, right) =>
      left.union.join(',') < right.union.join(',') ? -1 :
        left.union.join(',') > right.union.join(',') ? 1 : 0);

    return {
      mode: 'joint-models',
      anchor: { ...clues[0] },
      receiver: { ...clues[1] },
      clues: clues.map(clue => ({ ...clue })),
      ringA: localA.ring.slice(),
      ringB: localB.ring.slice(),
      shared: shared.slice(),
      models,
      signatureCounts: {
        anchor: groupsA.size,
        receiver: groupsB.size,
        common: commonKeys.length,
      },
      conclusions: conclusions.map(item => ({ ...item })),
      conclusionsTargetFirst: [
        ...step.conclusions.filter(item =>
          item.cell === target.cell && item.val === target.value),
        ...step.conclusions.filter(item =>
          !(item.cell === target.cell && item.val === target.value))
          .sort((left, right) => left.cell - right.cell),
      ].map(item => ({ cell: item.cell, val: item.val })),
      target: { ...target },
      evidence: clues.map(clue => ({ kind: 'clue', ...clue })),
      refs: null,
    };
  }

  function resolveTarget(proof, base, explicitTarget, step) {
    let target = null;
    if (explicitTarget !== null && explicitTarget !== undefined) {
      if (!isTargetObject(explicitTarget)) return null;
      target = { cell: explicitTarget.cell, value: explicitTarget.value };
    } else if (isTargetObject(proof.target)) {
      target = { cell: proof.target.cell, value: proof.target.value };
    } else if (step && Array.isArray(step.conclusions) && step.conclusions.length === 1 &&
        Number.isInteger(step.conclusions[0]?.cell) &&
        (step.conclusions[0].val === SAFE || step.conclusions[0].val === MINE)) {
      target = { cell: step.conclusions[0].cell, value: step.conclusions[0].val };
    }
    if (!target || !Core.validTarget(target, base.n) ||
        base.before[target.cell] !== UNK) return null;
    return target;
  }

  function normalizeRefs(refs) {
    if (refs === null || refs === undefined) return null;
    let source = null, receiver = null;
    if (Array.isArray(refs) && refs.length === 2 &&
        refs.every(value => Number.isInteger(value))) {
      [source, receiver] = refs;
    } else if (refs && typeof refs === 'object') {
      source = Number.isInteger(refs.source) ? refs.source :
        Number.isInteger(refs.anchor) ? refs.anchor : null;
      receiver = Number.isInteger(refs.receiver) ? refs.receiver : null;
    }
    if (source === null || receiver === null || source === receiver) return null;
    return { source, receiver };
  }

  function cloneStep(step) {
    return {
      kind: 'derive',
      rule: { type: 'wall-unit', cells: step.rule.cells.slice() },
      conclusions: step.conclusions.map(item => ({ cell: item.cell, val: item.val })),
    };
  }

  function analyzeOrientation(base, anchor, receiver, target, expectedConclusions) {
    const localA = localDomain(base.N, base.before, anchor);
    const localB = localDomain(base.N, base.before, receiver);
    if (!localA.masks.length || !localB.masks.length) return null;
    if (localA.ring.some(cell => cell >= 0 && base.before[cell] === MINE) ||
        localB.ring.some(cell => cell >= 0 && base.before[cell] === MINE)) return null;

    const domain = explainableDomain(localA, base.before);
    if (!domain) return null;
    const joint = Core.wallPair(base.before, localA, localB);
    if (!joint || !joint.agreement.length) return null;
    const shared = sorted(joint.shared);
    if (!shared.length || shared.some(cell =>
      !localA.ring.includes(cell) || !localB.ring.includes(cell))) return null;

    const targetInA = localA.ring.includes(target.cell);
    const targetInB = localB.ring.includes(target.cell);
    if (!targetInA && !targetInB) return null;

    const offboardB = localB.ring.reduce(
      (mask, cell, index) => mask | (cell < 0 ? 1 << index : 0), 0);
    const receiverByKey = new Map();
    for (const mask of localB.masks) {
      if (!Number.isInteger(mask) || mask < 0 || mask > 255 ||
          Boolean(mask & offboardB)) return null;
      const key = sharedKey(localB, shared, mask);
      if (!receiverByKey.has(key)) receiverByKey.set(key, []);
      receiverByKey.get(key).push({ mask, cells: maskCells(localB, mask) });
    }

    const rows = [];
    let viable = true;
    let jointCount = 0;
    for (const candidate of domain.candidates) {
      const mask = maskOf(localA, candidate.cells);
      const key = sharedKey(localA, shared, mask);
      const matches = (receiverByKey.get(key) || []).map(match => ({
        mask: match.mask, cells: match.cells.slice(),
      }));
      const sharedCells = shared.filter(cell =>
        Boolean(mask & (1 << localA.ring.indexOf(cell))));
      if (matches.length) {
        jointCount += matches.length;
        if (targetInA) {
          const value = mask & (1 << localA.ring.indexOf(target.cell)) ? MINE : SAFE;
          if (value !== target.value) { viable = false; break; }
        }
        if (targetInB) {
          for (const match of matches) {
            const value = match.cells.includes(target.cell) ? MINE : SAFE;
            if (value !== target.value) { viable = false; break; }
          }
          if (!viable) break;
        }
      }
      rows.push({
        cells: candidate.cells.slice(), mask, key, sharedCells, matches,
        ...(domain.kind === 'window' ? { start: candidate.start }
          : { leftCount: candidate.leftCount }),
      });
    }
    if (!viable || !jointCount) return null;

    // The explicit join from Core must agree with the independently rebuilt
    // masks and with every per-source match listed on the second card.
    const predictedA = rows.filter(row => row.matches.length)
      .map(row => row.mask).sort((a, b) => a - b);
    const predictedB = [...new Set(rows.filter(row => row.matches.length)
      .flatMap(row => row.matches.map(match => match.mask)))]
      .sort((a, b) => a - b);
    const actualA = joint.layouts[0].masks.slice().sort((a, b) => a - b);
    const actualB = joint.layouts[1].masks.slice().sort((a, b) => a - b);
    if (!sameNumbers(predictedA, actualA) || !sameNumbers(predictedB, actualB)) return null;

    const jointConclusions = Core.wallConclusions(base.before, joint.layouts);
    if (!sameConclusions(jointConclusions, expectedConclusions)) return null;
    if (Core.wallConclusions(base.before, [localA]).some(item => item.cell === target.cell) ||
        Core.wallConclusions(base.before, [localB]).some(item => item.cell === target.cell))
      return null;

    // Every source row needs a local, directly checkable account of what the
    // receiver reading forces from the current row's shared-cell state. If a
    // row has no such account, decline the view rather than falling back to a
    // machine-summary sentence.
    const explainedRows = rows.map(row =>
      explainReceiverRow(base, localB, shared, row));
    if (explainedRows.some(reason => !reason)) return null;

    const allowedReceiverPatterns = [];
    const receiverPatterns = [];
    for (const [key, list] of receiverByKey) {
      const cells = shared.filter((_, index) => key[index] === '1');
      allowedReceiverPatterns.push(cells);
      receiverPatterns.push({
        cells: cells.slice(),
        masks: list.map(item => item.mask),
        layouts: list.map(item => item.cells.slice()),
      });
    }

    return {
      anchor: { cell: anchor.cell, value: anchor.value },
      receiver: { cell: receiver.cell, value: receiver.value },
      refs: { source: anchor.cell, receiver: receiver.cell },
      evidence: [
        { kind: 'clue', cell: anchor.cell, value: anchor.value },
        { kind: 'clue', cell: receiver.cell, value: receiver.value },
      ],
      conclusions: expectedConclusions.map(item => ({ cell: item.cell, val: item.val })),
      target: { cell: target.cell, value: target.value },
      kind: domain.kind,
      arc: domain.arc.slice(),
      ...(domain.kind === 'window'
        ? { length: domain.length, starts: domain.starts }
        : { pairs: domain.pairs.map(pair => pair.slice()) }),
      lengths: domain.lengths.slice(),
      candidates: domain.candidates.map(candidate => candidate.cells.slice()),
      shared,
      allowedReceiverPatterns,
      receiverPatterns,
      anchorRing: localA.ring.slice(),
      receiverRing: localB.ring.slice(),
      anchorMasks: localA.masks.slice(),
      receiverMasks: localB.masks.slice(),
      anchorSafe: localA.ring.filter(cell => cell >= 0 && base.before[cell] === SAFE)
        .sort((a, b) => a - b),
      anchorOutside: localA.ring.some(cell => cell < 0),
      jointConclusions: jointConclusions.map(item => ({ cell: item.cell, val: item.val })),
      rows: rows.map((row, index) => ({
        cells: row.cells, mask: row.mask, sharedCells: row.sharedCells,
        matches: row.matches.map(match => ({ mask: match.mask, cells: match.cells })),
        reason: explainedRows[index],
        ...(row.start !== undefined ? { start: row.start } : {}),
        ...(row.leftCount !== undefined ? { leftCount: row.leftCount } : {}),
      })),
      targetInA,
      targetInB,
    };
  }

  function evaluatePair(base, pairEntries, target, expectedConclusions, options) {
    const pair = pairEntries.slice().sort((a, b) => a.index - b.index);
    if (pair.length !== 2 || pair[0].cell === pair[1].cell) return null;
    const first = materializeClue(pair[0]);
    const second = materializeClue(pair[1]);
    if (!first || !second) return null;
    if (!authorizeClues(base, [first, second])) return null;

    const cluesByCell = new Map([[first.cell, first], [second.cell, second]]);
    let orientations;
    if (options.refs) {
      const sourceEntry = pair.find(entry => entry.cell === options.refs.source);
      const receiverEntry = pair.find(entry => entry.cell === options.refs.receiver);
      if (!sourceEntry || !receiverEntry) return null;
      orientations = [[
        cluesByCell.get(sourceEntry.cell), cluesByCell.get(receiverEntry.cell), sourceEntry.index,
      ]];
    } else {
      orientations = [
        [first, second, pair[0].index],
        [second, first, pair[1].index],
      ];
    }

    let best = null;
    for (const [anchor, receiver, anchorIndex] of orientations) {
      const analysis = analyzeOrientation(
        base, anchor, receiver, target, expectedConclusions);
      if (!analysis) continue;
      if (!best ||
          analysis.candidates.length < best.analysis.candidates.length ||
          (analysis.candidates.length === best.analysis.candidates.length &&
            anchorIndex < best.anchorIndex)) {
        best = { analysis, anchorIndex };
      }
    }
    return best ? best.analysis : null;
  }

  function pairBudgetOf(options) {
    return Number.isInteger(options?.pairBudget) && options.pairBudget >= 0
      ? options.pairBudget : PAIR_BUDGET;
  }

  function presentationOf(step, analysis) {
    return {
      ...analysis,
      step: cloneStep(step),
      witness: analysis,
    };
  }

  function analyzeStep(base, proof, step, target, options) {
    if (!isStepLike(step) || step.kind !== 'derive' ||
        step.rule?.type !== 'wall-unit' ||
        !Array.isArray(step.rule.cells) || ![1, 2].includes(step.rule.cells.length) ||
        new Set(step.rule.cells).size !== step.rule.cells.length ||
        !Array.isArray(step.conclusions) || step.conclusions.length !== 1) return null;
    const conclusion = step.conclusions[0];
    if (!conclusion || conclusion.cell !== target.cell || conclusion.val !== target.value)
      return null;

    const ruleEntries = [];
    for (const cell of step.rule.cells) {
      const entry = entryFor(base, cell);
      if (!entry) return null;
      ruleEntries.push(entry);
    }
    const ruleClues = ruleEntries.map(materializeClue);
    if (ruleClues.some(clue => !clue) || !authorizeClues(base, ruleClues)) return null;
    const ruleContext = { N: base.N, wall: true, clues: ruleClues };
    const checked = Core.inspectWall(ruleContext, base.before, step.rule);
    if (!checked || checked.layouts.some(layout => !layout.masks.length)) return null;
    if (!sameConclusions(Core.wallConclusions(base.before, checked.layouts), step.conclusions))
      return null;

    let refs = null;
    if (options.refs !== null && options.refs !== undefined) {
      refs = normalizeRefs(options.refs);
      if (!refs) return null;
    }

    let candidatePairs;
    if (ruleEntries.length === 2) {
      candidatePairs = [ruleEntries];
    } else {
      const fixed = ruleEntries[0];
      candidatePairs = [];
      for (const other of base.catalog) {
        if (other.cell === fixed.cell) continue;
        candidatePairs.push([fixed, other].sort((a, b) => a.index - b.index));
      }
    }

    const budget = ruleEntries.length === 2 ? 1 : pairBudgetOf(options);
    for (let index = 0; index < candidatePairs.length && index < budget; index++) {
      const pair = candidatePairs[index];
      if (refs && !pair.some(entry => entry.cell === refs.source) ||
          refs && !pair.some(entry => entry.cell === refs.receiver)) continue;
      const analysis = evaluatePair(
        base, pair, target, step.conclusions, { refs });
      if (analysis) return analysis;
    }
    return null;
  }

  function findAutomatic(base, proof, target, options) {
    let refs = null;
    if (options.refs !== null && options.refs !== undefined) {
      refs = normalizeRefs(options.refs);
      if (!refs) return null;
      const source = entryFor(base, refs.source);
      const receiver = entryFor(base, refs.receiver);
      if (!source || !receiver || source.cell === receiver.cell) return null;
      const analysis = evaluatePair(
        base, [source, receiver].sort((a, b) => a.index - b.index),
        target, [{ cell: target.cell, val: target.value }], { refs });
      if (!analysis) return null;
      return {
        step: {
          kind: 'derive',
          rule: { type: 'wall-unit', cells: [analysis.anchor.cell, analysis.receiver.cell] },
          conclusions: [{ cell: target.cell, val: target.value }],
        },
        analysis,
      };
    }

    const budget = pairBudgetOf(options);
    let attempted = 0;
    for (let i = 0; i < base.catalog.length; i++) {
      for (let j = i + 1; j < base.catalog.length; j++) {
        if (attempted >= budget) return null;
        attempted++;
        const analysis = evaluatePair(
          base, [base.catalog[i], base.catalog[j]], target,
          [{ cell: target.cell, val: target.value }], {});
        if (!analysis) continue;
        return {
          step: {
            kind: 'derive',
            rule: { type: 'wall-unit', cells: [analysis.anchor.cell, analysis.receiver.cell] },
            conclusions: [{ cell: target.cell, val: target.value }],
          },
          analysis,
        };
      }
    }
    return null;
  }

  function inspect(proof, before, step, arg4, arg5) {
    const base = baseContext(proof, before);
    if (!base || !isStepLike(step)) return null;
    let explicitTarget = null, options = {}, refs = null;
    if (isTargetObject(arg4)) {
      explicitTarget = arg4;
      refs = arg5 === undefined ? null : arg5;
    } else if (arg4 && typeof arg4 === 'object') {
      options = arg4;
      explicitTarget = options.target === undefined ? null : options.target;
      refs = options.refs === undefined ? (arg5 === undefined ? null : arg5) : options.refs;
    } else if (Number.isInteger(arg4)) {
      if (isTargetObject(proof.target) && proof.target.cell === arg4)
        explicitTarget = { cell: proof.target.cell, value: proof.target.value };
      else if (Array.isArray(step.conclusions) && step.conclusions.length === 1 &&
          step.conclusions[0]?.cell === arg4)
        explicitTarget = { cell: arg4, value: step.conclusions[0].val };
      else return null;
      refs = arg5 === undefined ? null : arg5;
    } else if (arg4 !== undefined && arg4 !== null) {
      return null;
    }
    const target = resolveTarget(proof, base, explicitTarget, step);
    if (!target) return null;
    if (refs !== null) {
      refs = normalizeRefs(refs);
      if (!refs) return null;
    }
    return analyzeStep(base, proof, step, target, { ...options, refs }) ||
      analyzeCompactWindowMinGap(base, proof, step, target, { ...options, refs }) ||
      analyzeJointModels(base, proof, step, target, { ...options, refs });
  }

  function findPresentation(proof, before, arg3, arg4) {
    const base = baseContext(proof, before);
    if (!base) return null;
    let step = null, targetArg = null, options = {};
    if (isStepLike(arg3)) {
      step = arg3;
      options = arg4 && typeof arg4 === 'object' ? arg4 : {};
      targetArg = options.target === undefined ? null : options.target;
      const target = resolveTarget(proof, base, targetArg, step);
      if (!target) return null;
      const analysis = analyzeStep(base, proof, step, target, options) ||
        analyzeCompactWindowMinGap(base, proof, step, target, options) ||
        analyzeJointModels(base, proof, step, target, options);
      return analysis ? presentationOf(step, analysis) : null;
    }
    if (isTargetObject(arg3)) {
      targetArg = arg3;
      options = arg4 && typeof arg4 === 'object' ? arg4 : {};
    } else if (arg3 && typeof arg3 === 'object') {
      options = arg3;
      targetArg = options.target === undefined ? null : options.target;
    } else if (arg3 !== undefined && arg3 !== null) {
      return null;
    } else if (arg4 && typeof arg4 === 'object') {
      options = arg4;
      targetArg = options.target === undefined ? null : options.target;
    }
    const target = resolveTarget(proof, base, targetArg, null);
    if (!target) return null;
    const found = findAutomatic(base, proof, target, options);
    return found ? presentationOf(found.step, found.analysis) : null;
  }

  function find(proof, before, target) {
    return findPresentation(proof, before, target)?.step || null;
  }

  function writerContext(base, analysis) {
    return {
      N: base.N,
      clues: base.catalog.map(entry => ({ cell: entry.cell })),
      target: { cell: analysis.target.cell, value: analysis.target.value },
    };
  }

  function completeScenarioModels(witness) {
    const models = [];
    witness.rows.forEach((row, rowIndex) => {
      row.matches.forEach((match, matchIndex) => {
        models.push({
          row: rowIndex + 1,
          match: matchIndex + 1,
          cells: sorted([...new Set([...row.cells, ...match.cells])]),
        });
      });
    });
    return models;
  }

  function scenarioDotOptions(base, witness, requested) {
    if (requested === false ||
        (requested && typeof requested === 'object' && requested.enabled === false))
      return null;
    const enabled = requested === true ||
      (requested && typeof requested === 'object') ||
      base.N <= 6;
    if (!enabled || witness.candidates.length > MAX_LAYOUTS) return null;
    const models = completeScenarioModels(witness);
    if (!models.length || models.length > MAX_LAYOUTS) return null;
    if (models.some(model => model.cells.some(cell => base.before[cell] !== UNK)))
      return null;
    const multipleMatches = witness.rows.some(row => row.matches.length > 1);
    const labels = models.map(model => multipleMatches
      ? `第${model.row}种·接收${model.match}`
      : `第${model.row}种`);
    const dots = requested && typeof requested === 'object' ? { ...requested } : {};
    if (!Array.isArray(dots.labels)) dots.labels = labels;
    if (!dots.caption && !dots.title)
      dots.caption = '圆点表示该颜色方案在该格有雷；同一格可并列多种颜色。';
    return {
      mines: models.map(model => model.cells),
      dots,
    };
  }

  function runLengthWords(value) {
    const digits = [...String(value)].map(Number);
    if (digits.length === 1 && digits[0] === 0) return '环上没有雷';
    if (digits.length === 1) return `恰有一段连续${digits[0]}格为雷`;
    if (digits.every(length => length === 1))
      return `恰有${digits.length}颗互不相邻的单雷`;
    const counts = new Map();
    for (const length of digits) counts.set(length, (counts.get(length) || 0) + 1);
    const parts = [...counts].map(([length, count]) => {
      const copies = count === 1 ? '一段' : `${count}段`;
      return `${copies}连续${length}格为雷`;
    });
    return `恰有${parts.join('、')}，各段之间至少隔一格空位`;
  }



  function compactCountWord(count) {
    return ['零', '一', '两', '三', '四', '五', '六', '七', '八'][count] ||
      String(count);
  }

  function compactSegmentWords(digits) {
    const counts = new Map();
    for (const length of digits)
      counts.set(length, (counts.get(length) || 0) + 1);
    const parts = [];
    for (const [length, count] of [...counts].sort((a, b) => a[0] - b[0])) {
      if (count === 1) parts.push(`一段连续${length}格`);
      else parts.push(`${compactCountWord(count)}段各连续${length}格`);
    }
    return parts.join('与');
  }

  function compactOrderWords(order) {
    if (order.length > 1 && order.every(length => length === order[0]))
      return `${compactCountWord(order.length)}段都是${order[0]}格`;
    return `依次为${order.map(length => `${length}格`).join('、')}`;
  }

  function compactRequiredWords(digits) {
    const counts = new Map();
    for (const length of digits)
      counts.set(length, (counts.get(length) || 0) + 1);
    const parts = [...counts].sort((a, b) => a[0] - b[0]).map(([length, count]) =>
      count === 1
        ? `一段${compactCountWord(length)}格的雷`
        : `${compactCountWord(count)}段各${compactCountWord(length)}格的雷`);
    const runs = parts.join('、');
    const gaps = digits.length - 1;
    if (gaps <= 0) return runs;
    return `${runs}和${gaps === 1 ? '中间一格空' : `段间共${compactCountWord(gaps)}格空`}`;
  }

  function renderCompactWindowCards(base, proof, presentation, options) {
    const d = presentation.witness;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(options.first) ? options.first : 1;
    const writer = options.writer || View.createProofWriter(writerContext(base, d));
    const before = base.before.slice();
    const named = (api, cells) => cells.map(cell => api.letter(cell)).join('、');
    const compactCells = (api, cells) =>
      cells.length > 1 ? api.group(cells) : named(api, cells);
    const conclusions = d.conclusionsTargetFirst;

    const firstReserved = d.anchorArcs.map((cells, index) => ({
      cells: cells.slice(), color: COLORS[index % COLORS.length],
    }));
    const firstCard = writer.card({
      number,
      before,
      conclusions: [],
      reserved: firstReserved,
      css: 'pwall-small-models',
      describe(api) {
        const clue = api.clue(d.anchor.cell);
        const length = d.anchorLength;
        const title = `${clue}的${compactCountWord(length)}颗雷只可能在这${compactCountWord(d.anchorWindows.length)}处`;
        const lines = [
          `${clue}的读数为「${E.wallLabel(d.anchor.value)}」，` +
          `表示恰有一段连续的雷，共${compactCountWord(length)}颗，其余位置为空。`,
        ];
        const cuts = [];
        if (d.anchorSafe.length)
          cuts.push(`已翻开的安全格${named(api, d.anchorSafe)}`);
        if (d.anchorOutside)
          cuts.push(`棋盘外${d.anchorOutside}格`);
        if (cuts.length)
          lines.push(`${cuts.join('和')}不能放雷，把${clue}周围的环切开。`);
        lines.push(
          `切开后，环上只剩` +
          (d.anchorArcs.length === 1
            ? '一串'
            : `${compactCountWord(d.anchorArcs.length)}串`) +
          `相邻的未知格：` +
          d.anchorArcs.map((arc, index) =>
            `${api.group(arc)}（${named(api, arc)}，共${arc.length}格）`)
            .join('、') + '。',
        );
        lines.push(
          `同一串里的格在环上依次相连，两端都顶着切口，连续的雷不能跨过切口。` +
          `先看一段连续的雷可能占哪些格：沿每一串把能连续放下${length}格的位置都列出来，` +
          `只有下面${compactCountWord(d.anchorWindows.length)}处：`,
        );
        d.anchorWindows.forEach((window, index) => {
          lines.push(`第${index + 1}处：${named(api, window.cells)}。`);
        });
        return { title, text: lines };
      },
    });

    const secondTitle = `只剩${compactCountWord(d.models.length)}种完整方案`;
    const secondCard = writer.card({
      number: number + 1,
      before,
      conclusions: [],
      reserved: d.shared.length > 1
        ? [{ cells: d.shared.slice(), color: 'blue' }] : [],
      css: 'pwall-small-models',
      describe(api) {
        const clue = api.clue(d.receiver.cell);
        const title = secondTitle;
        const multipleSegments = d.rows[0].segments.length > 1;
        const lines = [
          `${clue}的读数为「${E.wallLabel(d.receiver.value)}」，表示恰有` +
          `${compactSegmentWords(d.rows[0].segments)}。` +
          (multipleSegments ? '相邻两段连续雷之间至少隔一格空。' : '') +
          `所以${clue}周围至少要占${d.rows[0].required}格。` +
          `整串恰好排满时的规律见「` +
          `${api.wiki('w-exact-gap-single-arc', '雷段恰好排满时，雷位由段长次序确定')}」。`,
        ];
        d.rows.forEach(row => {
          const blockTitle = `本处${named(api, row.anchorCells)}是雷` +
            (row.sharedEmpty.length
              ? `，同时${named(api, row.sharedEmpty)}为空` : '');
          const blockLines = [];
          if (row.status === 'short') {
            blockLines.push(
              `${clue}只剩一串相邻格${named(api, row.receiverArc)}，` +
              `只有${row.arcLength}格，而至少需要${row.required}格；` +
              `这${compactCountWord(row.arcLength)}格放不下${compactRequiredWords(row.segments)}，` +
              '所以排除这一处。',
            );
          } else {
            const from = api.letter(row.receiverArc[0]);
            const to = api.letter(row.receiverArc[row.receiverArc.length - 1]);
            blockLines.push(
              `${clue}只剩一串相邻格${named(api, row.receiverArc)}，` +
              `正好${row.arcLength}格；各段必须沿弧从${from}到${to}依次排满，` +
              '段间只隔一格空。',
            );
            if (row.orders.length > 1) {
              blockLines.push(`可能的长度次序只有${compactCountWord(row.orders.length)}种：`);
            } else if (row.orders.length === 1) {
              blockLines.push(row.segments.length > 1
                ? `${compactCountWord(row.segments.length)}段同长，只有一种排法：`
                : '只有一种排法：');
            }
            row.orders.forEach(order => {
              const placement = [
                ...order.segments.map((segment, index) =>
                  `第${index + 1}段${compactCells(api, segment.cells)}为雷`),
                ...(order.gapCells.length
                  ? [`段间${named(api, order.gapCells)}为空`] : []),
              ].join('；');
              let outcome;
              if (order.status === 'kept') {
                if (row.fixedMines.length) {
                  const fixed = named(api, row.fixedMines);
                  outcome = row.fixedMines.length === 1
                    ? `本处规定的雷${fixed}在雷段内，所以留下。`
                    : `本处规定的雷${fixed}都在雷段内，所以留下。`;
                } else {
                  outcome = '没有漏掉本处规定的雷，所以留下。';
                }
              } else {
                const conflicts = [];
                if (order.blockedCells.length) {
                  const blocked = named(api, order.blockedCells);
                  conflicts.push(`本处${blocked}为空，这个排法却把${blocked}当成雷`);
                }
                if (order.missedMines.length) {
                  const missed = named(api, order.missedMines);
                  conflicts.push(`本处${missed}是雷，这个排法却把${missed}留为空`);
                }
                if (!conflicts.length) conflicts.push('这个排法与本处的雷空冲突');
                outcome = `${conflicts.join('；')}，所以排除。`;
              }
              const label = row.orders.length > 1
                ? `${compactOrderWords(order.order)}：` : '';
              blockLines.push(
                `<div style="margin-left:8px">${label}${placement}；${outcome}</div>`,
              );
            });
          }
          lines.push(
            `<div class="pl-sub pwall-candidate" style="margin-top:8px">` +
            `<span class="pwall-candidate-title" style="font-weight:700;color:#ffd966">${blockTitle}</span><br>` +
            blockLines.map(line => line.startsWith('<div') ? line : `<div>${line}</div>`).join('') +
            '</div>',
          );
        });
        return { title, text: lines };
      },
    });

    const thirdCard = writer.card({
      number: number + 2,
      before,
      conclusions,
      reserved: d.shared.length > 1
        ? [{ cells: d.shared.slice(), color: 'blue' }] : [],
      css: 'pwall-small-models',
      describe(api) {
        const mines = conclusions.filter(item => item.val === MINE)
          .map(item => item.cell);
        const safes = conclusions.filter(item => item.val === SAFE)
          .map(item => item.cell);
        const titleParts = [];
        if (mines.length)
          titleParts.push(`${named(api, mines)}${mines.length === 1 ? '是雷' : '都是雷'}`);
        if (safes.length)
          titleParts.push(`${named(api, safes)}${safes.length === 1 ? '是空' : '都是空'}`);
        const title = titleParts.join('；');
        const lines = [`完整方案只有下面${d.models.length}种：`];
        d.models.forEach((model, index) => {
          lines.push(
            `第${index + 1}种：${named(api, model.fullMines)}是雷，其余环格为空。`,
          );
        });
        const checks = [];
        if (mines.length)
          checks.push(`${named(api, mines)}在每种完整方案里都是雷`);
        if (safes.length)
          checks.push(`${named(api, safes)}在每种完整方案里都是空`);
        lines.push(`${checks.join('；')}。`);
        lines.push(`所以${title}。`);
        return { title, text: lines };
      },
    });
    thirdCard.opts.scenarioMines = d.models.map(model => model.fullMines.slice());
    thirdCard.opts.scenarioDots = {
      labels: d.models.map((_, index) => `第${index + 1}种`),
      caption: '圆点表示该种完整方案在该格有雷；固定结论按本卡结论显示。',
    };

    const cards = [firstCard, secondCard, thirdCard];
    const htmlProof = {
      N: base.N,
      rows: base.rows.slice(),
      wall: true,
      clues: base.catalog.map(entry => ({ cell: entry.cell })),
      target: { cell: d.target.cell, value: d.target.value },
    };
    return {
      production: true,
      witness: d,
      analysis: d,
      step: presentation.step,
      refs: d.refs,
      evidence: d.evidence,
      cards,
      html: writer.html(htmlProof, cards),
      text: writer.text(cards),
    };
  }

  function renderVisibleWindowCards(base, proof, presentation, options) {
    const d = presentation.witness;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(options.first) ? options.first : 1;
    const writer = options.writer || View.createProofWriter(writerContext(base, d));
    const before = base.before.slice();
    const named = (api, cells) => cells.map(cell => api.letter(cell)).join('、');
    const conclusions = d.conclusionsTargetFirst;

    const firstReserved = d.anchorArcs.map((cells, index) => ({
      cells: cells.slice(), color: COLORS[index % COLORS.length],
    }));
    const firstCard = writer.card({
      number,
      before,
      conclusions: [],
      reserved: firstReserved,
      css: 'pwall-small-models',
      describe(api) {
        const clue = api.clue(d.anchor.cell);
        const length = d.anchorLength;
        const title = `${clue}周围连续${length}格的雷位只有这${d.anchorWindows.length}个完整窗口`;
        const lines = [
          `${clue}的读数为「${E.wallLabel(d.anchor.value)}」，表示恰有一段连续${length}格为雷，其余位置为空。`,
        ];
        const cutParts = [];
        if (d.anchorSafe.length)
          cutParts.push(`${named(api, d.anchorSafe)}已经翻开，` +
            (d.anchorSafe.length === 1 ? '是安全格' : '都是安全格'));
        if (d.anchorOutside)
          cutParts.push(`棋盘外还有${d.anchorOutside}格`);
        if (cutParts.length)
          lines.push(`不能放雷的位置有这些：${cutParts.join('；')}。` +
            `这些位置会把${clue}周围的环切开。`);
        lines.push(
          `剩下的格子连成${d.anchorArcs.length}段：` +
          d.anchorArcs.map((arc, index) =>
            `第${index + 1}段是${api.group(arc)}（${named(api, arc)}），共${arc.length}格`)
            .join('；') + '。',
        );
        d.anchorArcs.forEach((arc, index) => {
          if (arc.length < length) {
            lines.push(
              `第${index + 1}段只有${arc.length}格，放不下连续${length}格雷，这一段没有窗口。`,
            );
            return;
          }
          const starts = arc.length - length + 1;
          lines.push(
            starts === 1
              ? `第${index + 1}段正好只有这${length}格，连续${length}格只能占满整段，只有这1个窗口。`
              : `第${index + 1}段共${arc.length}格，连续${length}格只能从这一段的前${starts}个位置开始，` +
                `每个起点都唯一确定紧接着的${length}格，共${starts}个窗口。`,
          );
        });
        lines.push(`把每一段都看完，完整窗口只有下面${d.anchorWindows.length}个：`);
        d.anchorWindows.forEach((window, index) => {
          lines.push(`第${index + 1}个窗口：${named(api, window.cells)}。`);
        });
        return { title, text: lines };
      },
    });

    const secondCard = writer.card({
      number: number + 1,
      before,
      conclusions,
      reserved: d.shared.length > 1
        ? [{ cells: d.shared.slice(), color: 'blue' }] : [],
      css: 'pwall-small-models',
      describe(api) {
        const anchorClue = api.clue(d.anchor.cell);
        const clue = api.clue(d.receiver.cell);
        const mines = conclusions.filter(item => item.val === MINE)
          .map(item => item.cell);
        const safes = conclusions.filter(item => item.val === SAFE)
          .map(item => item.cell);
        const titleParts = [];
        if (mines.length)
          titleParts.push(`${named(api, mines)}${mines.length === 1 ? '是雷' : '都是雷'}`);
        if (safes.length)
          titleParts.push(`${named(api, safes)}${safes.length === 1 ? '是空' : '都是空'}`);
        const title = titleParts.join('；');
        const lines = [
          `${anchorClue}周围每一个完整窗口，都要与${clue}周围同时成立。` +
          `${clue}的读数为「${E.wallLabel(d.receiver.value)}」，` +
          `${runLengthWords(d.receiver.value)}。` +
          `两条线索周围共有的未知格是${api.group(d.shared)}。`,
        ];
        d.rows.forEach((row, rowIndex) => {
          const prefix = `第${rowIndex + 1}个窗口（${named(api, row.anchorCells)}是雷）`;
          const sharedParts = [];
          if (row.sharedMines.length)
            sharedParts.push(`${named(api, row.sharedMines)}是雷`);
          if (row.sharedEmpty.length)
            sharedParts.push(`${named(api, row.sharedEmpty)}是空`);
          lines.push(
            `${prefix}：这一行里，两条线索共有的格中` +
            (sharedParts.length ? `${sharedParts.join('，')}。` : '没有额外确定。'),
          );
          const cutParts = [];
          if (row.receiverBaseSafe.length)
            cutParts.push(`${named(api, row.receiverBaseSafe)}已经翻开，` +
              (row.receiverBaseSafe.length === 1 ? '是安全格' : '都是安全格'));
          if (row.sharedEmpty.length)
            cutParts.push(`这一行又定下${named(api, row.sharedEmpty)}为空`);
          if (d.receiverOutside)
            cutParts.push(`棋盘外还有${d.receiverOutside}格`);
          if (cutParts.length)
            lines.push(`不能放雷的位置有这些：${cutParts.join('；')}。` +
              `这些位置会把${clue}周围的环切开。`);
          if (!row.receiverArcs.length) {
            lines.push(`${clue}周围没有能放雷的连续格。`);
          } else {
            lines.push(
              `剩下能放雷的格子连成${row.receiverArcs.length}段：` +
              row.receiverArcs.map((arc, index) =>
                `第${index + 1}段（${named(api, arc)}）共${arc.length}格`).join('；') + '。',
            );
          }
          row.windowGroups.forEach(group => {
            const copies = ['零', '一', '两', '三', '四', '五', '六', '七', '八'][group.count] ||
              String(group.count);
            const condition = group.count === 1
              ? `一段连续${group.length}格为雷`
              : `${copies}段各连续${group.length}格为雷`;
            if (!group.windows.length) {
              lines.push(`${clue}周围${condition}时，没有能用的窗口。`);
              return;
            }
            lines.push(
              `${condition}时，可能的窗口有：` +
              group.windows.map(window => named(api, window.cells)).join('；') + '。',
            );
          });
          if (!row.rawPairs.length) {
            lines.push(
              `这一行没有能配成整套的长度窗口，所以这个窗口行不通。`,
            );
          } else {
            lines.push(
              `把上面这些长度窗口配成整套，共${row.rawPairs.length}对，逐对看：`,
            );
            row.rawPairs.forEach(pair => {
              const pairName = pair.segments.map(segment =>
                `长度${segment.length}窗口（${named(api, segment.cells)}）`).join('与');
              let reason;
              if (pair.status === 'touching' && pair.kind === 'overlap') {
                reason = `两段重叠在${named(api, pair.cells)}，会粘成一段，不能算两段。`;
              } else if (pair.status === 'touching') {
                reason = `两段在${named(api, pair.pair)}处紧挨，会粘成一段，不能算两段。`;
              } else if (pair.status === 'missing-mines') {
                reason = `两段拼起来漏掉这一行已定的雷${named(api, pair.missing)}。`;
              } else {
                reason = `两段合起来是${named(api, pair.cells)}，盖住这一行已定的雷，` +
                  `彼此又隔开，正好补齐这一行。`;
              }
              lines.push(`${pairName}：${reason}`);
            });
          }
          if (!row.legal) {
            lines.push(`这一行没有完整的补齐，所以这个窗口行不通。`);
          } else {
            lines.push(
              `这一行${clue}周围的完整雷位只有${named(api, row.legal.cells)}，其余格为空。`,
            );
          }
        });
        const checks = conclusions.map(item =>
          `${named(api, [item.cell])}在每一种完整排法里` +
          `${item.val === MINE ? '都是雷' : '都是空'}`);
        lines.push(
          `把行不通的窗口去掉，能同时成立的完整排法逐条核对如下：` +
          `${checks.join('；')}。`,
        );
        lines.push(`所以${title}。`);
        return { title, text: lines };
      },
    });

    const cards = [firstCard, secondCard];
    const htmlProof = {
      N: base.N,
      rows: base.rows.slice(),
      wall: true,
      clues: base.catalog.map(entry => ({ cell: entry.cell })),
      target: { cell: d.target.cell, value: d.target.value },
    };
    return {
      production: true,
      witness: d,
      analysis: d,
      step: presentation.step,
      refs: d.refs,
      evidence: d.evidence,
      cards,
      html: writer.html(htmlProof, cards),
      text: writer.text(cards),
    };
  }

  function renderJointModelCards(base, proof, presentation, options) {
    const d = presentation.witness;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(options.first) ? options.first : 1;
    const writer = options.writer || View.createProofWriter(writerContext(base, d));
    const before = base.before.slice();
    // The green frame is already drawn by the figure for the target cell;
    // keep prose titles and sentences limited to the single-cell letters.
    const displayOrder = [];
    const named = (api, cells) => {
      const wanted = cells.slice().sort((left, right) =>
        (left === d.target.cell ? 0 : 1) - (right === d.target.cell ? 0 : 1) ||
        left - right);
      for (const cell of wanted)
        if (!displayOrder.includes(cell)) displayOrder.push(cell);
      return wanted
        .sort((left, right) => displayOrder.indexOf(left) - displayOrder.indexOf(right))
        .map(cell => api.letter(cell)).join('、');
    };
    const firstClue = d.clues[0];
    const secondClue = d.clues[1];
    const firstCard = writer.card({
      number,
      before,
      conclusions: [],
      reserved: [{ cells: d.shared.slice(), color: 'blue' }],
      css: 'pwall-small-models',
      describe(api) {
        const clueA = api.clue(firstClue.cell);
        const clueB = api.clue(secondClue.cell);
        const lines = [
          `${clueA}的读数为「${E.wallLabel(firstClue.value)}」，${runLengthWords(firstClue.value)}。`,
          `${clueB}的读数为「${E.wallLabel(secondClue.value)}」，${runLengthWords(secondClue.value)}。`,
          `两环共有的未知格是${api.group(d.shared)}，图中涂成蓝色；已翻开的安全格和棋盘外都不能放雷，空位会把相邻的雷段隔开。`,
          `同时满足两条线索的完整雷位只有下面${d.models.length}种；每种都把两条环上的雷位全部列出：`,
          ...d.models.map((model, index) =>
            `第${index + 1}种：${clueA}的环上雷在 ${named(api, model.cellsA)}；` +
            `${clueB}的环上雷在 ${named(api, model.cellsB)}。`),
          `两条线索在蓝区的共同雷位已经全部与各自完整的环绕排法补齐并列出，因此没有别的排法。`,
        ];
        return {
          title: `同时满足两条线索的完整排法只有${d.models.length}种`,
          text: lines,
        };
      },
    });
    firstCard.opts.scenarioMines = d.models.map(model => model.union.slice());
    firstCard.opts.scenarioDots = {
      labels: d.models.map((_, index) => `第${index + 1}种`),
      caption: '圆点表示该种完整排法在此格有雷；同格并列的圆点属于不同排法。',
    };

    const conclusions = d.conclusionsTargetFirst;
    const secondCard = writer.card({
      number: number + 1,
      before,
      conclusions,
      reserved: [{ cells: d.shared.slice(), color: 'blue' }],
      css: 'pwall-small-models',
      describe(api) {
        const mines = conclusions.filter(item => item.val === MINE).map(item => item.cell);
        const safes = conclusions.filter(item => item.val === SAFE).map(item => item.cell);
        const parts = [];
        if (mines.length)
          parts.push(`${named(api, mines)} ${mines.length === 1 ? '是雷' : '都是雷'}`);
        if (safes.length)
          parts.push(`${named(api, safes)} ${safes.length === 1 ? '是空' : '都是空'}`);
        const title = parts.join('；');
        const checks = [];
        if (mines.length)
          checks.push(`${named(api, mines)} 在每种排法里都有雷`);
        if (safes.length)
          checks.push(`${named(api, safes)} 在每种排法里都没有雷`);
        const lines = [
          `逐项对照上面${d.models.length}种完整排法：${checks.join('；')}。`,
          `能够同时满足${api.clue(firstClue.cell)}和${api.clue(secondClue.cell)}的排法已经全部列出，所以 ${title}。`,
        ];
        return { title, text: lines };
      },
    });

    const cards = [firstCard, secondCard];
    const htmlProof = {
      N: base.N,
      rows: base.rows.slice(),
      wall: true,
      clues: base.catalog.map(entry => ({ cell: entry.cell })),
      target: { cell: d.target.cell, value: d.target.value },
    };
    return {
      production: true,
      witness: d,
      analysis: d,
      step: presentation.step,
      refs: null,
      evidence: d.evidence,
      cards,
      html: writer.html(htmlProof, cards),
      text: writer.text(cards),
    };
  }

  function renderCards(base, proof, presentation, options) {
    const d = presentation.witness;
    if (d.mode === 'compact-window-min-gap')
      return renderCompactWindowCards(base, proof, presentation, options);
    if (d.mode === 'visible-window-pairs')
      return renderVisibleWindowCards(base, proof, presentation, options);
    if (d.mode === 'joint-models')
      return renderJointModelCards(base, proof, presentation, options);
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(options.first) ? options.first : 1;
    const writer = options.writer || View.createProofWriter(writerContext(base, d));
    const before = base.before.slice();
    const namedOf = api => cells => cells.map(cell => api.cell(cell)).join('、');
    const targetState = d.target.value === MINE ? '为雷' : '为空';
    const receiverReadingText = value => {
      const lengths = [...String(value)].map(Number);
      if (lengths.length === 1 && lengths[0] === 0) return '表示周围没有雷';
      if (lengths.every(length => length === 1))
        return `表示${lengths.length}颗互不相邻的单雷`;
      return `表示恰好有一段连续${lengths[0]}格为雷，其余格为空`;
    };

    const describeReceiverReason = (reason, api, named) => {
      const clue = api.clue(d.receiver.cell);
      const parts = [];
      if (reason.sharedMines.length) parts.push(`${named(reason.sharedMines)}是雷`);
      if (reason.sharedEmpty.length) parts.push(`${named(reason.sharedEmpty)}是空`);
      const effect = parts.length
        ? `这一行里，两边共有的${parts.join('，')}。` : '';
      const minesClause = () => {
        if (!reason.mines || !reason.mines.length) return '';
        if (reason.mines.length === 1 && reason.blocked && reason.blocked.length)
          return `其中${named(reason.mines)}是已知单雷，与它紧挨的${named(reason.blocked)}也不能是雷；`;
        if (reason.mines.length > 1 && reason.blocked && reason.blocked.length)
          return `其中${named(reason.mines)}都是已知单雷，与它们紧挨的${named(reason.blocked)}也不能是雷；`;
        return reason.mines.length === 1
          ? `其中${named(reason.mines)}是已知单雷；`
          : `其中${named(reason.mines)}都是已知单雷；`;
      };
      switch (reason.kind) {
        case 'isolated-zero':
          return `${effect}${clue}周围要求没有雷，所以${clue}周围全是空。`;
        case 'isolated-full':
          return `${effect}这些雷正好是${clue}周围全部${reason.total}颗互不相邻的单雷，已经放满；` +
            `所以${clue}周围其余格全空。`;
        case 'isolated-forced': {
          const forced = reason.candidates.length === 1
            ? `${named(reason.candidates)}是雷` : `${named(reason.candidates)}全是雷`;
          return `${effect}${minesClause()}${clue}周围还要放${reason.needed}颗互不相邻的单雷。` +
            `盘面上已经定为空的格和棋盘外也不能放雷；去掉这些位置，还能放雷的格子只有` +
            `${named(reason.candidates)}，所以${forced}，其余格全空。`;
        }
        case 'isolated-unique':
          return `${effect}${minesClause()}${clue}周围还要放${reason.needed}颗互不相邻的单雷。` +
            `盘面上已经定为空的格和棋盘外也不能放雷；还能放雷的格子只有${named(reason.candidates)}，` +
            `其中相邻的格不能同时是雷。按这个条件检查，只有${named(reason.chosen)}这一种完整放法，` +
            `所以${clue}周围其余格全空。`;
        case 'isolated-residual':
          return `${effect}${minesClause()}${clue}周围还要放${reason.needed}颗互不相邻的单雷。` +
            `盘面上已经定为空的格和棋盘外也不能放雷；还能放雷的格子只有${named(reason.candidates)}，` +
            `其中相邻的格不能同时是雷。所有符合条件的放法都逐项列在下面。`;
        case 'isolated-impossible-adjacent-mines':
          return `${effect}${clue}只允许互不相邻的单雷，但这一行使紧挨的` +
            `${named(reason.adjacentPair)}同时为雷，因此${clue}周围没有与这一行同时成立的完整排法。`;
        case 'isolated-impossible-too-many':
          return `${effect}${clue}只允许${reason.total}颗互不相邻的单雷；这一行在两边共有的格子里` +
            `已经放下${named(reason.mines)}这些雷，超过了允许的数量，` +
            `因此${clue}周围没有与这一行同时成立的完整排法。`;
        case 'isolated-impossible-short':
          return `${effect}${minesClause()}${clue}周围还要放${reason.needed}颗互不相邻的单雷。` +
            `盘面上已经定为空的格、棋盘外和紧挨已有雷的位置都不能放雷；这样剩下可放雷的格子` +
            `${reason.candidates.length ? `只有${named(reason.candidates)}` : '一个也没有'}，` +
            `放不下这么多互不相邻的雷，因此${clue}周围没有与这一行同时成立的完整排法。`;
        case 'isolated-impossible-adjacent-candidates':
          return `${effect}${minesClause()}${clue}周围还要放${reason.needed}颗互不相邻的单雷。` +
            `除盘面已知空格、棋盘外和紧挨已有雷的位置外，还能放雷的格子只剩${named(reason.candidates)}，` +
            `但${named(reason.adjacentPair)}紧挨着，不能同时放雷，` +
            `因此${clue}周围没有与这一行同时成立的完整排法。`;
        case 'window-full':
          return `${effect}这段雷正好连成一段连续${reason.runLength}格，` +
            `正好满足${clue}要求的唯一一段连续${reason.runLength}格雷，` +
            `所以${clue}周围其余格全空。`;
        case 'window-forced':
          return `${effect}${clue}的读数为「${E.wallLabel(d.receiver.value)}」，` +
            `表示恰好有一段连续${reason.runLength}格为雷，其余格为空。` +
            (reason.mines.length
              ? `这段雷必须包含已有雷${named(reason.mines)}，并且` : '这段雷') +
            `不能经过盘面上已定为空的格、棋盘外或这一行定为空的共有格。` +
            `沿${clue}周围逐段看，符合条件的放法只有${named(reason.layout)}这一种，` +
            `所以这一段都是雷，其余格全空。`;
        case 'window-multiple':
          return `${effect}${clue}的读数为「${E.wallLabel(d.receiver.value)}」，` +
            `表示恰好有一段连续${reason.runLength}格为雷，其余格为空。` +
            (reason.mines.length
              ? `这段雷必须包含已有雷${named(reason.mines)}，并且` : '这段雷') +
            `不能经过盘面上已定为空的格、棋盘外或这一行定为空的共有格。` +
            `沿${clue}周围逐段看，符合条件的放法都列在下面。`;
        case 'window-impossible-too-many':
          return `${effect}${clue}要求恰好一段连续${reason.runLength}格为雷，` +
            `这一行已有${named(reason.mines)}这些雷位于${clue}周围，` +
            `放不进一段连续${reason.runLength}格，因此没有与这一行同时成立的完整排法。`;
        case 'window-impossible-single': {
          const sides = reason.neighbors.map(neighbor => neighbor.offboard
            ? '棋盘外' : `${named([neighbor.cell])}（这一行为空）`);
          return `${effect}${clue}要求恰好一段连续${reason.runLength}格为雷。` +
            `这一行已有${named([reason.mine])}是雷，连续${reason.runLength}格必须把它和相邻的一格一起放雷；` +
            `但它紧挨的两侧分别是${sides.join('和')}，都放不了雷，` +
            `因此没有与这一行同时成立的完整排法。`;
        }
        case 'window-impossible-stretch':
          return `${effect}${clue}要求恰好一段连续${reason.runLength}格为雷，其余格为空。` +
            `盘面上已定为空的格和棋盘外把${clue}周围隔开，剩下的每一段连续格子都不到` +
            `${reason.runLength}格，放不下这一段连续${reason.runLength}格雷，` +
            `因此没有与这一行同时成立的完整排法。`;
        case 'window-impossible-contains-mines':
          return `${effect}${clue}要求恰好一段连续${reason.runLength}格为雷，其余格为空。` +
            `这段雷必须同时包含已有雷${named(reason.mines)}，但避开盘面上已定为空的格、棋盘外` +
            `和这一行定为空的共有格后，沿${clue}周围找不到能同时包含这些雷的` +
            `连续${reason.runLength}格，因此没有与这一行同时成立的完整排法。`;
        default:
          return null;
      }
    };

    const firstReserved = d.kind === 'window'
      ? [{ cells: d.arc.slice(), color: 'blue' }]
      : d.pairs.map((cells, index) => ({ cells: cells.slice(), color: COLORS[index % COLORS.length] }));

    const firstCard = writer.card({
      number,
      before,
      conclusions: [],
      reserved: firstReserved,
      css: 'pwall-small-layouts',
      describe(api) {
        const named = namedOf(api);
        const title = `${api.clue(d.anchor.cell)}的雷只有这${d.candidates.length}种排法`;
        const lines = [
          `${api.clue(d.anchor.cell)}的读数为「${E.wallLabel(d.anchor.value)}」，表示` +
            (d.kind === 'window'
              ? `一段连续${d.length}格有雷，其余位置为空。`
              : `${d.lengths.length}颗互不相邻的单雷。`),
        ];
        if (d.anchorOutside) lines.push('这条环在棋盘外的位置为空。');
        if (d.anchorSafe.length)
          lines.push(`${named(d.anchorSafe)}已经翻开，都是安全格。`);
        lines.push(`除去这些位置，环上能放雷的格子连成${api.group(d.arc)}，共${d.arc.length}格。`);
        if (d.kind === 'window') {
          lines.push(
            `一段连续${d.length}格有雷，不能断开，也不能越过弧两端的已知空格或板外。`,
            `这段雷在弧上有一个起点。起点只能在弧的前${d.starts}格中选定；每个起点都唯一确定紧随其后的${d.length}格，` +
              `把全部起点逐个列完，完整排法只有下面${d.candidates.length}种：`,
          );
        } else {
          lines.push(
            `沿这条弧从一端到另一端，把格子两两分成${d.pairs.length}个相邻组：` +
              `${d.pairs.map(pair => api.group(pair)).join('、')}。`,
            `每组中沿这条弧先遇到的一格称为前格，另一格称为后格。`,
            `两颗相邻的格子不能同时是雷，所以每组至多放一颗单雷。` +
              `这条线索一共要放${d.lengths.length}颗单雷，组数也正好是${d.lengths.length}，所以每组恰有一颗。`,
            `前一组若取了后格，后一组的前格就与它相邻，不能再取。` +
              `于是取法只能先连续取若干组的前格，再全部改取后格；` +
              `也可以全取前格或全取后格。`,
            `把从哪一组起改取后格逐一看完，完整排法只有下面${d.candidates.length}种：`,
          );
        }
        d.candidates.forEach((cells, index) => {
          lines.push(`第${index + 1}种：${named(cells)}。`);
        });
        return { title, text: lines };
      },
    });

    const secondCard = writer.card({
      number: number + 1,
      before,
      conclusions: [{ cell: d.target.cell, val: d.target.value }],
      reserved: d.shared.length > 1
        ? [{ cells: d.shared.slice(), color: 'blue' }] : [],
      css: 'pwall-small-layouts',
      describe(api) {
        const named = namedOf(api);
        const clue = api.clue(d.receiver.cell);
        const lines = [
          `${api.clue(d.anchor.cell)}的每一种完整排法，都要与${clue}周围同时成立。` +
            `${clue}的读数为「${E.wallLabel(d.receiver.value)}」，` +
            `${receiverReadingText(d.receiver.value)}；` +
            `${api.clue(d.anchor.cell)}周围与${clue}周围共有的格子是${api.group(d.shared)}。`,
        ];
        d.rows.forEach((row, index) => {
          const source = `第${index + 1}种排法（${named(row.cells)}）`;
          const reasonText = describeReceiverReason(row.reason, api, named);
          if (!row.matches.length) {
            lines.push(`${source}行不通：${reasonText}`);
            return;
          }
          const matchText = row.matches.map(match => {
            const name = named(match.cells);
            if (!d.targetInB) return name;
            const state = match.cells.includes(d.target.cell) ? '为雷' : '为空';
            return `${name}（${api.cell(d.target.cell)}${state}）`;
          }).join('；');
          const intro = row.matches.length === 1
            ? '只有1种' : `共有${row.matches.length}种`;
          const targetInRow = d.targetInA
            ? `这一行里${api.cell(d.target.cell)}` +
              `${row.mask & (1 << d.anchorRing.indexOf(d.target.cell)) ? '为雷' : '为空'}。`
            : '';
          lines.push(
            `${source}：${reasonText}${targetInRow}` +
              `与${clue}周围同时成立的完整排法${intro}：${matchText}。`,
          );
        });
        lines.push(
          `能够同时成立的完整排法都在上面对应列出，其中每种排法里${api.cell(d.target.cell)}${targetState}。` +
            `所以${api.cell(d.target.cell)}必${targetState}。`,
        );
        return {
          title: `${api.cell(d.target.cell)}${targetState}`,
          text: lines,
        };
      },
    });

    const scenario = scenarioDotOptions(base, d, options.scenarioDots);
    if (scenario) {
      secondCard.opts.scenarioMines = scenario.mines;
      secondCard.opts.scenarioDots = scenario.dots;
    }
    const cards = [firstCard, secondCard];
    const htmlProof = {
      N: base.N,
      rows: base.rows.slice(),
      wall: true,
      clues: base.catalog.map(entry => ({ cell: entry.cell })),
      target: { cell: d.target.cell, value: d.target.value },
    };
    return {
      production: true,
      witness: d,
      analysis: d,
      step: presentation.step,
      refs: presentation.refs,
      evidence: presentation.evidence,
      cards,
      html: writer.html(htmlProof, cards),
      text: writer.text(cards),
    };
  }

  function cards(arg1, arg2, arg3, arg4) {
    let options;
    if (arg1 && typeof arg1 === 'object' && !Array.isArray(arg1) &&
        Object.prototype.hasOwnProperty.call(arg1, 'proof') && arg2 === undefined) {
      options = { ...arg1 };
    } else {
      options = {
        proof: arg1, before: arg2, step: arg3,
        ...(arg4 && typeof arg4 === 'object' ? arg4 : {}),
      };
    }
    const base = baseContext(options.proof, options.before);
    if (!base) return null;
    let presentation;
    if (options.step !== undefined && options.step !== null) {
      presentation = findPresentation(options.proof, base.before, options.step, {
        target: options.target, refs: options.refs,
      });
    } else {
      presentation = findPresentation(options.proof, base.before, {
        target: options.target,
        refs: options.refs,
        pairBudget: options.pairBudget,
      });
    }
    if (!presentation) return null;
    return renderCards(base, options.proof, presentation, options);
  }

  function render(proof, before, step, options = {}) {
    let actualStep = step;
    let actualOptions = options || {};
    if (step && !isStepLike(step) && isTargetObject(step)) {
      actualStep = undefined;
      actualOptions = { ...actualOptions, target: step };
    } else if (step && !isStepLike(step) && typeof step === 'object' &&
        !Array.isArray(step)) {
      actualStep = undefined;
      actualOptions = { ...step };
    }
    const shown = cards({
      proof, before, step: actualStep,
      number: Number.isInteger(actualOptions.first) ? actualOptions.first : actualOptions.number,
      writer: actualOptions.writer,
      refs: actualOptions.refs,
      target: actualOptions.target,
      pairBudget: actualOptions.pairBudget,
      scenarioDots: actualOptions.scenarioDots,
    });
    return shown;
  }

  function html(proof, before, step, options = {}) {
    return render(proof, before, step, options)?.html || '';
  }

  function text(proof, before, step, options = {}) {
    return render(proof, before, step, options)?.text || '';
  }

  function cardCount(proof, before, step, options = {}) {
    if (step !== undefined && step !== null) {
      const analysis = inspect(proof, before, step, options);
      return analysis ? (analysis.mode === 'compact-window-min-gap' ? 3 : 2) : 0;
    }
    const presentation = findPresentation(proof, before, options);
    return presentation ? (presentation.mode === 'compact-window-min-gap' ? 3 : 2) : 0;
  }

  function handles(arg1, arg2, arg3) {
    if (arguments.length === 1) {
      const value = arg1;
      return Boolean(value && (
        value.kind === 'derive' && value.rule?.type === 'wall-unit' ||
        value.type === 'wall-unit'));
    }
    return Boolean(inspect(arg1, arg2, arg3));
  }

  return {
    production: true,
    MAX_LAYOUTS,
    PAIR_BUDGET,
    ringArcs,
    explainableDomain,
    handles,
    inspect,
    findPresentation,
    find,
    cards,
    render,
    html,
    text,
    cardCount,
  };
});
