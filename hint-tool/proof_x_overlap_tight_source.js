/*
 * Generic [X] source-union tightness candidate.
 *
 * This module only proposes certificates built from existing public steps.
 * It defines no checker and imports neither proof_state.js nor proof_operators.js.
 *
 * Variable theorem:
 * Take any selected collection of at least two exact count sources, whether
 * they are authorized [X] clue readings or already-published exact count facts.
 * Let their total readings be R, their cell union U, and let O be all other
 * unknown cells. Existing source-cover proves U <= R. If total remaining mines
 * equals R + |O|, then partition-tight fixes U at exactly R and fills O with
 * mines. If O is empty, U is the whole unknown set and total already gives U
 * exact R without an empty capacity bound or partition-tight step.
 *
 * For one source S1, let V be the union of every other source. A single other
 * source's exact count already bounds V, so no same-group source-cover is
 * emitted. Otherwise source-cover bounds V by the sum of the other readings.
 * Subtracting V from U leaves the cells exclusive to S1 with at least r1
 * mines. When r1 is one, S1 and its exclusive group's lower bound directly
 * satisfy bool.unique-intersection, which proves the overlap empty. Other
 * readings use remainder and count.fill.
 *
 * The same flow handles every source count >= 2. Subset enumeration is
 * limited by its own explicit work budget, independent of geometry.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_cross_count_source.js'));
  else
    root.HintProofXOverlapTightSource = factory(root.HintProofCrossCountSource);
})(typeof self !== 'undefined' ? self : this, function (CrossSource) {
  'use strict';

  const VARIANT = 'x-source-union-tight';
  const DEFAULT_SUBSET_WORK = 8192;
  const DEFAULT_MAX_CANDIDATES = 32;
  const MINE = 1, SAFE = 0, UNK = -1;

  const sorted = cells => [...new Set(cells)].sort((a, b) => a - b);
  const same = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const knownMines = st => st.reduce((sum, value) => sum + Number(value === MINE), 0);
  const refOf = fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id });
  const factKey = ref => `${ref?.kind || ''}:${ref?.scope}:${ref?.id}`;
  const countKey = body => JSON.stringify([body.cells, body.side, body.value]);
  const validRef = ref => ref && typeof ref.kind === 'string' &&
    (typeof ref.scope === 'string' || Number.isSafeInteger(ref.scope)) &&
    Number.isSafeInteger(ref.id) && ref.id > 0;
  const validCells = (cells, n) => Array.isArray(cells) && cells.length > 0 &&
    cells.length <= n && cells.every((cell, index) =>
      Number.isInteger(cell) && cell >= 0 && cell < n && (!index || cells[index - 1] < cell));

  function pureCrossContext(ctx) {
    return !!ctx && ctx.cross === true && Number.isInteger(ctx.N) && ctx.N >= 1 &&
      Number.isInteger(ctx.total) && !ctx.multi && !ctx.liar && !ctx.wall &&
      !ctx.cancellation && Array.isArray(ctx.clues);
  }

  function validSnapshot(ctx, snapshot) {
    const n = ctx.N * ctx.N;
    return !!snapshot && Array.isArray(snapshot.st) && snapshot.st.length === n &&
      snapshot.st.every(value => value === UNK || value === SAFE || value === MINE) &&
      Array.isArray(snapshot.facts) &&
      (typeof snapshot.scope === 'string' || Number.isSafeInteger(snapshot.scope));
  }

  function countBody(fact) {
    if (!fact) return null;
    if (fact.kind === 'bound') return fact.content || fact.bound || null;
    if (fact.kind === 'prop' && fact.content?.theory === 'count') return fact.content.body;
    return null;
  }

  function validExactBody(body, n) {
    return body && body.side === 'exact' && validCells(body.cells, n) &&
      Number.isInteger(body.value) && body.value >= 0 && body.value <= body.cells.length;
  }

  /*
   * Collect all currently available exact sources:
   *   - already-published exact count properties or bounds;
   *   - exact counts obtained from authorized [X] clues on this snapshot.
   *
   * Published facts retain their original reference. If some of their cells
   * have since become known, the emitted reduce-known bound performs that
   * projection before the source is used. Identical mathematical sources are
   * deduplicated, preferring an already-published fact over a new clue step.
   */
  function collectSources(ctx, snapshot) {
    if (!pureCrossContext(ctx) || !validSnapshot(ctx, snapshot)) return [];
    const n = ctx.N * ctx.N, byKey = new Map();
    const priority = source => source.origin === 'fact'
      ? (source.needsProjection ? 20 : 10) : 30;
    function add(source) {
      const key = JSON.stringify([source.cells, source.value]);
      const prior = byKey.get(key);
      if (!prior || priority(source) < priority(prior)) byKey.set(key, source);
    }

    for (const fact of snapshot.facts) {
      const body = countBody(fact);
      if (!validExactBody(body, n) || !validRef(refOf(fact))) continue;
      const cells = body.cells.filter(cell => snapshot.st[cell] === UNK);
      const deducted = body.cells.filter(cell => snapshot.st[cell] === MINE).length;
      const value = body.value - deducted;
      if (!cells.length || value < 0 || value > cells.length) continue;
      const clue = fact.step?.op === 'x.count-source' && fact.step.args?.clue
        ? { cell: fact.step.args.clue.cell, value: fact.step.args.clue.value,
          reach: fact.step.args.clue.reach }
        : null;
      add({
        origin: 'fact', ref: refOf(fact), body, cells, value,
        needsProjection: cells.length !== body.cells.length,
        clue,
      });
    }

    for (const auth of ctx.clues) {
      if (!auth || !Number.isInteger(auth.cell) || !Number.isInteger(auth.value)) continue;
      const clue = { cell: auth.cell, value: auth.value };
      const info = CrossSource.analyze(ctx, snapshot, clue);
      if (!info) continue;
      add({
        origin: 'clue', clue: { ...clue },
        cells: info.cells.slice(), value: info.need,
        reach: info.reach, flags: info.flags.slice(),
      });
    }
    return [...byKey.values()];
  }

  /*
   * Reproduce the existing source-cover mathematical calculation for fast
   * subset filtering. The public source-cover checker remains authoritative.
   */
  function sourceCoverMaximum(parts) {
    const weights = new Map();
    let budget = 0;
    for (const part of parts) {
      budget += part.value;
      for (const cell of part.cells) weights.set(cell, (weights.get(cell) || 0) + 1);
    }
    let value = 0;
    for (const weight of [...weights.values()].sort((a, b) => a - b)) {
      if (budget < weight) break;
      budget -= weight;
      value++;
    }
    return value;
  }

  function analyzeSubset(ctx, snapshot, target, sources, indices) {
    const n = ctx.N * ctx.N;
    if (!validSnapshot(ctx, snapshot) || !sources?.length || !Array.isArray(indices) ||
        indices.length < 2 || indices.some((index, at) =>
          !Number.isInteger(index) || index < 0 || index >= sources.length ||
          at && index <= indices[at - 1])) return null;
    if (!target || !Number.isInteger(target.cell) || target.cell < 0 || target.cell >= n)
      return null;
    const chosen = indices.map(index => sources[index]);
    const allUnknown = snapshot.st.flatMap((value, cell) => value === UNK ? [cell] : []);
    const remaining = ctx.total - knownMines(snapshot.st);
    if (remaining < 0 || remaining > allUnknown.length) return null;
    const union = sorted(chosen.flatMap(source => source.cells));
    const unionCap = sourceCoverMaximum(chosen);
    const sumValues = chosen.reduce((sum, source) => sum + source.value, 0);
    const outside = allUnknown.filter(cell => !union.includes(cell));
    const targetParts = chosen.filter(source => source.cells.includes(target.cell));
    const unionReachesSum = unionCap === sumValues;
    const totalTight = remaining === unionCap + outside.length;
    const selections = [];

    if (unionReachesSum && totalTight && targetParts.length >= 2) {
      for (let anchorAt = 0; anchorAt < chosen.length; anchorAt++) {
        const anchor = chosen[anchorAt];
        if (!anchor.cells.includes(target.cell)) continue;
        const otherEntries = chosen.filter((_, index) => index !== anchorAt);
        if (!otherEntries.some(source => source.cells.includes(target.cell))) continue;
        const otherUnion = sorted(otherEntries.flatMap(source => source.cells));
        const otherCap = sourceCoverMaximum(otherEntries);
        const otherSum = otherEntries.reduce((sum, source) => sum + source.value, 0);
        if (otherCap !== otherSum) continue;
        const exclusive = anchor.cells.filter(cell => !otherUnion.includes(cell));
        const overlap = anchor.cells.filter(cell => otherUnion.includes(cell));
        if (!exclusive.length || !overlap.length || !overlap.includes(target.cell)) continue;
        selections.push({
          indices: indices.slice(), anchorIndex: indices[anchorAt], anchorAt,
          anchor, others: otherEntries,
          union, outside, otherUnion, exclusive, overlap,
          unionCap, otherCap, sumValues, otherSum,
          remaining, totalValue: remaining,
          outsideValue: outside.length,
          exclusiveLower: unionCap - otherCap,
          overlapUpper: anchor.value - (unionCap - otherCap),
        });
      }
    }

    return {
      indices: indices.slice(), chosen, union, outside, unionCap, sumValues,
      remaining, targetParts: targetParts.length,
      unionReachesSum, totalTight, selections,
    };
  }

  /*
   * Enumerate source subsets by increasing size. Work is charged once per
   * evaluated subset and stops at subsetWork; no board size, line shape,
   * coordinate, or sample geometry supplies a hidden subset limit.
   */
  function searchSelections(ctx, snapshot, target, options = {}) {
    const empty = workLimit => ({
      sources: [], selections: [], evaluated: [],
      stats: {
        sourceCount: 0, workLimit, workUsed: 0, evaluated: 0,
        exhausted: workLimit === 0, candidateCount: 0,
      },
    });
    if (!pureCrossContext(ctx) || !validSnapshot(ctx, snapshot) ||
        !target || !Number.isInteger(target.cell) || target.value !== SAFE ||
        snapshot.st[target.cell] !== UNK) return empty(0);
    const workLimit = Number.isInteger(options.subsetWork) && options.subsetWork >= 0
      ? options.subsetWork : DEFAULT_SUBSET_WORK;
    const maxCandidates = Number.isInteger(options.maxCandidates) && options.maxCandidates >= 0
      ? options.maxCandidates : DEFAULT_MAX_CANDIDATES;
    const sources = collectSources(ctx, snapshot);
    const evaluated = [], selections = [];
    let work = workLimit, stopped = false, order = 0;

    for (let size = 2; size <= sources.length && !stopped; size++) {
      const picked = [];
      const choose = start => {
        if (stopped) return;
        const needed = size - picked.length;
        if (!needed) {
          if (work <= 0) { stopped = true; return; }
          work--;
          const info = analyzeSubset(ctx, snapshot, target, sources, picked.slice());
          if (!info) return;
          info.order = order++;
          evaluated.push(info);
          if (info.selections.length) selections.push(info.selections[0]);
          return;
        }
        for (let index = start; index <= sources.length - needed; index++) {
          if (stopped) return;
          picked.push(index);
          choose(index + 1);
          picked.pop();
        }
      };
      choose(0);
    }

    const limited = maxCandidates < selections.length
      ? selections.slice(0, maxCandidates) : selections;
    return {
      sources, selections: limited, evaluated,
      stats: {
        sourceCount: sources.length,
        workLimit, workUsed: workLimit - work,
        evaluated: evaluated.length,
        exhausted: stopped,
        candidateCount: limited.length,
      },
    };
  }

  /*
   * A single exact source that already fixes the target as all-empty or
   * all-mine means the existing one-step entry (x-clue-fill / count.fill) is
   * shorter. Do not let the union-tightness chain replace that short proof.
   */
  function sourceFixesTarget(source, targetCell) {
    return !!source && source.cells.includes(targetCell) &&
      (source.value === 0 || source.value === source.cells.length);
  }

  function hasDirectGoalSource(ctx, snapshot, targetCell) {
    if (!pureCrossContext(ctx) || !validSnapshot(ctx, snapshot) ||
        !Number.isInteger(targetCell)) return false;
    return collectSources(ctx, snapshot).some(source => sourceFixesTarget(source, targetCell));
  }

  function allocateIds(snapshot) {
    const maxId = kind => 1 + Math.max(0, ...snapshot.facts
      .filter(fact => fact.kind === kind && fact.scope === snapshot.scope)
      .map(fact => fact.id));
    return { prop: maxId('prop'), bound: maxId('bound') };
  }

  function availableCounts(snapshot) {
    const available = new Map();
    for (const fact of snapshot.facts) {
      const body = countBody(fact);
      if (validExactBody(body, snapshot.st.length) || body &&
          validCells(body.cells, snapshot.st.length) &&
          ['min', 'max', 'exact'].includes(body.side) &&
          Number.isInteger(body.value) && body.value >= 0 && body.value <= body.cells.length)
        available.set(countKey(body), refOf(fact));
    }
    return available;
  }

  /*
   * Build the uniform certificate for any selected source count >= 2:
   *
   *   O nonempty:
   *     all sources --source-cover--> U max R
   *     total + U max + O full --partition-tight--> U exact R
   *   O empty:
   *     total already gives U exact R (no empty capacity or partition step)
   *   one other source: reuse its exact count as V upper bound;
   *   otherwise others --source-cover--> V max R-r1
   *   U exact - V max --remainder--> S1\V min r1
   *   S1 exact 1 + S1\V lower 1 --bool.unique-intersection--> overlap empty
   *   (other S1 readings: S1 exact - (S1\V) lower --remainder--> overlap
   *    max 0, then count.fill)
   */
  function buildChain(ctx, snapshot, target, found, selection) {
    if (!pureCrossContext(ctx) || !validSnapshot(ctx, snapshot) || !selection ||
        !target || selection.overlap.indexOf(target.cell) < 0) return null;
    const scope = snapshot.scope, ids = allocateIds(snapshot);
    const steps = [], available = availableCounts(snapshot);
    const sourceRefs = new Map();

    function emitBound(body, rule) {
      const key = countKey(body);
      if (available.has(key)) return available.get(key);
      const id = ids.bound++;
      const ref = { kind: 'bound', scope, id };
      steps.push({ kind: 'bound', id, bound: body, rule });
      available.set(key, ref);
      return ref;
    }

    for (const index of selection.indices) {
      const source = found.sources[index];
      const projected = { cells: source.cells.slice(), side: 'exact', value: source.value };
      let ref = available.get(countKey(projected));
      if (ref) {
        sourceRefs.set(index, ref);
        continue;
      }
      if (source.origin === 'fact') {
        ref = emitBound(projected, { type: 'reduce-known', from: [source.ref] });
      } else {
        const id = ids.prop++;
        ref = { kind: 'prop', scope, id };
        steps.push({
          kind: 'operator', op: 'x.count-source', args: { clue: { ...source.clue } },
          premises: [], claims: [{ id, prop: { theory: 'count', body: projected } }], children: [],
        });
        available.set(countKey(projected), ref);
      }
      sourceRefs.set(index, ref);
    }

    const selectedRefs = selection.indices.map(index => sourceRefs.get(index));
    const allUnknown = snapshot.st.flatMap((value, cell) => value === UNK ? [cell] : []);
    let unionExactRef;
    if (selection.outside.length > 0) {
      const unionCapRef = emitBound(
        { cells: selection.union.slice(), side: 'max', value: selection.unionCap },
        { type: 'source-cover', from: selectedRefs, replacements: [] });
      const totalRef = emitBound(
        { cells: allUnknown, side: 'exact', value: selection.remaining },
        { type: 'source', from: [{ kind: 'total' }] });
      const outsideRef = emitBound(
        { cells: selection.outside.slice(), side: 'max', value: selection.outside.length },
        { type: 'source', from: [{ kind: 'capacity', cells: selection.outside.slice() }] });
      unionExactRef = emitBound(
        { cells: selection.union.slice(), side: 'exact', value: selection.unionCap },
        { type: 'partition-tight', from: [totalRef, unionCapRef, outsideRef] });
    } else {
      // U already covers every unknown cell; total itself is U exact R.
      unionExactRef = emitBound(
        { cells: allUnknown, side: 'exact', value: selection.remaining },
        { type: 'source', from: [{ kind: 'total' }] });
    }

    const otherIndices = selection.indices
      .filter(index => index !== selection.anchorIndex)
    const otherRefs = otherIndices.map(index => sourceRefs.get(index));
    const singleOther = otherIndices.length === 1;
    const otherUnionRef = singleOther
      ? otherRefs[0]
      : emitBound(
        { cells: selection.otherUnion.slice(), side: 'max', value: selection.otherCap },
        { type: 'source-cover', from: otherRefs, replacements: [] });
    const exclusiveRef = emitBound(
      { cells: selection.exclusive.slice(), side: singleOther ? 'exact' : 'min',
        value: selection.exclusiveLower },
      { type: 'remainder', from: [unionExactRef, otherUnionRef] });
    const anchorRef = sourceRefs.get(selection.anchorIndex);
    let finalOperator;
    if (selection.anchor.value === 1) {
      steps.push({
        kind: 'operator', op: 'bool.unique-intersection', args: { val: 1 },
        premises: [anchorRef, exclusiveRef],
        claims: selection.overlap.map(cell => ({
          id: ids.prop++, prop: { theory: 'bool', body: { cell, val: SAFE } },
        })),
        children: [],
      });
      finalOperator = 'bool.unique-intersection';
    } else {
      const overlapRef = emitBound(
        { cells: selection.overlap.slice(), side: 'max', value: 0 },
        { type: 'remainder', from: [anchorRef, exclusiveRef] });
      steps.push({
        kind: 'operator', op: 'count.fill', args: {},
        premises: [overlapRef],
        claims: selection.overlap.map(cell => ({
          id: ids.prop++, prop: { theory: 'bool', body: { cell, val: SAFE } },
        })),
        children: [],
      });
      finalOperator = 'count.fill';
    }
    return {
      steps, provider: 'composition', variant: VARIANT,
      selection: {
        sourceCount: selection.indices.length,
        indices: selection.indices.slice(), anchorIndex: selection.anchorIndex,
        unionCap: selection.unionCap, otherCap: selection.otherCap,
        exclusiveLower: selection.exclusiveLower, overlapUpper: selection.overlapUpper,
        remaining: selection.remaining, outsideValue: selection.outsideValue,
        usesTotalAsUnionExact: selection.outside.length === 0,
        otherUpper: singleOther ? 'exact' : 'source-cover',
        finalOperator,
      },
    };
  }

  function* propose(ctx, snapshot, objective, options = {}) {
    if (!pureCrossContext(ctx) || !validSnapshot(ctx, snapshot) ||
        !objective || objective.type !== 'goal' ||
        !objective.target || objective.target.value !== SAFE ||
        !Number.isInteger(objective.target.cell) ||
        snapshot.st[objective.target.cell] !== UNK) return;
    if (hasDirectGoalSource(ctx, snapshot, objective.target.cell)) return;
    const found = searchSelections(ctx, snapshot, objective.target, options);
    for (const selection of found.selections) {
      const candidate = buildChain(ctx, snapshot, objective.target, found, selection);
      if (candidate) yield candidate;
    }
  }

  return Object.freeze({
    VARIANT, BUDGETS: Object.freeze({
      subsetWork: DEFAULT_SUBSET_WORK,
      maxCandidates: DEFAULT_MAX_CANDIDATES,
    }),
    countBody, collectSources, sourceCoverMaximum, analyzeSubset,
    searchSelections, sourceFixesTarget, hasDirectGoalSource, buildChain, propose,
  });
});
