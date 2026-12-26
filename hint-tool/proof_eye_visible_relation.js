/*
 * [E] visible-length relations.
 *
 * This module deliberately has no default registration, no board mutation and
 * no generic linear solver. It exports:
 *
 *   eye.visible-difference
 *     two authorised clues in one known-safe row/column -> exact signed
 *     difference between their two perpendicular visible-length sums;
 *
 *   eye.visible-length-lower
 *     one published difference + current board bounds and earlier published
 *     eye-visible-length bounds -> a positive eye-visible-length min fact;
 *
 *   bool.eye-visible-length-prefix-safe
 *     only earlier eye-visible-length min facts for one clue -> safe cells in
 *     the corresponding leading ray prefixes.
 *
 * The last operator is intentionally distinct from the existing single-clue
 * bool.eye-visible-prefix-safe atom. Production wiring and presentation live
 * outside this file.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./eye_core.js'));
  else
    root.HintProofEyeVisibleRelation = factory(root.HintEyeCore);
})(typeof self !== 'undefined' ? self : this, function (Eye) {
  'use strict';

  const THEORY_LENGTH = 'eye-visible-length';
  const THEORY_DIFFERENCE = 'eye-visible-difference';
  const OP_DIFFERENCE = 'eye.visible-difference';
  const OP_LENGTH_LOWER = 'eye.visible-length-lower';
  const OP_PREFIX_SAFE = 'bool.eye-visible-length-prefix-safe';
  const OP_UPPER = 'eye.visible-length-upper';
  const OP_PREFIX_POSITIVE = 'eye.visible-length-prefix-positive';
  const OP_UPPER_FROM_POSITIVE = 'eye.visible-length-upper-from-positive';
  const OP_LOWER_READING = 'eye.visible-length-lower-from-reading';
  const COUNT_THEORY = 'count';
  const COUNT_SIDES = new Set(['min', 'max', 'exact']);
  const CLUE_WORK = 512;

  const UNK = -1;
  const SIDES = new Set(['min', 'max', 'exact']);
  const OPPOSITE = Object.freeze({ 0: 2, 1: 3, 2: 0, 3: 1 });
  const fields = (value, keys) => !!value && typeof value === 'object' &&
    !Array.isArray(value) && Object.keys(value).every(key => keys.includes(key));
  const sortedCells = cells => [...new Set(cells)].sort((a, b) => a - b);
  const stable = value => {
    if (value === null || typeof value !== 'object') return JSON.stringify(value);
    if (Array.isArray(value)) return '[' + value.map(stable).join(',') + ']';
    return '{' + Object.keys(value).sort().map(key =>
      JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  };

  function normalizeCountBody(raw, state) {
    if (!fields(raw, ['cells', 'side', 'value']) || !Array.isArray(raw.cells) ||
        !raw.cells.length || raw.cells.length > state.st.length ||
        !COUNT_SIDES.has(raw.side) || !Number.isSafeInteger(raw.value) ||
        raw.value < 0 || raw.value > raw.cells.length) return null;
    for (let i = 0; i < raw.cells.length; i++) {
      const cell = raw.cells[i];
      if (!Number.isSafeInteger(cell) || cell < 0 || cell >= state.st.length ||
          (i && raw.cells[i - 1] >= cell)) return null;
    }
    return { cells: raw.cells.slice(), side: raw.side, value: raw.value };
  }

  function lengthBodyOfPremise(premise) {
    if (!premise || typeof premise !== 'object') return null;
    const prop = premise.prop;
    if (prop?.theory === THEORY_LENGTH) return prop.body;
    const fact = premise.fact;
    if (fact?.theory === THEORY_LENGTH) return fact.body;
    return null;
  }

  function countBodyOfPremise(premise) {
    if (!premise || typeof premise !== 'object') return null;
    const prop = premise.prop;
    if (prop?.theory === COUNT_THEORY) return prop.body;
    if (prop?.theory) return null;
    const fact = premise.fact;
    if (fact && fields(fact, ['cells', 'side', 'value'])) return fact;
    return null;
  }

  function normalizedPremiseLengths(premises, ctx, state, clue, allowedSides) {
    const out = [];
    for (const premise of premises || []) {
      const raw = lengthBodyOfPremise(premise);
      if (!raw) return null;
      const normalized = normalizeLengthBody(raw, state, ctx);
      if (!normalized || stable(normalized) !== stable(raw)) return null;
      if (stable(normalized.ray.clue) !== stable(clue)) return null;
      if (!allowedSides.includes(normalized.side)) return null;
      out.push(normalized);
    }
    return out;
  }

  function normalizedCountPremise(premise, state) {
    const raw = countBodyOfPremise(premise);
    if (!raw) return null;
    const normalized = normalizeCountBody(raw, state);
    if (!normalized || stable(normalized) !== stable(raw)) return null;
    if (premise.fact && fields(premise.fact, ['cells', 'side', 'value']) &&
        stable(normalized) !== stable(premise.fact)) return null;
    return normalized;
  }

  function validContext(ctx, state) {
    return ctx?.e === true && Number.isSafeInteger(ctx.N) && ctx.N > 0 &&
      !ctx.multi && !ctx.liar && !ctx.wall && !ctx.cancellation &&
      !ctx.cross && !ctx.p &&
      state?.st?.length === ctx.N * ctx.N &&
      Array.from(state.st).every(value => value === UNK || value === 0 || value === 1);
  }

  // Only a named evidence clue is authorised. Other displayed digits remain
  // board-safe cells and their readings are never inspected.
  function authorizedClue(ctx, state, raw) {
    if (!validContext(ctx, state) || !fields(raw, ['cell', 'value']) ||
        !Number.isSafeInteger(raw.cell) || raw.cell < 0 ||
        raw.cell >= state.st.length || state.st[raw.cell] !== 0 ||
        !Number.isSafeInteger(raw.value) || raw.value < 1 ||
        raw.value > 2 * ctx.N - 1 || !Array.isArray(ctx.clues)) return null;
    const matches = ctx.clues.filter(item => item?.cell === raw.cell);
    if (matches.length !== 1 || matches[0].value !== raw.value) return null;
    if (ctx.rows !== undefined) {
      if (!Array.isArray(ctx.rows) || ctx.rows.length !== ctx.N ||
          ctx.rows.some(row => typeof row !== 'string' || row.length !== ctx.N)) return null;
      const ch = ctx.rows[Math.floor(raw.cell / ctx.N)][raw.cell % ctx.N];
      const value = /^[0-9A-Z]$/.test(ch) ? parseInt(ch, 36) : null;
      if (value !== raw.value) return null;
    }
    return { cell: raw.cell, value: raw.value };
  }

  function normalizeClue(value, ctx, state) {
    const clue = authorizedClue(ctx, state, value);
    return clue ? { cell: clue.cell, value: clue.value } : null;
  }

  function normalizeRay(raw, ctx, state) {
    if (!fields(raw, ['clue', 'direction']) ||
        !Number.isSafeInteger(raw.direction) ||
        raw.direction < 0 || raw.direction > 3) return null;
    const clue = normalizeClue(raw.clue, ctx, state);
    return clue ? { clue, direction: raw.direction } : null;
  }

  function rayLength(ctx, ray) {
    return Eye.rays(ctx.N, ray.clue.cell)[ray.direction].length;
  }

  function rowOf(ctx, cell) { return Math.floor(cell / ctx.N); }
  function colOf(ctx, cell) { return cell % ctx.N; }

  function alignmentOf(ctx, first, second) {
    if (!first || !second || first.cell === second.cell) return null;
    const r1 = rowOf(ctx, first.cell), c1 = colOf(ctx, first.cell);
    const r2 = rowOf(ctx, second.cell), c2 = colOf(ctx, second.cell);
    if (r1 === r2) return { axis: 'row', step: 1, perpendicular: [0, 2] };
    if (c1 === c2) return { axis: 'column', step: ctx.N, perpendicular: [1, 3] };
    return null;
  }

  function betweenCells(ctx, first, second, alignment) {
    const lo = Math.min(first.cell, second.cell);
    const hi = Math.max(first.cell, second.cell);
    const out = [];
    for (let cell = lo + alignment.step; cell < hi; cell += alignment.step) out.push(cell);
    return out;
  }

  /*
   * Normalisation is independent of the current mine/safe frontier: it fixes
   * the ray order and sign convention, but never stores frontier extrema in
   * the fact. A later state change therefore cannot make an old fact stale.
   */
  function normalizeLengthBody(raw, state, ctx) {
    if (!fields(raw, ['ray', 'side', 'value']) ||
        !SIDES.has(raw.side) || !Number.isSafeInteger(raw.value)) return null;
    const ray = normalizeRay(raw.ray, ctx, state);
    if (!ray) return null;
    const length = rayLength(ctx, ray);
    if (raw.value < 0 || raw.value > length) return null;
    return { ray, side: raw.side, value: raw.value };
  }

  function normalizeDifferenceBody(raw, state, ctx) {
    if (!fields(raw, ['positive', 'negative', 'side', 'value']) ||
        !SIDES.has(raw.side) || !Number.isSafeInteger(raw.value) ||
        !Array.isArray(raw.positive) || raw.positive.length !== 2 ||
        !Array.isArray(raw.negative) || raw.negative.length !== 2) return null;
    let positive = raw.positive.map(ray => normalizeRay(ray, ctx, state));
    let negative = raw.negative.map(ray => normalizeRay(ray, ctx, state));
    if (positive.some(ray => !ray) || negative.some(ray => !ray)) return null;
    const first = positive[0].clue, second = negative[0].clue;
    if (positive.some(ray => stable(ray.clue) !== stable(first)) ||
        negative.some(ray => stable(ray.clue) !== stable(second))) return null;
    const alignment = alignmentOf(ctx, first, second);
    if (!alignment) return null;
    const directions = alignment.perpendicular.slice().sort((a, b) => a - b);
    positive.sort((a, b) => a.direction - b.direction);
    negative.sort((a, b) => a.direction - b.direction);
    if (positive.length !== directions.length ||
        positive.some((ray, index) => ray.direction !== directions[index]) ||
        negative.some((ray, index) => ray.direction !== directions[index])) return null;
    let side = raw.side, value = raw.value;
    if (first.cell > second.cell) {
      [positive, negative] = [negative, positive];
      side = side === 'min' ? 'max' : side === 'max' ? 'min' : 'exact';
      value = -value;
    }
    const limit = ctx.N - 1;
    if (value < -limit || value > limit) return null;
    return { positive, negative, side, value };
  }

  function lengthProp(body) { return { theory: THEORY_LENGTH, body }; }
  function differenceProp(body) { return { theory: THEORY_DIFFERENCE, body }; }

  // Integer-bound negation for a ray visible length in [0, ray.length].
  function negateLength(raw, state, ctx) {
    const body = normalizeLengthBody(raw, state, ctx);
    if (!body) return [];
    const length = rayLength(ctx, body.ray);
    const out = [];
    if ((body.side === 'exact' || body.side === 'min') && body.value > 0)
      out.push([lengthProp({ ray: body.ray, side: 'max', value: body.value - 1 })]);
    if ((body.side === 'exact' || body.side === 'max') && body.value < length)
      out.push([lengthProp({ ray: body.ray, side: 'min', value: body.value + 1 })]);
    return out;
  }

  // Integer-bound negation for D = sum(positive) - sum(negative) in [-N+1, N-1].
  function negateDifference(raw, state, ctx) {
    const body = normalizeDifferenceBody(raw, state, ctx);
    if (!body) return [];
    const limit = ctx.N - 1, out = [];
    const add = (side, value) => {
      if (value >= -limit && value <= limit)
        out.push([differenceProp({
          positive: body.positive, negative: body.negative, side, value,
        })]);
    };
    if ((body.side === 'exact' || body.side === 'min') && body.value > -limit)
      add('max', body.value - 1);
    if ((body.side === 'exact' || body.side === 'max') && body.value < limit)
      add('min', body.value + 1);
    return out;
  }

  function boardRayBounds(state, ray) {
    let lower = 0;
    while (lower < ray.length && state.st[ray[lower]] === 0) lower++;
    let upper = 0;
    while (upper < ray.length && state.st[ray[upper]] !== 1) upper++;
    const stop = upper < ray.length ? ray[upper] : null;
    return { lower, upper, stop };
  }

  function actualRayLength(board, N, ray) {
    let length = 0;
    for (const cell of Eye.rays(N, ray.clue.cell)[ray.direction]) {
      if (board[cell] === 1) break;
      length++;
    }
    return length;
  }

  function holdsSide(side, value, low, high) {
    if (side === 'min') return low >= value;
    if (side === 'max') return high <= value;
    return low === value && high === value;
  }

  /*
   * Theory holds use only currently guaranteed board bounds. A stronger
   * published fact is found by exact fact lookup before this fallback runs.
   * Exact length holds when the ray bounds meet, or when the whole board is
   * assigned and the actual ray length is unambiguous.
   */
  function holdsLength(raw, state, ctx) {
    const body = normalizeLengthBody(raw, state, ctx);
    if (!body) return false;
    const ray = Eye.rays(ctx.N, body.ray.clue.cell)[body.ray.direction];
    const bounds = boardRayBounds(state, ray);
    if (body.side === 'min') return holdsSide('min', body.value, bounds.lower, bounds.upper);
    if (body.side === 'max') return holdsSide('max', body.value, bounds.lower, bounds.upper);
    if (bounds.lower === bounds.upper) return bounds.lower === body.value;
    if (Array.from(state.st).every(value => value !== UNK))
      return actualRayLength(state.st, ctx.N, body.ray) === body.value;
    return false;
  }

  function commonSafeRun(ctx, state, positiveClue, negativeClue) {
    const alignment = alignmentOf(ctx, positiveClue, negativeClue);
    if (!alignment) return null;
    const between = betweenCells(ctx, positiveClue, negativeClue, alignment);
    if (between.some(cell => state.st[cell] !== 0)) return null;
    return { alignment, between };
  }

  function holdsDifference(raw, state, ctx) {
    const body = normalizeDifferenceBody(raw, state, ctx);
    if (!body) return false;
    const positiveClue = body.positive[0].clue;
    const negativeClue = body.negative[0].clue;
    if (Array.from(state.st).every(value => value !== UNK)) {
      const positive = body.positive.reduce((sum, ray) =>
        sum + actualRayLength(state.st, ctx.N, ray), 0);
      const negative = body.negative.reduce((sum, ray) =>
        sum + actualRayLength(state.st, ctx.N, ray), 0);
      return holdsSide(body.side, body.value, positive - negative, positive - negative);
    }
    if (!commonSafeRun(ctx, state, positiveClue, negativeClue)) return false;
    const difference = positiveClue.value - negativeClue.value;
    return holdsSide(body.side, body.value, difference, difference);
  }

  function pushRead(out, entry) {
    out.push(entry);
  }

  function finishReads(entries) {
    const unique = new Map();
    for (const entry of entries) unique.set(stable(entry), entry);
    return [...unique.values()].sort((a, b) =>
      a.cell - b.cell || String(a.kind).localeCompare(String(b.kind)) ||
      stable(a).localeCompare(stable(b)));
  }

  function clueReadingReads(positiveClue, negativeClue) {
    return [
      { cell: positiveClue.cell, val: 0, kind: 'clue-reading',
        reading: positiveClue.value, sign: 1 },
      { cell: negativeClue.cell, val: 0, kind: 'clue-reading',
        reading: negativeClue.value, sign: -1 },
    ];
  }

  function commonAxisReads(state, between) {
    return between.map(cell => ({
      cell, val: state.st[cell], kind: 'interval-safe', interval: 'common-axis',
    }));
  }

  function differenceReads(state, first, second, info) {
    const positiveClue = first, negativeClue = second;
    return finishReads([
      ...clueReadingReads(positiveClue, negativeClue),
      ...commonAxisReads(state, info.between),
    ]);
  }

  function raysForClue(ctx, clue, directions) {
    return directions.map(direction => ({ clue: { ...clue }, direction }));
  }

  function analyzeCommonClues(ctx, state, rawFirst, rawSecond) {
    const first = authorizedClue(ctx, state, rawFirst);
    const second = authorizedClue(ctx, state, rawSecond);
    if (!first || !second) return null;
    const run = commonSafeRun(ctx, state, first, second);
    if (!run) return null;
    return {
      first, second, ...run,
      difference: first.value - second.value,
      positive: raysForClue(ctx, first, run.alignment.perpendicular),
      negative: raysForClue(ctx, second, run.alignment.perpendicular),
    };
  }

  function analyzeDifferenceBody(ctx, state, rawBody) {
    const body = normalizeDifferenceBody(rawBody, state, ctx);
    if (!body || body.side !== 'exact') return null;
    const positiveClue = body.positive[0].clue;
    const negativeClue = body.negative[0].clue;
    const run = commonSafeRun(ctx, state, positiveClue, negativeClue);
    if (!run) return null;
    const readingDifference = positiveClue.value - negativeClue.value;
    if (readingDifference !== body.value) return null;
    return {
      body, positiveClue, negativeClue,
      alignment: run.alignment, between: run.between,
    };
  }

  function boolBody(claim) {
    const prop = claim?.prop, body = prop?.body;
    return fields(prop, ['theory', 'body']) && prop.theory === 'bool' &&
      fields(body, ['cell', 'val']) && Number.isSafeInteger(body.cell) &&
      (body.val === 0 || body.val === 1) ? body : null;
  }

  function propClaim(claim, theory) {
    const prop = claim?.prop, body = prop?.body;
    return fields(prop, ['theory', 'body']) && prop.theory === theory &&
      body && typeof body === 'object' && !Array.isArray(body) ? body : null;
  }

  function validIdPair(raw, normalized) {
    return Number.isSafeInteger(raw?.id) && raw.id > 0 &&
      raw.id === normalized?.id;
  }

  function singleClaimStep(step, claims, operators) {
    return step?.kind === 'operator' && operators.includes(step.op) &&
      Array.isArray(step.children) && step.children.length === 0 &&
      Array.isArray(step.premises) && Array.isArray(step.claims) &&
      step.claims.length === 1 && Array.isArray(claims) && claims.length === 1;
  }

  function inspectDifference(ctx, state, request) {
    const { step, claims } = request || {};
    if (!validContext(ctx, state) || !singleClaimStep(step, claims, [OP_DIFFERENCE]) ||
        step.premises.length !== 0 || !fields(step.args, ['first', 'second']))
      return null;
    const analyzed = analyzeCommonClues(ctx, state, step.args.first, step.args.second);
    if (!analyzed) return null;
    const expectedBody = {
      positive: analyzed.positive, negative: analyzed.negative,
      side: 'exact', value: analyzed.difference,
    };
    const rawBody = propClaim(step.claims[0], THEORY_DIFFERENCE);
    const normalizedRaw = normalizeDifferenceBody(rawBody, state, ctx);
    const normalizedClaim = propClaim(claims[0], THEORY_DIFFERENCE);
    const checked = normalizedClaim && normalizeDifferenceBody(normalizedClaim, state, ctx);
    if (!rawBody || !normalizedRaw || !normalizedClaim || !checked ||
        stable(normalizedRaw) !== stable(checked) ||
        stable(checked) !== stable(normalizeDifferenceBody(expectedBody, state, ctx)) ||
        !validIdPair(step.claims[0], claims[0])) return null;
    return {
      reads: differenceReads(state, checked.positive[0].clue,
        checked.negative[0].clue, analyzed),
      analysis: {
        first: analyzed.first, second: analyzed.second,
        alignment: analyzed.alignment, between: analyzed.between,
        difference: analyzed.difference, body: checked,
      },
    };
  }

  function premisePayload(premise) {
    if (!premise || typeof premise !== 'object') return null;
    if (premise.prop?.theory) return premise.prop;
    if (premise.fact?.theory) return premise.fact;
    return null;
  }

  function normalizedLengthPremises(premises, ctx, state) {
    const bodies = [];
    for (const premise of premises || []) {
      const prop = premisePayload(premise);
      if (!prop) return null;
      if (prop.theory !== THEORY_LENGTH) continue;
      const normalized = normalizeLengthBody(prop.body, state, ctx);
      if (!normalized || stable(normalized) !== stable(prop.body)) return null;
      bodies.push(normalized);
    }
    return bodies;
  }

  function normalizedDifferencePremises(premises, ctx, state) {
    const out = [];
    for (const premise of premises || []) {
      const prop = premisePayload(premise);
      if (!prop || prop.theory !== THEORY_DIFFERENCE) continue;
      const normalized = normalizeDifferenceBody(prop.body, state, ctx);
      if (!normalized || stable(normalized) !== stable(prop.body)) return null;
      out.push(normalized);
    }
    return out;
  }

  function rayKey(ray) { return stable(ray); }

  /*
   * Effective interval for one ray:
   *   board known-safe prefix -> lower bound;
   *   board prefix before the first known mine/edge -> upper bound;
   *   earlier published eye-visible-length min/max facts may tighten either.
   */
  function effectiveRay(ctx, state, ray, lengthBodies) {
    const normalized = normalizeRay(ray, ctx, state);
    if (!normalized) return null;
    const cells = Eye.rays(ctx.N, normalized.clue.cell)[normalized.direction];
    const board = boardRayBounds(state, cells);
    let lower = board.lower, upper = board.upper;
    const used = [];
    for (const fact of lengthBodies || []) {
      if (rayKey(fact.ray) !== rayKey(normalized)) continue;
      if (fact.side === 'min' || fact.side === 'exact') lower = Math.max(lower, fact.value);
      if (fact.side === 'max' || fact.side === 'exact') upper = Math.min(upper, fact.value);
      used.push(fact);
    }
    if (lower > upper || upper < 0 || lower > cells.length) return null;
    return {
      ray: normalized, cells, board, lower, upper, used,
    };
  }

  function relationRays(body) {
    return [...body.positive, ...body.negative];
  }

  function sameRay(a, b) { return rayKey(a) === rayKey(b); }

  function deriveLengthLower(ctx, state, differenceBody, targetRay, lengthBodies) {
    const body = normalizeDifferenceBody(differenceBody, state, ctx);
    if (!body) return null;
    const target = normalizeRay(targetRay, ctx, state);
    if (!target) return null;
    const posIndex = body.positive.findIndex(ray => sameRay(ray, target));
    const negIndex = body.negative.findIndex(ray => sameRay(ray, target));
    if (posIndex < 0 && negIndex < 0) return null;
    if (posIndex >= 0 && body.side === 'max') return null;
    if (negIndex >= 0 && body.side === 'min') return null;
    const relevant = new Set(relationRays(body).map(rayKey));
    if ((lengthBodies || []).some(fact => !relevant.has(rayKey(fact.ray))))
      return null;

    const intervals = new Map();
    for (const ray of relationRays(body)) {
      const interval = effectiveRay(ctx, state, ray, lengthBodies);
      if (!interval) return null;
      intervals.set(rayKey(ray), interval);
    }
    const get = ray => intervals.get(rayKey(ray));
    let rawLower, sourceKind, opposite;
    if (posIndex >= 0) {
      const other = body.positive[1 - posIndex];
      const otherInterval = get(other);
      const negativeIntervals = body.negative.map(get);
      rawLower = body.value
        + negativeIntervals[0].lower + negativeIntervals[1].lower
        - otherInterval.upper;
      sourceKind = 'positive';
      opposite = other;
    } else {
      const other = body.negative[1 - negIndex];
      const otherInterval = get(other);
      const positiveIntervals = body.positive.map(get);
      rawLower = positiveIntervals[0].lower + positiveIntervals[1].lower
        - body.value - otherInterval.upper;
      sourceKind = 'negative';
      opposite = other;
    }
    const targetInterval = get(target);
    if (rawLower > targetInterval.upper) return null;
    const lower = Math.max(0, rawLower);
    if (lower > targetInterval.upper) return null;
    const positiveClue = body.positive[0].clue;
    const negativeClue = body.negative[0].clue;
    const alignment = alignmentOf(ctx, positiveClue, negativeClue);
    if (!alignment) return null;
    return {
      relation: { body, positiveClue, negativeClue, alignment },
      difference: body.value, target: targetInterval,
      intervals: [...intervals.values()], opposite,
      sourceKind, side: body.side, rawLower, lower,
    };
  }

  function intervalReads(state, intervals) {
    const out = [];
    for (const interval of intervals) {
      for (let i = 0; i < interval.board.lower; i++) {
        const cell = interval.cells[i];
        pushRead(out, { cell, val: state.st[cell], kind: 'interval-safe',
          interval: 'ray-known-prefix' });
      }
      for (let i = 0; i < interval.board.upper; i++) {
        const cell = interval.cells[i];
        pushRead(out, { cell, val: state.st[cell], kind: 'visibility-window',
          interval: 'ray-before-known-mine-or-edge' });
      }
      if (interval.board.stop !== null) {
        pushRead(out, { cell: interval.board.stop, val: state.st[interval.board.stop],
          kind: 'visibility-stop', interval: 'known-mine' });
      }
    }
    return finishReads(out);
  }

  function lengthLowerReads(ctx, state, info) {
    // The common-axis run that originally justified a published difference is
    // carried by the premise reference. Here a min/max relation applies even
    // if that fact came from negate or another checked scope. Its signed clue
    // readings and current ray windows are the only board reads needed.
    const signed = clueReadingReads(
      info.relation.positiveClue, info.relation.negativeClue);
    return finishReads([...signed, ...intervalReads(state, info.intervals)]);
  }

  function inspectLengthLower(ctx, state, request) {
    const { step, claims, premises } = request || {};
    if (!validContext(ctx, state) || !singleClaimStep(step, claims, [OP_LENGTH_LOWER]) ||
        !fields(step.args, ['clue', 'direction']) ||
        !Array.isArray(step.premises) || step.premises.length < 1 ||
        !Array.isArray(premises) || premises.length !== step.premises.length)
      return null;
    if (premises.some(premise => {
      const prop = premisePayload(premise);
      return !prop || ![THEORY_LENGTH, THEORY_DIFFERENCE].includes(prop.theory);
    })) return null;
    const diffBodies = normalizedDifferencePremises(premises, ctx, state);
    const lengthBodies = normalizedLengthPremises(premises, ctx, state);
    if (!diffBodies || !lengthBodies || diffBodies.length !== 1) return null;
    const body = propClaim(claims[0], THEORY_LENGTH);
    const rawBody = propClaim(step.claims[0], THEORY_LENGTH);
    const normalized = body && normalizeLengthBody(body, state, ctx);
    const normalizedRaw = rawBody && normalizeLengthBody(rawBody, state, ctx);
    if (!body || !normalized || !normalizedRaw ||
        stable(body) !== stable(normalized) ||
        stable(normalizedRaw) !== stable(normalized) ||
        normalized.side !== 'min' || normalized.value <= 0 ||
        !validIdPair(step.claims[0], claims[0])) return null;
    const argsClue = normalizeClue(step.args.clue, ctx, state);
    if (!argsClue || stable(argsClue) !== stable(normalized.ray.clue) ||
        step.args.direction !== normalized.ray.direction) return null;
    const info = deriveLengthLower(
      ctx, state, diffBodies[0], normalized.ray, lengthBodies);
    if (!info || normalized.value > info.lower) return null;
    return {
      reads: lengthLowerReads(ctx, state, info),
      analysis: { ...info, claimed: normalized },
    };
  }

  function positiveLengthBounds(ctx, state, clue, premises) {
    if (!validContext(ctx, state) || !Array.isArray(premises) || !premises.length)
      return null;
    const bodies = normalizedLengthPremises(premises, ctx, state);
    if (!bodies) return null;
    const lower = new Map(), used = [];
    for (const fact of bodies) {
      if (stable(fact.ray.clue) !== stable(clue)) return null;
      if ((fact.side !== 'min' && fact.side !== 'exact') || fact.value <= 0)
        return null;
      const old = lower.get(fact.ray.direction) || 0;
      lower.set(fact.ray.direction, Math.max(old, fact.value));
      used.push(fact);
    }
    if (!lower.size) return null;
    const rays = Eye.rays(ctx.N, clue.cell);
    const prefixes = [];
    for (const [direction, length] of [...lower.entries()].sort((a, b) => a[0] - b[0])) {
      if (length > rays[direction].length) return null;
      prefixes.push({ direction, length, cells: rays[direction].slice(0, length) });
    }
    return { bodies: used, lower, prefixes };
  }

  function prefixReads(state, info) {
    const out = [];
    for (const prefix of info.prefixes) {
      for (const cell of prefix.cells) {
        out.push({ cell, val: state.st[cell], kind: 'length-prefix',
          rayDirection: prefix.direction, lowerBound: prefix.length });
      }
    }
    return finishReads(out);
  }

  function inspectLengthPrefix(ctx, state, request) {
    const { step, claims, premises } = request || {};
    if (!validContext(ctx, state) || step?.kind !== 'operator' ||
        step.op !== OP_PREFIX_SAFE ||
        !Array.isArray(step.children) || step.children.length !== 0 ||
        !Array.isArray(step.premises) || step.premises.length < 1 ||
        !Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(claims) || claims.length !== step.claims.length ||
        !Array.isArray(premises) || premises.length !== step.premises.length ||
        !fields(step.args, ['clue'])) return null;
    if (premises.some(premise => premisePayload(premise)?.theory !== THEORY_LENGTH))
      return null;
    const clue = normalizeClue(step.args.clue, ctx, state);
    if (!clue) return null;
    const info = positiveLengthBounds(ctx, state, clue, premises);
    if (!info) return null;
    const allowed = new Set(info.prefixes.flatMap(prefix => prefix.cells));
    const seen = new Set();
    for (let i = 0; i < claims.length; i++) {
      const body = boolBody(claims[i]);
      const raw = boolBody(step.claims[i]);
      if (!body || !raw || stable(body) !== stable(raw) ||
          body.val !== 0 || !allowed.has(body.cell) ||
          state.st[body.cell] !== UNK || seen.has(body.cell) ||
          !validIdPair(step.claims[i], claims[i])) return null;
      seen.add(body.cell);
    }
    return { reads: prefixReads(state, info), analysis: info };
  }

  function readingBounds(ctx, state, clue, bodies) {
    return Eye.rays(ctx.N, clue.cell).map((cells, direction) => {
      const board = boardRayBounds(state, cells);
      let lower = board.lower, upper = board.upper;
      for (const body of bodies || []) {
        if (body.ray.direction !== direction) continue;
        if (body.side === 'min' || body.side === 'exact') lower = Math.max(lower, body.value);
        if (body.side === 'max' || body.side === 'exact') upper = Math.min(upper, body.value);
      }
      return { direction, cells, board, lower, upper };
    });
  }

  function effectiveBoundsFor(ctx, state, clue, direction, bodies) {
    const cells = Eye.rays(ctx.N, clue.cell)[direction];
    const board = boardRayBounds(state, cells);
    let lower = board.lower, upper = board.upper;
    for (const body of bodies || []) {
      if (body.ray.direction !== direction) continue;
      if (body.side === 'min' || body.side === 'exact') lower = Math.max(lower, body.value);
      if (body.side === 'max' || body.side === 'exact') upper = Math.min(upper, body.value);
    }
    return { cells, board, lower, upper };
  }

  function publishedLengthBodies(state, ctx, clue, sides) {
    const out = [];
    for (const fact of state.facts || []) {
      if (fact.kind !== 'prop' || fact.content?.theory !== THEORY_LENGTH) continue;
      const normalized = normalizeLengthBody(fact.content.body, state, ctx);
      if (!normalized || stable(normalized) !== stable(fact.content.body)) continue;
      if (stable(normalized.ray.clue) !== stable(clue)) continue;
      if (!sides.includes(normalized.side)) continue;
      out.push({ fact, body: normalized });
    }
    return out;
  }

  function canonicalCountFact(state, fact) {
    if (fact.kind === 'prop' && fact.content?.theory === COUNT_THEORY) {
      const normalized = normalizeCountBody(fact.content.body, state);
      return normalized && stable(normalized) === stable(fact.content.body) ? normalized : null;
    }
    if (fact.kind === 'bound' && fact.content &&
        fields(fact.content, ['cells', 'side', 'value'])) {
      const normalized = normalizeCountBody(fact.content, state);
      return normalized && stable(normalized) === stable(fact.content) ? normalized : null;
    }
    return null;
  }

  function hasCountFact(state, body) {
    for (const fact of state.facts || []) {
      const existing = canonicalCountFact(state, fact);
      if (existing && stable(existing) === stable(body)) return true;
    }
    return false;
  }

  function upperReads(state, clue, bounds) {
    const out = [{ cell: clue.cell, val: state.st[clue.cell], kind: 'clue-reading', reading: clue.value }];
    for (const item of bounds) {
      for (let i = 0; i < item.board.lower; i++) {
        const cell = item.cells[i];
        out.push({ cell, val: state.st[cell], kind: 'reading-known-prefix', rayDirection: item.direction });
      }
    }
    return finishReads(out);
  }

  function lowerReadingReads(state, clue, bounds) {
    const out = [{ cell: clue.cell, val: state.st[clue.cell], kind: 'clue-reading', reading: clue.value }];
    for (const item of bounds) {
      for (let i = 0; i < item.board.lower; i++) {
        const cell = item.cells[i];
        out.push({ cell, val: state.st[cell], kind: 'reading-known-prefix', rayDirection: item.direction });
      }
      for (let i = 0; i < item.board.upper; i++) {
        const cell = item.cells[i];
        out.push({ cell, val: state.st[cell], kind: 'reading-window', rayDirection: item.direction });
      }
      if (item.board.stop !== null) {
        const cell = item.board.stop;
        out.push({ cell, val: state.st[cell], kind: 'reading-stop', rayDirection: item.direction });
      }
    }
    return finishReads(out);
  }

  function inspectLengthUpper(ctx, state, request) {
    const { step, claims, premises } = request || {};
    if (!validContext(ctx, state) || !singleClaimStep(step, claims, [OP_UPPER]) ||
        !Array.isArray(premises) || premises.length !== step.premises.length ||
        !fields(step.args, ['clue', 'direction']) ||
        !Number.isSafeInteger(step.args.direction) ||
        step.args.direction < 0 || step.args.direction > 3) return null;
    const clue = normalizeClue(step.args.clue, ctx, state);
    if (!clue) return null;
    const body = propClaim(claims[0], THEORY_LENGTH);
    const rawBody = propClaim(step.claims[0], THEORY_LENGTH);
    const normalized = body && normalizeLengthBody(body, state, ctx);
    const normalizedRaw = rawBody && normalizeLengthBody(rawBody, state, ctx);
    if (!body || !normalized || !normalizedRaw ||
        stable(body) !== stable(normalized) ||
        stable(rawBody) !== stable(normalizedRaw) ||
        stable(normalizedRaw) !== stable(normalized) ||
        normalized.side !== 'max' ||
        stable(normalized.ray.clue) !== stable(clue) ||
        normalized.ray.direction !== step.args.direction ||
        !validIdPair(step.claims[0], claims[0])) return null;
    const premiseBodies = normalizedPremiseLengths(premises, ctx, state, clue, ['min', 'exact']);
    if (!premiseBodies) return null;
    const bounds = readingBounds(ctx, state, clue, premiseBodies);
    const sumLower = bounds.reduce((sum, item) => sum + item.lower, 0);
    if (clue.value - 1 < sumLower) return null;
    const direction = step.args.direction;
    const rawUpper = (clue.value - 1) -
      bounds.reduce((sum, item) => item.direction === direction ? sum : sum + item.lower, 0);
    if (rawUpper < 0 || rawUpper < bounds[direction].lower) return null;
    if (rawUpper > bounds[direction].cells.length ||
        normalized.value < rawUpper || normalized.value > bounds[direction].cells.length) return null;
    return {
      reads: upperReads(state, clue, bounds),
      analysis: { clue, direction, ray: bounds[direction].cells,
        lowerBounds: bounds.map(item => item.lower), rawUpper, claimed: normalized,
        premiseBodies },
    };
  }

  function inspectLengthPrefixPositive(ctx, state, request) {
    const { step, claims, premises } = request || {};
    if (!validContext(ctx, state) || !singleClaimStep(step, claims, [OP_PREFIX_POSITIVE]) ||
        !Array.isArray(premises) || premises.length !== 1 || step.premises.length !== 1 ||
        !fields(step.args, ['clue', 'direction']) ||
        !Number.isSafeInteger(step.args.direction) ||
        step.args.direction < 0 || step.args.direction > 3) return null;
    const clue = normalizeClue(step.args.clue, ctx, state);
    if (!clue) return null;
    const body = propClaim(claims[0], COUNT_THEORY);
    const rawBody = propClaim(step.claims[0], COUNT_THEORY);
    const normalized = body && normalizeCountBody(body, state);
    const normalizedRaw = rawBody && normalizeCountBody(rawBody, state);
    if (!body || !normalized || !normalizedRaw ||
        stable(body) !== stable(normalized) ||
        stable(rawBody) !== stable(normalizedRaw) ||
        stable(normalizedRaw) !== stable(normalized) ||
        normalized.side !== 'min' || normalized.value !== 1 ||
        !validIdPair(step.claims[0], claims[0])) return null;
    const premiseRaw = lengthBodyOfPremise(premises[0]);
    const premise = premiseRaw && normalizeLengthBody(premiseRaw, state, ctx);
    if (!premise || stable(premise) !== stable(premiseRaw) ||
        premise.side !== 'max' ||
        stable(premise.ray.clue) !== stable(clue) ||
        premise.ray.direction !== step.args.direction) return null;
    const ray = Eye.rays(ctx.N, clue.cell)[step.args.direction];
    const m = premise.value;
    if (m < 0 || m + 1 > ray.length) return null;
    const expected = ray.slice(0, m + 1).sort((a, b) => a - b);
    if (stable(normalized.cells) !== stable(expected)) return null;
    if (!expected.some(cell => state.st[cell] !== 0)) return null;
    const nonSafe = expected.filter(cell => state.st[cell] !== 0);
    const reads = finishReads([
      { cell: clue.cell, val: state.st[clue.cell], kind: 'clue-reading', reading: clue.value },
      ...expected.map(cell => ({ cell, val: state.st[cell], kind: 'positive-prefix',
        rayDirection: step.args.direction })),
    ]);
    return {
      reads,
      analysis: { clue, direction: step.args.direction, ray, maxValue: m,
        prefixCells: expected, nonSafe, claimed: normalized, premise },
    };
  }

  function inspectLengthUpperFromPositive(ctx, state, request) {
    const { step, claims, premises } = request || {};
    if (!validContext(ctx, state) || !singleClaimStep(step, claims, [OP_UPPER_FROM_POSITIVE]) ||
        !Array.isArray(premises) || premises.length !== 1 || step.premises.length !== 1 ||
        !fields(step.args, ['clue', 'direction']) ||
        !Number.isSafeInteger(step.args.direction) ||
        step.args.direction < 0 || step.args.direction > 3) return null;
    const clue = normalizeClue(step.args.clue, ctx, state);
    if (!clue) return null;
    const body = propClaim(claims[0], THEORY_LENGTH);
    const rawBody = propClaim(step.claims[0], THEORY_LENGTH);
    const normalized = body && normalizeLengthBody(body, state, ctx);
    const normalizedRaw = rawBody && normalizeLengthBody(rawBody, state, ctx);
    if (!body || !normalized || !normalizedRaw ||
        stable(body) !== stable(normalized) ||
        stable(rawBody) !== stable(normalizedRaw) ||
        stable(normalizedRaw) !== stable(normalized) ||
        normalized.side !== 'max' ||
        stable(normalized.ray.clue) !== stable(clue) ||
        normalized.ray.direction !== step.args.direction ||
        !validIdPair(step.claims[0], claims[0])) return null;
    const count = normalizedCountPremise(premises[0], state);
    if (!count || !['min', 'exact'].includes(count.side) || count.value < 1) return null;
    const knownMines = count.cells.filter(cell => state.st[cell] === 1).length;
    const nonSafe = count.cells.filter(cell => state.st[cell] !== 0);
    if (!nonSafe.length) return null;
    if (count.side === 'min' && count.value > nonSafe.length) return null;
    if (count.side === 'exact' &&
        (count.value < knownMines || count.value > nonSafe.length)) return null;
    const ray = Eye.rays(ctx.N, clue.cell)[step.args.direction];
    const positions = nonSafe.map(cell => ray.indexOf(cell));
    if (positions.some(index => index < 0)) return null;
    const s = Math.max(...positions) + 1;
    if (s < 1 || s > ray.length || normalized.value !== s - 1) return null;
    const reads = finishReads([
      { cell: clue.cell, val: state.st[clue.cell], kind: 'clue-reading', reading: clue.value },
      ...count.cells.map(cell => ({ cell, val: state.st[cell], kind: 'positive-group' })),
      ...ray.slice(0, s).map((cell, index) => ({ cell, val: state.st[cell],
        kind: 'transfer-prefix', rayDirection: step.args.direction, prefixIndex: index + 1 })),
    ]);
    return {
      reads,
      analysis: { clue, direction: step.args.direction, ray, count, nonSafe, s,
        claimed: normalized },
    };
  }

  function inspectLengthLowerFromReading(ctx, state, request) {
    const { step, claims, premises } = request || {};
    if (!validContext(ctx, state) || !singleClaimStep(step, claims, [OP_LOWER_READING]) ||
        !Array.isArray(premises) || premises.length !== step.premises.length ||
        !fields(step.args, ['clue', 'direction']) ||
        !Number.isSafeInteger(step.args.direction) ||
        step.args.direction < 0 || step.args.direction > 3) return null;
    const clue = normalizeClue(step.args.clue, ctx, state);
    if (!clue) return null;
    const body = propClaim(claims[0], THEORY_LENGTH);
    const rawBody = propClaim(step.claims[0], THEORY_LENGTH);
    const normalized = body && normalizeLengthBody(body, state, ctx);
    const normalizedRaw = rawBody && normalizeLengthBody(rawBody, state, ctx);
    if (!body || !normalized || !normalizedRaw ||
        stable(body) !== stable(normalized) ||
        stable(rawBody) !== stable(normalizedRaw) ||
        stable(normalizedRaw) !== stable(normalized) ||
        normalized.side !== 'min' || normalized.value <= 0 ||
        stable(normalized.ray.clue) !== stable(clue) ||
        normalized.ray.direction !== step.args.direction ||
        !validIdPair(step.claims[0], claims[0])) return null;
    const premiseBodies = normalizedPremiseLengths(premises, ctx, state, clue, ['max', 'exact']);
    if (!premiseBodies) return null;
    const bounds = readingBounds(ctx, state, clue, premiseBodies);
    if (bounds.some(item => item.lower > item.upper)) return null;
    const direction = step.args.direction;
    const rawLower = (clue.value - 1) -
      bounds.reduce((sum, item) => item.direction === direction ? sum : sum + item.upper, 0);
    if (rawLower > bounds[direction].upper) return null;
    if (normalized.value > rawLower || normalized.value > bounds[direction].cells.length) return null;
    return {
      reads: lowerReadingReads(state, clue, bounds),
      analysis: { clue, direction, ray: bounds[direction].cells,
        upperBounds: bounds.map(item => item.upper),
        boardBounds: bounds.map(item => ({ lower: item.board.lower,
          upper: item.board.upper, stop: item.board.stop })),
        premiseUpper: bounds.map(item => {
          let value = null;
          for (const premise of premiseBodies) {
            if (premise.ray.direction !== item.direction) continue;
            if (premise.side !== 'max' && premise.side !== 'exact') continue;
            value = value === null ? premise.value : Math.min(value, premise.value);
          }
          return value;
        }),
        rawLower, claimed: normalized, premiseBodies },
    };
  }

  function nextPropId(state) {
    let max = 0;
    for (const fact of state.facts || [])
      if (fact.kind === 'prop' && fact.scope === state.scope)
        max = Math.max(max, fact.id);
    return max + 1;
  }

  function factRef(fact) {
    return { kind: 'prop', scope: fact.scope, id: fact.id };
  }

  function sortClues(ctx, state) {
    return (ctx.clues || []).map(raw => authorizedClue(ctx, state, raw))
      .filter(Boolean).sort((a, b) => a.cell - b.cell);
  }

  function* generateDifference(ctx, state) {
    if (!validContext(ctx, state) || !Array.isArray(state.facts)) return;
    const clues = sortClues(ctx, state);
    const id = nextPropId(state);
    let work = CLUE_WORK;
    for (let i = 0; i < clues.length; i++) {
      for (let j = i + 1; j < clues.length; j++) {
        if (work-- <= 0) return;
        const info = analyzeCommonClues(ctx, state, clues[i], clues[j]);
        if (!info) continue;
        const body = normalizeDifferenceBody({
          positive: info.positive, negative: info.negative,
          side: 'exact', value: info.difference,
        }, state, ctx);
        if (!body) continue;
        yield {
          kind: 'operator', op: OP_DIFFERENCE,
          args: { first: info.first, second: info.second },
          premises: [],
          claims: [{ id, prop: differenceProp(body) }],
          children: [],
        };
      }
    }
  }

  function canonicalLengthFact(ctx, state, fact) {
    if (fact.kind !== 'prop' || fact.content?.theory !== THEORY_LENGTH) return null;
    const normalized = normalizeLengthBody(fact.content.body, state, ctx);
    return normalized && stable(normalized) === stable(fact.content.body)
      ? normalized : null;
  }

  function lengthFactsForRays(ctx, state, rays) {
    const keys = new Set(rays.map(rayKey));
    return (state.facts || []).filter(fact => {
      if (fact.kind !== 'prop' || fact.content?.theory !== THEORY_LENGTH) return false;
      const normalized = canonicalLengthFact(ctx, state, fact);
      return normalized && keys.has(rayKey(normalized.ray));
    });
  }

  function* generateLengthLower(ctx, state) {
    if (!validContext(ctx, state) || !Array.isArray(state.facts)) return;
    const differences = (state.facts || []).filter(fact =>
      fact.kind === 'prop' && fact.content?.theory === THEORY_DIFFERENCE);
    let id = nextPropId(state);
    let work = CLUE_WORK;
    for (const fact of differences) {
      if (work-- <= 0) return;
      const normalized = normalizeDifferenceBody(fact.content.body, state, ctx);
      if (!normalized || stable(normalized) !== stable(fact.content.body)) continue;
      const rays = relationRays(normalized);
      const prior = lengthFactsForRays(ctx, state, rays);
      const priorBodies = prior.map(item => item.content.body);
      for (const ray of rays) {
        if (work-- <= 0) return;
        const info = deriveLengthLower(ctx, state, normalized, ray, priorBodies);
        if (!info || info.lower <= 0) continue;
        const current = effectiveRay(ctx, state, ray, priorBodies);
        if (!current || info.lower <= current.lower || info.lower > current.upper) continue;
        const claimBody = { ray, side: 'min', value: info.lower };
        yield {
          kind: 'operator', op: OP_LENGTH_LOWER,
          args: { clue: ray.clue, direction: ray.direction },
          premises: [factRef(fact), ...prior.map(factRef)],
          claims: [{ id, prop: lengthProp(claimBody) }],
          children: [],
        };
        id++;
      }
    }
  }

  function* generateLengthPrefix(ctx, state) {
    if (!validContext(ctx, state) || !Array.isArray(state.facts)) return;
    const grouped = new Map();
    for (const fact of state.facts || []) {
      if (fact.kind !== 'prop' || fact.content?.theory !== THEORY_LENGTH) continue;
      if (!canonicalLengthFact(ctx, state, fact)) continue;
      const body = fact.content.body;
      if ((body.side !== 'min' && body.side !== 'exact') || body.value <= 0) continue;
      const key = stable(body.ray.clue);
      if (!grouped.has(key)) grouped.set(key, { clue: body.ray.clue, facts: [] });
      grouped.get(key).facts.push(fact);
    }
    let id = nextPropId(state);
    let work = CLUE_WORK;
    for (const group of grouped.values()) {
      if (work-- <= 0) return;
      const clue = authorizedClue(ctx, state, group.clue);
      if (!clue) continue;
      const premises = group.facts.map(fact => ({
        ref: factRef(fact), prop: fact.content, fact: null,
      }));
      const info = positiveLengthBounds(ctx, state, clue, premises);
      if (!info) continue;
      const cells = sortedCells(info.prefixes.flatMap(prefix => prefix.cells))
        .filter(cell => state.st[cell] === UNK);
      if (!cells.length) continue;
      yield {
        kind: 'operator', op: OP_PREFIX_SAFE,
        args: { clue },
        premises: group.facts.map(factRef),
        claims: cells.map((cell, index) => ({
          id: id + index,
          prop: { theory: 'bool', body: { cell, val: 0 } },
        })),
        children: [],
      };
      id += cells.length;
    }
  }

  function* generateLengthUpper(ctx, state) {
    if (!validContext(ctx, state) || !Array.isArray(state.facts)) return;
    const clues = sortClues(ctx, state);
    const id = nextPropId(state);
    let work = CLUE_WORK;
    for (const clue of clues) {
      const allFacts = publishedLengthBodies(state, ctx, clue, ['min', 'exact', 'max']);
      const minFacts = allFacts.filter(item => item.body.side === 'min' || item.body.side === 'exact');
      const bounds = readingBounds(ctx, state, clue, minFacts.map(item => item.body));
      const sumLower = bounds.reduce((sum, item) => sum + item.lower, 0);
      if (clue.value - 1 < sumLower) continue;
      for (let direction = 0; direction < 4; direction++) {
        if (work-- <= 0) return;
        const rawUpper = (clue.value - 1) -
          bounds.reduce((sum, item) => item.direction === direction ? sum : sum + item.lower, 0);
        const current = effectiveBoundsFor(ctx, state, clue, direction, allFacts.map(item => item.body));
        const length = Eye.rays(ctx.N, clue.cell)[direction].length;
        if (rawUpper < 0 || rawUpper < bounds[direction].lower || rawUpper > length) continue;
        if (rawUpper >= current.upper) continue;
        yield {
          kind: 'operator', op: OP_UPPER,
          args: { clue: { cell: clue.cell, value: clue.value }, direction },
          premises: minFacts.map(item => factRef(item.fact)),
          claims: [{ id, prop: lengthProp({ ray: {
            clue: { cell: clue.cell, value: clue.value }, direction,
          }, side: 'max', value: rawUpper }) }],
          children: [],
        };
      }
    }
  }

  function* generateLengthPrefixPositive(ctx, state) {
    if (!validContext(ctx, state) || !Array.isArray(state.facts)) return;
    const id = nextPropId(state);
    let work = CLUE_WORK;
    for (const fact of state.facts) {
      if (work-- <= 0) return;
      if (fact.kind !== 'prop' || fact.content?.theory !== THEORY_LENGTH) continue;
      const body = normalizeLengthBody(fact.content.body, state, ctx);
      if (!body || stable(body) !== stable(fact.content.body) || body.side !== 'max') continue;
      const ray = Eye.rays(ctx.N, body.ray.clue.cell)[body.ray.direction];
      const m = body.value;
      if (m < 0 || m + 1 > ray.length) continue;
      const cells = ray.slice(0, m + 1).sort((a, b) => a - b);
      if (!cells.some(cell => state.st[cell] !== 0)) continue;
      const countBody = { cells, side: 'min', value: 1 };
      if (hasCountFact(state, countBody)) continue;
      yield {
        kind: 'operator', op: OP_PREFIX_POSITIVE,
        args: { clue: body.ray.clue, direction: body.ray.direction },
        premises: [factRef(fact)],
        claims: [{ id, prop: { theory: COUNT_THEORY, body: countBody } }],
        children: [],
      };
    }
  }

  function* generateLengthUpperFromPositive(ctx, state) {
    if (!validContext(ctx, state) || !Array.isArray(state.facts)) return;
    const clues = sortClues(ctx, state);
    const counts = [];
    for (const fact of state.facts) {
      const body = canonicalCountFact(state, fact);
      if (!body || !['min', 'exact'].includes(body.side) || body.value < 1) continue;
      counts.push({ fact, body });
    }
    const id = nextPropId(state);
    let work = CLUE_WORK;
    for (const clue of clues) {
      const allFacts = publishedLengthBodies(state, ctx, clue, ['min', 'exact', 'max']);
      for (let direction = 0; direction < 4; direction++) {
        const ray = Eye.rays(ctx.N, clue.cell)[direction];
        const current = effectiveBoundsFor(ctx, state, clue, direction, allFacts.map(item => item.body));
        for (const item of counts) {
          if (work-- <= 0) return;
          const count = item.body;
          const knownMines = count.cells.filter(cell => state.st[cell] === 1).length;
          const nonSafe = count.cells.filter(cell => state.st[cell] !== 0);
          if (!nonSafe.length) continue;
          if (count.side === 'min' && count.value > nonSafe.length) continue;
          if (count.side === 'exact' &&
              (count.value < knownMines || count.value > nonSafe.length)) continue;
          const positions = nonSafe.map(cell => ray.indexOf(cell));
          if (positions.some(index => index < 0)) continue;
          const s = Math.max(...positions) + 1;
          const max = s - 1;
          if (s < 1 || s > ray.length || max >= current.upper) continue;
          yield {
            kind: 'operator', op: OP_UPPER_FROM_POSITIVE,
            args: { clue: { cell: clue.cell, value: clue.value }, direction },
            premises: [factRef(item.fact)],
            claims: [{ id, prop: lengthProp({ ray: {
              clue: { cell: clue.cell, value: clue.value }, direction,
            }, side: 'max', value: max }) }],
            children: [],
          };
        }
      }
    }
  }

  function* generateLengthLowerFromReading(ctx, state) {
    if (!validContext(ctx, state) || !Array.isArray(state.facts)) return;
    const clues = sortClues(ctx, state);
    const id = nextPropId(state);
    let work = CLUE_WORK;
    for (const clue of clues) {
      const allFacts = publishedLengthBodies(state, ctx, clue, ['min', 'exact', 'max']);
      const maxFacts = allFacts.filter(item => item.body.side === 'max' || item.body.side === 'exact');
      const bounds = readingBounds(ctx, state, clue, maxFacts.map(item => item.body));
      if (bounds.some(item => item.lower > item.upper)) continue;
      for (let direction = 0; direction < 4; direction++) {
        if (work-- <= 0) return;
        const rawLower = (clue.value - 1) -
          bounds.reduce((sum, item) => item.direction === direction ? sum : sum + item.upper, 0);
        const current = effectiveBoundsFor(ctx, state, clue, direction, allFacts.map(item => item.body));
        if (rawLower <= 0 || rawLower <= current.lower || rawLower > current.upper) continue;
        if (rawLower > bounds[direction].cells.length) continue;
        yield {
          kind: 'operator', op: OP_LOWER_READING,
          args: { clue: { cell: clue.cell, value: clue.value }, direction },
          premises: maxFacts.map(item => factRef(item.fact)),
          claims: [{ id, prop: lengthProp({ ray: {
            clue: { cell: clue.cell, value: clue.value }, direction,
          }, side: 'min', value: rawLower }) }],
          children: [],
        };
      }
    }
  }

  const lengthTheory = Object.freeze({
    normalize: normalizeLengthBody,
    negate: negateLength,
    holds: holdsLength,
  });
  const differenceTheory = Object.freeze({
    normalize: normalizeDifferenceBody,
    negate: negateDifference,
    holds: holdsDifference,
  });

  const operators = Object.freeze({
    [OP_DIFFERENCE]: Object.freeze({
      check(ctx, state, request) {
        const checked = inspectDifference(ctx, state, request);
        return checked ? { reads: checked.reads } : false;
      },
      generate: generateDifference,
    }),
    [OP_LENGTH_LOWER]: Object.freeze({
      check(ctx, state, request) {
        const checked = inspectLengthLower(ctx, state, request);
        return checked ? { reads: checked.reads } : false;
      },
      generate: generateLengthLower,
    }),
    [OP_PREFIX_SAFE]: Object.freeze({
      check(ctx, state, request) {
        const checked = inspectLengthPrefix(ctx, state, request);
        return checked ? { reads: checked.reads } : false;
      },
      generate: generateLengthPrefix,
    }),
    [OP_UPPER]: Object.freeze({
      check(ctx, state, request) {
        const checked = inspectLengthUpper(ctx, state, request);
        return checked ? { reads: checked.reads } : false;
      },
      generate: generateLengthUpper,
    }),
    [OP_PREFIX_POSITIVE]: Object.freeze({
      check(ctx, state, request) {
        const checked = inspectLengthPrefixPositive(ctx, state, request);
        return checked ? { reads: checked.reads } : false;
      },
      generate: generateLengthPrefixPositive,
    }),
    [OP_UPPER_FROM_POSITIVE]: Object.freeze({
      check(ctx, state, request) {
        const checked = inspectLengthUpperFromPositive(ctx, state, request);
        return checked ? { reads: checked.reads } : false;
      },
      generate: generateLengthUpperFromPositive,
    }),
    [OP_LOWER_READING]: Object.freeze({
      check(ctx, state, request) {
        const checked = inspectLengthLowerFromReading(ctx, state, request);
        return checked ? { reads: checked.reads } : false;
      },
      generate: generateLengthLowerFromReading,
    }),
  });

  const theories = Object.freeze({
    [THEORY_LENGTH]: lengthTheory,
    [THEORY_DIFFERENCE]: differenceTheory,
  });
  const extension = Object.freeze({ theories, operators });

  return Object.freeze({
    THEORY_LENGTH,
    THEORY_DIFFERENCE,
    OP_DIFFERENCE,
    OP_LENGTH_LOWER,
    OP_PREFIX_SAFE,
    OP_UPPER,
    OP_PREFIX_POSITIVE,
    OP_UPPER_FROM_POSITIVE,
    OP_LOWER_READING,
    CLUE_WORK,
    handles: op => [OP_DIFFERENCE, OP_LENGTH_LOWER, OP_PREFIX_SAFE,
      OP_UPPER, OP_PREFIX_POSITIVE, OP_UPPER_FROM_POSITIVE, OP_LOWER_READING].includes(op),
    normalizeLengthBody,
    normalizeDifferenceBody,
    negateLength,
    negateDifference,
    holdsLength,
    holdsDifference,
    analyzeCommonClues,
    analyzeDifferenceBody,
    effectiveRay,
    deriveLengthLower,
    positiveLengthBounds,
    inspectDifference,
    inspectLengthLower,
    inspectLengthPrefix,
    inspectLengthUpper,
    inspectLengthPrefixPositive,
    inspectLengthUpperFromPositive,
    inspectLengthLowerFromReading,
    generateDifference,
    generateLengthLower,
    generateLengthPrefix,
    generateLengthUpper,
    generateLengthPrefixPositive,
    generateLengthUpperFromPositive,
    generateLengthLowerFromReading,
    theory: Object.freeze({
      [THEORY_LENGTH]: lengthTheory,
      [THEORY_DIFFERENCE]: differenceTheory,
    }),
    theories,
    operators,
    extension,
  });
});
