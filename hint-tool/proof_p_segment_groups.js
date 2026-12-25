/*
 * Minimal [P] segment-group atoms.
 *
 * This module is standalone. It registers no global operator and imports no
 * board, search, certificate or UI implementation. The four atoms are:
 *
 *   count.p-nonzero-mine-bound
 *   p.segment-groups-exact
 *   bool.p-empty-segment-safe
 *   bool.p-single-group-between-flags-mine
 *
 * Group counts on an [P] ring segment are distinct from mine-cell counts.
 * They are carried by the p-segment-groups proposition theory below.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintProofPSegmentGroups = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const THEORY = 'p-segment-groups';
  const OP_MINE_SOURCE = 'count.p-nonzero-mine-bound';
  const OP_SEGMENTS = 'p.segment-groups-exact';
  const OP_EMPTY = 'bool.p-empty-segment-safe';
  const OP_FILL = 'bool.p-single-group-between-flags-mine';

  // Discovery budgets only. The mathematical checks impose no such cap.
  const SOURCE_WORK = 256;
  const SEGMENT_WORK = 512;
  const CONSUMER_WORK = 256;

  const SIDES = Object.freeze(['min', 'max', 'exact']);
  const RING_OFFSETS = Object.freeze([
    Object.freeze([-1, -1]), Object.freeze([-1, 0]),
    Object.freeze([-1, 1]), Object.freeze([0, 1]),
    Object.freeze([1, 1]), Object.freeze([1, 0]),
    Object.freeze([1, -1]), Object.freeze([0, -1]),
  ]);

  const fields = (value, keys) => !!value && typeof value === 'object' &&
    !Array.isArray(value) && Object.keys(value).every(key => keys.includes(key));
  const stable = value => JSON.stringify(value);
  const same = (a, b) => stable(a) === stable(b);
  const int = value => Number.isSafeInteger(value);
  const sorted = values => [...new Set(values)].sort((a, b) => a - b);
  const linearGroups = bits => {
    let count = 0, previous = 0;
    for (const bit of bits) {
      if (bit === 1 && previous === 0) count++;
      previous = bit;
    }
    return count;
  };

  function boardOK(ctx, snapshot) {
    return Number.isSafeInteger(ctx?.N) && ctx.N > 0 &&
      Number.isSafeInteger(snapshot?.st?.length) &&
      snapshot.st.length === ctx.N * ctx.N &&
      Array.from(snapshot.st).every(value => value === -1 || value === 0 || value === 1);
  }

  // Preserve the semantic guard of the existing [P] readers. Extra global
  // facts such as outside/quad are allowed to coexist; competing numeric clue
  // interpretations are not.
  function pContext(ctx) {
    return ctx?.p === true && !ctx.e && !ctx.multi && !ctx.liar &&
      !ctx.wall && !ctx.cancellation && !ctx.cross;
  }

  function validP(ctx, snapshot) {
    return pContext(ctx) && boardOK(ctx, snapshot) &&
      snapshot?.version === 2 && Array.isArray(snapshot.facts);
  }

  function ring(N, clueCell) {
    const r = Math.floor(clueCell / N), c = clueCell % N;
    return RING_OFFSETS.map(([dr, dc]) => {
      const rr = r + dr, cc = c + dc;
      return rr < 0 || rr >= N || cc < 0 || cc >= N ? -1 : rr * N + cc;
    });
  }

  function clueShape(value) {
    return fields(value, ['cell', 'value']) &&
      int(value.cell) && value.cell >= 0 &&
      int(value.value) && value.value >= 0 && value.value <= 4
      ? { cell: value.cell, value: value.value } : null;
  }

  function authorizedClue(ctx, snapshot, candidate) {
    if (!validP(ctx, snapshot)) return null;
    const clue = clueShape(candidate);
    if (!clue || clue.cell >= snapshot.st.length || snapshot.st[clue.cell] !== 0)
      return null;
    if (!Array.isArray(ctx.clues)) return null;
    const matches = ctx.clues.filter(item => item?.cell === clue.cell);
    if (matches.length !== 1 || matches[0].value !== clue.value) return null;
    if (ctx.rows !== undefined) {
      if (!Array.isArray(ctx.rows) || ctx.rows.length !== ctx.N ||
          ctx.rows.some(row => typeof row !== 'string' || row.length !== ctx.N))
        return null;
      const digit = ctx.rows[Math.floor(clue.cell / ctx.N)][clue.cell % ctx.N];
      if (!/^[0-4]$/.test(digit) || Number(digit) !== clue.value) return null;
    }
    return clue;
  }

  function readsFor(snapshot, cells) {
    return sorted(cells.filter(cell => int(cell) && cell >= 0 &&
      cell < snapshot.st.length)).map(cell => ({ cell, val: snapshot.st[cell] }));
  }

  function nextPropId(snapshot) {
    const current = snapshot.facts.filter(fact => fact.kind === 'prop' &&
      fact.scope === snapshot.scope && int(fact.id)).reduce((max, fact) =>
      Math.max(max, fact.id), 0);
    return current + 1;
  }

  function registeredFact(snapshot, ref) {
    if (!fields(ref, ['kind', 'scope', 'id']) ||
        !['prop', 'bound'].includes(ref.kind) ||
        ref.scope !== snapshot.scope || !int(ref.id) || ref.id < 1) return null;
    return snapshot.facts.find(fact => fact.kind === ref.kind &&
      fact.scope === ref.scope && fact.id === ref.id) || null;
  }

  function propositionOfFact(fact) {
    if (!fact) return null;
    if (fact.kind === 'prop') return fact.content || null;
    if (fact.kind === 'bound') {
      const body = fact.content || fact.bound;
      return body ? { theory: 'count', body: {
        cells: body.cells, side: body.side || 'exact', value: body.value,
      } } : null;
    }
    return null;
  }

  function countPublished(snapshot, body) {
    const expected = normalizeCountBody(body);
    if (!expected) return false;
    return snapshot.facts.some(fact => {
      if (fact.scope !== snapshot.scope) return false;
      const prop = propositionOfFact(fact);
      return prop?.theory === 'count' &&
        same(normalizeCountBody(prop.body), expected);
    });
  }

  function segmentPublished(ctx, snapshot, prop) {
    const expected = normalizeSegmentBody(prop.body, ctx, snapshot, false);
    if (!expected) return false;
    return snapshot.facts.some(fact => {
      if (fact.kind !== 'prop' || fact.scope !== snapshot.scope ||
          fact.content?.theory !== THEORY) return false;
      const body = normalizeSegmentBody(fact.content.body, ctx, snapshot, false);
      return !!body && same(body, expected);
    });
  }

  /* --------------------------------------------------------------------- *
   * p-segment-groups proposition theory
   * --------------------------------------------------------------------- */

  function normalizeCut(cut, ringCells) {
    if (!fields(cut, ['slot', 'cell']) || !int(cut.slot) ||
        cut.slot < 0 || cut.slot >= 8) return null;
    const actual = ringCells[cut.slot];
    if (actual < 0) {
      return cut.cell === null ? { slot: cut.slot, cell: null } : null;
    }
    return cut.cell === actual ? { slot: cut.slot, cell: actual } : null;
  }

  function cutIsKnownSafe(snapshot, ringCells, cut) {
    const actual = ringCells[cut.slot];
    return actual < 0 ? cut.cell === null :
      cut.cell === actual && snapshot.st[actual] === 0;
  }

  // Rebuild the complete ordered segment from the authorized clue and its two
  // boundary cuts. With strictCurrent=true every interior cell must still be
  // a flag or unknown; false validates an already registered historical fact
  // after later assignments may have fixed interior cells.
  function normalizeSegmentBody(body, ctx, snapshot, strictCurrent) {
    if (!validP(ctx, snapshot) ||
        !fields(body, ['cells', 'side', 'value', 'source']) ||
        !Array.isArray(body.cells) || body.cells.length < 1 || body.cells.length > 7 ||
        !SIDES.includes(body.side) || !int(body.value) || body.value < 0 ||
        !fields(body.source, ['clue', 'cuts']) ||
        !Array.isArray(body.source.cuts) || body.source.cuts.length !== 2) return null;
    const clue = authorizedClue(ctx, snapshot, body.source.clue);
    if (!clue) return null;
    const ringCells = ring(ctx.N, clue.cell);
    const left = normalizeCut(body.source.cuts[0], ringCells);
    const right = normalizeCut(body.source.cuts[1], ringCells);
    if (!left || !right ||
        !cutIsKnownSafe(snapshot, ringCells, left) ||
        !cutIsKnownSafe(snapshot, ringCells, right)) return null;

    const expectedSlots = Array.from({ length: body.cells.length },
      (_, index) => (left.slot + index + 1) % 8);
    if ((expectedSlots.at(-1) + 1) % 8 !== right.slot) return null;
    const expectedCells = expectedSlots.map(slot => ringCells[slot]);
    if (expectedCells.some(cell => cell < 0) ||
        new Set(expectedCells).size !== expectedCells.length ||
        !same(expectedCells, body.cells)) return null;
    const upper = Math.ceil(body.cells.length / 2);
    if (body.value > upper) return null;
    if (strictCurrent && body.cells.some(cell => snapshot.st[cell] === 0))
      return null;

    return {
      cells: expectedCells.slice(),
      side: body.side,
      value: body.value,
      source: {
        clue,
        cuts: [{ slot: left.slot, cell: left.cell },
          { slot: right.slot, cell: right.cell }],
      },
    };
  }

  function segmentProp(body) {
    return { theory: THEORY, body };
  }

  function negateSegment(body) {
    const out = [];
    const upper = Math.ceil(body.cells.length / 2);
    if (body.side !== 'max' && body.value > 0)
      out.push([segmentProp({ ...body, side: 'max', value: body.value - 1 })]);
    if (body.side !== 'min' && body.value < upper)
      out.push([segmentProp({ ...body, side: 'min', value: body.value + 1 })]);
    return out;
  }

  function splitSegment(body) {
    const upper = Math.ceil(body.cells.length / 2);
    const low = body.side === 'min' ? body.value : 0;
    const high = body.side === 'max' ? body.value : upper;
    const out = [];
    for (let value = low; value <= high; value++)
      out.push([segmentProp({ ...body, side: 'exact', value })]);
    return out;
  }

  function segmentHolds(body, snapshot) {
    if (!body || !Array.isArray(body.cells) ||
        body.cells.some(cell => snapshot.st[cell] === -1)) return false;
    const value = linearGroups(body.cells.map(cell => snapshot.st[cell]));
    return body.side === 'min' ? value >= body.value :
      body.side === 'max' ? value <= body.value : value === body.value;
  }

  const theory = Object.freeze({
    normalize: (body, snapshot, ctx) =>
      normalizeSegmentBody(body, ctx, snapshot, false),
    negate: negateSegment,
    split: splitSegment,
    holds: segmentHolds,
  });

  /* --------------------------------------------------------------------- *
   * Canonical cuts and registered source checks
   * --------------------------------------------------------------------- */

  function cutAt(snapshot, ringCells, slot) {
    const cell = ringCells[slot];
    if (cell < 0) return { slot, cell: null };
    return snapshot.st[cell] === 0 ? { slot, cell } : null;
  }

  function canonicalSegments(ctx, snapshot, clue) {
    const ringCells = ring(ctx.N, clue.cell);
    const nonSafe = slot => ringCells[slot] >= 0 &&
      snapshot.st[ringCells[slot]] !== 0;
    if (!ringCells.some((cell, slot) => !nonSafe(slot))) return null;
    const segments = [];
    for (let start = 0; start < 8; start++) {
      if (!nonSafe(start) || nonSafe((start + 7) % 8)) continue;
      const slots = [];
      for (let step = 0; step < 8 && nonSafe((start + step) % 8); step++)
        slots.push((start + step) % 8);
      const leftSlot = (start + 7) % 8;
      const rightSlot = (start + slots.length) % 8;
      const left = cutAt(snapshot, ringCells, leftSlot);
      const right = cutAt(snapshot, ringCells, rightSlot);
      if (!left || !right) return null;
      const cells = slots.map(slot => ringCells[slot]);
      const source = { clue, cuts: [left, right] };
      segments.push({
        start, slots, cells, source,
        body: { cells: cells.slice(), side: 'exact', value: null, source },
      });
    }
    return { ringCells, segments };
  }

  function normalizeCountBody(body) {
    if (!fields(body, ['cells', 'side', 'value']) ||
        !Array.isArray(body.cells) || !body.cells.length ||
        body.cells.some(cell => !int(cell) || cell < 0) ||
        new Set(body.cells).size !== body.cells.length ||
        !SIDES.includes(body.side) || !int(body.value) ||
        body.value < 0 || body.value > body.cells.length) return null;
    return {
      cells: body.cells.slice().sort((a, b) => a - b),
      side: body.side, value: body.value,
    };
  }

  function projectedCountSource(body, snapshot, segment) {
    const normalized = normalizeCountBody(body);
    if (!normalized || !['min', 'exact'].includes(normalized.side) ||
        normalized.cells.some(cell => cell >= snapshot.st.length)) return null;
    const known = normalized.cells.filter(cell => snapshot.st[cell] === 1).length;
    const remaining = normalized.value - known;
    const unknown = normalized.cells.filter(cell => snapshot.st[cell] === -1);
    if (remaining < 1 || unknown.length < 1 || remaining > unknown.length) return null;
    const inside = new Set(segment.cells);
    if (!unknown.every(cell => inside.has(cell))) return null;
    return { cells: unknown, remaining, support: normalized.cells };
  }

  function resolvedPremise(ctx, snapshot, premise, segments) {
    if (!premise?.ref || !premise?.prop) return null;
    const stored = registeredFact(snapshot, premise.ref);
    const prop = propositionOfFact(stored);
    if (!prop || prop.theory !== premise.prop.theory) return null;
    if (prop.theory === 'count') {
      const storedBody = normalizeCountBody(prop.body);
      const givenBody = normalizeCountBody(premise.prop.body);
      if (!storedBody || !givenBody || !same(storedBody, givenBody)) return null;
      const sources = [];
      segments.forEach((segment, index) => {
        const info = projectedCountSource(prop.body, snapshot, segment);
        if (info) sources.push({ index, kind: 'count', info });
      });
      return sources.length === 1 ? { ...sources[0], prop, stored } : null;
    }
    if (prop.theory === THEORY) {
      const body = normalizeSegmentBody(prop.body, ctx, snapshot, false);
      const given = normalizeSegmentBody(premise.prop.body, ctx, snapshot, false);
      if (!body || !given || !same(body, given) ||
          !['min', 'exact'].includes(body.side) || body.value < 1)
        return null;
      // A registered positive group count guarantees at least one mine in its
      // original segment. Current safety cannot erase that historical fact.
      if (body.cells.every(cell => snapshot.st[cell] === 0)) return null;
      const cells = new Set(body.cells);
      const hits = segments.flatMap((segment, index) =>
        segment.cells.some(cell => cells.has(cell)) &&
        body.cells.every(cell => segment.cells.includes(cell)) ? [index] : []);
      return hits.length === 1
        ? { index: hits[0], kind: 'segment', body, prop, stored } : null;
    }
    return null;
  }

  function segmentHasKnownMine(snapshot, segment) {
    return segment.cells.some(cell => snapshot.st[cell] === 1);
  }

  function supportCells(premise, ctx, segments) {
    if (premise.kind === 'count') return premise.info.support;
    const clue = premise.body.source.clue;
    return [
      ...premise.body.cells,
      clue.cell,
      ...ring(ctx.N, clue.cell).filter(cell => cell >= 0),
      ...premise.body.source.cuts.flatMap(cut =>
        cut.cell === null ? [] : [cut.cell]),
    ];
  }

  /* --------------------------------------------------------------------- *
   * Atom 1: nonzero [P] reading -> ordinary count.min
   * --------------------------------------------------------------------- */

  function analyzeMineSource(ctx, snapshot, candidate) {
    const clue = authorizedClue(ctx, snapshot, candidate);
    if (!clue || clue.value < 1) return null;
    const ringCells = ring(ctx.N, clue.cell);
    // The published fact counts the complete in-board non-safe ring group,
    // flags included, and states only the reading's minimum q.  Projecting
    // known flags away is left to consumers such as the segment allocator.
    const cells = sorted(ringCells.filter(cell => cell >= 0 &&
      snapshot.st[cell] !== 0));
    const flags = cells.filter(cell => snapshot.st[cell] === 1).length;
    const unknown = cells.filter(cell => snapshot.st[cell] === -1);
    if (clue.value > cells.length) return null;
    return {
      clue, ring: ringCells, cells, side: 'min', value: clue.value,
      projected: {
        cells: unknown,
        side: 'min',
        value: clue.value - flags,
      },
      useful: clue.value - flags >= 1 &&
        clue.value - flags <= unknown.length,
      reads: readsFor(snapshot, [clue.cell, ...ringCells.filter(cell => cell >= 0)]),
    };
  }

  function checkMineSource(ctx, snapshot, request) {
    const { step, claims, premises } = request || {};
    if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== OP_MINE_SOURCE ||
        !fields(step.args, ['clue']) ||
        !Array.isArray(step.premises) || step.premises.length !== 0 ||
        !Array.isArray(premises) || premises.length !== 0 ||
        !Array.isArray(step.children) || step.children.length !== 0 ||
        !Array.isArray(step.claims) || !Array.isArray(claims)) return false;
    const info = analyzeMineSource(ctx, snapshot, step.args.clue);
    if (!info || step.claims.length !== 1 || claims.length !== 1) return false;
    const rawClaim = step.claims[0], resolvedClaim = claims[0];
    if (!int(rawClaim?.id) || rawClaim.id < 1 ||
        rawClaim.id !== resolvedClaim?.id) return false;
    const raw = rawClaim.prop, resolved = resolvedClaim.prop;
    if (raw?.theory !== 'count' || resolved?.theory !== 'count') return false;
    const expected = { cells: info.cells, side: info.side, value: info.value };
    if (!same(normalizeCountBody(raw.body), expected) ||
        !same(normalizeCountBody(resolved.body), expected)) return false;
    return { reads: info.reads };
  }

  function* generateMineSource(ctx, snapshot, objective) {
    if (!validP(ctx, snapshot) || !Array.isArray(ctx.clues)) return;
    let work = SOURCE_WORK;
    const target = objective?.target?.cell;
    const candidates = [];
    for (const clue of ctx.clues) {
      if (work-- <= 0) break;
      const info = analyzeMineSource(ctx, snapshot, clue);
      if (info?.useful &&
          !countPublished(snapshot, {
            cells: info.cells, side: info.side, value: info.value,
          })) {
        const decomposition = canonicalSegments(ctx, snapshot, clue);
        const contained = !!decomposition?.segments?.some(segment =>
          info.projected.cells.length > 0 &&
          info.projected.cells.every(cell => segment.cells.includes(cell)));
        candidates.push({ ...info, contained });
      }
    }
    candidates.sort((a, b) =>
      Number(b.contained) - Number(a.contained) ||
      Number(b.ring.includes(target)) - Number(a.ring.includes(target)) ||
      b.projected.cells.length - a.projected.cells.length ||
      a.clue.cell - b.clue.cell || a.clue.value - b.clue.value);
    const id = nextPropId(snapshot);
    for (const info of candidates) {
      yield {
        kind: 'operator', op: OP_MINE_SOURCE, args: { clue: info.clue },
        premises: [],
        claims: [{ id, prop: {
          theory: 'count',
          body: { cells: info.cells, side: info.side, value: info.value },
        } }],
        children: [],
      };
    }
  }

  /* --------------------------------------------------------------------- *
   * Atom 2: tight allocation of exact segment group counts
   * --------------------------------------------------------------------- */

  function eligibleRegisteredSources(ctx, snapshot, segments, objective) {
    const target = objective?.target?.cell;
    const candidates = snapshot.facts.filter(fact => {
      if (fact.scope !== snapshot.scope) return false;
      if (fact.kind === 'bound') return true;
      return fact.kind === 'prop' && fact.content?.theory === 'count' ||
        fact.kind === 'prop' && fact.content?.theory === THEORY;
    });
    const choices = Array.from({ length: segments.length }, () => []);
    for (const fact of candidates) {
      const prop = propositionOfFact(fact);
      const ref = { kind: fact.kind, scope: fact.scope, id: fact.id };
      const premise = { ref, prop };
      let resolved;
      try { resolved = resolvedPremise(ctx, snapshot, premise, segments); }
      catch (_) { continue; }
      if (!resolved || segments[resolved.index].cells.some(cell => snapshot.st[cell] === 1))
        continue;
      const support = resolved.kind === 'count'
        ? resolved.info.support : resolved.body.cells;
      choices[resolved.index].push({
        ref, premise: resolved,
        score: Number(support.includes(target)) * 2 +
          Number(resolved.kind === 'count'),
      });
    }
    return choices.map(list => list.sort((a, b) =>
      b.score - a.score || a.ref.kind.localeCompare(b.ref.kind) ||
      a.ref.id - b.ref.id)[0] || null);
  }

  function analyzeSegmentAllocation(ctx, snapshot, clue, objective) {
    const auth = authorizedClue(ctx, snapshot, clue);
    if (!auth) return null;
    const decomposition = canonicalSegments(ctx, snapshot, auth);
    if (!decomposition || !decomposition.segments.length) return null;
    const { segments } = decomposition;
    const choices = eligibleRegisteredSources(ctx, snapshot, segments, objective);
    const premises = [], occupied = new Set();
    let work = SEGMENT_WORK;
    for (let index = 0; index < segments.length; index++) {
      if (work-- <= 0) return null;
      if (segmentHasKnownMine(snapshot, segments[index])) {
        occupied.add(index);
        continue;
      }
      if (choices[index]) {
        occupied.add(index);
        premises.push(choices[index].ref);
      }
    }
    if (occupied.size !== auth.value) return null;
    const expected = segments.map((segment, index) => segmentProp({
      ...segment.body,
      value: occupied.has(index) ? 1 : 0,
    }));
    const missing = expected.filter(prop =>
      !segmentPublished(ctx, snapshot, prop));
    if (!missing.length) return null;
    const claims = [];
    let id = nextPropId(snapshot);
    for (const prop of missing) {
      claims.push({
        id: id++,
        prop,
      });
    }
    return {
      clue: auth, segments, premises, occupied, expected, claims,
      reads: readsFor(snapshot, [auth.cell, ...decomposition.ringCells
        .filter(cell => cell >= 0)]),
    };
  }

  function checkSegmentAllocation(ctx, snapshot, request) {
    const { step, claims, premises } = request || {};
    if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== OP_SEGMENTS ||
        !fields(step.args, ['clue']) || !Array.isArray(step.premises) ||
        !Array.isArray(premises) || premises.length !== step.premises.length ||
        !Array.isArray(step.children) || step.children.length !== 0) return false;
    const auth = authorizedClue(ctx, snapshot, step.args.clue);
    const decomposition = auth && canonicalSegments(ctx, snapshot, auth);
    if (!decomposition?.segments?.length) return false;
    const { segments, ringCells } = decomposition;

    const occupied = new Set();
    segments.forEach((segment, index) => {
      if (segmentHasKnownMine(snapshot, segment)) occupied.add(index);
    });
    for (let index = 0; index < segments.length; index++)
      if (segmentHasKnownMine(snapshot, segments[index]))
        for (const premise of premises)
          if (resolvedPremise(ctx, snapshot, premise, segments)?.index === index)
            return false; // A flag already occupies this segment; fact is redundant.

    const factOccupied = new Set();
    for (const premise of premises) {
      const resolved = resolvedPremise(ctx, snapshot, premise, segments);
      if (!resolved || factOccupied.has(resolved.index)) return false;
      if (segmentHasKnownMine(snapshot, segments[resolved.index])) return false;
      factOccupied.add(resolved.index);
      occupied.add(resolved.index);
    }
    if (occupied.size !== auth.value) return false;

    const expected = segments.map((segment, index) => segmentProp({
      ...segment.body,
      value: occupied.has(index) ? 1 : 0,
    }));
    const missing = expected.filter(prop =>
      !segmentPublished(ctx, snapshot, prop));
    if (!Array.isArray(step.claims) || !Array.isArray(claims) ||
        !missing.length ||
        step.claims.length !== missing.length ||
        claims.length !== missing.length) return false;
    const seen = new Set();
    const seenIds = new Set();
    for (let index = 0; index < step.claims.length; index++) {
      const rawClaim = step.claims[index], resolvedClaim = claims[index];
      if (!int(rawClaim?.id) || rawClaim.id < 1 ||
          rawClaim.id !== resolvedClaim?.id ||
          seenIds.has(rawClaim.id)) return false;
      seenIds.add(rawClaim.id);
      const rawProp = rawClaim.prop, resolvedProp = resolvedClaim.prop;
      if (rawProp?.theory !== THEORY || resolvedProp?.theory !== THEORY) return false;
      const raw = normalizeSegmentBody(rawProp.body, ctx, snapshot, true);
      const resolved = normalizeSegmentBody(resolvedProp.body, ctx, snapshot, false);
      if (!raw || !resolved || !same(raw, resolved) ||
          raw.source.clue.cell !== auth.cell || raw.source.clue.value !== auth.value)
        return false;
      const expectedIndex = missing.findIndex(prop => {
        const body = normalizeSegmentBody(prop.body, ctx, snapshot, false);
        return !!body && same(body, raw);
      });
      if (expectedIndex < 0 || seen.has(expectedIndex)) return false;
      seen.add(expectedIndex);
    }
    if (seen.size !== missing.length) return false;

    const supports = [auth.cell, ...ringCells.filter(cell => cell >= 0)];
    for (const premise of premises) {
      const resolved = resolvedPremise(ctx, snapshot, premise, segments);
      if (!resolved) return false;
      supports.push(...supportCells(resolved, ctx, segments));
    }
    return { reads: readsFor(snapshot, supports) };
  }

  function* generateSegmentAllocation(ctx, snapshot, objective) {
    if (!validP(ctx, snapshot) || !Array.isArray(ctx.clues)) return;
    let work = SEGMENT_WORK;
    const target = objective?.target?.cell;
    const candidates = [];
    for (const clue of ctx.clues) {
      if (work-- <= 0) break;
      const info = analyzeSegmentAllocation(ctx, snapshot, clue, objective);
      if (!info) continue;
      const targetRank = info.claims.some(claim =>
        claim.prop.body.cells.includes(target)) ? 1 : 0;
      candidates.push({ ...info, targetRank });
    }
    candidates.sort((a, b) => b.targetRank - a.targetRank ||
      a.clue.cell - b.clue.cell || a.clue.value - b.clue.value);
    for (const info of candidates)
      yield {
        kind: 'operator', op: OP_SEGMENTS, args: { clue: info.clue },
        premises: info.premises.map(ref => ({ ...ref })),
        claims: info.claims.map(claim => ({
          id: claim.id, prop: segmentProp({ ...claim.prop.body }),
        })),
        children: [],
      };
  }

  /* --------------------------------------------------------------------- *
   * Registered p-segment-groups facts as public premises
   * --------------------------------------------------------------------- */

  function resolvedSegmentPremise(ctx, snapshot, premise, side, value) {
    if (!premise?.ref || premise?.prop?.theory !== THEORY) return null;
    const stored = registeredFact(snapshot, premise.ref);
    const prop = propositionOfFact(stored);
    const body = normalizeSegmentBody(prop.body, ctx, snapshot, false);
    const given = normalizeSegmentBody(premise.prop.body, ctx, snapshot, false);
    if (!prop || prop.theory !== THEORY || !body || !given ||
        !same(body, given) || body.side !== side || body.value !== value)
      return null;
    return { body, stored, prop };
  }

  function boolClaimBody(claim) {
    if (!int(claim?.id) || claim.id < 1) return null;
    const prop = claim?.prop;
    if (prop?.theory !== 'bool' ||
        !fields(prop.body, ['cell', 'val']) ||
        !int(prop.body.cell) || !int(prop.body.val) ||
        ![0, 1].includes(prop.body.val)) return null;
    return { id: claim.id, cell: prop.body.cell, val: prop.body.val };
  }

  function sameBoolClaims(rawClaims, resolvedClaims, expected) {
    if (!Array.isArray(rawClaims) || !Array.isArray(resolvedClaims) ||
        rawClaims.length !== expected.length || resolvedClaims.length !== expected.length)
      return false;
    const ids = new Set(), cells = new Set();
    for (let index = 0; index < expected.length; index++) {
      const raw = boolClaimBody(rawClaims[index]);
      const resolved = boolClaimBody(resolvedClaims[index]);
      if (!raw || !resolved || raw.id !== resolved.id ||
          raw.cell !== resolved.cell || raw.val !== resolved.val ||
          raw.cell !== expected[index].cell || raw.val !== expected[index].val ||
          ids.has(raw.id) || cells.has(raw.cell))
        return false;
      ids.add(raw.id);
      cells.add(raw.cell);
    }
    return true;
  }

  function zeroSegmentCells(snapshot, body) {
    if (body.cells.some(cell => snapshot.st[cell] === 1)) return null;
    return body.cells.filter(cell => snapshot.st[cell] === -1);
  }

  function checkEmptySegment(ctx, snapshot, request) {
    const { step, claims, premises } = request || {};
    if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== OP_EMPTY ||
        !fields(step.args, []) ||
        !Array.isArray(step.premises) || step.premises.length !== 1 ||
        !Array.isArray(premises) || premises.length !== 1 ||
        !Array.isArray(step.children) || step.children.length !== 0) return false;
    const premise = resolvedSegmentPremise(ctx, snapshot, premises[0], 'exact', 0);
    if (!premise) return false;
    const cells = zeroSegmentCells(snapshot, premise.body);
    if (!cells?.length) return false;
    const expected = cells.map(cell => ({ cell, val: 0 }));
    if (!sameBoolClaims(step.claims, claims, expected)) return false;
    return { reads: readsFor(snapshot, premise.body.cells) };
  }

  function fillSegmentCells(snapshot, body) {
    const positions = body.cells.flatMap((cell, index) =>
      snapshot.st[cell] === 1 ? [index] : []);
    if (positions.length < 2) return null;
    const first = positions[0], last = positions.at(-1);
    const between = body.cells.slice(first + 1, last);
    if (between.some(cell => snapshot.st[cell] === 0)) return null;
    return between.filter(cell => snapshot.st[cell] === -1);
  }

  function checkBetweenFlags(ctx, snapshot, request) {
    const { step, claims, premises } = request || {};
    if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
        step.kind !== 'operator' || step.op !== OP_FILL ||
        !fields(step.args, []) || !Array.isArray(step.premises) ||
        step.premises.length !== 1 ||
        !Array.isArray(premises) || premises.length !== 1 ||
        !Array.isArray(step.children) || step.children.length !== 0) return false;
    const premise = resolvedSegmentPremise(ctx, snapshot, premises[0], 'exact', 1);
    if (!premise) return false;
    const cells = fillSegmentCells(snapshot, premise.body);
    if (!cells?.length) return false;
    const expected = cells.map(cell => ({ cell, val: 1 }));
    if (!sameBoolClaims(step.claims, claims, expected)) return false;
    return { reads: readsFor(snapshot, premise.body.cells) };
  }

  function segmentFacts(snapshot) {
    return snapshot.facts.filter(fact => fact.kind === 'prop' &&
      fact.scope === snapshot.scope && fact.content?.theory === THEORY &&
      int(fact.id)).sort((a, b) => a.id - b.id);
  }

  function premiseRef(fact) {
    return { kind: fact.kind, scope: fact.scope, id: fact.id };
  }

  function* generateEmpty(ctx, snapshot, objective) {
    if (!validP(ctx, snapshot)) return;
    let work = CONSUMER_WORK;
    const target = objective?.target?.cell;
    const candidates = [];
    for (const fact of segmentFacts(snapshot)) {
      if (work-- <= 0) break;
      const premise = { ref: premiseRef(fact), prop: fact.content };
      const resolved = resolvedSegmentPremise(ctx, snapshot, premise, 'exact', 0);
      if (!resolved) continue;
      const cells = zeroSegmentCells(snapshot, resolved.body);
      if (!cells?.length) continue;
      candidates.push({ fact, cells, target: cells.includes(target) ? 1 : 0 });
    }
    candidates.sort((a, b) => b.target - a.target || a.fact.id - b.fact.id);
    const firstId = nextPropId(snapshot);
    for (const candidate of candidates)
      yield {
        kind: 'operator', op: OP_EMPTY, args: {},
        premises: [premiseRef(candidate.fact)],
        claims: candidate.cells.map(cell => ({
          id: firstId + candidate.cells.indexOf(cell),
          prop: { theory: 'bool', body: { cell, val: 0 } },
        })),
        children: [],
      };
  }

  function* generateFill(ctx, snapshot, objective) {
    if (!validP(ctx, snapshot)) return;
    let work = CONSUMER_WORK;
    const target = objective?.target?.cell;
    const candidates = [];
    for (const fact of segmentFacts(snapshot)) {
      if (work-- <= 0) break;
      const premise = { ref: premiseRef(fact), prop: fact.content };
      const resolved = resolvedSegmentPremise(ctx, snapshot, premise, 'exact', 1);
      if (!resolved) continue;
      const cells = fillSegmentCells(snapshot, resolved.body);
      if (!cells?.length) continue;
      candidates.push({
        fact, cells, target: cells.includes(target) ? 2 :
          resolved.body.cells.includes(target) ? 1 : 0,
      });
    }
    candidates.sort((a, b) => b.target - a.target || a.fact.id - b.fact.id);
    const firstId = nextPropId(snapshot);
    for (const candidate of candidates)
      yield {
        kind: 'operator', op: OP_FILL, args: {},
        premises: [premiseRef(candidate.fact)],
        claims: candidate.cells.map(cell => ({
          id: firstId + candidate.cells.indexOf(cell),
          prop: { theory: 'bool', body: { cell, val: 1 } },
        })),
        children: [],
      };
  }

  /* --------------------------------------------------------------------- *
   * Public extension surface
   * --------------------------------------------------------------------- */

  const operators = Object.freeze({
    [OP_MINE_SOURCE]: Object.freeze({
      check: checkMineSource,
      generate: generateMineSource,
    }),
    [OP_SEGMENTS]: Object.freeze({
      check: checkSegmentAllocation,
      generate: generateSegmentAllocation,
    }),
    [OP_EMPTY]: Object.freeze({
      check: checkEmptySegment,
      generate: generateEmpty,
    }),
    [OP_FILL]: Object.freeze({
      check: checkBetweenFlags,
      generate: generateFill,
    }),
  });

  const theories = Object.freeze({ [THEORY]: theory });

  return Object.freeze({
    THEORY,
    OP_MINE_SOURCE,
    OP_SEGMENTS,
    OP_EMPTY,
    OP_FILL,
    operators,
    theories,
    extension: Object.freeze({ theories, operators }),
    budgets: Object.freeze({
      source: SOURCE_WORK, segments: SEGMENT_WORK, consumers: CONSUMER_WORK,
    }),
    analyzeMineSource,
    analyzeSegmentAllocation,
    canonicalSegments,
    normalizeSegmentBody,
    ring,
  });
});
