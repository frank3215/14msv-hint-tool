/* Small connected region from a whole-board mine lower bound.
 *
 * A visible published count min/exact b on a group G, together with the known
 * flags, gives the whole-board lower bound
 *   B = F_all + max(0, b - F_in_G).
 * A canonical raw total gives B directly. Under [S] every mine is connected to
 * every other mine by horizontal/vertical steps; under [C] diagonal steps also
 * count (when both are active, the stronger [S] four-neighbour components are
 * used). Take one connected component of all current non-safe cells (unknown
 * cells and known mines, including flags). A component that already contains
 * a flag is rejected. Otherwise, if the component has fewer than B cells,
 * every mine must lie in it whenever it contains a mine, which cannot fit.
 * The atom publishes only count max0 on the unknown cells of that component;
 * the existing count.fill step turns them into safe cells.
 *
 * The checker accepts visible published count facts and an authorized raw
 * total reference. It never interprets numeric clues itself: count.source is
 * responsible for converting a clue under its actual reader. It never
 * rewrites ctx.adj.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'));
  else root.HintProofConnectedSmallRegion =
    factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const OPERATOR = 'count.connected-small-region-empty';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const emptyArgs = args => plain(args) && Object.keys(args).length === 0;
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, i) => cell === b[i]);
  const normalize = value => {
    if (value === null || typeof value !== 'object') return value;
    if (ArrayBuffer.isView(value)) return Array.from(value);
    if (Array.isArray(value)) return value.map(normalize);
    return Object.fromEntries(Object.keys(value).sort()
      .filter(key => value[key] !== undefined)
      .map(key => [key, normalize(value[key])]));
  };
  const stable = value => JSON.stringify(normalize(value));
  const same = (a, b) => stable(a) === stable(b);

  function cellsOf(value) {
    const cells = value && typeof value === 'object' && 'st' in value ? value.st : value;
    return cells && (Array.isArray(cells) || ArrayBuffer.isView(cells)) ? Array.from(cells) : null;
  }

  function snapshotOf(value, facts = []) {
    const cells = cellsOf(value);
    if (!cells || !Array.isArray(facts)) return null;
    if (value && typeof value === 'object' && 'facts' in value && !Array.isArray(value.facts)) return null;
    return {
      st: cells,
      facts: value && typeof value === 'object' && Array.isArray(value.facts) ? value.facts : facts,
      scope: value && typeof value === 'object' && typeof value.scope === 'string' ? value.scope : 'root',
      version: value && typeof value === 'object' && value.version !== undefined ? value.version : 2,
    };
  }

  function ruleMode(ctx) {
    if (!ctx || typeof ctx !== 'object') return null;
    // When both flags are present, the four-neighbour snake rule is stronger:
    // every connected snake component is also connected under eight-neighbour
    // conn, so its smaller component can be used directly.
    if (ctx.snake === true) return 'snake';
    if (ctx.conn === true) return 'conn';
    return null;
  }

  function validContext(ctx, snap) {
    const mode = ruleMode(ctx);
    return !!ctx && !!mode && Number.isInteger(ctx.N) && ctx.N >= 1 &&
      snap && Array.isArray(snap.st) && snap.st.length === ctx.N * ctx.N &&
      snap.st.every(value => value === UNKNOWN || value === SAFE || value === MINE)
      ? mode : null;
  }

  function eightNeighbors(N, cell) {
    const row = Math.floor(cell / N), col = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) {
      for (let dc = -1; dc <= 1; dc++) {
        if (!dr && !dc) continue;
        const r = row + dr, c = col + dc;
        if (r < 0 || r >= N || c < 0 || c >= N) continue;
        out.push(r * N + c);
      }
    }
    return out.sort((a, b) => a - b);
  }

  function neighborsFor(mode, N, cell) {
    return mode === 'snake'
      ? E.orthNeighbors(N, cell).slice().sort((a, b) => a - b)
      : eightNeighbors(N, cell);
  }

  function componentAt(mode, N, st, start) {
    if (!Number.isInteger(start) || start < 0 || start >= st.length ||
        st[start] !== UNKNOWN) return null;
    const seen = new Set([start]), queue = [start];
    for (let at = 0; at < queue.length; at++) {
      const cell = queue[at];
      for (const next of neighborsFor(mode, N, cell)) {
        if (st[next] === SAFE || seen.has(next)) continue;
        seen.add(next);
        queue.push(next);
      }
    }
    const all = [...seen].sort((a, b) => a - b);
    return {
      all,
      unknown: all.filter(cell => st[cell] === UNKNOWN),
      flags: all.filter(cell => st[cell] === MINE),
    };
  }

  function allComponents(mode, N, st) {
    const seen = new Set(), out = [];
    for (let start = 0; start < st.length; start++) {
      if (st[start] === SAFE || seen.has(start)) continue;
      const part = componentAt(mode, N, st, start) ||
        (() => {
          const queue = [start], block = new Set([start]);
          for (let at = 0; at < queue.length; at++) {
            for (const next of neighborsFor(mode, N, queue[at])) {
              if (st[next] === SAFE || block.has(next)) continue;
              block.add(next);
              queue.push(next);
            }
          }
          const all = [...block].sort((a, b) => a - b);
          return {
            all,
            unknown: all.filter(cell => st[cell] === UNKNOWN),
            flags: all.filter(cell => st[cell] === MINE),
          };
        })();
      part.all.forEach(cell => seen.add(cell));
      if (part.unknown.length) out.push(part);
    }
    return out;
  }

  function countBody(body, n) {
    if (!plain(body) || Object.keys(body).some(key => !['cells', 'side', 'value'].includes(key)) ||
        !Array.isArray(body.cells) || !body.cells.length ||
        !body.cells.every(cell => Number.isInteger(cell) && cell >= 0 && cell < n) ||
        new Set(body.cells).size !== body.cells.length ||
        !['min', 'max', 'exact'].includes(body.side) ||
        !Number.isInteger(body.value) || body.value < 0 || body.value > body.cells.length)
      return null;
    return { cells: sorted(body.cells), side: body.side, value: body.value };
  }

  function countProp(prop, n) {
    if (!plain(prop) || Object.keys(prop).some(key => !['theory', 'body'].includes(key)) ||
        prop.theory !== 'count') return null;
    const body = countBody(prop.body, n);
    return body ? { theory: 'count', body } : null;
  }

  function canonicalRef(ref) {
    if (!plain(ref)) return null;
    if (ref.kind === 'total' && Object.keys(ref).every(key => ['kind', 'side', 'value'].includes(key))) {
      if (ref.side !== undefined && ref.side !== 'exact') return null;
      if (ref.value !== undefined && !Number.isInteger(ref.value)) return null;
      return { kind: 'total' };
    }
    if ((ref.kind === undefined || ref.kind === 'prop' || ref.kind === 'bound') &&
        Object.keys(ref).every(key => ['kind', 'scope', 'id'].includes(key))) {
      if ((typeof ref.scope !== 'string' || !ref.scope) ||
          !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
      return { kind: ref.kind === 'bound' ? 'bound' : 'prop', scope: ref.scope, id: ref.id };
    }
    return null;
  }

  function factRecordBody(fact, n) {
    if (!plain(fact)) return null;
    if (fact.kind === 'prop') {
      const prop = countProp(fact.content, n);
      return prop ? { kind: 'prop', prop, body: prop.body } : null;
    }
    if (fact.kind === 'bound') {
      const body = countBody(fact.content || fact.bound, n);
      return body ? { kind: 'bound', prop: { theory: 'count', body }, body } : null;
    }
    return null;
  }

  function resolvePremise(ctx, snap, rawRef, resolved) {
    const ref = canonicalRef(rawRef);
    if (!ref) return null;
    const n = ctx.N * ctx.N;
    let out = null;

    if (ref.kind === 'prop' || ref.kind === 'bound') {
      // State.snapshot().facts is already the exact visibility set (local
      // facts plus explicitly imported facts from ancestor scopes). Match the
      // exact reference in that visible set rather than assuming snap.scope.
      const fact = snap.facts.find(item =>
        item && item.kind === ref.kind && item.scope === ref.scope && item.id === ref.id);
      const parsed = factRecordBody(fact, n);
      if (!parsed || parsed.kind !== ref.kind ||
          !['min', 'exact'].includes(parsed.body.side)) return null;
      const flags = snap.st.filter(value => value === MINE).length;
      const flagsIn = parsed.body.cells.filter(cell => snap.st[cell] === MINE).length;
      const unknownIn = parsed.body.cells.filter(cell => snap.st[cell] === UNKNOWN).length;
      const rawResidual = parsed.body.value - flagsIn;
      // A published exact/min count still concerns its original cell group.
      // Mines already flagged in that group are inside its count (so they do
      // not add to the residual), while flags outside the group are additional
      // known mines. The resulting whole-board lower bound keeps both kinds.
      // Reject a count whose residual is impossible in the current state
      // instead of deriving a conclusion from an inconsistent board.
      if (parsed.body.side === 'exact'
        ? rawResidual < 0 || rawResidual > unknownIn
        : rawResidual > unknownIn) return null;
      const residual = Math.max(0, rawResidual);
      const lowerBound = flags + residual;
      out = {
        ref, kind: 'published', body: parsed.body, prop: parsed.prop,
        cells: parsed.body.cells, side: parsed.body.side, value: parsed.body.value,
        flags, flagsIn, residual, lowerBound,
      };
    } else if (ref.kind === 'total') {
      if (!Number.isInteger(ctx.total) || ctx.total < 0 || ctx.total > n ||
          rawRef.value !== undefined && rawRef.value !== ctx.total) return null;
      const unknown = snap.st.flatMap((value, cell) => value === UNKNOWN ? [cell] : []);
      const flags = snap.st.filter(value => value === MINE).length;
      if (!unknown.length || ctx.total < flags || ctx.total - flags > unknown.length) return null;
      // A raw total states the mine count of the whole board, flags included.
      // Its resolved conservative residual (unknown cells only) is checked
      // below for compatibility with Composition.read, but the theorem uses
      // ctx.total itself so flags do not weaken the bound.
      const cells = Array.from({ length: n }, (_, cell) => cell);
      const body = { cells, side: 'exact', value: ctx.total };
      out = {
        ref, kind: 'total', body, prop: null, cells, side: 'exact', value: ctx.total,
        flags, unknown: unknown.length, residual: ctx.total - flags, lowerBound: ctx.total,
      };
    } else {
      return null;
    }

    if (resolved !== undefined && resolved !== null) {
      if (!plain(resolved) || !same(canonicalRef(resolved.ref), ref)) return null;
      if (out.kind === 'published') {
        if (resolved.prop !== undefined && resolved.prop !== null) {
          const prop = countProp(resolved.prop, n);
          if (!prop || !same(prop, out.prop)) return null;
        }
        if (resolved.fact !== undefined) {
          const fact = countBody(resolved.fact, n);
          if (!fact || !same(fact, out.body)) return null;
        }
      } else {
        if (resolved.prop !== undefined && resolved.prop !== null) return null;
        if (resolved.fact !== undefined) {
          const fact = countBody(resolved.fact, n);
          const flags = snap.st.filter(value => value === MINE).length;
          const residual = {
            cells: snap.st.flatMap((value, cell) => value === UNKNOWN ? [cell] : []),
            side: 'exact',
            value: ctx.total - flags,
          };
          if (!fact || !same(fact, residual)) return null;
        }
      }
    }
    return out;
  }

  function inspect(ctx, value, premiseResolved, claimProp) {
    const snap = snapshotOf(value);
    const mode = validContext(ctx, snap);
    if (!mode || snap.version !== 2) return null;
    const n = ctx.N * ctx.N;
    const premise = resolvePremise(ctx, snap, premiseResolved?.ref, premiseResolved);
    if (!premise) return null;
    const claim = countProp(claimProp, n);
    if (!claim || claim.body.side !== 'max' || claim.body.value !== 0) return null;
    const component = componentAt(mode, ctx.N, snap.st, claim.body.cells[0]);
    if (!component || !sameCells(component.unknown, claim.body.cells)) return null;
    // A flagged component cannot be cleared: using its known mine together
    // with an overloaded lower bound would start from an inconsistent rule
    // state. Other components may contain flags; they do not block this one.
    if (component.flags.length) return null;
    if (!(component.all.length < premise.lowerBound)) return null;
    return {
      mode,
      premise,
      claim,
      component: component.all,
      unknown: component.unknown,
      flags: component.flags,
      componentSize: component.all.length,
      lowerBound: premise.lowerBound,
    };
  }

  function knownReads(snap) {
    return snap.st.flatMap((val, cell) =>
      val === UNKNOWN ? [] : [{ cell, val }]);
  }

  function check(ctx, value, request) {
    const snap = snapshotOf(value);
    const mode = validContext(ctx, snap);
    if (!mode || snap.version !== 2 || !plain(request)) return false;
    const { step, claims, premises } = request;
    if (!plain(step) || step.kind !== 'operator' || step.op !== OPERATOR ||
        !emptyArgs(step.args) || !Array.isArray(step.children) || step.children.length !== 0 ||
        !Array.isArray(step.premises) || step.premises.length !== 1 ||
        !Array.isArray(premises) || premises.length !== 1 ||
        !Array.isArray(step.claims) || !Array.isArray(claims) ||
        step.claims.length !== 1 || claims.length !== 1) return false;

    const rawClaim = step.claims[0], resolvedClaim = claims[0];
    if (!plain(rawClaim) || !plain(resolvedClaim) || rawClaim.id !== resolvedClaim.id ||
        !Number.isSafeInteger(rawClaim.id) || rawClaim.id < 1) return false;
    const claim = countProp(rawClaim.prop, ctx.N * ctx.N);
    const normalized = countProp(resolvedClaim.prop, ctx.N * ctx.N);
    if (!claim || !normalized || !same(claim, normalized) ||
        claim.body.side !== 'max' || claim.body.value !== 0) return false;

    const premise = resolvePremise(ctx, snap, step.premises[0], premises[0]);
    if (!premise) return false;
    const component = componentAt(mode, ctx.N, snap.st, claim.body.cells[0]);
    if (!component || !sameCells(component.unknown, claim.body.cells)) return false;
    if (component.flags.length) return false;
    if (!(component.all.length < premise.lowerBound)) return false;
    return { reads: knownReads(snap) };
  }

  function premiseCandidates(ctx, snap) {
    const out = [], seen = new Set();
    // Generator consumes already published visible count facts. Raw total
    // is accepted by the checker, while count.source materializes it in traces
    // so provenance and the source-validity rejection test remain explicit.
    for (const fact of snap.facts) {
      if (!fact || !['prop', 'bound'].includes(fact.kind)) continue;
      const parsed = factRecordBody(fact, ctx.N * ctx.N);
      if (!parsed || !['min', 'exact'].includes(parsed.body.side)) continue;
      const ref = { kind: fact.kind, scope: fact.scope, id: fact.id };
      const resolved = resolvePremise(ctx, snap, ref);
      if (!resolved) continue;
      const key = stable([ref, parsed.body]);
      if (seen.has(key)) continue;
      seen.add(key);
      out.push({
        ref, body: parsed.body, prop: parsed.prop,
        value: parsed.body.value, side: parsed.body.side,
        lowerBound: resolved.lowerBound,
      });
    }
    return out;
  }

  function candidates(ctx, value) {
    const snap = snapshotOf(value);
    const mode = validContext(ctx, snap);
    if (!mode || snap.version !== 2) return [];
    const premises = premiseCandidates(ctx, snap);
    if (!premises.length) return [];
    const n = ctx.N * ctx.N;
    const existing = new Set(snap.facts
      .filter(Boolean)
      .map(fact => factRecordBody(fact, n))
      .filter(Boolean)
      .map(parsed => stable(parsed.body)));
    const components = allComponents(mode, ctx.N, snap.st);
    const out = [];
    for (const component of components) {
      if (!component.unknown.length || component.flags.length) continue;
      const claim = { cells: component.unknown.slice(), side: 'max', value: 0 };
      if (existing.has(stable(claim))) continue;
      const usable = premises
        .filter(premise => premise.lowerBound > component.all.length)
        .sort((a, b) => b.lowerBound - a.lowerBound ||
          Number(b.side === 'exact') - Number(a.side === 'exact') ||
          a.ref.id - b.ref.id);
      if (!usable.length) continue;
      out.push({
        component,
        premise: usable[0],
        allPremises: usable.map(item => item.ref),
        prop: { theory: 'count', body: claim },
      });
    }
    return out;
  }

  function* generate(ctx, value, objective) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap) || snap.version !== 2) return;
    const current = snap.facts.filter(fact => fact.kind === 'prop' && fact.scope === snap.scope);
    const next = 1 + Math.max(0, ...current.map(fact => Number.isInteger(fact.id) ? fact.id : 0));
    const target = objective?.target?.cell;
    const items = candidates(ctx, snap);
    items.sort((a, b) => {
      const hit = item => Number(Number.isInteger(target) && item.component.unknown.includes(target));
      return hit(b) - hit(a) ||
        a.component.all.length - b.component.all.length ||
        a.component.unknown[0] - b.component.unknown[0];
    });
    for (const item of items) {
      yield {
        kind: 'operator',
        op: OPERATOR,
        premises: [item.premise.ref],
        args: {},
        claims: [{ id: next, prop: item.prop }],
        children: [],
      };
    }
  }

  const operator = Object.freeze({ check, generate });
  const operators = Object.freeze({ [OPERATOR]: operator });

  return Object.freeze({
    OPERATOR,
    ruleMode,
    neighborsFor,
    componentAt,
    allComponents,
    inspect,
    candidates,
    check,
    generate,
    operator,
    operators,
  });
});
