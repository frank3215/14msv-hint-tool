/* [D] partner exclusion from a published mine-to-mine implication.
 *
 * Under [D], suppose an already checked implication says X mine => Y mine,
 * and X, Y are orthogonally adjacent. Whenever X is a mine, Y is therefore
 * also a mine and X/Y are each other's unique partner. Any other orthogonal
 * neighbour Z of either endpoint then cannot be a mine. Equivalently,
 * {X, Z} contains at most one mine.
 *
 * The atom consumes the published implication as its only premise. It never
 * re-derives how that implication was found and never reads a clue value.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'));
  else root.HintProofDominoPartnerExclusion =
    factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const OPERATOR = 'count.domino-partner-exclusion';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const emptyArgs = args => plain(args) && Object.keys(args).length === 0;
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, i) => cell === b[i]);
  const stable = value => value === null || typeof value !== 'object'
    ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const sameValue = (a, b) => stable(a) === stable(b);
  const refOf = fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id });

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

  function validContext(ctx, snap) {
    return !!ctx && ctx.domino === true && Number.isInteger(ctx.N) && ctx.N >= 1 &&
      snap && Array.isArray(snap.st) && snap.st.length === ctx.N * ctx.N &&
      snap.st.every(value => value === UNKNOWN || value === SAFE || value === MINE);
  }

  function neighborCells(ctx, cell) {
    return E.orthNeighbors(ctx.N, cell).slice().sort((a, b) => a - b);
  }

  function implicationBody(prop) {
    if (!plain(prop) || prop.theory !== 'implication' || !plain(prop.body)) return null;
    const when = prop.body.when, then = prop.body.then;
    if (!plain(when) || !plain(then) || when.val !== MINE || then.val !== MINE) return null;
    return { when: { cell: when.cell, val: when.val }, then: { cell: then.cell, val: then.val } };
  }

  function pairOf(ctx, body) {
    if (!body) return null;
    const x = body.when.cell, y = body.then.cell, n = ctx.N * ctx.N;
    if (!Number.isInteger(x) || !Number.isInteger(y) || x < 0 || y < 0 ||
        x >= n || y >= n || x === y) return null;
    if (!neighborCells(ctx, x).includes(y)) return null;
    return { x, y };
  }

  // Every cell outside {X,Y} orthogonally adjacent to either endpoint.
  function excludedNeighbors(ctx, pair) {
    const { x, y } = pair;
    return sorted([...new Set([...neighborCells(ctx, x), ...neighborCells(ctx, y)])]
      .filter(cell => cell !== x && cell !== y));
  }

  function publishedPremise(snap, premise) {
    if (!plain(premise) || !plain(premise.ref) || !plain(premise.prop)) return null;
    const ref = premise.ref;
    if (Object.keys(ref).some(key => !['kind', 'scope', 'id'].includes(key))) return null;
    if (typeof ref.scope !== 'string' || !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
    const kind = ref.kind === undefined ? 'prop' : ref.kind;
    if (kind !== 'prop') return null;
    // Scopes can differ: checked facts imported from an ancestor remain visible
    // in the current snapshot. Match the actual published (kind, scope, id).
    const fact = snap.facts.find(item => item && (item.kind || 'prop') === 'prop' &&
      item.scope === ref.scope && item.id === ref.id);
    if (!fact || fact.kind !== 'prop') return null;
    const stored = fact.content;
    if (!implicationBody(stored)) return null;
    if (!sameValue(premise.prop, stored)) return null;
    return { ref: { kind: 'prop', scope: ref.scope, id: ref.id }, fact, prop: stored };
  }

  function countPairClaim(ctx, pair, prop) {
    if (!plain(prop) || prop.theory !== 'count' || !plain(prop.body)) return null;
    const body = prop.body;
    if (Object.keys(body).some(key => !['cells', 'side', 'value'].includes(key))) return null;
    if (body.side !== 'max' || body.value !== 1 || !Array.isArray(body.cells) ||
        body.cells.length !== 2 || new Set(body.cells).size !== 2) return null;
    const cells = sorted(body.cells);
    if (!cells.every(cell => Number.isInteger(cell) && cell >= 0 && cell < ctx.N * ctx.N)) return null;
    if (!cells.includes(pair.x)) return null;
    const other = cells.find(cell => cell !== pair.x);
    if (!excludedNeighbors(ctx, pair).includes(other)) return null;
    return { cells, other };
  }

  function knownReads(snap, cells) {
    return sorted([...new Set(cells)]).filter(cell => snap.st[cell] !== UNKNOWN)
      .map(cell => ({ cell, val: snap.st[cell] }));
  }

  function inspect(ctx, value, prop) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap)) return null;
    const body = implicationBody(prop);
    const pair = pairOf(ctx, body);
    if (!pair) return null;
    const support = [pair.x, pair.y, ...excludedNeighbors(ctx, pair)];
    return { pair, body, support, reads: knownReads(snap, support) };
  }

  function analyzePremise(ctx, value, premise) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap)) return null;
    const published = publishedPremise(snap, premise);
    if (!published) return null;
    const body = implicationBody(published.prop);
    const pair = pairOf(ctx, body);
    if (!pair) return null;
    return {
      pair, body, premise: published, excluded: excludedNeighbors(ctx, pair),
      snap,
    };
  }

  function candidates(ctx, value) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap) || snap.version !== 2) return [];
    const countBodies = snap.facts.flatMap(fact => {
      if (fact?.kind === 'prop' && fact.content?.theory === 'count')
        return [fact.content.body];
      if (fact?.kind === 'bound')
        return [fact.content || fact.bound];
      return [];
    }).filter(plain);
    const hasCount = body => countBodies.some(candidate =>
      candidate.side === body.side && candidate.value === body.value &&
      Array.isArray(candidate.cells) &&
      sameCells(sorted(candidate.cells), body.cells));
    const out = [];
    const seenCounts = new Set();
    for (const fact of snap.facts) {
      if (!fact || (fact.kind || 'prop') !== 'prop') continue;
      const body = implicationBody(fact.content);
      const pair = pairOf(ctx, body);
      if (!pair || snap.st[pair.x] !== UNKNOWN || snap.st[pair.y] !== UNKNOWN) continue;
      for (const other of excludedNeighbors(ctx, pair)) {
        if (snap.st[other] !== UNKNOWN) continue;
        const count = { cells: sorted([pair.x, other]), side: 'max', value: 1 };
        const key = count.cells.join(',');
        if (hasCount(count) || seenCounts.has(key)) continue;
        seenCounts.add(key);
        out.push({
          premise: refOf(fact), pair, body, other,
          prop: { theory: 'count', body: count },
          reads: knownReads(snap, [pair.x, pair.y, ...excludedNeighbors(ctx, pair)]),
        });
      }
    }
    return out;
  }

  function check(ctx, value, request) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap) || snap.version !== 2 || !plain(request)) return false;
    const { step, claims, premises } = request;
    if (!plain(step) || step.kind !== 'operator' || step.op !== OPERATOR ||
        !emptyArgs(step.args) || !Array.isArray(step.children) || step.children.length !== 0) return false;
    if (!Array.isArray(step.premises) || step.premises.length !== 1 ||
        !Array.isArray(premises) || premises.length !== 1 ||
        !Array.isArray(step.claims) || !Array.isArray(claims) ||
        step.claims.length !== 1 || claims.length !== 1) return false;

    const info = analyzePremise(ctx, snap, premises[0]);
    if (!info) return false;
    const rawRef = step.premises[0];
    if (!plain(rawRef) || (rawRef.kind || 'prop') !== 'prop' ||
        rawRef.scope !== info.premise.ref.scope || rawRef.id !== info.premise.ref.id) return false;

    const raw = step.claims[0], resolved = claims[0];
    const rawClaim = countPairClaim(ctx, info.pair, raw?.prop);
    const claim = countPairClaim(ctx, info.pair, resolved?.prop);
    if (!rawClaim || !claim || raw?.id !== resolved?.id ||
        !sameCells(rawClaim.cells, claim.cells)) return false;
    const support = [info.pair.x, info.pair.y, ...info.excluded];
    return { reads: knownReads(snap, support) };
  }

  function* generate(ctx, value, objective) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap) || snap.version !== 2) return;
    const current = snap.facts.filter(fact => fact.kind === 'prop' &&
      fact.scope === snap.scope);
    const next = 1 + Math.max(0, ...current.map(fact => Number.isInteger(fact.id) ? fact.id : 0));
    const wanted = objective?.target?.cell;
    const items = candidates(ctx, snap);
    items.sort((a, b) =>
      Number(b.pair.x === wanted || b.other === wanted) -
      Number(a.pair.x === wanted || a.other === wanted));
    for (const item of items) {
      yield {
        kind: 'operator',
        op: OPERATOR,
        premises: [item.premise],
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
    inspect,
    candidates,
    check,
    generate,
    operator,
    operators,
  });
});
