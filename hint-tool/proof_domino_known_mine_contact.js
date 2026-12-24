/* [D] at-most-one pair from contact with a known mine.
 *
 * Under [D], suppose A and B are orthogonally adjacent unknown cells and A
 * also touches a known mine M other than B. If A and B were both mines, A
 * would have both M and B as orthogonal mine neighbours, violating the rule
 * that every mine has exactly one orthogonal mine neighbour. Therefore
 * {A, B} contains at most one mine.
 *
 * The atom reads only the current board state and the [D] switch. It does not
 * read any clue value, total, or previously selected proof goal.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'));
  else root.HintProofDominoKnownMineContact =
    factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const OPERATOR = 'count.domino-known-mine-contact-cap';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const emptyArgs = args => plain(args) && Object.keys(args).length === 0;
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, i) => cell === b[i]);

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

  function countPairClaim(ctx, prop) {
    if (!plain(prop) || prop.theory !== 'count' || !plain(prop.body)) return null;
    const body = prop.body;
    if (Object.keys(body).some(key => !['cells', 'side', 'value'].includes(key))) return null;
    if (body.side !== 'max' || body.value !== 1 || !Array.isArray(body.cells) ||
        body.cells.length !== 2 || new Set(body.cells).size !== 2) return null;
    const cells = sorted(body.cells);
    const n = ctx.N * ctx.N;
    if (!cells.every(cell => Number.isInteger(cell) && cell >= 0 && cell < n)) return null;
    if (!neighborCells(ctx, cells[0]).includes(cells[1])) return null;
    return { cells };
  }

  // Find a known mine M touching one endpoint without being the other endpoint.
  // Recompute from the board state; no candidate-supplied witness is trusted.
  function contactWitness(ctx, snap, cells) {
    const pair = sorted(cells);
    const [a, b] = pair;
    if (snap.st[a] !== UNKNOWN || snap.st[b] !== UNKNOWN) return null;
    const support = sorted([...new Set([...neighborCells(ctx, a), ...neighborCells(ctx, b)])]);
    for (const endpoint of pair) {
      const other = endpoint === a ? b : a;
      for (const mine of neighborCells(ctx, endpoint)) {
        if (mine !== other && snap.st[mine] === MINE)
          return { pair, endpoint, other, mine, support };
      }
    }
    return null;
  }

  function knownReads(snap, support) {
    return sorted([...new Set(support)]).filter(cell => snap.st[cell] !== UNKNOWN)
      .map(cell => ({ cell, val: snap.st[cell] }));
  }

  function inspect(ctx, value, prop) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap)) return null;
    const claim = countPairClaim(ctx, prop);
    if (!claim) return null;
    const witness = contactWitness(ctx, snap, claim.cells);
    if (!witness) return null;
    return {
      cells: witness.pair,
      endpoint: witness.endpoint,
      other: witness.other,
      mine: witness.mine,
      support: witness.support,
      reads: knownReads(snap, witness.support),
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
    const out = [], seen = new Set();
    for (let a = 0; a < snap.st.length; a++) {
      if (snap.st[a] !== UNKNOWN) continue;
      for (const b of neighborCells(ctx, a)) {
        if (b <= a || snap.st[b] !== UNKNOWN) continue;
        const witness = contactWitness(ctx, snap, [a, b]);
        if (!witness) continue;
        const body = { cells: [a, b], side: 'max', value: 1 };
        const key = body.cells.join(',');
        if (hasCount(body) || seen.has(key)) continue;
        seen.add(key);
        out.push({
          cells: body.cells,
          prop: { theory: 'count', body },
          witness,
          reads: knownReads(snap, witness.support),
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
    if (!Array.isArray(step.premises) || step.premises.length !== 0 ||
        !Array.isArray(premises) || premises.length !== 0) return false;
    if (!Array.isArray(step.claims) || !Array.isArray(claims) ||
        step.claims.length !== 1 || claims.length !== 1) return false;

    const raw = step.claims[0], resolved = claims[0];
    const rawClaim = countPairClaim(ctx, raw?.prop);
    const claim = countPairClaim(ctx, resolved?.prop);
    if (!rawClaim || !claim || raw?.id !== resolved?.id ||
        !sameCells(rawClaim.cells, claim.cells)) return false;
    const witness = contactWitness(ctx, snap, rawClaim.cells);
    if (!witness) return false;
    return { reads: knownReads(snap, witness.support) };
  }

  function* generate(ctx, value, objective) {
    const snap = snapshotOf(value);
    if (!validContext(ctx, snap) || snap.version !== 2) return;
    const current = snap.facts.filter(fact => fact.kind === 'prop' &&
      fact.scope === snap.scope);
    const next = 1 + Math.max(0, ...current.map(fact => Number.isInteger(fact.id) ? fact.id : 0));
    const wanted = objective?.target?.cell;
    const items = candidates(ctx, snap);
    items.sort((a, b) => {
      const score = item => Number(item.cells.includes(wanted) || item.witness.mine === wanted);
      return score(b) - score(a) || a.cells[0] - b.cells[0] || a.cells[1] - b.cells[1];
    });
    for (const item of items) {
      yield {
        kind: 'operator',
        op: OPERATOR,
        premises: [],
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
