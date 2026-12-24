/*
 * One-cell bridge limit under [C].
 *
 * Universal proposition: let G be a group with at most two unknown mines,
 * and let x be an unknown cell of G. Remove the unknown cells of G, keep every
 * known mine, and treat every unknown cell outside G as traversable; this only
 * enlarges possible mine connections. If x has no neighbour in that relaxed
 * graph, then x can join the mine component only through another mine in G.
 * Since at most one such other mine exists, it must be adjacent to x and to
 * every relaxed component that contains a known mine. If the intersection of
 * those adjacency sets in G\{x} is empty, x is empty.
 *
 * The theorem is independent of board shape, group size, component count and
 * coordinates. The fixed bound two is essential: it leaves at most one other
 * G-cell to carry all connections. The checker computes the one relaxed graph,
 * its known-mine components, and the adjacency-set intersection directly; it
 * neither enumerates mine pairs nor runs a reachability search per partner.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintProofConnReachGroup = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const OPERATOR = 'bool.conn-single-connector-safe';
  const DISCOVERY_WORK = 512;
  const REMAINDER_WORK = 4096;
  const fields = (value, keys) => !!value && typeof value === 'object' &&
    !Array.isArray(value) && Object.keys(value).every(key => keys.includes(key));

  function adjacent(N, a, b) {
    return Math.max(Math.abs(Math.floor(a / N) - Math.floor(b / N)),
      Math.abs(a % N - b % N)) === 1;
  }

  function neighbors(N, cell) {
    const n = N * N, row = Math.floor(cell / N), col = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = row + dr, c = col + dc;
      if (r < 0 || r >= N || c < 0 || c >= N) continue;
      const next = r * N + c;
      if (next >= 0 && next < n) out.push(next);
    }
    return out;
  }

  function ordinary(ctx) {
    return !!ctx && ctx.conn === true && !ctx.multi && !ctx.liar && !ctx.wall &&
      !ctx.cancellation && !ctx.cross && !ctx.p && !ctx.e && !ctx.snake;
  }

  function validState(ctx, state) {
    return Number.isInteger(ctx?.N) && ctx.N > 0 &&
      state?.st?.length === ctx.N * ctx.N &&
      state.st.every(value => value === -1 || value === 0 || value === 1);
  }

  function countContent(value, n) {
    if (!fields(value, ['cells', 'side', 'value']) || !Array.isArray(value.cells) ||
        !value.cells.length ||
        value.cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n) ||
        (value.side !== 'exact' && value.side !== 'max') ||
        !Number.isInteger(value.value) || value.value < 0 || value.value > value.cells.length)
      return null;
    const cells = value.cells.slice().sort((a, b) => a - b);
    return new Set(cells).size === cells.length ? { cells, side: value.side, value: value.value } : null;
  }

  function premiseCount(premise, n) {
    if (!premise || premise.prop && premise.prop.theory !== 'count' ||
        !premise.fact || !fields(premise.fact, ['cells', 'side', 'value'])) return null;
    return countContent(premise.fact, n);
  }

  function relaxedComponents(N, open) {
    const seen = new Set(), blocks = [];
    for (const start of [...open].sort((a, b) => a - b)) {
      if (seen.has(start)) continue;
      const part = [], queue = [start];
      seen.add(start);
      for (let at = 0; at < queue.length; at++) {
        const cell = queue[at];
        part.push(cell);
        for (const next of neighbors(N, cell)) {
          if (!open.has(next) || seen.has(next)) continue;
          seen.add(next);
          queue.push(next);
        }
      }
      blocks.push(part.sort((a, b) => a - b));
    }
    return blocks;
  }

  /*
   * Independent checker. It trusts no path, connector witness, partner list or
   * expected value; adjacency, relaxed components and the set intersection are
   * all recomputed from ctx.N and the current state.
   */
  function check(ctx, state, { step, claims, premises }) {
    if (!ordinary(ctx) || !validState(ctx, state) || !fields(step?.args || {}, []) ||
        !Array.isArray(step?.children) || step.children.length !== 0 ||
        !Array.isArray(premises) || premises.length !== 1 ||
        !Array.isArray(claims) || claims.length !== 1) return false;
    const claim = claims[0].prop;
    if (claim?.theory !== 'bool' || !fields(claim.body, ['cell', 'val']) ||
        claim.body.val !== 0) return false;
    const target = claim.body.cell, n = state.st.length;
    if (!Number.isInteger(target) || target < 0 || target >= n || state.st[target] !== -1) return false;
    const fact = premiseCount(premises[0], n);
    if (!fact || !fact.cells.includes(target)) return false;

    const knownInGroup = fact.cells.filter(cell => state.st[cell] === 1).length;
    const group = fact.cells.filter(cell => state.st[cell] === -1);
    const groupSet = new Set(group);
    if (!groupSet.has(target)) return false;
    const budget = fact.value - knownInGroup;
    if (fact.side === 'exact' && (budget < 1 || budget > group.length)) return false;
    const upper = fact.side === 'max' ? Math.min(budget, group.length) : budget;
    if (!Number.isInteger(upper) || upper < 1 || upper > 2) return false;
    const otherAllowance = upper - 1;

    const knownMines = state.st.flatMap((value, cell) => value === 1 ? [cell] : []);
    if (!knownMines.length) return false;

    // Only unknown cells of G are removed. Every other unknown cell is opened
    // in addition to all known mines, which can only add possible connections.
    const open = new Set(state.st.flatMap((value, cell) =>
      value === 1 || value === -1 && !groupSet.has(cell) ? [cell] : []));
    if (neighbors(ctx.N, target).some(cell => open.has(cell))) return false;

    const knownBlocks = relaxedComponents(ctx.N, open)
      .filter(part => part.some(cell => state.st[cell] === 1));
    if (!knownBlocks.length) return false;

    // Adjacency sets in G\{target}. The intersection is computed directly;
    // there is no {target,y} enumeration and no BFS from target or from y.
    const nearTarget = new Set(group.filter(cell =>
      cell !== target && adjacent(ctx.N, target, cell)));
    const touchesAll = new Set(group.filter(cell => cell !== target));
    for (const block of knownBlocks) {
      const touches = new Set();
      for (const cell of group) {
        if (cell === target) continue;
        if (block.some(other => adjacent(ctx.N, cell, other))) touches.add(cell);
      }
      for (const cell of [...touchesAll]) if (!touches.has(cell)) touchesAll.delete(cell);
      if (!touchesAll.size) break;
    }
    const connectors = [...nearTarget].filter(cell => touchesAll.has(cell));
    if (otherAllowance >= 1 && connectors.length) return false;

    const reads = state.st.flatMap((value, cell) =>
      value === -1 ? [] : [{ cell, val: value }]).sort((a, b) => a.cell - b.cell);
    return { reads };
  }

  function refOf(fact) {
    return { kind: fact.kind, scope: fact.scope, id: fact.id };
  }

  function countFact(fact) {
    if (fact?.kind === 'bound') return fact.content || fact.bound;
    if (fact?.kind === 'prop' && fact.content?.theory === 'count') return fact.content.body;
    return null;
  }

  /*
   * Discovery scans published count facts and asks the same theorem whether
   * the requested safe target follows. The checker remains the sole authority.
   */
  function* generate(ctx, snapshot, objective) {
    const target = objective?.target;
    if (!ordinary(ctx) || !validState(ctx, { st: snapshot?.st }) ||
        !target || target.value !== 0 || snapshot.st[target.cell] !== -1) return;
    let work = DISCOVERY_WORK;
    for (const fact of snapshot.facts || []) {
      if (work-- <= 0) return;
      const body = countFact(fact);
      if (!body || body.side === 'min' || !body.cells?.includes(target.cell)) continue;
      const prop = { theory: 'bool', body: { cell: target.cell, val: 0 } };
      if ((snapshot.facts || []).some(item => item.kind === 'prop' &&
          JSON.stringify(item.content) === JSON.stringify(prop))) continue;
      const ref = refOf(fact);
      const premises = [{ ref, prop: { theory: 'count', body }, fact: body }];
      const claims = [{ id: 1, prop }];
      if (!check(ctx, snapshot, {
        step: { kind: 'operator', op: OPERATOR, args: {}, premises: [ref], claims, children: [] },
        claims, premises,
      })) continue;
      const next = 1 + Math.max(0, ...(snapshot.facts || [])
        .filter(item => item.kind === 'prop' && item.scope === snapshot.scope)
        .map(item => item.id));
      const step = {
        kind: 'operator', op: OPERATOR, premises: [ref], args: {},
        claims: [{ id: next, prop }], children: [],
      };
      yield { steps: [step], provider: 'composition', variant: OPERATOR };
    }

    // Existing mathematics only: whole exact count minus an exact subset.
    // Publish the relevant remainder alone, then let the ordinary queue
    // revisit this generator on the checked new state and propose the bool.
    // Both inputs must already be published in this scope; there is no source
    // macro, private propagation, group-size limit or bundled goal proof.
    const counts = (snapshot.facts || []).filter(fact =>
      fact.scope === snapshot.scope && countFact(fact)?.side === 'exact');
    const next = 1 + Math.max(0, ...(snapshot.facts || [])
      .filter(fact => fact.kind === 'prop' && fact.scope === snapshot.scope).map(fact => fact.id));
    const offered = new Set();
    let comparisons = REMAINDER_WORK;
    for (const whole of counts) for (const part of counts) {
      if (comparisons-- <= 0) return;
      if (whole === part) continue;
      const a = countFact(whole), b = countFact(part);
      if (!b.cells.every(cell => a.cells.includes(cell))) continue;
      const cells = a.cells.filter(cell => !b.cells.includes(cell));
      if (!cells.includes(target.cell)) continue;
      const body = { cells, side: 'exact', value: a.value - b.value };
      const normalized = countContent(body, snapshot.st.length);
      if (!normalized) continue;
      const remaining = normalized.value -
        normalized.cells.filter(cell => snapshot.st[cell] === 1).length;
      if (remaining < 1 || remaining > 2) continue;
      const key = JSON.stringify(normalized);
      if (offered.has(key) || (snapshot.facts || []).some(fact => {
        const published = countContent(countFact(fact), snapshot.st.length);
        return published && JSON.stringify(published) === key;
      })) continue;
      // The geometric check focuses discovery, while the public
      // count.remainder checker is the authority for the proposed count.
      const claims = [{ id: 1, prop: { theory: 'bool', body: { cell: target.cell, val: 0 } } }];
      if (!check(ctx, snapshot, {
        step: { args: {}, children: [] }, claims,
        premises: [{ prop: { theory: 'count', body: normalized }, fact: normalized }],
      })) continue;
      offered.add(key);
      yield {
        steps: [{
          kind: 'operator', op: 'count.remainder', args: {},
          premises: [refOf(whole), refOf(part)],
          claims: [{ id: next, prop: { theory: 'count', body: normalized } }], children: [],
        }],
        provider: 'composition', variant: 'conn-single-connector-remainder',
      };
    }
  }

  const operators = Object.freeze({
    [OPERATOR]: Object.freeze({ check, generate }),
  });
  const extension = Object.freeze({ operators });

  return Object.freeze({
    OPERATOR, check, generate, operators, extension,
    budgets: Object.freeze({ discovery: DISCOVERY_WORK, remainders: REMAINDER_WORK }),
  });
});
