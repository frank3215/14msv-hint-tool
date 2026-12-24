/* [D] unique viable partner: an unknown mine X entails its only unblocked neighbour Y. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.HintProofDominoImplication = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const OPERATOR = 'bool.domino-partner-implication';
  const UNKNOWN = -1;
  const MINE = 1;

  function orthNeighbors(N, cell) {
    const r = Math.floor(cell / N), c = cell % N, out = [];
    if (r > 0) out.push(cell - N);
    if (r + 1 < N) out.push(cell + N);
    if (c > 0) out.push(cell - 1);
    if (c + 1 < N) out.push(cell + 1);
    return out;
  }

  function cellsOf(value) {
    const cells = value && typeof value === 'object' && 'st' in value ? value.st : value;
    return cells && (Array.isArray(cells) || ArrayBuffer.isView(cells)) ? cells : null;
  }

  function snapshotOf(value, facts = []) {
    if (value && typeof value === 'object' && 'st' in value)
      return {
        st: cellsOf(value),
        facts: Array.isArray(value.facts) ? value.facts : facts,
        scope: value.scope,
        version: value.version,
      };
    return { st: cellsOf(value), facts, scope: 'root' };
  }

  function validBoard(ctx, cells) {
    if (!ctx || ctx.domino !== true || !Number.isInteger(ctx.N) || ctx.N < 1) return false;
    if (!cells || cells.length !== ctx.N * ctx.N) return false;
    return Array.from(cells).every(v => v === UNKNOWN || v === 0 || v === MINE);
  }

  function aloneProp(x, y) {
    return {
      theory: 'implication',
      body: { when: { cell: x, val: 1 }, then: { cell: y, val: 1 } },
    };
  }

  function claimedPair(prop) {
    const p = prop?.prop || prop;
    if (!p || p.theory !== 'implication' || !p.body || typeof p.body !== 'object') return null;
    const when = p.body.when, then = p.body.then;
    if (!when || !then || when.val !== 1 || then.val !== 1) return null;
    if (!Number.isInteger(when.cell) || !Number.isInteger(then.cell)) return null;
    return { x: when.cell, y: then.cell };
  }

  function readCells(cells, list) {
    return [...new Set(list)].filter(c => Number.isInteger(c) && c >= 0 && c < cells.length)
      .filter(cell => cells[cell] !== UNKNOWN)
      .sort((a, b) => a - b).map(cell => ({ cell, val: cells[cell] }));
  }

  // Independent source analysis shared by the checker and candidate generator.
  // No clue value, total, or certificate-supplied candidate list is consulted.
  function analyzeSource(ctx, value, x) {
    const snap = snapshotOf(value), cells = snap.st;
    if (!validBoard(ctx, cells) || !Number.isInteger(x) || x < 0 || x >= cells.length ||
        cells[x] !== UNKNOWN) return null;

    const neighbors = orthNeighbors(ctx.N, x).sort((a, b) => a - b);
    // A known mine next to X can already be X's partner. In that case the
    // claimed unique unknown partner is not forced, so this atom does not apply.
    if (neighbors.some(c => cells[c] === MINE)) return null;

    const raw = neighbors.filter(c => cells[c] === UNKNOWN);
    if (!raw.length) return null;

    const blocked = [], viable = [];
    for (const candidate of raw) {
      const blockers = orthNeighbors(ctx.N, candidate)
        .filter(other => other !== x && cells[other] === MINE)
        .sort((a, b) => a - b);
      if (blockers.length) blocked.push({ cell: candidate, blockers });
      else viable.push(candidate);
    }
    if (viable.length !== 1) return null;

    const y = viable[0];
    const support = [x, y, ...neighbors, ...blocked.flatMap(item => item.blockers)];
    return {
      when: { cell: x, val: 1 },
      then: { cell: y, val: 1 },
      raw,
      blocked,
      viable: viable.slice(),
      reads: readCells(cells, support),
    };
  }

  function inspect(ctx, value, prop) {
    const pair = claimedPair(prop);
    if (!pair || pair.x === pair.y) return null;
    const analyzed = analyzeSource(ctx, value, pair.x);
    return analyzed && analyzed.then.cell === pair.y ? analyzed : null;
  }

  function candidates(ctx, value) {
    const snap = snapshotOf(value), cells = snap.st;
    if (!validBoard(ctx, cells)) return [];
    const out = [];
    for (let x = 0; x < cells.length; x++) {
      if (cells[x] !== UNKNOWN) continue;
      const info = analyzeSource(ctx, snap, x);
      if (info) out.push(info);
    }
    return out;
  }

  function propKey(prop) {
    if (prop?.theory !== 'implication') return '';
    const { when, then } = prop.body || {};
    return JSON.stringify([when?.cell, when?.val, then?.cell, then?.val]);
  }

  function nextPropId(snap) {
    return 1 + Math.max(0, ...(snap.facts || [])
      .filter(f => f?.kind === 'prop' && f.scope === (snap.scope ?? 'root'))
      .map(f => Number.isInteger(f.id) ? f.id : 0));
  }

  function emptyArgs(step) {
    const args = step?.args;
    return !!args && typeof args === 'object' && !Array.isArray(args) && Object.keys(args).length === 0;
  }

  function check(ctx, value, request) {
    if (!request || !Array.isArray(request.premises) || request.premises.length !== 0 ||
        !Array.isArray(request.claims) || request.claims.length !== 1 || !emptyArgs(request.step))
      return false;
    const info = inspect(ctx, value, request.claims[0].prop);
    return info ? { reads: info.reads } : false;
  }

  function* generate(ctx, value, objective) {
    void objective;
    const snap = snapshotOf(value);
    if (snap && snap.version === 1) return;
    if (!validBoard(ctx, snap.st)) return;
    const scope = snap.scope ?? 'root';
    const known = new Set((snap.facts || [])
      .filter(f => f?.kind === 'prop' && (f.scope ?? scope) === scope)
      .map(f => propKey(f.content)));
    const id = nextPropId(snap);
    for (const item of candidates(ctx, snap)) {
      const prop = aloneProp(item.when.cell, item.then.cell);
      if (known.has(propKey(prop))) continue;
      yield {
        kind: 'operator',
        op: OPERATOR,
        premises: [],
        args: {},
        claims: [{ id, prop }],
        children: [],
      };
    }
  }

  const operator = Object.freeze({ check, generate });
  const operators = Object.freeze({ [OPERATOR]: operator });

  return Object.freeze({
    OPERATOR,
    proposition: aloneProp,
    inspect,
    candidates,
    check,
    generate,
    operator,
    operators,
  });
});
