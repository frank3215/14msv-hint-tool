/* [D]/[S] partner cover from current validated count facts. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintProofDominoPartnerCover = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const OPERATOR = 'bool.domino-partner-cover-safe';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const emptyArgs = args => plain(args) && Object.keys(args).length === 0;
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

  function validBoard(ctx, cells) {
    if (!ctx || (ctx.domino !== true && ctx.snake !== true) ||
        !Number.isSafeInteger(ctx.N) || ctx.N < 1 || !cells) return false;
    return cells.length === ctx.N * ctx.N &&
      cells.every(value => value === UNKNOWN || value === SAFE || value === MINE);
  }

  function sortedCells(value, n) {
    if (!value || !(Array.isArray(value) || ArrayBuffer.isView(value))) return null;
    const cells = Array.from(value);
    if (!cells.length || cells.some(cell => !Number.isSafeInteger(cell) || cell < 0 || cell >= n) ||
        new Set(cells).size !== cells.length) return null;
    return cells.sort((a, b) => a - b);
  }

  function countFromFact(fact, n) {
    if (!plain(fact) || !Number.isSafeInteger(fact.id) || fact.id < 1 ||
        typeof fact.scope !== 'string' || (!plain(fact.content) && !plain(fact.bound))) return null;
    let body;
    if (fact.kind === 'bound') {
      body = plain(fact.content) ? fact.content : fact.bound;
    } else if (fact.kind === 'prop') {
      const content = fact.content;
      if (!plain(content) || content.theory !== 'count' ||
          Object.keys(content).some(key => key !== 'theory' && key !== 'body') ||
          !plain(content.body)) return null;
      body = content.body;
    } else return null;
    if (!plain(body) || Object.keys(body).some(key => !['cells', 'side', 'value'].includes(key)) ||
        (body.side !== 'exact' && body.side !== 'max') ||
        !Number.isSafeInteger(body.value) || body.value < 0) return null;
    const cells = sortedCells(body.cells, n);
    if (!cells || body.value > cells.length) return null;
    return {
      ref: { kind: fact.kind, scope: fact.scope, id: fact.id },
      cells,
      side: body.side,
      value: body.value,
    };
  }

  function countSource(f, snap) {
    if (!f || f.scope !== snap.scope) return null;
    const count = countFromFact(f, snap.st.length);
    if (!count) return null;
    let known = 0;
    for (const cell of count.cells) if (snap.st[cell] === MINE) known++;
    const remaining = count.value - known;
    if (remaining < 0 || remaining > 1) return null;
    return { ...count, known, remaining, cellSet: new Set(count.cells) };
  }

  function currentSources(snap) {
    const sources = [];
    for (const fact of snap.facts) {
      const source = countSource(fact, snap);
      if (source) sources.push(source);
    }
    return sources;
  }

  function geometry(ctx, snap, target) {
    if (!validBoard(ctx, snap.st) || !Number.isSafeInteger(target) ||
        target < 0 || target >= snap.st.length || snap.st[target] !== UNKNOWN) return null;
    const orth = E.orthNeighbors(ctx.N, target).slice().sort((a, b) => a - b);
    if (orth.some(cell => snap.st[cell] === MINE)) return null;
    const partners = orth.filter(cell => snap.st[cell] === UNKNOWN);
    // The atom explains partner candidates by the cited count facts; the
    // separate no-partner rule owns an isolated target with no candidates.
    if (!partners.length) return null;
    return { target, orth, partners };
  }

  function cover(shape, sources) {
    const covers = [], used = new Map();
    for (const partner of shape.partners) {
      const source = sources.find(item =>
        item.cellSet.has(shape.target) && item.cellSet.has(partner));
      if (!source) return null;
      covers.push({ partner, source });
      const key = JSON.stringify(source.ref);
      if (!used.has(key)) used.set(key, source);
    }
    return { covers, sources: [...used.values()] };
  }

  function knownReads(shape, sources, st) {
    const cells = new Set([shape.target, ...shape.orth]);
    for (const source of sources) for (const cell of source.cells) cells.add(cell);
    return [...cells].filter(cell => st[cell] !== UNKNOWN).sort((a, b) => a - b)
      .map(cell => ({ cell, val: st[cell] }));
  }

  function canonicalRef(ref, scope) {
    if (!plain(ref)) return null;
    const kind = ref.kind === undefined ? 'prop' : ref.kind;
    if (kind !== 'bound' && kind !== 'prop') return null;
    if (Object.keys(ref).some(key => !['kind', 'scope', 'id'].includes(key))) return null;
    if (ref.scope !== scope || !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
    return { kind, scope: ref.scope, id: ref.id };
  }

  function sameRef(a, b) {
    return !!a && !!b && a.kind === b.kind && a.scope === b.scope && a.id === b.id;
  }

  function sameCount(a, b) {
    return plain(a) && plain(b) &&
      (a.side === 'exact' || a.side === 'max') && a.side === b.side &&
      a.value === b.value && Array.isArray(a.cells) && Array.isArray(b.cells) &&
      sameCells(a.cells.slice().sort((x, y) => x - y), b.cells.slice().sort((x, y) => x - y));
  }

  function resolvedMatches(premise, source, scope) {
    if (!plain(premise)) return false;
    if (!sameRef(canonicalRef(premise.ref, scope), source.ref) ||
        !sameCount(premise.fact, source) ||
        !plain(premise.prop) || premise.prop.theory !== 'count' ||
        !sameCount(premise.prop.body, source)) return false;
    return true;
  }

  function actualSource(snap, ref) {
    const canonical = canonicalRef(ref, snap.scope);
    if (!canonical) return null;
    const fact = snap.facts.find(item => item && item.kind === canonical.kind &&
      item.scope === canonical.scope && item.id === canonical.id);
    return fact ? countSource(fact, snap) : null;
  }

  function boolClaim(value) {
    const prop = value && plain(value) && value.prop !== undefined ? value.prop : value;
    if (!plain(prop) || prop.theory !== 'bool' || !plain(prop.body) ||
        Object.keys(prop.body).some(key => key !== 'cell' && key !== 'val')) return null;
    const { cell, val } = prop.body;
    return Number.isSafeInteger(cell) && cell >= 0 && (val === SAFE || val === MINE) ? { cell, val } : null;
  }

  function inspect(ctx, value, prop) {
    const snap = snapshotOf(value);
    if (!snap || snap.version !== 2 || !validBoard(ctx, snap.st)) return null;
    const claim = boolClaim(prop);
    if (!claim || claim.val !== SAFE) return null;
    const shape = geometry(ctx, snap, claim.cell);
    if (!shape) return null;
    const covered = cover(shape, currentSources(snap));
    return covered ? { ...shape, sources: covered.sources, covers: covered.covers,
      reads: knownReads(shape, covered.sources, snap.st) } : null;
  }

  function candidates(ctx, value) {
    const snap = snapshotOf(value);
    if (!snap || snap.version !== 2 || !validBoard(ctx, snap.st)) return [];
    const sources = currentSources(snap), out = [];
    for (let target = 0; target < snap.st.length; target++) {
      const shape = geometry(ctx, snap, target);
      if (!shape) continue;
      const covered = cover(shape, sources);
      if (covered) out.push({ ...shape, sources: covered.sources, covers: covered.covers,
        reads: knownReads(shape, covered.sources, snap.st) });
    }
    return out;
  }

  function check(ctx, value, request) {
    const snap = snapshotOf(value);
    if (!snap || snap.version !== 2 || !validBoard(ctx, snap.st) || !plain(request)) return false;
    const { step, claims, premises } = request;
    if (!plain(step) || step.kind !== 'operator' || step.op !== OPERATOR ||
        !emptyArgs(step.args) || !Array.isArray(step.children) || step.children.length !== 0) return false;
    if (!Array.isArray(step.claims) || step.claims.length !== 1 ||
        !Array.isArray(claims) || claims.length !== 1) return false;
    const rawClaim = boolClaim(step.claims[0]), resolvedClaim = boolClaim(claims[0]);
    if (!rawClaim || !resolvedClaim || rawClaim.cell !== resolvedClaim.cell ||
        rawClaim.val !== resolvedClaim.val || rawClaim.val !== SAFE) return false;

    const shape = geometry(ctx, snap, rawClaim.cell);
    if (!shape || !Array.isArray(step.premises) || !step.premises.length ||
        !Array.isArray(premises) || premises.length !== step.premises.length) return false;
    const sources = [];
    for (let i = 0; i < step.premises.length; i++) {
      const source = actualSource(snap, step.premises[i]);
      if (!source || !resolvedMatches(premises[i], source, snap.scope)) return false;
      sources.push(source);
    }
    const covered = cover(shape, sources);
    return covered ? { reads: knownReads(shape, sources, snap.st) } : false;
  }

  function* generate(ctx, value, objective) {
    const snap = snapshotOf(value);
    if (!snap || snap.version !== 2 || !validBoard(ctx, snap.st)) return;
    const id = 1 + Math.max(0, ...snap.facts.filter(fact =>
      fact && fact.kind === 'prop' && fact.scope === snap.scope &&
      Number.isSafeInteger(fact.id)).map(fact => fact.id));
    const items = candidates(ctx, snap);
    const wanted = objective?.type === 'goal' ? objective.target?.cell : null;
    const ordered = Number.isInteger(wanted)
      ? [...items.filter(item => item.target === wanted), ...items.filter(item => item.target !== wanted)]
      : items;
    for (const item of ordered) {
      yield {
        kind: 'operator',
        op: OPERATOR,
        premises: item.sources.map(source => ({ ...source.ref })),
        args: {},
        claims: [{ id, prop: { theory: 'bool', body: { cell: item.target, val: SAFE } } }],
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
