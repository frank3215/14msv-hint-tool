/* [B] equal-line floor from a published count lower bound.
 *
 * In [B], every row and every column contains the same number k of mines.
 * If a published count fact says that a cell group D contains at least b
 * mines, and D is completely covered by m >= 2 pairwise disjoint board
 * lines of one orientation, then m lines together contain m*k >= b mines.
 * Hence every board line contains k >= ceil(b/m) mines.
 *
 * The atom consumes one actually published count premise, recomputes the
 * covering lines and the conclusion from the live board state, and reads no
 * total, clue value, or rule other than [B]. Sizes, line counts, and b are
 * variable; there is no acceptance limit.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory();
  else root.HintProofBalanceEqualLineFloor = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const OPERATOR = 'b.equal-line-floor';
  const UNKNOWN = -1;
  const SAFE = 0;
  const MINE = 1;
  const MIXED_RULES = Object.freeze([
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'domino', 'quad', 'triple', 'conn', 'outside',
  ]);

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const exactKeys = (value, keys) => plain(value) &&
    Object.keys(value).length === keys.length &&
    Object.keys(value).every(key => keys.includes(key));
  const sortedCells = cells => cells.slice().sort((a, b) => a - b);
  const stable = value => value === null || typeof value !== 'object'
    ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const same = (a, b) => stable(a) === stable(b);
  const refOf = fact => ({ kind: fact.kind || 'prop', scope: fact.scope, id: fact.id });

  function cellsOf(value) {
    const cells = value && typeof value === 'object' && 'st' in value ? value.st : value;
    return cells && (Array.isArray(cells) || ArrayBuffer.isView(cells))
      ? Array.from(cells) : null;
  }

  function snapshotOf(value, facts = []) {
    const cells = cellsOf(value);
    if (!cells || !Array.isArray(facts)) return null;
    if (value && plain(value) && 'facts' in value && !Array.isArray(value.facts)) return null;
    return {
      st: cells,
      facts: plain(value) && Array.isArray(value.facts) ? value.facts : facts,
      scope: plain(value) && typeof value.scope === 'string' ? value.scope : 'root',
      version: plain(value) && value.version !== undefined ? value.version : 2,
    };
  }

  function guard(ctx) {
    return !!ctx && ctx.balance === true && Number.isInteger(ctx.N) &&
      ctx.N >= 1 && Number.isSafeInteger(ctx.N * ctx.N) &&
      !MIXED_RULES.some(flag => ctx[flag] === true);
  }

  function validSnapshot(ctx, snap) {
    return guard(ctx) && !!snap && snap.version === 2 &&
      Array.isArray(snap.st) && snap.st.length === ctx.N * ctx.N &&
      snap.st.every(value => value === UNKNOWN || value === SAFE || value === MINE) &&
      Array.isArray(snap.facts);
  }

  function lineCells(N, kind, index) {
    const cells = [];
    for (let i = 0; i < N; i++)
      cells.push(kind === 'row' ? index * N + i : i * N + index);
    return cells;
  }

  function lineSpec(N, line) {
    if (!exactKeys(line, ['kind', 'index']) ||
        !['row', 'column'].includes(line.kind) ||
        !Number.isInteger(line.index) || line.index < 0 || line.index >= N) return null;
    return { kind: line.kind, index: line.index, cells: lineCells(N, line.kind, line.index) };
  }

  function countBody(body, n, lowerOnly = false) {
    const sides = lowerOnly ? ['min', 'exact'] : ['min', 'max', 'exact'];
    if (!exactKeys(body, ['cells', 'side', 'value']) || !Array.isArray(body.cells) ||
        body.cells.length < 1 || body.cells.length > n ||
        !body.cells.every((cell, i) => Number.isInteger(cell) && cell >= 0 && cell < n &&
          (!i || body.cells[i - 1] < cell)) ||
        !sides.includes(body.side) || !Number.isInteger(body.value) ||
        body.value < 0 || body.value > body.cells.length) return null;
    return { cells: body.cells.slice(), side: body.side, value: body.value };
  }

  function factCountBody(fact, n, lowerOnly = false) {
    if (!plain(fact) || !Number.isInteger(fact.id) || fact.id < 1 ||
        typeof fact.scope !== 'string' || !fact.scope.length) return null;
    const kind = fact.kind || 'prop';
    if (kind === 'prop') {
      if (!exactKeys(fact.content, ['theory', 'body']) ||
          fact.content.theory !== 'count') return null;
      return countBody(fact.content.body, n, lowerOnly);
    }
    if (kind === 'bound') {
      const body = exactKeys(fact.content, ['cells', 'side', 'value'])
        ? fact.content : exactKeys(fact.bound, ['cells', 'side', 'value'])
          ? fact.bound : null;
      return countBody(body, n, lowerOnly);
    }
    return null;
  }

  function countProp(body) {
    return { theory: 'count', body: {
      cells: body.cells.slice(), side: body.side, value: body.value,
    } };
  }

  function countContentKey(body) {
    return stable(['count', body.cells, body.side, body.value]);
  }

  function publishedCounts(snap, lowerOnly = false) {
    const out = [];
    for (const fact of snap.facts) {
      const body = factCountBody(fact, snap.st.length, lowerOnly);
      if (body) out.push({ fact, ref: refOf(fact), body });
    }
    return out;
  }

  function publishedPremise(snap, premise) {
    if (!plain(premise) || !exactKeys(premise.ref || {}, ['kind', 'scope', 'id']) ||
        !plain(premise.prop)) return null;
    const ref = premise.ref;
    if (!['prop', 'bound'].includes(ref.kind) || typeof ref.scope !== 'string' ||
        !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
    const fact = snap.facts.find(item => item && (item.kind || 'prop') === ref.kind &&
      item.scope === ref.scope && item.id === ref.id);
    if (!fact) return null;
    const body = factCountBody(fact, snap.st.length, true);
    if (!body || body.value < 1) return null;
    const expected = countProp(body);
    if (!exactKeys(premise.prop, ['theory', 'body']) ||
        premise.prop.theory !== 'count' || !same(premise.prop, expected)) return null;
    return { ref: { kind: ref.kind, scope: ref.scope, id: ref.id }, fact, body };
  }

  function analyzeCover(ctx, snap, premise, args) {
    if (!validSnapshot(ctx, snap) || !exactKeys(args, ['cover', 'line']) ||
        !Array.isArray(args.cover) || args.cover.length < 2) return null;
    const published = publishedPremise(snap, premise);
    if (!published) return null;
    const cover = args.cover.map(line => lineSpec(ctx.N, line));
    if (cover.some(line => !line)) return null;
    const orientation = cover[0].kind;
    if (cover.some(line => line.kind !== orientation)) return null;
    const indices = cover.map(line => line.index);
    if (new Set(indices).size !== indices.length) return null;

    const D = published.body.cells;
    const dSet = new Set(D);
    for (const line of cover)
      if (!line.cells.some(cell => dSet.has(cell))) return null;
    const selected = new Set(cover.flatMap(line => line.cells));
    if (!D.every(cell => selected.has(cell))) return null;

    const line = lineSpec(ctx.N, args.line);
    if (!line) return null;
    const floor = Math.ceil(published.body.value / cover.length);
    if (floor < 1) return null;
    const unknown = line.cells.filter(cell => snap.st[cell] === UNKNOWN);
    const flags = line.cells.filter(cell => snap.st[cell] === MINE).length;
    const value = floor - flags;
    if (!unknown.length || value < 1 || value > unknown.length) return null;
    return {
      premise: published,
      cover,
      line,
      floor,
      value,
      unknown: sortedCells(unknown),
      flags,
      prop: countProp({ cells: sortedCells(unknown), side: 'min', value }),
    };
  }

  function relevantReads(snap, info) {
    const cells = new Set(info.premise.body.cells);
    for (const line of info.cover) for (const cell of line.cells) cells.add(cell);
    for (const cell of info.line.cells) cells.add(cell);
    return sortedCells([...cells]).map(cell => ({ cell, val: snap.st[cell] }));
  }

  function analyze(ctx, value, args, premise) {
    const snap = snapshotOf(value);
    if (!validSnapshot(ctx, snap) || !plain(premise)) return null;
    const info = analyzeCover(ctx, snap, premise, args);
    return info ? { ...info, reads: relevantReads(snap, info) } : null;
  }

  function check(ctx, value, request) {
    const snap = snapshotOf(value);
    if (!validSnapshot(ctx, snap) || !plain(request)) return false;
    const { step, claims, premises } = request;
    if (!plain(step) || step.kind !== 'operator' || step.op !== OPERATOR ||
        !Array.isArray(step.children) || step.children.length !== 0 ||
        !Array.isArray(step.premises) || step.premises.length !== 1 ||
        !Array.isArray(step.claims) || step.claims.length !== 1 ||
        !Array.isArray(claims) || claims.length !== 1 ||
        !Array.isArray(premises) || premises.length !== 1) return false;

    const info = analyzeCover(ctx, snap, premises[0], step.args);
    if (!info) return false;
    const rawPremise = step.premises[0];
    if (!plain(rawPremise) || !same(
      [rawPremise.kind || 'prop', rawPremise.scope, rawPremise.id],
      [info.premise.ref.kind, info.premise.ref.scope, info.premise.ref.id])) return false;

    const rawClaim = step.claims[0], resolved = claims[0];
    if (!plain(rawClaim) || !plain(resolved) ||
        !Number.isSafeInteger(rawClaim.id) || rawClaim.id !== resolved.id ||
        !exactKeys(rawClaim.prop, ['theory', 'body']) ||
        !exactKeys(resolved.prop, ['theory', 'body']) ||
        rawClaim.prop.theory !== 'count' || resolved.prop.theory !== 'count' ||
        !same(rawClaim.prop, info.prop) || !same(resolved.prop, info.prop)) return false;
    return { reads: relevantReads(snap, info) };
  }

  function objectiveTarget(objective, ctx) {
    const target = objective?.target || ctx?.target;
    return Number.isInteger(target?.cell) ? target : null;
  }

  function candidates(ctx, value, objective) {
    const snap = snapshotOf(value);
    if (!validSnapshot(ctx, snap)) return [];
    const published = publishedCounts(snap, true);
    const existing = new Set(snap.facts.map(fact => {
      const body = factCountBody(fact, snap.st.length, false);
      return body ? countContentKey(body) : null;
    }).filter(Boolean));
    const target = objectiveTarget(objective, ctx);
    const out = [], seen = new Set();
    const orientations = ['row', 'column'];

    for (const fact of published) {
      const D = fact.body.cells, dSet = new Set(D);
      for (const orientation of orientations) {
        const indices = new Set();
        for (const cell of D)
          indices.add(orientation === 'row'
            ? Math.floor(cell / ctx.N) : cell % ctx.N);
        if (indices.size < 2) continue;
        const cover = [...indices].sort((a, b) => a - b)
          .map(index => ({ kind: orientation, index }));
        for (const kind of orientations) {
          for (let index = 0; index < ctx.N; index++) {
            const line = lineSpec(ctx.N, { kind, index });
            if (!line) continue;
            const unknown = line.cells.filter(cell => snap.st[cell] === UNKNOWN);
            const flags = line.cells.filter(cell => snap.st[cell] === MINE).length;
            const floor = Math.ceil(fact.body.value / cover.length);
            const need = floor - flags;
            if (!unknown.length || need < 1 || need > unknown.length) continue;
            const prop = countProp({
              cells: sortedCells(unknown), side: 'min', value: need,
            });
            const contentKey = countContentKey(prop.body);
            const key = fact.ref.scope + ':' + fact.ref.id + '|' +
              fact.ref.kind + '|' + orientation + '|' + indices.size + '|' +
              kind + line.index + '|' + contentKey;
            if (existing.has(contentKey) || seen.has(key)) continue;
            seen.add(key);
            out.push({
              premise: fact.ref,
              args: { cover, line: { kind, index } },
              prop,
              floor,
              cover,
              line,
              unknownCount: unknown.length,
              value: need,
              reads: relevantReads(snap, {
                premise: fact,
                cover: cover.map(item => lineSpec(ctx.N, item)),
                line,
              }),
            });
          }
        }
      }
    }
    out.sort((a, b) =>
      b.floor - a.floor ||
      Number(b.line.cells.includes(target?.cell)) - Number(a.line.cells.includes(target?.cell)) ||
      b.cover.length - a.cover.length ||
      a.unknownCount - b.unknownCount ||
      b.value - a.value ||
      a.line.kind.localeCompare(b.line.kind) ||
      a.line.index - b.line.index);
    return out;
  }

  function* generate(ctx, value, objective) {
    const snap = snapshotOf(value);
    if (!validSnapshot(ctx, snap)) return;
    const scope = snap.scope || 'root';
    const next = 1 + Math.max(0, ...snap.facts.filter(fact =>
      (fact.kind || 'prop') === 'prop' && fact.scope === scope &&
      Number.isSafeInteger(fact.id)).map(fact => fact.id));
    for (const item of candidates(ctx, snap, objective)) {
      yield {
        kind: 'operator',
        op: OPERATOR,
        premises: [item.premise],
        args: {
          cover: item.args.cover.map(line => ({ ...line })),
          line: { ...item.args.line },
        },
        claims: [{ id: next, prop: countProp(item.prop.body) }],
        children: [],
      };
    }
  }

  const operator = Object.freeze({ check, generate });
  const operators = Object.freeze({ [OPERATOR]: operator });

  return Object.freeze({
    OPERATOR,
    MIXED_RULES,
    guard,
    lineCells,
    analyze,
    candidates,
    check,
    generate,
    operator,
    operators,
  });
});
