/*
 * [M] single-clue bounds for a group whose cells have one common weight.
 *
 * The operator reads one authorized clue.  Choose a nonempty group G of its
 * unknown neighbours whose cells all have the same weight w, where the full
 * [M] weight range is {1, 2}.  The
 * remaining unknown neighbours R may have published ordinary count.min/max/
 * exact facts on pairwise disjoint subsets.  Their uncovered cells contribute
 * 0..size, so R has an ordinary lower and upper mine count.  Since a mine in
 * R weighs 1 or 2, those counts give the least and greatest score R can add.
 * The clue's remaining reading after known flags therefore gives an ordinary
 * lower and upper mine count for G once divided by w.
 *
 * Output facts use the existing ordinary count theory.  Other count atoms
 * (for example count.remainder and count.fill) can consume them without
 * knowing this operator.  No board shape, clue position, group length, fixed
 * k, total mine count or other visible clue reading is part of the theorem.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'));
  else root.HintProofWeightedGroupBounds = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const OPERATOR = 'weighted.group-bounds';
  const UNKNOWN = -1, SAFE = 0, MINE = 1;
  // Discovery work only.  The checker has no group-size or k limit.
  const BUDGETS = Object.freeze({ work: 8192 });
  const MIXED = Object.freeze([
    'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'domino', 'quad', 'triple', 'conn', 'outside', 'balance',
  ]);

  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const exactKeys = (value, keys) => plain(value) &&
    Object.keys(value).length === keys.length &&
    Object.keys(value).every(key => keys.includes(key));
  const sorted = cells => cells.slice().sort((a, b) => a - b);
  const uniqueSorted = cells => {
    const out = sorted(cells);
    return out.every((cell, index) => index === 0 || cell > out[index - 1]) ? out : null;
  };
  const stable = value => value === null || typeof value !== 'object'
    ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const same = (a, b) => stable(a) === stable(b);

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
    return plain(ctx) && ctx.multi === true && Number.isInteger(ctx.N) &&
      ctx.N >= 1 && Number.isSafeInteger(ctx.N * ctx.N) &&
      !MIXED.some(flag => ctx[flag] === true);
  }

  function validSnapshot(ctx, snapshot) {
    return guard(ctx) && snapshot?.version === 2 &&
      Array.isArray(snapshot.st) && snapshot.st.length === ctx.N * ctx.N &&
      snapshot.st.every(value => value === UNKNOWN || value === SAFE || value === MINE) &&
      Array.isArray(snapshot.facts) && typeof snapshot.scope === 'string';
  }

  function neighbours(N, cell) {
    const row = Math.floor(cell / N), col = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = row + dr, c = col + dc;
      if (r >= 0 && r < N && c >= 0 && c < N) out.push(r * N + c);
    }
    return sorted(out);
  }

  const weightAt = (N, cell) =>
    E.mineWeight(Math.floor(cell / N), cell % N, true);

  function authorizedClue(ctx, snapshot, cell) {
    if (!Number.isInteger(cell) || cell < 0 || cell >= ctx.N * ctx.N ||
        snapshot.st[cell] !== SAFE || !Array.isArray(ctx.clues)) return null;
    const matches = ctx.clues.filter(clue => clue?.cell === cell);
    if (matches.length !== 1) return null;
    const clue = matches[0];
    if (!Number.isInteger(clue.value) || clue.value < 0 || clue.value > 13) return null;
    if (ctx.evidence !== undefined) {
      if (!Array.isArray(ctx.evidence)) return null;
      const allowed = ctx.evidence.filter(item =>
        item?.kind === 'clue' && item.cell === cell);
      if (allowed.length !== 1 || allowed[0].value !== clue.value) return null;
    }
    if (ctx.rows !== undefined) {
      const rows = Array.isArray(ctx.rows) ? ctx.rows :
        String(ctx.rows).trim().split(/\r?\n/);
      const row = Math.floor(cell / ctx.N), col = cell % ctx.N;
      if (rows.length !== ctx.N || typeof rows[row] !== 'string' ||
          rows[row].length !== ctx.N ||
          E.clueValue(rows[row][col], false) !== clue.value) return null;
    }
    return { cell, value: clue.value };
  }

  function countBody(body, n) {
    if (!plain(body) || Object.keys(body).some(key =>
      !['cells', 'side', 'value'].includes(key)) ||
        !Array.isArray(body.cells) || !body.cells.length ||
        body.cells.length > n ||
        body.cells.some((cell, index) =>
          !Number.isInteger(cell) || cell < 0 || cell >= n ||
          index > 0 && body.cells[index - 1] >= cell) ||
        !['min', 'max', 'exact'].includes(body.side) ||
        !Number.isInteger(body.value) || body.value < 0 ||
        body.value > body.cells.length) return null;
    return { cells: body.cells.slice(), side: body.side, value: body.value };
  }

  function factCountBody(fact, n) {
    if (!plain(fact) || !Number.isInteger(fact.id) || fact.id < 1 ||
        typeof fact.scope !== 'string' || !fact.scope.length) return null;
    if (fact.kind === 'prop') {
      if (!exactKeys(fact.content, ['theory', 'body']) ||
          fact.content.theory !== 'count') return null;
      return countBody(fact.content.body, n);
    }
    if (fact.kind === 'bound') {
      const body = fact.content || fact.bound;
      return countBody(body, n);
    }
    return null;
  }

  const factRef = fact => ({
    kind: fact.kind || 'prop', scope: fact.scope, id: fact.id,
  });
  const countProp = body => ({
    theory: 'count',
    body: { cells: sorted(body.cells), side: body.side, value: body.value },
  });

  function publishedCounts(snapshot) {
    const out = [];
    for (const fact of snapshot.facts) {
      const body = factCountBody(fact, snapshot.st.length);
      if (body && fact.scope === snapshot.scope)
        out.push({ fact, ref: factRef(fact), body });
    }
    return out.sort((a, b) =>
      a.body.cells[0] - b.body.cells[0] ||
      a.ref.id - b.ref.id);
  }

  function resolvePremise(snapshot, raw, resolved, n) {
    if (!plain(raw) || !plain(resolved)) return null;
    const rawKind = raw.kind || 'prop';
    const ref = resolved.ref;
    if (!plain(ref) || ref.kind !== rawKind || ref.scope !== raw.scope ||
        ref.id !== raw.id || ref.scope !== snapshot.scope) return null;
    const fact = snapshot.facts.find(item =>
      (item.kind || 'prop') === ref.kind &&
      item.scope === ref.scope && item.id === ref.id);
    const body = factCountBody(fact, n);
    if (!body) return null;
    const supplied = countBody(resolved.fact, n) ||
      (resolved.prop?.theory === 'count'
        ? countBody(resolved.prop.body, n) : null);
    if (!supplied || !same(body, supplied)) return null;
    return { ref, fact: body, prop: countProp(body) };
  }

  function minimumScore(weights, mines) {
    const ones = weights.filter(weight => weight === 1).length;
    const light = Math.min(mines, ones);
    return light + 2 * (mines - light);
  }

  function maximumScore(weights, mines) {
    const twos = weights.filter(weight => weight === 2).length;
    const heavy = Math.min(mines, twos);
    return 2 * heavy + (mines - heavy);
  }

  function relevantFacts(snapshot, rest) {
    const restSet = new Set(rest);
    return publishedCounts(snapshot).filter(item =>
      item.body.cells.every(cell => restSet.has(cell)));
  }

  function analyzeWithPremises(ctx, snapshot, args, premises) {
    if (!validSnapshot(ctx, snapshot) || !exactKeys(args, ['clue', 'group'])) return null;
    const clue = authorizedClue(ctx, snapshot, args.clue);
    if (!clue || !Array.isArray(args.group) || !args.group.length) return null;
    const group = uniqueSorted(args.group);
    if (!group || group.some(cell => cell < 0 || cell >= snapshot.st.length)) return null;

    const around = neighbours(ctx.N, clue.cell);
    const unknown = around.filter(cell => snapshot.st[cell] === UNKNOWN);
    const unknownSet = new Set(unknown), groupSet = new Set(group);
    if (!group.every(cell => unknownSet.has(cell))) return null;
    const rest = unknown.filter(cell => !groupSet.has(cell));
    const restSet = new Set(rest);
    const weights = group.map(cell => weightAt(ctx.N, cell));
    const weight = weights[0];
    if (![1, 2].includes(weight) || weights.some(value => value !== weight)) return null;

    const knownScore = around.reduce((sum, cell) =>
      sum + (snapshot.st[cell] === MINE ? weightAt(ctx.N, cell) : 0), 0);
    const residual = clue.value - knownScore;
    if (residual < 0) return null;

    let lowerRest = 0, upperRest = 0;
    const used = new Set(), selected = [];
    for (const premise of premises || []) {
      const body = countBody(premise?.fact, snapshot.st.length);
      if (!body || !body.cells.every(cell => restSet.has(cell)) ||
          body.cells.some(cell => used.has(cell))) return null;
      body.cells.forEach(cell => used.add(cell));
      if (body.side === 'min' || body.side === 'exact') lowerRest += body.value;
      if (body.side === 'max' || body.side === 'exact') upperRest += body.value;
      else if (body.side === 'min') upperRest += body.cells.length;
      selected.push(premise);
    }
    upperRest += rest.length - used.size;
    if (lowerRest > upperRest || lowerRest < 0 || upperRest > rest.length) return null;

    const restWeights = rest.map(cell => weightAt(ctx.N, cell));
    const leastRestScore = minimumScore(restWeights, lowerRest);
    const greatestRestScore = maximumScore(restWeights, upperRest);
    const leastGroupScore = residual - greatestRestScore;
    const greatestGroupScore = residual - leastRestScore;
    const minGroup = Math.max(0, Math.ceil(leastGroupScore / weight));
    const maxGroup = Math.min(group.length, Math.floor(greatestGroupScore / weight));
    if (minGroup > maxGroup) return null;

    return {
      clue, group, rest, weight, residual, knownScore,
      lowerRest, upperRest, leastRestScore, greatestRestScore,
      minGroup, maxGroup, premises: selected,
      support: sorted([...new Set([...around, ...selected.flatMap(item => item.fact.cells)])]),
    };
  }

  function analyze(ctx, value, args, premises = []) {
    const snapshot = snapshotOf(value);
    return validSnapshot(ctx, snapshot)
      ? analyzeWithPremises(ctx, snapshot, args, premises) : null;
  }

  function entails(info, body) {
    if (!same(body.cells, info.group)) return false;
    // Recheck each published side on its own.  A pair of weaker bounds never
    // stands in for an exact claim, and min/max are not inferred from each
    // other.
    switch (body.side) {
      case 'exact':
        return info.minGroup === info.maxGroup && body.value === info.minGroup;
      case 'min':
        return body.value <= info.minGroup;
      case 'max':
        return body.value >= info.maxGroup;
      default:
        return false;
    }
  }

  function check(ctx, value, request) {
    const snapshot = snapshotOf(value);
    if (!validSnapshot(ctx, snapshot) || !plain(request)) return false;
    const { step, claims, premises } = request;
    if (!plain(step) || step.kind !== 'operator' || step.op !== OPERATOR ||
        !Array.isArray(step.children) || step.children.length !== 0 ||
        !Array.isArray(step.premises) || !Array.isArray(step.claims) ||
        !Array.isArray(claims) || claims.length !== step.claims.length ||
        claims.length < 1 || claims.length > 2 ||
        !Array.isArray(premises) || premises.length !== step.premises.length)
      return false;

    const resolvedPremises = [];
    for (let index = 0; index < step.premises.length; index++) {
      const resolved = resolvePremise(snapshot, step.premises[index],
        premises[index], snapshot.st.length);
      if (!resolved) return false;
      resolvedPremises.push(resolved);
    }
    const info = analyzeWithPremises(ctx, snapshot, step.args, resolvedPremises);
    if (!info) return false;

    for (let index = 0; index < claims.length; index++) {
      const raw = step.claims[index], resolved = claims[index];
      if (!plain(raw) || !plain(resolved) || raw.id !== resolved.id ||
          !exactKeys(raw.prop, ['theory', 'body']) ||
          !exactKeys(resolved.prop, ['theory', 'body']) ||
          raw.prop.theory !== 'count' || resolved.prop.theory !== 'count' ||
          !same(raw.prop, resolved.prop)) return false;
      const body = countBody(resolved.prop.body, snapshot.st.length);
      // Validate this exact/min/max claim separately; one valid side cannot
      // excuse another side or another claim in the same step.
      if (!body || !entails(info, body)) return false;
    }
    return {
      reads: info.support.map(cell => ({ cell, val: snapshot.st[cell] })),
    };
  }

  function nextPropId(snapshot) {
    return 1 + Math.max(0, ...snapshot.facts
      .filter(fact => fact.kind === 'prop' && fact.scope === snapshot.scope)
      .map(fact => fact.id));
  }

  function* selections(items, index, chosen, used, budget) {
    if (budget.work-- <= 0) return;
    yield chosen.slice();
    for (let cursor = index; cursor < items.length; cursor++) {
      const item = items[cursor];
      if (item.body.cells.some(cell => used.has(cell))) continue;
      item.body.cells.forEach(cell => used.add(cell));
      chosen.push(item);
      yield* selections(items, cursor + 1, chosen, used, budget);
      chosen.pop();
      item.body.cells.forEach(cell => used.delete(cell));
      if (budget.work <= 0) return;
    }
  }

  function existingBounds(snapshot) {
    const exact = new Set(), mins = new Map(), maxs = new Map();
    for (const item of publishedCounts(snapshot)) {
      const key = JSON.stringify(item.body.cells);
      if (item.body.side === 'exact') exact.add(key + ':' + item.body.value);
      if (item.body.side === 'min' || item.body.side === 'exact') {
        const old = mins.get(key);
        if (old === undefined || item.body.value > old) mins.set(key, item.body.value);
      }
      if (item.body.side === 'max' || item.body.side === 'exact') {
        const old = maxs.get(key);
        if (old === undefined || item.body.value < old) maxs.set(key, item.body.value);
      }
    }
    return { exact, mins, maxs };
  }

  function strongestClaims(info, existing) {
    const key = JSON.stringify(info.group);
    if (info.minGroup === info.maxGroup) {
      return existing.exact.has(key + ':' + info.minGroup) ||
        existing.mins.get(key) >= info.minGroup &&
        existing.maxs.get(key) <= info.minGroup
        ? [] : [{ cells: info.group, side: 'exact', value: info.minGroup }];
    }
    const claims = [];
    if (info.minGroup > 0 &&
        !(existing.mins.get(key) >= info.minGroup))
      claims.push({ cells: info.group, side: 'min', value: info.minGroup });
    if (info.maxGroup < info.group.length &&
        !(existing.maxs.get(key) <= info.maxGroup))
      claims.push({ cells: info.group, side: 'max', value: info.maxGroup });
    return claims;
  }

  function* generate(ctx, value, objective) {
    const snapshot = snapshotOf(value);
    if (!validSnapshot(ctx, snapshot) || !Array.isArray(ctx.clues)) return;
    const budget = { work: BUDGETS.work };
    const existing = existingBounds(snapshot);
    const target = objective?.target || ctx.target;
    const seen = new Set();

    for (const clueEntry of ctx.clues) {
      const clue = authorizedClue(ctx, snapshot, clueEntry?.cell);
      if (!clue) continue;
      const unknown = neighbours(ctx.N, clue.cell)
        .filter(cell => snapshot.st[cell] === UNKNOWN);
      const byWeight = new Map([[1, []], [2, []]]);
      for (const cell of unknown) byWeight.get(weightAt(ctx.N, cell)).push(cell);

      const groups = [];
      for (const weight of [1, 2]) {
        const cells = byWeight.get(weight);
        for (let mask = 1; mask < 2 ** cells.length; mask++) {
          const group = cells.filter((_, index) => mask & (1 << index));
          if (budget.work-- <= 0) return;
          groups.push({
            group: sorted(group),
            containsTarget: Number.isInteger(target?.cell) && group.includes(target.cell),
          });
        }
      }
      groups.sort((a, b) => Number(b.containsTarget) - Number(a.containsTarget) ||
        a.group.length - b.group.length ||
        a.group[0] - b.group[0]);

      for (const entry of groups) {
        const group = entry.group, groupSet = new Set(group);
        const rest = unknown.filter(cell => !groupSet.has(cell));
        const items = relevantFacts(snapshot, rest);
        for (const chosen of selections(items, 0, [], new Set(), budget)) {
          const premises = chosen.map(item => ({
            ref: item.ref,
            prop: countProp(item.body),
            fact: item.body,
          }));
          const info = analyzeWithPremises(ctx, snapshot, {
            clue: clue.cell, group,
          }, premises);
          if (!info) continue;
          const bodies = strongestClaims(info, existing);
          if (!bodies.length) continue;
          const id = nextPropId(snapshot);
          const step = {
            kind: 'operator',
            op: OPERATOR,
            premises: chosen.map(item => item.ref),
            args: { clue: clue.cell, group },
            claims: bodies.map((body, index) => ({
              id: id + index, prop: countProp(body),
            })),
            children: [],
          };
          const key = stable({ step });
          if (seen.has(key)) continue;
          seen.add(key);
          yield { steps: [step], provider: 'composition', variant: OPERATOR };
          if (budget.work <= 0) return;
        }
      }
    }
  }

  const operators = Object.freeze({
    [OPERATOR]: Object.freeze({ check, generate }),
  });
  const extension = Object.freeze({
    theories: Object.freeze({}),
    operators,
  });

  return Object.freeze({
    OPERATOR, BUDGETS, operators, extension,
    check, generate, analyze,
    analyzeWithPremises, relevantFacts,
  });
});
