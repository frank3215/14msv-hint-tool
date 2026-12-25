/*
 * Pure [N] zero-read color-difference atoms.
 *
 * This file depends only on engine.js so proof_composition.js can load and
 * register it without a circular dependency. It contains no runtime, search,
 * replay or presentation code.
 *
 * Three independent relations are exposed:
 *   - n.color-balance: a checker zero clue and visible flags imply
 *     count(positive) - count(negative) = negativeFlags - positiveFlags;
 *   - n.difference-upper-bound: one directed difference fact implies a
 *     reusable ordinary count upper bound for one of the two color groups;
 *   - n.difference-lower-bound: the symmetric lower bound. If one group has
 *     more mines than the other by d, it has at least d mines because the
 *     other group's mine count is nonnegative; when the larger group has
 *     exactly d cells, all of them are mines. Both directions and variable
 *     group sizes are supported, and the premise is any scoped difference
 *     fact (no source clue number is required).
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory(require('./engine.js'));
  else root.HintProofColorDifference = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const UNK = -1;
  const THEORY = 'color-difference';
  const OP_BALANCE = 'n.color-balance';
  const OP_UPPER_BOUND = 'n.difference-upper-bound';
  const OP_LOWER_BOUND = 'n.difference-lower-bound';
  const fields = (value, keys) => value && typeof value === 'object' && !Array.isArray(value) &&
    Object.keys(value).every(key => keys.includes(key));
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
    a.every((cell, i) => cell === b[i]);
  const stable = value => {
    if (value === null || typeof value !== 'object') return JSON.stringify(value);
    if (Array.isArray(value)) return '[' + value.map(stable).join(',') + ']';
    return '{' + Object.keys(value).sort().map(key => JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  };
  const normalizeCells = value => {
    if (!Array.isArray(value) || value.some(cell => !Number.isInteger(cell))) return null;
    const sorted = value.slice().sort((a, b) => a - b);
    return new Set(sorted).size === sorted.length ? sorted : null;
  };

  function normalizeColorDifference(body, state, ctx) {
    if (!fields(body, ['positive', 'negative', 'side', 'value']) ||
        !Array.isArray(body.positive) || !Array.isArray(body.negative) ||
        !['exact', 'min', 'max'].includes(body.side) || !Number.isInteger(body.value)) return null;
    const n = state?.st?.length ?? ctx?.n ?? (Number.isInteger(ctx?.N) ? ctx.N * ctx.N : null);
    if (!Number.isInteger(n) || n < 1) return null;
    const positive = normalizeCells(body.positive);
    const negative = normalizeCells(body.negative);
    if (!positive || !negative || !positive.length && !negative.length ||
        positive.some(cell => cell < 0 || cell >= n) || negative.some(cell => cell < 0 || cell >= n)) return null;
    const negativeSet = new Set(negative);
    if (positive.some(cell => negativeSet.has(cell))) return null;
    const min = -negative.length, max = positive.length;
    if (body.value < min || body.value > max) return null;
    return { positive, negative, side: body.side, value: body.value };
  }

  function differentProp(positive, negative, value, side = 'exact') {
    return { theory: THEORY, body: {
      positive: positive.slice().sort((a, b) => a - b),
      negative: negative.slice().sort((a, b) => a - b),
      side, value,
    } };
  }

  function colorDifferenceTheory() {
    const negate = body => {
      const min = -body.negative.length, max = body.positive.length, out = [];
      const add = (side, value) => {
        if (value < min || value > max) return;
        out.push([differentProp(body.positive, body.negative, value, side)]);
      };
      if (body.side === 'exact' || body.side === 'max') add('min', body.value + 1);
      if (body.side === 'exact' || body.side === 'min') add('max', body.value - 1);
      return out;
    };
    const split = body => {
      const out = [];
      for (let value = -body.negative.length; value <= body.positive.length; value++)
        out.push([differentProp(body.positive, body.negative, value, 'exact')]);
      return out;
    };
    const holds = (body, state) => {
      if (!state?.st) return false;
      const fixedPositive = body.positive.filter(cell => state.st[cell] === 1).length;
      const fixedNegative = body.negative.filter(cell => state.st[cell] === 1).length;
      const unknownPositive = body.positive.filter(cell => state.st[cell] === UNK).length;
      const unknownNegative = body.negative.filter(cell => state.st[cell] === UNK).length;
      const low = fixedPositive - fixedNegative - unknownNegative;
      const high = fixedPositive + unknownPositive - fixedNegative;
      if (body.side === 'min') return low >= body.value;
      if (body.side === 'max') return high <= body.value;
      return low === body.value && high === body.value;
    };
    return Object.freeze({ normalize: normalizeColorDifference, negate, split, holds });
  }

  function clueRelation(ctx, st, clue) {
    if (!ctx?.cancellation || (ctx.coloring || 'checker') !== 'checker' ||
        !Number.isInteger(ctx.N) || ctx.N < 1 || !clue || !Number.isInteger(clue.cell) ||
        clue.value !== 0 || !Array.isArray(ctx.clues) ||
        !ctx.clues.some(entry => entry.cell === clue.cell && entry.value === 0) ||
        !Array.isArray(st) || st.length !== ctx.N * ctx.N ||
        clue.cell < 0 || clue.cell >= st.length || st[clue.cell] !== 0) return null;
    const row = Math.floor(clue.cell / ctx.N), col = clue.cell % ctx.N, neighbors = [];
    if (ctx.rows !== undefined) {
      const lines = Array.isArray(ctx.rows) ? ctx.rows : String(ctx.rows).trim().split(/\r?\n/);
      if (lines.length !== ctx.N || typeof lines[row] !== 'string' || lines[row].length !== ctx.N ||
          E.clueValue(lines[row][col], false) !== 0) return null;
    }
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = row + dr, c = col + dc;
      if (r >= 0 && r < ctx.N && c >= 0 && c < ctx.N) neighbors.push(r * ctx.N + c);
    }
    const positive = [], negative = [], positiveFlags = [], negativeFlags = [];
    for (const cell of neighbors) {
      if (st[cell] === UNK) (E.cancellationSign(ctx.N, cell, 'checker') > 0 ? positive : negative).push(cell);
      else if (st[cell] === 1) (E.cancellationSign(ctx.N, cell, 'checker') > 0 ? positiveFlags : negativeFlags).push(cell);
    }
    positive.sort((a, b) => a - b);
    negative.sort((a, b) => a - b);
    positiveFlags.sort((a, b) => a - b);
    negativeFlags.sort((a, b) => a - b);
    if (!positive.length && !negative.length) return null;
    return {
      positive, negative,
      difference: negativeFlags.length - positiveFlags.length,
      reads: [{ cell: clue.cell, val: 0 }, ...positiveFlags.map(cell => ({ cell, val: 1 })),
        ...negativeFlags.map(cell => ({ cell, val: 1 }))].sort((a, b) => a.cell - b.cell),
    };
  }

  function validCountUpper(body, n) {
    if (!fields(body, ['cells', 'side', 'value']) || body.side !== 'max' ||
        !Array.isArray(body.cells) || !body.cells.length || !Number.isInteger(body.value) ||
        body.value < 0 || body.value > body.cells.length) return null;
    const cells = normalizeCells(body.cells);
    return cells && cells.every(cell => cell >= 0 && cell < n) ? { cells, side: 'max', value: body.value } : null;
  }

  function validCountLower(body, n) {
    if (!fields(body, ['cells', 'side', 'value']) || body.side !== 'min' ||
        !Array.isArray(body.cells) || !body.cells.length || !Number.isInteger(body.value) ||
        body.value <= 0 || body.value > body.cells.length) return null;
    const cells = normalizeCells(body.cells);
    return cells && cells.every(cell => cell >= 0 && cell < n) ? { cells, side: 'min', value: body.value } : null;
  }

  /*
   * Project known assignments out of the directed difference, then use the
   * opposite group's remaining cells as the exact upper limit. Both formulas
   * are pure consequences of the one stored difference fact.
   */
  function derivedUpperBounds(body, st) {
    const fixedPositive = body.positive.filter(cell => st[cell] === 1).length;
    const fixedNegative = body.negative.filter(cell => st[cell] === 1).length;
    const positive = body.positive.filter(cell => st[cell] === UNK).sort((a, b) => a - b);
    const negative = body.negative.filter(cell => st[cell] === UNK).sort((a, b) => a - b);
    const out = [];
    if (body.side === 'exact' || body.side === 'min') {
      const residual = body.value - fixedPositive + fixedNegative;
      const value = Math.min(negative.length, positive.length - residual);
      if (negative.length && value >= 0 && value < negative.length)
        out.push({ cells: negative, side: 'max', value });
    }
    if (body.side === 'exact' || body.side === 'max') {
      const residual = body.value - fixedPositive + fixedNegative;
      const value = Math.min(positive.length, negative.length + residual);
      if (positive.length && value >= 0 && value < positive.length)
        out.push({ cells: positive, side: 'max', value });
    }
    return out;
  }

  /*
   * Symmetric pure consequences of the same directed difference fact.
   * After projecting known mines, the unknown groups satisfy
   *   P - N = residual  (exact), P - N >= residual (min), or
   *   P - N <= residual (max).
   * Since N >= 0, min/exact gives P >= residual; since P >= 0,
   * max/exact gives N >= -residual. A positive lower bound that fits in the
   * group is reusable as an ordinary count-min fact; when it equals the
   * group size, count.fill turns every cell into a mine.
   */
  function derivedLowerBounds(body, st) {
    const fixedPositive = body.positive.filter(cell => st[cell] === 1).length;
    const fixedNegative = body.negative.filter(cell => st[cell] === 1).length;
    const positive = body.positive.filter(cell => st[cell] === UNK).sort((a, b) => a - b);
    const negative = body.negative.filter(cell => st[cell] === UNK).sort((a, b) => a - b);
    const residual = body.value - fixedPositive + fixedNegative;
    const out = [];
    if (body.side === 'exact' || body.side === 'min') {
      const value = residual;
      if (positive.length && value > 0 && value <= positive.length)
        out.push({ cells: positive, side: 'min', value });
    }
    if (body.side === 'exact' || body.side === 'max') {
      const value = -residual;
      if (negative.length && value > 0 && value <= negative.length)
        out.push({ cells: negative, side: 'min', value });
    }
    return out;
  }

  function checkBalance(ctx, state, { step, claims, premises }) {
    if (!fields(step.args, ['clue']) || !fields(step.args.clue, ['cell', 'value']) ||
        step.args.clue.value !== 0 || premises.length !== 0 || claims.length !== 1) return false;
    const prop = claims[0].prop;
    if (prop?.theory !== THEORY) return false;
    const body = normalizeColorDifference(prop.body, state, ctx);
    const relation = clueRelation(ctx, state.st, step.args.clue);
    if (!body || !relation || body.side !== 'exact' || body.value !== relation.difference ||
        !sameCells(body.positive, relation.positive) || !sameCells(body.negative, relation.negative)) return false;
    return { reads: relation.reads };
  }

  function checkUpperBound(ctx, state, { step, claims, premises }) {
    if (!fields(step.args, []) || premises.length !== 1 || claims.length !== 1) return false;
    const premise = premises[0];
    if (premise.prop?.theory !== THEORY) return false;
    const relation = normalizeColorDifference(premise.prop.body, state, ctx);
    const claim = claims[0].prop;
    if (!relation || claim?.theory !== 'count') return false;
    const bound = validCountUpper(claim.body, state.st.length);
    if (!bound) return false;
    const match = derivedUpperBounds(relation, state.st)
      .some(candidate => sameCells(candidate.cells, bound.cells) && candidate.value === bound.value);
    if (!match) return false;
    const reads = [...relation.positive, ...relation.negative]
      .filter((cell, i, all) => all.indexOf(cell) === i && state.st[cell] !== UNK)
      .sort((a, b) => a - b).map(cell => ({ cell, val: state.st[cell] }));
    return { reads };
  }

  function checkLowerBound(ctx, state, { step, claims, premises }) {
    if (!fields(step.args, []) || premises.length !== 1 || claims.length !== 1) return false;
    const premise = premises[0];
    if (premise.prop?.theory !== THEORY) return false;
    const relation = normalizeColorDifference(premise.prop.body, state, ctx);
    const claim = claims[0].prop;
    if (!relation || claim?.theory !== 'count') return false;
    const bound = validCountLower(claim.body, state.st.length);
    if (!bound) return false;
    const match = derivedLowerBounds(relation, state.st)
      .some(candidate => sameCells(candidate.cells, bound.cells) && candidate.value === bound.value);
    if (!match) return false;
    const reads = [...relation.positive, ...relation.negative]
      .filter((cell, i, all) => all.indexOf(cell) === i && state.st[cell] !== UNK)
      .sort((a, b) => a - b).map(cell => ({ cell, val: state.st[cell] }));
    return { reads };
  }

  function nextPropId(snapshot) {
    return snapshot.facts.filter(fact => fact.kind === 'prop' && fact.scope === snapshot.scope)
      .reduce((max, fact) => Math.max(max, fact.id), 0) + 1;
  }

  function hasProp(snapshot, prop) {
    const key = stable(prop);
    return snapshot.facts.some(fact => fact.kind === 'prop' && stable(fact.content) === key);
  }

  function hasCountBound(snapshot, bound) {
    const required = stable({ theory: 'count', body: bound });
    return snapshot.facts.some(fact => {
      if (fact.kind === 'bound') return stable({ theory: 'count', body: fact.content }) === required;
      return fact.kind === 'prop' && fact.content?.theory === 'count' && stable(fact.content) === required;
    });
  }

  function* generateBalances(ctx, snapshot) {
    for (const clue of ctx.clues || []) {
      if (clue.value !== 0) continue;
      const relation = clueRelation(ctx, snapshot.st, clue);
      if (!relation) continue;
      const prop = differentProp(relation.positive, relation.negative, relation.difference);
      if (hasProp(snapshot, prop)) continue;
      yield {
        steps: [{ kind: 'operator', op: OP_BALANCE, premises: [],
          args: { clue: { cell: clue.cell, value: 0 } },
          claims: [{ id: nextPropId(snapshot), prop }], children: [] }],
        provider: 'composition', variant: OP_BALANCE,
      };
    }
  }

  function* generateUpperBounds(ctx, snapshot) {
    for (const fact of snapshot.facts) {
      if (fact.kind !== 'prop' || fact.scope !== snapshot.scope || fact.content?.theory !== THEORY) continue;
      const relation = normalizeColorDifference(fact.content.body, snapshot, ctx);
      if (!relation) continue;
      for (const bound of derivedUpperBounds(relation, snapshot.st)) {
        if (hasCountBound(snapshot, bound)) continue;
        yield {
          steps: [{ kind: 'operator', op: OP_UPPER_BOUND,
            premises: [{ kind: 'prop', scope: fact.scope, id: fact.id }], args: {},
            claims: [{ id: nextPropId(snapshot), prop: { theory: 'count', body: bound } }], children: [] }],
          provider: 'composition', variant: OP_UPPER_BOUND,
        };
      }
    }
  }

  function* generateLowerBounds(ctx, snapshot) {
    for (const fact of snapshot.facts) {
      if (fact.kind !== 'prop' || fact.scope !== snapshot.scope || fact.content?.theory !== THEORY) continue;
      const relation = normalizeColorDifference(fact.content.body, snapshot, ctx);
      if (!relation) continue;
      for (const bound of derivedLowerBounds(relation, snapshot.st)) {
        if (hasCountBound(snapshot, bound)) continue;
        yield {
          steps: [{ kind: 'operator', op: OP_LOWER_BOUND,
            premises: [{ kind: 'prop', scope: fact.scope, id: fact.id }], args: {},
            claims: [{ id: nextPropId(snapshot), prop: { theory: 'count', body: bound } }], children: [] }],
          provider: 'composition', variant: OP_LOWER_BOUND,
        };
      }
    }
  }

  /*
   * Semantic descriptor only. The proof-view adapter supplies group markers,
   * cell names and the final plain-language title.
   */
  function displayDescriptor(op, prop) {
    if (op === OP_BALANCE && prop?.theory === THEORY)
      return { kind: 'directed-color-difference', positive: prop.body.positive.slice(),
        negative: prop.body.negative.slice(), difference: prop.body.value };
    if (op === OP_UPPER_BOUND && prop?.theory === 'count')
      return { kind: 'group-upper-bound', cells: prop.body.cells.slice(), value: prop.body.value };
    if (op === OP_LOWER_BOUND && prop?.theory === 'count')
      return { kind: 'group-lower-bound', cells: prop.body.cells.slice(), value: prop.body.value };
    return null;
  }

  const theory = colorDifferenceTheory();
  const operators = Object.freeze({
    [OP_BALANCE]: Object.freeze({ check: checkBalance, generate: generateBalances }),
    [OP_UPPER_BOUND]: Object.freeze({ check: checkUpperBound, generate: generateUpperBounds }),
    [OP_LOWER_BOUND]: Object.freeze({ check: checkLowerBound, generate: generateLowerBounds }),
  });
  const extension = Object.freeze({
    theories: Object.freeze({ [THEORY]: theory }),
    operators,
  });

  return Object.freeze({
    THEORY, OP_BALANCE, OP_UPPER_BOUND, OP_LOWER_BOUND,
    theory, operators, extension,
    normalizeColorDifference, derivedUpperBounds, derivedLowerBounds, displayDescriptor,
  });
});
