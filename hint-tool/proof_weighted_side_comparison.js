/*
 * [M] two-clue side comparison with ordinary-cell parity cancellation.
 *
 * Dependencies: engine.js only. This module defines the two atomic relations
 * used by the certificate, without search, replay, presentation or UI code:
 *
 *   - m.exclusive-parity: after cancelling common ordinary unknown neighbours,
 *     the two clues' remaining odd/even readings fix the parity of the
 *     symmetric-difference ordinary cells;
 *   - m.weighted-side-fill: when the exclusive ordinary cells cancel (equal
 *     parity and at most one per side), the residual weighted difference is
 *     saturated by the higher side's coloured cells.
 *
 * All group lengths, clue positions and readings are derived from the current
 * state and the two authorized clues. No board, level or coordinate is fixed.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'));
  else root.HintProofWeightedSideComparison = factory(root.HintEngine);
})(typeof self !== 'undefined' ? self : this, function (E) {
  'use strict';

  const UNK = -1, SAFE = 0, MINE = 1;
  const THEORY = 'm-ordinary-parity';
  const OP_PARITY = 'm.exclusive-parity';
  const OP_FILL = 'm.weighted-side-fill';
  const PAIR_WORK = 256;

  const fields = (value, keys) => value && typeof value === 'object' &&
    !Array.isArray(value) && Object.keys(value).every(key => keys.includes(key));
  const sorted = cells => [...cells].sort((a, b) => a - b);
  const same = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const stable = value => {
    if (value === null || typeof value !== 'object') return JSON.stringify(value);
    if (Array.isArray(value)) return '[' + value.map(stable).join(',') + ']';
    return '{' + Object.keys(value).sort().map(key =>
      JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  };
  const weightAt = (N, cell) => E.mineWeight(Math.floor(cell / N), cell % N, true);
  const capacityOf = (N, cells) => cells.reduce((sum, cell) => sum + weightAt(N, cell), 0);

  function neighbours(N, cell) {
    const row = Math.floor(cell / N), col = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = row + dr, c = col + dc;
      if (r >= 0 && r < N && c >= 0 && c < N) out.push(r * N + c);
    }
    return out;
  }

  function boardOK(ctx, snapshot) {
    return ctx?.multi === true && !ctx.liar && !ctx.wall && !ctx.cross &&
      !ctx.cancellation && !ctx.p && !ctx.e && !ctx.snake &&
      Number.isInteger(ctx.N) && ctx.N > 0 &&
      Array.isArray(snapshot?.st) && snapshot.st.length === ctx.N * ctx.N &&
      snapshot.st.every(value => value === UNK || value === SAFE || value === MINE);
  }

  // Only the value of a selected authorized clue is ever read. Other catalog
  // entries and unrelated evidence objects are never inspected for a value.
  function authorizedClue(ctx, cell) {
    if (!Number.isInteger(cell) || cell < 0 || cell >= ctx.N * ctx.N ||
        !Array.isArray(ctx.clues)) return null;
    let count = 0, chosen = null;
    for (const clue of ctx.clues) {
      if (clue && clue.cell === cell) {
        count++;
        if (!chosen) chosen = clue;
      }
    }
    if (count !== 1 || !chosen || !Number.isInteger(chosen.value) ||
        chosen.value < 0 || chosen.value > 13) return null;
    const value = chosen.value;
    if (ctx.evidence !== undefined) {
      if (!Array.isArray(ctx.evidence)) return null;
      let authorized = 0;
      for (const item of ctx.evidence) {
        if (item && item.kind === 'clue' && item.cell === cell) {
          authorized++;
          if (item.value !== value) return null;
        }
      }
      if (!authorized) return null;
    }
    if (ctx.rows !== undefined) {
      const rows = Array.isArray(ctx.rows) ? ctx.rows : String(ctx.rows).trim().split(/\r?\n/);
      const row = Math.floor(cell / ctx.N), col = cell % ctx.N;
      if (rows.length !== ctx.N || typeof rows[row] !== 'string' || rows[row].length !== ctx.N ||
          E.clueValue(rows[row][col], false) !== value) return null;
    }
    return { cell, value };
  }

  // In [M], weights are 1 and 2. If a weight-1 cell is present, every value in
  // [0, total] is attainable; otherwise only even values are attainable.
  function attainable(weights, target) {
    if (!Number.isInteger(target) || target < 0) return false;
    const total = weights.reduce((sum, weight) => sum + weight, 0);
    return target <= total && (target % 2 === 0 || weights.includes(1));
  }

  function clueState(ctx, snapshot, cell) {
    const clue = authorizedClue(ctx, cell);
    if (!clue || snapshot.st[cell] !== SAFE) return null;
    const all = neighbours(ctx.N, cell), unknown = [];
    const weights = new Map(), knownMines = [];
    let knownWeight = 0;
    for (const other of all) {
      const weight = weightAt(ctx.N, other);
      weights.set(other, weight);
      if (snapshot.st[other] === MINE) {
        knownMines.push(other);
        knownWeight += weight;
      } else if (snapshot.st[other] === UNK) {
        unknown.push(other);
      }
    }
    const need = clue.value - knownWeight;
    const unknownWeights = unknown.map(other => weights.get(other));
    if (!attainable(unknownWeights, need)) return null;
    return {
      ...clue,
      neighbours: all,
      unknown: sorted(unknown),
      weights,
      knownMines: sorted(knownMines),
      knownWeight,
      need,
    };
  }

  function cluePair(ctx, snapshot, firstCell, secondCell) {
    if (!boardOK(ctx, snapshot) || !Number.isInteger(firstCell) ||
        !Number.isInteger(secondCell) || firstCell === secondCell) return null;
    const first = clueState(ctx, snapshot, firstCell);
    const second = clueState(ctx, snapshot, secondCell);
    if (!first || !second) return null;
    const firstSet = new Set(first.unknown), secondSet = new Set(second.unknown);
    const common = sorted(first.unknown.filter(cell => secondSet.has(cell)));
    if (common.some(cell => first.weights.get(cell) !== second.weights.get(cell))) return null;
    const firstOnly = sorted(first.unknown.filter(cell => !secondSet.has(cell)));
    const secondOnly = sorted(second.unknown.filter(cell => !firstSet.has(cell)));
    let high, low, highOnly, lowOnly;
    if (first.need > second.need) {
      high = first; low = second; highOnly = firstOnly; lowOnly = secondOnly;
    } else if (second.need > first.need) {
      high = second; low = first; highOnly = secondOnly; lowOnly = firstOnly;
    }
    const support = sorted(new Set([
      ...first.neighbours, ...second.neighbours, first.cell, second.cell,
    ]));
    return {
      first, second, common, firstOnly, secondOnly,
      high, low, highOnly, lowOnly,
      gap: high && low ? high.need - low.need : 0,
      support,
    };
  }

  function parityBasis(ctx, snapshot, firstCell, secondCell) {
    const pair = cluePair(ctx, snapshot, firstCell, secondCell);
    if (!pair) return null;
    const ordinary = clue => clue.unknown.filter(cell => weightAt(ctx.N, cell) === 1);
    const firstOrdinary = ordinary(pair.first);
    const secondOrdinary = ordinary(pair.second);
    const firstSet = new Set(firstOrdinary), secondSet = new Set(secondOrdinary);
    const exclusive = sorted([
      ...firstOrdinary.filter(cell => !secondSet.has(cell)),
      ...secondOrdinary.filter(cell => !firstSet.has(cell)),
    ]);
    return {
      ...pair,
      firstOrdinary,
      secondOrdinary,
      commonOrdinary: pair.common.filter(cell => weightAt(ctx.N, cell) === 1),
      firstOnlyOrdinary: firstOrdinary.filter(cell => !secondSet.has(cell)),
      secondOnlyOrdinary: secondOrdinary.filter(cell => !firstSet.has(cell)),
      exclusiveOrdinary: exclusive,
      parity: (pair.first.need & 1) ^ (pair.second.need & 1),
    };
  }

  // Returns the full saturated outcome, or null when the simple parity
  // cancellation plus saturated weighted-difference relation does not apply.
  function fillBasis(ctx, snapshot, firstCell, secondCell) {
    const pair = cluePair(ctx, snapshot, firstCell, secondCell);
    if (!pair?.high || !pair.low) return null;
    if (!(pair.gap > 0)) return null;
    const ordinaryOf = cells => cells.filter(cell => weightAt(ctx.N, cell) === 1);
    const highOrdinary = ordinaryOf(pair.highOnly);
    const lowOrdinary = ordinaryOf(pair.lowOnly);
    if (highOrdinary.length > 1 || lowOrdinary.length > 1) return null;
    const parityCells = sorted([...highOrdinary, ...lowOrdinary]);
    if (parityCells.length > 2) return null;
    const parity = (pair.first.need & 1) ^ (pair.second.need & 1);
    if (parityCells.length && parity !== 0) return null;
    const highColoured = pair.highOnly.filter(cell => weightAt(ctx.N, cell) === 2);
    const lowColoured = pair.lowOnly.filter(cell => weightAt(ctx.N, cell) === 2);
    if (!highColoured.length || capacityOf(ctx.N, highColoured) !== pair.gap) return null;

    // Once the coloured high side contributes exactly the gap, the common
    // unknown cells plus an equal ordinary pair (or a proved-safe lone
    // ordinary cell) must be able to supply the lower remaining reading.
    const commonWeights = pair.common.map(cell => weightAt(ctx.N, cell));
    const bothOrdinary = highOrdinary.length === 1 && lowOrdinary.length === 1;
    const feasible = attainable(commonWeights, pair.low.need) ||
      bothOrdinary && attainable(commonWeights, pair.low.need - 1);
    if (!feasible) return null;

    const forced = [
      ...highColoured.map(cell => ({ cell, val: MINE })),
      ...lowColoured.map(cell => ({ cell, val: SAFE })),
    ];
    if (highOrdinary.length === 1 && lowOrdinary.length === 0)
      forced.push({ cell: highOrdinary[0], val: SAFE });
    if (lowOrdinary.length === 1 && highOrdinary.length === 0)
      forced.push({ cell: lowOrdinary[0], val: SAFE });
    forced.sort((a, b) => a.cell - b.cell);

    return {
      ...pair,
      highOrdinary,
      lowOrdinary,
      parityCells,
      parity,
      bothOrdinary,
      highColoured,
      lowColoured,
      forced,
    };
  }

  const theory = Object.freeze({
    normalize(body, snapshot, ctx) {
      if (!fields(body, ['cells', 'value']) || ![0, 1].includes(body.value) ||
          !Array.isArray(body.cells) || !body.cells.length ||
          !Number.isInteger(ctx?.N) || ctx.N < 1) return null;
      if (body.cells.some(cell => !Number.isInteger(cell) || cell < 0 ||
          cell >= ctx.N * ctx.N) || new Set(body.cells).size !== body.cells.length) return null;
      const cells = sorted(body.cells);
      if (cells.some(cell => weightAt(ctx.N, cell) !== 1)) return null;
      return { cells, value: body.value };
    },
    negate(body) {
      return [[{ theory: THEORY, body: { cells: sorted(body.cells), value: 1 - body.value } }]];
    },
    split(body) {
      return [[{ theory: THEORY, body: { cells: sorted(body.cells), value: 0 } }],
        [{ theory: THEORY, body: { cells: sorted(body.cells), value: 1 } }]];
    },
    holds(body, snapshot, ctx) {
      const normal = theory.normalize(body, snapshot, ctx);
      if (!normal || normal.cells.some(cell => snapshot.st[cell] === UNK)) return false;
      const mines = normal.cells.filter(cell => snapshot.st[cell] === MINE).length;
      return (mines & 1) === normal.value;
    },
  });

  function resolvedParity(premise, snapshot, ctx) {
    const ref = premise?.ref;
    const fact = snapshot.facts?.find(item => item.kind === 'prop' &&
      item.scope === ref?.scope && item.id === ref?.id);
    const actual = fact?.content;
    if (actual?.theory !== THEORY || !premise?.prop ||
        stable(actual) !== stable(premise.prop)) return null;
    return theory.normalize(actual.body, snapshot, ctx);
  }

  function reads(snapshot, support) {
    return sorted(new Set(support)).map(cell => ({ cell, val: snapshot.st[cell] }));
  }

  function checkParity(ctx, snapshot, { step, claims, premises }) {
    if (!boardOK(ctx, snapshot) || !fields(step.args, ['clues']) ||
        !Array.isArray(step.args.clues) || step.args.clues.length !== 2 ||
        new Set(step.args.clues).size !== 2 || premises.length !== 0 ||
        claims.length !== 1 || claims[0].prop?.theory !== THEORY) return false;
    const basis = parityBasis(ctx, snapshot, step.args.clues[0], step.args.clues[1]);
    if (!basis || !basis.exclusiveOrdinary.length) return false;
    const expected = { cells: basis.exclusiveOrdinary, value: basis.parity };
    const claim = theory.normalize(claims[0].prop.body, snapshot, ctx);
    if (!claim || !same(claim.cells, expected.cells) || claim.value !== expected.value) return false;
    return { reads: reads(snapshot, basis.support) };
  }

  function checkFill(ctx, snapshot, { step, claims, premises }) {
    if (!boardOK(ctx, snapshot) || !fields(step.args, ['clues']) ||
        !Array.isArray(step.args.clues) || step.args.clues.length !== 2 ||
        new Set(step.args.clues).size !== 2 ||
        !Array.isArray(claims) || !claims.length) return false;
    const basis = fillBasis(ctx, snapshot, step.args.clues[0], step.args.clues[1]);
    if (!basis) return false;
    if (basis.parityCells.length) {
      if (premises.length !== 1) return false;
      const parity = resolvedParity(premises[0], snapshot, ctx);
      if (!parity || parity.value !== 0 || !same(parity.cells, basis.parityCells)) return false;
    } else if (premises.length !== 0) return false;

    const seen = new Set();
    for (const claim of claims) {
      const prop = claim.prop;
      if (prop?.theory !== 'bool' || !fields(prop.body, ['cell', 'val']) ||
          !Number.isInteger(prop.body.cell) || !Number.isInteger(prop.body.val) ||
          seen.has(prop.body.cell) || snapshot.st[prop.body.cell] !== UNK) return false;
      const forced = basis.forced.find(item =>
        item.cell === prop.body.cell && item.val === prop.body.val);
      if (!forced) return false;
      seen.add(prop.body.cell);
    }
    const outputCells = claims.map(claim => claim.prop.body.cell);
    const support = [...basis.support, ...outputCells];
    return { reads: reads(snapshot, support) };
  }

  const refOf = fact => ({ kind: fact.kind, scope: fact.scope, id: fact.id });
  const nextId = snapshot => 1 + Math.max(0, ...(snapshot.facts || [])
    .filter(fact => fact.kind === 'prop' && fact.scope === snapshot.scope)
    .map(fact => fact.id));
  const hasProp = (snapshot, prop) => (snapshot.facts || []).some(fact =>
    fact.kind === 'prop' && fact.scope === snapshot.scope &&
    stable(fact.content) === stable(prop));

  function* generateParity(ctx, snapshot) {
    if (!boardOK(ctx, snapshot) || !Array.isArray(ctx.clues) || ctx.clues.length < 2) return;
    const cells = [];
    const seen = new Set();
    for (const clue of ctx.clues) {
      if (!clue || !Number.isInteger(clue.cell) || seen.has(clue.cell)) continue;
      seen.add(clue.cell);
      cells.push(clue.cell);
    }
    let work = PAIR_WORK;
    for (let i = 0; i < cells.length; i++) for (let j = 0; j < i; j++) {
      if (work-- <= 0) return;
      const basis = parityBasis(ctx, snapshot, cells[j], cells[i]);
      if (!basis?.exclusiveOrdinary.length) continue;
      const prop = { theory: THEORY, body: {
        cells: basis.exclusiveOrdinary, value: basis.parity,
      } };
      if (hasProp(snapshot, prop)) continue;
      const step = {
        kind: 'operator', op: OP_PARITY,
        args: { clues: sorted([cells[j], cells[i]]) },
        premises: [],
        claims: [{ id: nextId(snapshot), prop }],
        children: [],
      };
      yield { steps: [step], provider: 'composition', variant: OP_PARITY };
    }
  }

  function* generateFill(ctx, snapshot, objective) {
    if (!boardOK(ctx, snapshot) || !Array.isArray(ctx.clues) || ctx.clues.length < 2) return;
    const target = objective?.target;
    if (target && snapshot.st[target.cell] !== UNK) return;
    const cells = [];
    const seen = new Set();
    for (const clue of ctx.clues) {
      if (!clue || !Number.isInteger(clue.cell) || seen.has(clue.cell)) continue;
      seen.add(clue.cell);
      cells.push(clue.cell);
    }
    let work = PAIR_WORK;
    for (let i = 0; i < cells.length; i++) for (let j = 0; j < i; j++) {
      if (work-- <= 0) return;
      const basis = fillBasis(ctx, snapshot, cells[j], cells[i]);
      if (!basis) continue;
      let premise = null;
      if (basis.parityCells.length) {
        const wanted = { theory: THEORY, body: { cells: basis.parityCells, value: 0 } };
        const fact = (snapshot.facts || []).find(item => item.kind === 'prop' &&
          item.scope === snapshot.scope && stable(item.content) === stable(wanted));
        if (!fact) continue;
        premise = refOf(fact);
      }
      const chosen = target
        ? basis.forced.filter(item => item.cell === target.cell && item.val === target.value)
        : basis.forced;
      if (!chosen.length) continue;
      const id = nextId(snapshot);
      const step = {
        kind: 'operator', op: OP_FILL,
        args: { clues: sorted([cells[j], cells[i]]) },
        premises: premise ? [premise] : [],
        claims: chosen.map((item, index) => ({
          id: id + index,
          prop: { theory: 'bool', body: { cell: item.cell, val: item.val } },
        })),
        children: [],
      };
      yield { steps: [step], provider: 'composition', variant: OP_FILL };
    }
  }

  const operators = Object.freeze({
    [OP_PARITY]: Object.freeze({ check: checkParity, generate: generateParity }),
    [OP_FILL]: Object.freeze({ check: checkFill, generate: generateFill }),
  });
  const extension = Object.freeze({
    theories: Object.freeze({ [THEORY]: theory }),
    operators,
  });

  return Object.freeze({
    THEORY, OP_PARITY, OP_FILL, theory, operators, extension,
    checkParity, checkFill, generateParity, generateFill,
    analyzeParity: parityBasis, analyzeFill: fillBasis,
    budgets: Object.freeze({ pairs: PAIR_WORK }),
  });
});
