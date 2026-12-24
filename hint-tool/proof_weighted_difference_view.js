/*
 * Readable presentation for one [M] weighted-balance comparison.
 *
 * This module is intentionally independent of proof_algebra_view.js and the
 * shared renderer. inspect() reconstructs the two clue neighbourhoods from
 * the supplied before state and accepts only a two-clue, empty-subtract
 * balance whose remaining-reading gap equals the full weighted count of the
 * higher side's exclusive unknown cells. Every claimed assignment is checked
 * again from the same unchanged before state.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./proof_core.js'), require('./proof_view.js'));
  } else {
    root.HintProofWeightedDifferenceView = factory(root.HintEngine, root.HintProofCore, root.HintProofView);
  }
})(typeof self !== 'undefined' ? self : this, function (E, Core, View) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const sorted = cells => [...cells].sort((a, b) => a - b);
  const weightAt = (N, cell) => E.mineWeight(Math.floor(cell / N), cell % N, true);
  const attainable = (weights, target) =>
    target >= 0 && target <= weights.reduce((sum, weight) => sum + weight, 0) &&
    (target % 2 === 0 || weights.includes(1));

  function context(ctx, before, rule) {
    if (!ctx || ctx.multi !== true || ['liar', 'wall', 'cross', 'cancellation'].some(k => ctx[k]) ||
        !Core.validRows(ctx.N, ctx.rows, false) || !Array.isArray(ctx.clues) || before == null ||
        !(Array.isArray(before) || ArrayBuffer.isView(before)) || before.length !== ctx.N * ctx.N ||
        Array.from(before).some(x => x !== UNK && x !== SAFE && x !== MINE) ||
        !rule || !Number.isInteger(rule.clue) || !Number.isInteger(rule.minus) ||
        rule.clue === rule.minus) return null;

    const state = Array.from(before);
    const initial = Core.parseRows(ctx.N, ctx.rows, false);
    if (initial.some((x, cell) => x !== UNK && state[cell] !== x)) return null;

    // The catalog authorizes sources, but only the selected pair supplies
    // readings. Never read the value of an unselected catalog entry.
    const clues = [];
    for (const cell of [rule.clue, rule.minus]) {
      const matches = ctx.clues.filter(clue => clue && clue.cell === cell);
      if (matches.length !== 1) return null;
      clues.push({ cell, value: matches[0].value });
    }
    if (clues.some(clue => !Number.isInteger(clue.cell) || !Number.isInteger(clue.value)) ||
        Core.clueEvidenceError(ctx.N, ctx.rows, state, clues, true, false, false, false, false)) return null;

    // Explicit evidence must authorize both selected readings. Other clues,
    // rules and totals are allowed in the directory and are not read here.
    if (ctx.evidence !== undefined) {
      if (!Array.isArray(ctx.evidence)) return null;
      for (const clue of clues) {
        const matches = ctx.evidence.filter(item => item && item.kind === 'clue' && item.cell === clue.cell);
        if (!matches.length || matches.some(item => item.value !== clue.value)) return null;
      }
    }

    return {
      N: ctx.N,
      rows: ctx.rows,
      clues,
      adj: Core.buildAdj(ctx.N),
      state,
    };
  }

  function clueState(env, clue) {
    const neighbors = env.adj[clue.cell];
    if (!neighbors) return null;
    const knownMines = sorted(neighbors.filter(cell => env.state[cell] === MINE));
    const unknown = sorted(neighbors.filter(cell => env.state[cell] === UNK));
    const weights = new Map(unknown.map(cell => [cell, weightAt(env.N, cell)]));
    const knownPoints = knownMines.reduce((total, cell) => total + weightAt(env.N, cell), 0);
    const unknownMax = unknown.reduce((total, cell) => total + weights.get(cell), 0);
    return {
      clue: { ...clue },
      knownMines,
      knownPoints,
      unknown,
      unknownMax,
      need: clue.value - knownPoints,
      weights,
    };
  }

  function relationFromBefore(env, rule) {
    if (!rule || !Number.isInteger(rule.clue) || !Number.isInteger(rule.minus) ||
        rule.clue === rule.minus) return null;
    const leftClue = env.clues.find(clue => clue.cell === rule.clue);
    const rightClue = env.clues.find(clue => clue.cell === rule.minus);
    if (!leftClue || !rightClue) return null;

    const plus = clueState(env, leftClue);
    const minus = clueState(env, rightClue);
    if (!plus || !minus) return null;

    const plusSet = new Set(plus.unknown);
    const minusSet = new Set(minus.unknown);
    const shared = sorted(plus.unknown.filter(cell => minusSet.has(cell)));

    // The common cells must have the same per-cell weight in both clues.
    for (const cell of shared) {
      if (plus.weights.get(cell) !== minus.weights.get(cell)) return null;
    }

    let high, low;
    if (plus.need > minus.need) {
      high = plus;
      low = minus;
    } else if (minus.need > plus.need) {
      high = minus;
      low = plus;
    } else {
      return null;
    }

    const highUnknownSet = new Set(high.unknown);
    const lowUnknownSet = new Set(low.unknown);
    const highOnly = sorted(high.unknown.filter(cell => !lowUnknownSet.has(cell)));
    const lowOnly = sorted(low.unknown.filter(cell => !highUnknownSet.has(cell)));

    // This presentation describes two genuine exclusive groups and the
    // common region that cancels between them.
    if (!shared.length || !highOnly.length || !lowOnly.length) return null;

    const maxHigh = highOnly.reduce((total, cell) => total + high.weights.get(cell), 0);
    const difference = high.need - low.need;
    if (difference <= 0 || difference !== maxHigh) return null;

    // Both local readings and the forced common-cell contribution must be
    // feasible before the equality comparison is used as a direct proof.
    const highWeights = high.unknown.map(cell => high.weights.get(cell));
    const lowWeights = low.unknown.map(cell => low.weights.get(cell));
    const sharedWeights = shared.map(cell => low.weights.get(cell));
    if (!attainable(highWeights, high.need) || !attainable(lowWeights, low.need) ||
        !attainable(sharedWeights, low.need)) return null;

    return { high, low, shared, highOnly, lowOnly, maxHigh, difference };
  }

  function forcedOutcome(relation, cell) {
    if (!Number.isInteger(cell)) return null;
    if (relation.highOnly.includes(cell)) return { cell, val: MINE, side: 'high', weight: relation.high.weights.get(cell) };
    if (relation.lowOnly.includes(cell)) return { cell, val: SAFE, side: 'low', weight: relation.low.weights.get(cell) };
    return null;
  }

  function validStep(step, env) {
    const rule = step && step.rule;
    const items = step && step.conclusions;
    const count = step && step.count;
    if (!step || step.kind !== 'weighted-count' || !rule || rule.type !== 'weighted-balance' ||
        !Number.isInteger(rule.clue) || !Number.isInteger(rule.minus) || rule.clue === rule.minus ||
        !Array.isArray(rule.subtract) || rule.subtract.length !== 0 ||
        !Array.isArray(items) || !items.length || !count ||
        !Array.isArray(count.cells) || !count.cells.length || !Number.isInteger(count.value) ||
        new Set(items.map(item => item && item.cell)).size !== items.length ||
        items.some(item => !item || !Number.isInteger(item.cell) || ![SAFE, MINE].includes(item.val)) ||
        new Set(count.cells).size !== count.cells.length || count.cells.length !== items.length ||
        count.cells.some((cell, index) => !Number.isInteger(cell) || cell < 0 || cell >= env.N * env.N ||
          env.state[cell] !== UNK || index > 0 && cell <= count.cells[index - 1]) ||
        items.some(item => !count.cells.includes(item.cell))) return null;

    // weighted-count with conclusions is emitted for saturated groups: all
    // declared cells have the same value, and the count equals their total.
    if (new Set(items.map(item => item.val)).size !== 1) return null;
    const expectedCount = items.reduce((total, item) =>
      total + item.val * weightAt(env.N, item.cell), 0);
    if (count.value !== expectedCount) return null;
    return { rule, items, count };
  }

  function publicClue(info) {
    return {
      clue: { ...info.clue },
      knownMines: info.knownMines.slice(),
      knownPoints: info.knownPoints,
      unknown: info.unknown.slice(),
      unknownMax: info.unknownMax,
      need: info.need,
    };
  }

  function inspect(ctx, before, step) {
    const env = context(ctx, before, step && step.rule);
    if (!env) return null;
    const shape = validStep(step, env);
    if (!shape) return null;

    const relation = relationFromBefore(env, shape.rule);
    if (!relation) return null;

    // Check every cell named anywhere in the readable comparison from the
    // original before state. No earlier assignment from this step is applied.
    const forced = [];
    for (const item of [
      ...relation.highOnly.map(cell => ({ cell, val: MINE })),
      ...relation.lowOnly.map(cell => ({ cell, val: SAFE })),
    ].sort((a, b) => a.cell - b.cell)) {
      const fresh = relationFromBefore(env, shape.rule);
      const outcome = fresh && forcedOutcome(fresh, item.cell);
      if (!outcome || outcome.val !== item.val) return null;
      forced.push(outcome);
    }

    // Each declared conclusion is also checked independently against the same
    // unchanged before state, so no same-step propagation can satisfy it.
    const conclusions = [];
    for (const item of shape.items) {
      const fresh = relationFromBefore(env, shape.rule);
      const outcome = fresh && forcedOutcome(fresh, item.cell);
      if (!outcome || env.state[item.cell] !== UNK || outcome.val !== item.val) return null;
      conclusions.push(outcome);
    }
    if (new Set(conclusions.map(item => item.side)).size !== 1) return null;

    return {
      high: publicClue(relation.high),
      low: publicClue(relation.low),
      shared: relation.shared.slice(),
      sharedWeights: relation.shared.map(cell => ({
        cell,
        high: relation.high.weights.get(cell),
        low: relation.low.weights.get(cell),
      })),
      highOnly: relation.highOnly.slice(),
      lowOnly: relation.lowOnly.slice(),
      highOnlyWeights: relation.highOnly.map(cell => ({ cell, weight: relation.high.weights.get(cell) })),
      lowOnlyWeights: relation.lowOnly.map(cell => ({ cell, weight: relation.low.weights.get(cell) })),
      difference: relation.difference,
      maxHigh: relation.maxHigh,
      forced,
      conclusions,
      count: { cells: shape.count.cells.slice(), value: shape.count.value },
    };
  }

  function conclusionTitle(api, conclusions) {
    return [MINE, SAFE].map(val => {
      const cells = sorted(conclusions.filter(item => item.val === val).map(item => item.cell));
      if (!cells.length) return '';
      const name = cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
      return name + (cells.length === 1 ? (val === MINE ? '是雷' : '为空') : (val === MINE ? '全是雷' : '全为空'));
    }).filter(Boolean).join('，');
  }

  function groupName(api, cells) {
    return cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
  }

  function knownMinePhrase(api, ctx, info) {
    return info.knownMines.map(cell => {
      const row = Math.floor(cell / ctx.N), col = cell % ctx.N;
      const kind = ctx.rows[row][col] === 'F' ? '旗' : '已知雷';
      const weight = weightAt(ctx.N, cell);
      return `${weight === 2 ? '染色' : ''}${kind}${api.cell(cell)}（计 ${weight}）`;
    }).join('、');
  }

  function clueSentence(api, ctx, info) {
    const clue = api.clue(info.clue.cell);
    if (!info.knownMines.length) {
      return info.need === 0
        ? `${clue}的读数是 ${info.clue.value}，眼前没有旗，未知邻格一格雷也不能有。`
        : `${clue}的读数是 ${info.clue.value}，眼前没有旗，未知邻格还要计 ${info.need}。`;
    }
    return info.need === 0
      ? `${clue}的读数是 ${info.clue.value}，眼前已有${knownMinePhrase(api, ctx, info)}，未知邻格一格雷也不能有。`
      : `${clue}的读数是 ${info.clue.value}，眼前已有${knownMinePhrase(api, ctx, info)}，未知邻格还要计 ${info.need}。`;
  }

  function card(ctx, before, step, { number = 1, writer } = {}) {
    const analysis = inspect(ctx, before, step);
    if (!analysis) return null;
    const proofWriter = writer || View.createProofWriter(ctx);
    const reserved = [];
    if (analysis.shared.length > 1) reserved.push({ cells: analysis.shared, color: 'shared' });
    if (analysis.highOnly.length > 1) reserved.push({ cells: analysis.highOnly, color: 'blue' });
    if (analysis.lowOnly.length > 1) reserved.push({ cells: analysis.lowOnly, color: 'orange' });

    const rendered = proofWriter.card({
      number,
      before: Array.from(before),
      conclusions: analysis.conclusions.map(({ cell, val }) => ({ cell, val })),
      reserved,
      css: 'pweighted pweighted-difference',
      describe: api => {
        const highName = groupName(api, analysis.highOnly);
        const lowName = groupName(api, analysis.lowOnly);
        const sharedName = groupName(api, analysis.shared);
        const highClue = api.clue(analysis.high.clue.cell);
        const lowClue = api.clue(analysis.low.clue.cell);
        const title = conclusionTitle(api, analysis.conclusions);
        const highFill = analysis.highOnly.length === 1
          ? `即使${highName}是雷，也只计 ${analysis.maxHigh}，这是它最多能计的雷数`
          : `${highName}全部放雷也只计 ${analysis.maxHigh}，这是它最多能计的雷数`;
        const highForce = analysis.highOnly.length === 1
          ? `${highName}必须是雷`
          : `${highName}必须全放雷`;
        const lowForce = analysis.lowOnly.length === 1
          ? `${lowName}必须为空`
          : `${lowName}必须全为空`;
        return {
          title,
          text: [
            '在 [M] 规则下，染色格里的雷在线索中计 2，其余格有雷计 1。',
            clueSentence(api, ctx, analysis.high),
            clueSentence(api, ctx, analysis.low),
            `两条线索共同看到的未知格${sharedName}，每一格在两条线索里的计法相同，共同的雷数一样，比较时可以略过。`,
            `只看各自独有的未知格。${highClue}还要计 ${analysis.high.need}，${lowClue}还要计 ${analysis.low.need}，前者多要 ${analysis.difference}。${highFill}；它正好等于前者多要的雷数。`,
            `因此${highForce}，${lowForce}。所以${title}。`,
          ],
        };
      },
    });
    return { analysis, card: rendered, writer: proofWriter };
  }

  function render(ctx, before, step, options = {}) {
    const built = card(ctx, before, step, options);
    if (!built) return null;
    return {
      analysis: built.analysis,
      card: built.card,
      html: built.writer.html(ctx, [built.card]),
      text: built.writer.text([built.card]),
    };
  }

  return { inspect, card, render };
});
