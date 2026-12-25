/*
 * Reader-facing cards for a forward count relay:
 *
 *   clue subset upper bound
 *   -> upper bound plus capacity cells
 *   -> another clue leaves a positive lower bound
 *   -> a third clue fills its remainder as safe cells.
 *
 * The recognizer reads the verified replay and checks the four published
 * relations.  It never verifies or creates a certificate.  Cards are written
 * through the common ProofWriter; stable colors come from disjoint atoms of
 * the four displayed sets, so the same relation works with other clue cells,
 * readings, directions, and variable group sizes.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'));
  else
    root.HintProofCountRelayView = factory(root.HintProofCore, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Core, View) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OPS = Object.freeze(['remainder', 'sum', 'remainder', 'remainder']);
  const CHANGED_CLUE_READING_FLAGS = Object.freeze([
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e',
  ]);
  const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|坐标|undefined|NaN|\u0001|\u0002/;
  const PLAIN_FORMULA = /[=＋−≤≥+]/;
  const COLORS = Object.freeze({
    upper: 'violet',
    capacity: 'blue',
    lower: 'orange',
    rest: 'mint',
    spare: Object.freeze(['rose', 'gold', 'indigo', 'lime']),
  });

  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const uniqueSorted = cells => sorted(new Set(cells));
  const stable = value => value === null || typeof value !== 'object'
    ? JSON.stringify(value)
    : Array.isArray(value)
      ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const same = (a, b) => stable(a) === stable(b);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const validCells = (cells, n) => Array.isArray(cells) && cells.length > 0 &&
    new Set(cells).size === cells.length &&
    cells.every(cell => Number.isInteger(cell) && cell >= 0 && cell < n);
  const vector = (value, n) => {
    if (!Array.isArray(value) && !ArrayBuffer.isView(value)) return null;
    const out = Array.from(value);
    return out.length === n && out.every(v => v === UNK || v === SAFE || v === MINE) ? out : null;
  };
  const stripHtml = value => String(value).replace(/<[^>]*>/g, '');

  function boundStep(step, side, value) {
    return step?.kind === 'bound' && Number.isSafeInteger(step.id) && step.id > 0 &&
      step.bound && step.bound.side === side && step.bound.value === value &&
      validCells(step.bound.cells, Number.MAX_SAFE_INTEGER);
  }

  function clueState(state, clue, adj) {
    const around = adj[clue.cell];
    const unknown = sorted(around.filter(cell => state[cell] === UNK));
    const flags = around.filter(cell => state[cell] === MINE);
    const need = clue.value - flags.length;
    return need >= 0 && need <= unknown.length ? { unknown, flags, need } : null;
  }

  // The local count below is valid only for the ordinary eight-neighbor
  // reading. Whole-board restrictions (conn/domino/balance/outside/quad/
  // triple/snake/total) leave that reading intact, but these flags or clue
  // overrides change what a displayed clue number means.
  function hasChangedClueReading(proof) {
    if (!proof || CHANGED_CLUE_READING_FLAGS.some(flag => proof[flag] === true))
      return true;
    return Array.isArray(proof?.clues) && proof.clues.some(clue =>
      clue && typeof clue === 'object' &&
      CHANGED_CLUE_READING_FLAGS.some(flag => clue[flag] === true));
  }

  function colorPlan(info) {
    const semantic = [
      { key: 'upper', cells: info.upper.cells, color: COLORS.upper },
      { key: 'capacity', cells: info.capacityCells, color: COLORS.capacity },
      { key: 'lower', cells: info.lower.cells, color: COLORS.lower },
      { key: 'rest', cells: info.rest.cells, color: COLORS.rest },
    ];
    const members = new Map();
    for (let bit = 0; bit < semantic.length; bit++) {
      for (const cell of semantic[bit].cells) {
        if (!members.has(cell)) members.set(cell, 0);
        members.set(cell, members.get(cell) | (1 << bit));
      }
    }
    const byMask = new Map();
    for (const [cell, mask] of members) {
      if (!byMask.has(mask)) byMask.set(mask, []);
      byMask.get(mask).push(cell);
    }
    for (const cells of byMask.values()) cells.sort((a, b) => a - b);

    let spare = 0;
    const atoms = [...byMask.entries()].sort((a, b) => a[0] - b[0]).map(([mask, cells]) => {
      const exact = semantic.find((_, bit) => mask === 1 << bit);
      const color = exact?.color || COLORS.spare[spare++] || null;
      return { mask, cells, color: cells.length > 1 ? color : null };
    });
    if (atoms.some(atom => atom.cells.length > 1 && !atom.color)) return null;
    return {
      semantic,
      atoms,
      reserved: atoms.filter(atom => atom.color)
        .map(atom => ({ cells: atom.cells.slice(), color: atom.color })),
      atomsOf(cells) {
        const wanted = new Set(cells);
        return atoms.filter(atom => atom.cells.some(cell => wanted.has(cell)));
      },
    };
  }

  function analyze(proof, trace) {
    if (!proof || proof.version !== 1 || proof.mode !== 'direct' ||
        !proof.root || proof.root.direct !== true || proof.root.assume !== null ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length !== 4 ||
        !Number.isInteger(proof.N) || proof.N < 1 || hasChangedClueReading(proof) ||
        !Core.validRows(proof.N, proof.rows, false) ||
        !Core.validTarget(proof.target, proof.N * proof.N) ||
        !Array.isArray(proof.clues) || proof.clues.length < 3)
      return null;
    const N = proof.N, n = N * N, initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (initial[proof.target.cell] !== UNK) return null;
    const traceBefore = vector(trace?.before, n);
    const traceAssumed = vector(trace?.assumed, n);
    const traceAfter = vector(trace?.after, n);
    if (!same(Array.from(proof.facts || []), initial) ||
        Core.clueEvidenceError(N, proof.rows, initial, proof.clues,
          false, false, false, false, false) !== null ||
        !trace || trace.version !== 1 || trace.scope !== 'root' ||
        trace.status !== 'proved' || !same(trace.target, proof.target) ||
        !same(trace.imports, []) || !same(trace.assumptions, []) ||
        !same(trace.finish, { type: 'goal' }) || !Array.isArray(trace.steps) ||
        trace.steps.length !== 4 || !same(traceBefore, initial) ||
        !same(traceAssumed, initial) || !traceAfter)
      return null;

    const expectedInitial = initial.slice();
    let expected = initial.slice();
    for (let index = 0; index < 4; index++) {
      const entry = trace.steps[index], step = entry?.step;
      const before = vector(entry?.before, n), after = vector(entry?.after, n);
      if (!entry || entry.index !== index || entry.version !== 1 ||
          entry.scope !== 'root' || !Array.isArray(entry.children) || entry.children.length ||
          !step || !same(step, proof.root.steps[index]) ||
          !same(before, expected) || !after || !Array.isArray(entry.facts) || !entry.facts.length)
        return null;
      expected = after;
    }
    if (!same(expected, traceAfter) ||
        expected[proof.target.cell] !== proof.target.value ||
        !same(initial, expectedInitial))
      return null;

    const adj = Core.buildAdj(N), clues = new Map(proof.clues.map(clue => [clue.cell, clue]));
    const steps = proof.root.steps, entries = trace.steps;
    if (new Set(steps.map(step => step.id)).size !== steps.length) return null;
    const stateAt = index => Array.from(entries[index].before);
    const boundRecorded = (index, step) => entries[index].facts.some(fact =>
      fact?.kind === 'bound' && fact.id === step.id &&
      fact.scope === 'root' && same(fact.content, step.bound));

    const upperStep = steps[0], upperState = stateAt(0);
    if (!boundStep(upperStep, 'max', upperStep?.bound?.value) ||
        !boundRecorded(0, upperStep) || upperStep.rule?.type !== 'remainder' ||
        !Array.isArray(upperStep.rule.from) || upperStep.rule.from.length !== 1 ||
        upperStep.rule.from[0]?.kind !== 'clue' || upperStep.rule.from[0]?.side !== 'max')
      return null;
    const upperClue = clues.get(upperStep.rule.from[0].cell);
    if (!upperClue) return null;
    const upperClueState = clueState(upperState, upperClue, adj);
    const upperCells = sorted(upperStep.bound.cells);
    if (!upperClueState || upperStep.bound.value !== Math.min(upperClueState.need, upperCells.length) ||
        upperStep.bound.value >= upperCells.length ||
        !upperCells.every(cell => upperClueState.unknown.includes(cell)))
      return null;

    const sumStep = steps[1], sumState = stateAt(1);
    if (!boundStep(sumStep, 'max', sumStep?.bound?.value) ||
        !boundRecorded(1, sumStep) || sumStep.rule?.type !== 'sum' ||
        !Array.isArray(sumStep.rule.from) || sumStep.rule.from.length < 2)
      return null;
    let sawUpper = 0;
    const capacityParts = [];
    for (const part of sumStep.rule.from) {
      if (part?.kind === 'bound' && part.id === upperStep.id) {
        sawUpper++;
      } else if (part?.kind === 'capacity' && validCells(part.cells, n)) {
        if (!part.cells.every(cell => sumState[cell] === UNK)) return null;
        capacityParts.push(sorted(part.cells));
      } else {
        return null;
      }
    }
    const capacityCells = sorted(capacityParts.flat());
    const sumCells = sorted(sumStep.bound.cells);
    if (sawUpper !== 1 || !capacityParts.length ||
        new Set(capacityCells).size !== capacityCells.length ||
        capacityCells.some(cell => upperCells.includes(cell)) ||
        !sameCells(sumCells, uniqueSorted([...upperCells, ...capacityCells])) ||
        sumStep.bound.value !== upperStep.bound.value + capacityCells.length)
      return null;

    const lowerStep = steps[2], lowerState = stateAt(2);
    if (!boundStep(lowerStep, 'min', lowerStep?.bound?.value) ||
        !boundRecorded(2, lowerStep) || lowerStep.rule?.type !== 'remainder' ||
        !Array.isArray(lowerStep.rule.from) || lowerStep.rule.from.length !== 2)
      return null;
    const lowerClueTerm = lowerStep.rule.from.find(part => part?.kind === 'clue' && part.side === 'min');
    const lowerBoundTerm = lowerStep.rule.from.find(part => part?.kind === 'bound');
    const lowerClue = clues.get(lowerClueTerm?.cell);
    if (!lowerClue || lowerBoundTerm?.id !== sumStep.id) return null;
    const lowerClueState = clueState(lowerState, lowerClue, adj);
    if (!lowerClueState ||
        !sumCells.every(cell => lowerClueState.unknown.includes(cell)))
      return null;
    const lowerCells = sorted(lowerState.map((value, cell) =>
      value === UNK ? cell : -1).filter(cell => cell >= 0 &&
      lowerClueState.unknown.includes(cell) && !sumCells.includes(cell)));
    const lowerNeed = lowerClueState.need - sumStep.bound.value;
    if (!lowerCells.length || lowerNeed <= 0 || lowerStep.bound.value !== lowerNeed ||
        !sameCells(sorted(lowerStep.bound.cells), lowerCells))
      return null;

    const restStep = steps[3], restState = stateAt(3);
    if (!boundStep(restStep, 'max', 0) || !boundRecorded(3, restStep) ||
        restStep.rule?.type !== 'remainder' ||
        !Array.isArray(restStep.rule.from) || restStep.rule.from.length !== 2)
      return null;
    const restClueTerm = restStep.rule.from.find(part => part?.kind === 'clue' && part.side === 'max');
    const restBoundTerm = restStep.rule.from.find(part => part?.kind === 'bound');
    const restClue = clues.get(restClueTerm?.cell);
    if (!restClue || restBoundTerm?.id !== lowerStep.id ||
        !lowerCells.every(cell => restState[cell] === UNK))
      return null;
    const restClueState = clueState(restState, restClue, adj);
    if (!restClueState || restClueState.need !== lowerStep.bound.value ||
        !lowerCells.every(cell => restClueState.unknown.includes(cell)))
      return null;
    const restCells = restClueState.unknown.filter(cell => !lowerCells.includes(cell));
    const conclusions = restStep.conclusions;
    if (!restCells.length || !restCells.includes(proof.target.cell) ||
        !sameCells(sorted(restStep.bound.cells), restCells) ||
        !Array.isArray(conclusions) || conclusions.length !== restCells.length ||
        !restCells.every(cell => conclusions.some(item => item.cell === cell && item.val === SAFE)) ||
        !restCells.every(cell => expected[cell] === SAFE))
      return null;
    if (new Set([upperClue.cell, lowerClue.cell, restClue.cell]).size !== 3 ||
        proof.target.value !== SAFE)
      return null;

    const info = {
      N, n, initial, expected, adj,
      target: proof.target,
      clues: proof.clues,
      entries,
      traceSteps: [[0], [1, 2], [3]],
      upper: { index: 0, step: upperStep, clue: upperClue, clueState: upperClueState,
        cells: upperCells, value: upperStep.bound.value },
      sum: { index: 1, step: sumStep, cells: sumCells,
        capacityParts, capacityCells },
      lower: { index: 2, step: lowerStep, clue: lowerClue, clueState: lowerClueState,
        cells: lowerCells, value: lowerStep.bound.value },
      rest: { index: 3, step: restStep, clue: restClue, clueState: restClueState,
        cells: restCells },
      capacityCells,
      upperCells,
      lowerCells,
      restCells,
    };
    info.colorPlan = colorPlan(info);
    return info.colorPlan ? info : null;
  }

  function setWriter(info, card, traceIndexes, atoms, conclusions) {
    card.scope = 'root';
    card.role = 'derive';
    card.traceSteps = traceIndexes.slice();
    card.proof = {
      number: card.number,
      scope: 'root',
      role: 'derive',
      atoms: atoms.slice(),
      traceSteps: traceIndexes.slice(),
      conclusions: conclusions.map(item => ({ ...item })),
      premises: traceIndexes.map(index => info.entries[index].step.rule?.type || info.entries[index].step.kind),
      cardReferences: [],
    };
    return card;
  }

  function render(proof, trace, options = {}) {
    const info = analyze(proof, trace);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter({ N: info.N, clues: info.clues, target: info.target });
    const { colorPlan: plan } = info;
    const setRef = (api, cells) => plan.atomsOf(cells).map(atom =>
      atom.cells.length > 1
        ? api.group(atom.cells)
        : atom.cells[0] === info.target.cell ? api.letter(atom.cells[0]) : api.cell(atom.cells[0])
    ).join('、');
    const remainingLine = (api, clue, clueState) => clueState.flags.length
      ? `${api.clue(clue.cell)} 周围已有 ${clueState.flags.length} 颗已知雷，未翻开的邻格还要放 ${clueState.need} 颗雷。`
      : `${api.clue(clue.cell)} 未翻开的邻格合起来恰有 ${clueState.need} 颗雷。`;

    const before = info.initial.slice();
    const card1 = writer.card({
      number: 1,
      before,
      conclusions: [],
      reserved: plan.reserved,
      describe: api => {
        const upper = setRef(api, info.upperCells);
        const position = info.upperCells.length === info.upper.clueState.unknown.length
          ? `${upper}就在这些邻格中`
          : `${upper}只占其中 ${info.upperCells.length} 格`;
        return {
          title: `${upper}至多 ${info.upper.value} 颗雷`,
          text: [
            remainingLine(api, info.upper.clue, info.upper.clueState),
            `${position}，所以${upper}至多有 ${info.upper.value} 颗雷。`,
          ],
        };
      },
    });
    card1.before = before.slice();
    setWriter(info, card1, info.traceSteps[0], ['remainder'], []);

    const card2 = writer.card({
      number: 2,
      before,
      conclusions: [],
      reserved: plan.reserved,
      describe: api => {
        const upper = setRef(api, info.upperCells);
        const capacity = setRef(api, info.capacityCells);
        const lower = setRef(api, info.lowerCells);
        return {
          title: `${lower}至少 ${info.lower.value} 颗雷`,
          text: [
            `${api.clue(info.lower.clue.cell)} 未翻开的邻格正好分成${upper}、${capacity}和${lower}。`,
            `前一卡已经说明${upper}至多有 ${info.upper.value} 颗雷；${capacity}只有 ${info.capacityCells.length} 格，全放雷也只有 ${info.capacityCells.length} 颗。`,
            `这些未翻开的邻格需要 ${info.lower.clueState.need} 颗雷，因此${lower}至少要有 ${info.lower.value} 颗雷。`,
          ],
        };
      },
    });
    card2.before = before.slice();
    setWriter(info, card2, info.traceSteps[1], ['sum', 'remainder'], []);

    const card3 = writer.card({
      number: 3,
      before,
      conclusions: info.restCells.map(cell => ({ cell, val: SAFE })),
      reserved: plan.reserved,
      describe: api => {
        const lower = setRef(api, info.lowerCells);
        const rest = setRef(api, info.restCells);
        const target = api.letter(info.target.cell);
        const onlyTarget = info.restCells.length === 1 && info.restCells[0] === info.target.cell;
        const blocked = onlyTarget ? `${target}不能是雷` : `${rest}里不能再放雷`;
        const limit = info.rest.clueState.flags.length
          ? `周围已有 ${info.rest.clueState.flags.length} 颗已知雷，未翻开的邻格只允许 ${info.rest.clueState.need} 颗雷`
          : `只允许 ${info.rest.clueState.need} 颗雷`;
        return {
          title: `${target}为空`,
          text: [
            `${api.clue(info.rest.clue.cell)} ${limit}。${lower}已经至少有 ${info.lower.value} 颗雷，因此这些雷都落在${lower}里，${blocked}。`,
            ...(onlyTarget ? [] : [`${rest}中的 ${target} 为空。`]),
          ],
        };
      },
    });
    const conclusions = info.restCells.map(cell => ({ cell, val: SAFE }));
    card3.before = before.slice();
    setWriter(info, card3, info.traceSteps[2], ['remainder', 'count.fill'], conclusions);

    const cards = [card1, card2, card3];
    const expectedAfter = [info.entries[0].after, info.entries[2].after, info.entries[3].after]
      .map(value => Array.from(value));
    for (let index = 0; index < cards.length; index++) {
      const card = cards[index];
      if (!same(Array.from(card.after), expectedAfter[index]) ||
          card.before.some((value, cell) => value !== info.initial[cell]))
        return null;
      if (card.opts.letters.has(info.target.cell) && card.opts.letters.get(info.target.cell) !== 'A')
        return null;
      for (const atom of plan.atoms) {
        if (atom.cells.length < 2) continue;
        const used = atom.cells.every(cell => card.opts.regionColors.has(cell));
        if (used && atom.cells.some(cell => card.opts.regionColors.get(cell) !== atom.color))
          return null;
      }
      const plain = stripHtml(card.title) + '\n' + stripHtml(card.text);
      if (BANNED.test(plain) || PLAIN_FORMULA.test(plain) || /[?？]\s*$/.test(stripHtml(card.title)))
        return null;
    }

    const html = writer.html(proof, cards, options.assumedCells || []);
    const text = writer.text(cards);
    if (BANNED.test(text) || PLAIN_FORMULA.test(text)) return null;
    return { analysis: info, writer, cards, html, text };
  }

  return Object.freeze({
    OPS,
    COLORS,
    analyze,
    render,
    html: (proof, trace, options) => render(proof, trace, options)?.html || null,
    text: (proof, trace, options) => render(proof, trace, options)?.text || null,
  });
});
