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
  const MINE_FILL_COLORS = Object.freeze({
    rest: 'blue',
    groups: Object.freeze(['violet', 'orange', 'rose', 'gold', 'indigo', 'lime', 'mint']),
  });
  const NON_ORDINARY_V_FLAGS = Object.freeze([
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e',
    'snake', 'balance', 'conn', 'outside', 'quad', 'triple', 'domino',
  ]);
  const INPUT_RULE_FLAGS = NON_ORDINARY_V_FLAGS;
  const MINE_FILL_BANNED = /名额|容量|份雷|扣除|扣减|算式|计数扣减|联立|反证|分类|假设|枚举|坐标|undefined|NaN|\u0001|\u0002/;
  const MINE_FILL_FORMULA = /[=＋−≤≥+×÷]/;
  const COORDINATE_TEXT = /\(\s*\d+\s*,\s*\d+\s*\)/;

  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const uniqueSorted = cells => sorted(new Set(cells));
  const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);
  const plain = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const keysExactly = (value, keys) => plain(value) &&
    Object.keys(value).length === keys.length && keys.every(key => own(value, key));
  const validSortedCells = (cells, n) =>
    validCells(cells, n) && sameCells(cells, sorted(cells));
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

  // The new mine-fill card is limited to the ordinary V base. Whole-board
  // variants and changed clue readings keep their own checked views.
  function hasNonOrdinaryV(proof) {
    if (!plain(proof)) return true;
    if (NON_ORDINARY_V_FLAGS.some(flag => proof[flag] === true)) return true;
    if (proof.total !== null && proof.total !== undefined) return true;
    if (!Array.isArray(proof.clues) || proof.clues.some(clue =>
      !keysExactly(clue, ['cell', 'value']))) return true;
    return false;
  }

  function failInputBinding(message) {
    const error = new Error(message);
    error.inputBinding = true;
    throw error;
  }

  // Bind a public render call to the original hint input when one is supplied.
  // The proof still carries the checked target/evidence; this guard rejects a
  // mismatched input instead of silently falling back to an unbound card.
  function validateInputBinding(proof, input, { allowRules = false } = {}) {
    if (!plain(input))
      failInputBinding('原始输入不是普通对象');
    if (input.N !== proof.N || !Array.isArray(input.rows) ||
        input.rows.length !== proof.rows.length ||
        input.rows.some((row, index) => row !== proof.rows[index]))
      failInputBinding('证明盘面与原始输入不一致');
    if (!plain(input.target) || input.target.cell !== proof.target.cell ||
        input.target.value !== proof.target.value)
      failInputBinding('证明目标与原始输入不一致');
    if (!Array.isArray(input.evidence))
      failInputBinding('原始输入缺少最小 evidence');
    const clues = new Map();
    for (const item of input.evidence) {
      if (!plain(item) || typeof item.kind !== 'string')
        failInputBinding('原始输入 evidence 只接受不重复的线索');
      if (item.kind !== 'clue') {
        // The legacy relay accepts whole-board rule markers in its original
        // input.  The new mine-fill view is restricted to ordinary V only.
        if (!allowRules) failInputBinding('原始输入 evidence 只接受不重复的线索');
        continue;
      }
      if (!Number.isSafeInteger(item.cell) || !Number.isInteger(item.value) ||
          clues.has(item.cell) ||
          Object.keys(item).some(key => !['kind', 'cell', 'value'].includes(key)))
        failInputBinding('原始输入 evidence 只接受不重复的线索');
      clues.set(item.cell, item.value);
    }
    if (!Array.isArray(proof.clues) || proof.clues.length !== clues.size ||
        proof.clues.some(clue => clues.get(clue.cell) !== clue.value))
      failInputBinding('证明授权线索与原始输入最小 evidence 不一致');
    if (own(input, 'total') && input.total !== null && input.total !== undefined &&
        (!allowRules || proof.total !== input.total))
      failInputBinding('原始输入不得携带未使用总雷数');
    for (const flag of INPUT_RULE_FLAGS) {
      if (own(input, flag) && input[flag] !== undefined && input[flag] !== false &&
          (!allowRules || proof[flag] !== true))
        failInputBinding('原始输入启用了未使用规则：' + flag);
    }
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

  function analyzeRelay(proof, trace) {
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

  function renderRelay(proof, info, options = {}) {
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

  // General sum/remainder mine fill.  The final remainder names a whole clue
  // and one or more disjoint groups; recursive sum bounds are flattened to
  // their clue/capacity atoms.  Every accepted group count is read from the
  // publicly replayed trace, never matched by board coordinates or group count.
  function analyzeMineFill(proof, trace) {
    try { return analyzeMineFillUnsafe(proof, trace); }
    catch (_) { return null; }
  }

  function analyzeMineFillUnsafe(proof, trace) {
    if (!plain(proof) || proof.version !== 1 || proof.mode !== 'direct' ||
        !plain(proof.root) || proof.root.direct !== true || proof.root.assume !== null ||
        !Array.isArray(proof.root.steps) || !proof.root.steps.length ||
        !Number.isInteger(proof.N) || proof.N < 1 ||
        hasNonOrdinaryV(proof) || hasChangedClueReading(proof) ||
        !Core.validRows(proof.N, proof.rows, false) ||
        !Core.validTarget(proof.target, proof.N * proof.N) ||
        proof.target.value !== MINE ||
        !Array.isArray(proof.clues) || !proof.clues.length)
      return null;
    const N = proof.N, n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (initial[proof.target.cell] !== UNK) return null;
    if (!same(Array.from(proof.facts || []), initial) ||
        Core.clueEvidenceError(N, proof.rows, initial, proof.clues,
          false, false, false, false, false) !== null)
      return null;
    const traceBefore = vector(trace?.before, n);
    const traceAssumed = vector(trace?.assumed, n);
    const traceAfter = vector(trace?.after, n);
    if (!trace || trace.version !== 1 || trace.scope !== 'root' ||
        trace.status !== 'proved' || !same(trace.target, proof.target) ||
        !same(trace.imports, []) || !same(trace.assumptions, []) ||
        !same(trace.finish, { type: 'goal' }) ||
        !Array.isArray(trace.steps) ||
        trace.steps.length !== proof.root.steps.length ||
        !same(traceBefore, initial) || !same(traceAssumed, initial) ||
        !traceAfter)
      return null;

    const adj = Core.buildAdj(N);
    const clues = new Map(proof.clues.map(clue => [clue.cell, clue]));
    const steps = proof.root.steps;
    const entries = trace.steps;
    const lastIndex = steps.length - 1;
    const stepInfos = [];
    const stepById = new Map();
    for (let index = 0; index < steps.length; index++) {
      const step = steps[index], entry = entries[index];
      const before = vector(entry?.before, n), after = vector(entry?.after, n);
      if (!entry || entry.index !== index || entry.version !== 1 ||
          entry.scope !== 'root' || !Array.isArray(entry.children) ||
          entry.children.length || !plain(step) || !same(step, entry.step) ||
          !same(before, initial) || !after ||
          !Array.isArray(entry.facts) || entry.facts.length !== 1 ||
          !Array.isArray(entry.refs) || !same(entry.refs, step.rule?.from) ||
          !Array.isArray(entry.premises))
        return null;
      if (step.kind !== 'bound' || !Number.isSafeInteger(step.id) ||
          step.id !== index + 1 || !plain(step.bound) || !plain(step.rule) ||
          !Array.isArray(step.rule.from) || !step.rule.from.length ||
          !validSortedCells(step.bound.cells, n) ||
          !['min', 'max', 'exact'].includes(step.bound.side) ||
          !Number.isInteger(step.bound.value) || step.bound.value < 0 ||
          step.bound.value > step.bound.cells.length)
        return null;
      const fact = entry.facts[0];
      if (!keysExactly(fact, ['content', 'id', 'kind', 'scope']) ||
          fact.kind !== 'bound' || fact.id !== step.id ||
          fact.scope !== 'root' || !same(fact.content, step.bound))
        return null;
      if (index < lastIndex) {
        if (step.rule.type !== 'sum' ||
            !['max', 'exact'].includes(step.bound.side) ||
            (step.conclusions !== undefined &&
              (!Array.isArray(step.conclusions) || step.conclusions.length)) ||
            !same(after, before))
          return null;
      } else if (step.rule.type !== 'remainder' ||
          !['min', 'exact'].includes(step.bound.side) ||
          !Array.isArray(step.conclusions) || !step.conclusions.length)
        return null;
      const info = { index, step, entry, before, after };
      stepInfos.push(info);
      stepById.set(step.id, info);
    }

    const resolvedCache = new Map();
    function resolveTerms(index) {
      if (resolvedCache.has(index)) return resolvedCache.get(index);
      const info = stepInfos[index], step = info.step, entry = info.entry;
      const before = info.before, from = step.rule.from;
      if (!Array.isArray(entry.premises) || entry.premises.length !== from.length)
        return null;
      const terms = [];
      for (let i = 0; i < from.length; i++) {
        const ref = from[i], premise = entry.premises[i];
        if (!plain(ref) || !plain(premise) || !same(premise.ref, ref))
          return null;
        if (ref.kind === 'clue') {
          if (!keysExactly(ref, ['cell', 'kind', 'side']) ||
              !['min', 'max', 'exact'].includes(ref.side) ||
              !Number.isSafeInteger(ref.cell) || ref.cell < 0 || ref.cell >= n)
            return null;
          const clue = clues.get(ref.cell);
          if (!clue) return null;
          const around = adj[ref.cell];
          const unknown = around.filter(cell => before[cell] === UNK)
            .sort((a, b) => a - b);
          const known = around.filter(cell => before[cell] === MINE).length;
          const need = clue.value - known;
          if (need < 0 || need > unknown.length) return null;
          const source = {
            cells: unknown, side: 'exact', value: need, known,
            clue: { cell: clue.cell, value: clue.value }, all: around.slice(),
          };
          const fact = { cells: unknown, side: ref.side, value: need };
          if (!keysExactly(premise, ['fact', 'ref', 'source']) ||
              !same(premise.source, source) || !same(premise.fact, fact))
            return null;
          terms.push({
            kind: 'clue', ref, clue, cells: unknown.slice(), side: ref.side,
            value: need, exact: true, known, source,
            fact: { cells: unknown.slice(), side: ref.side, value: need },
          });
        } else if (ref.kind === 'capacity') {
          if (!keysExactly(ref, ['cells', 'kind']) ||
              !validSortedCells(ref.cells, n) ||
              !ref.cells.every(cell => before[cell] === UNK))
            return null;
          const fact = {
            cells: ref.cells.slice(), side: 'max', value: ref.cells.length,
          };
          if (!keysExactly(premise, ['fact', 'ref']) ||
              !same(premise.fact, fact))
            return null;
          terms.push({
            kind: 'capacity', ref, cells: ref.cells.slice(), side: 'max',
            value: ref.cells.length, exact: false, fact,
          });
        } else if (ref.kind === 'bound') {
          if (!keysExactly(ref, ['id', 'kind']) ||
              !Number.isSafeInteger(ref.id) || ref.id < 1)
            return null;
          const earlier = stepById.get(ref.id);
          if (!earlier || earlier.index >= index) return null;
          if (!keysExactly(premise, ['fact', 'ref']) ||
              !same(premise.fact, earlier.step.bound))
            return null;
          terms.push({
            kind: 'bound', ref, id: ref.id, stepIndex: earlier.index,
            cells: earlier.step.bound.cells.slice(),
            side: earlier.step.bound.side,
            value: earlier.step.bound.value, fact: earlier.step.bound,
          });
        } else return null;
      }
      // The public replay records every read cell and its board value.
      const readCells = [];
      for (const term of terms)
        for (const cell of term.fact.cells)
          if (!readCells.includes(cell)) readCells.push(cell);
      readCells.sort((a, b) => a - b);
      const expectedReads = readCells.map(cell => ({ cell, val: before[cell] }));
      const seen = new Set(readCells);
      for (const term of terms) {
        if (term.kind !== 'clue') continue;
        for (const cell of adj[term.ref.cell]) {
          if (seen.has(cell)) continue;
          seen.add(cell);
          expectedReads.push({ cell, val: before[cell] });
        }
      }
      if (!Array.isArray(entry.reads) || !same(entry.reads, expectedReads))
        return null;
      resolvedCache.set(index, terms);
      return terms;
    }

    const finalInfo = stepInfos[lastIndex];
    const finalStep = finalInfo.step, finalBound = finalStep.bound;
    const finalTerms = resolveTerms(lastIndex);
    if (!finalTerms || finalTerms.length < 2) return null;
    const base = finalTerms[0];
    if (base.kind !== 'clue' || base.side !== finalBound.side ||
        !['min', 'exact'].includes(base.side) || base.exact !== true)
      return null;
    const parts = finalTerms.slice(1);
    const allowedPartSides = finalBound.side === 'exact'
      ? ['exact'] : ['max', 'exact'];
    if (parts.some(part => !allowedPartSides.includes(part.side))) return null;

    const usedSum = new Set();
    function flattenTerm(term, allowedSides) {
      if (!allowedSides.includes(term.side)) return null;
      if (term.kind === 'clue' || term.kind === 'capacity') {
        if (term.kind === 'capacity' && !allowedSides.includes('max'))
          return null;
        return {
          atoms: [{ ...term }], cells: term.cells.slice(),
          value: term.value, side: term.side,
        };
      }
      if (term.kind !== 'bound') return null;
      const info = stepInfos[term.stepIndex];
      if (!info || info.step.rule.type !== 'sum' ||
          !['max', 'exact'].includes(info.step.bound.side))
        return null;
      const side = info.step.bound.side;
      if (!allowedSides.includes(side) || usedSum.has(info.index))
        return null;
      usedSum.add(info.index);
      const terms = resolveTerms(info.index);
      if (!terms) return null;
      const atoms = [], cells = [];
      let value = 0;
      for (const child of terms) {
        if (child.side !== side) return null;
        const expanded = flattenTerm(child, [side]);
        if (!expanded) return null;
        atoms.push(...expanded.atoms);
        cells.push(...expanded.cells);
        value += expanded.value;
      }
      const union = uniqueSorted(cells);
      if (union.length !== cells.length ||
          !sameCells(info.step.bound.cells, union) ||
          info.step.bound.value !== value)
        return null;
      return { atoms, cells: union, value, side };
    }

    const groupAtoms = [];
    for (const part of parts) {
      const expanded = flattenTerm(part, allowedPartSides);
      if (!expanded) return null;
      groupAtoms.push(...expanded.atoms);
    }
    if (usedSum.size !== lastIndex) return null;
    for (let index = 0; index < lastIndex; index++)
      if (!usedSum.has(index)) return null;
    if (!groupAtoms.length ||
        groupAtoms.length > MINE_FILL_COLORS.groups.length)
      return null;

    const restCells = finalBound.cells.slice();
    if (!restCells.length || !restCells.includes(proof.target.cell) ||
        finalBound.value !== restCells.length)
      return null;
    const occupied = new Set();
    for (const group of groupAtoms) {
      if (!validSortedCells(group.cells, n) || !group.cells.length ||
          !group.cells.every(cell => initial[cell] === UNK))
        return null;
      for (const cell of group.cells) {
        if (occupied.has(cell)) return null;
        occupied.add(cell);
      }
    }
    for (const cell of restCells) {
      if (initial[cell] !== UNK || occupied.has(cell)) return null;
      occupied.add(cell);
    }
    const wholeCells = base.cells;
    if (!wholeCells.length || wholeCells.some(cell => initial[cell] !== UNK) ||
        !sameCells(uniqueSorted([
          ...groupAtoms.flatMap(group => group.cells), ...restCells,
        ]), wholeCells))
      return null;
    const groupSum = groupAtoms.reduce((sum, group) => sum + group.value, 0);
    if (base.value !== groupSum + restCells.length ||
        base.source.side !== 'exact' || base.value !== base.source.value)
      return null;

    const conclusions = finalStep.conclusions;
    if (!Array.isArray(conclusions) ||
        conclusions.length !== restCells.length)
      return null;
    const seenConclusions = new Set();
    for (const item of conclusions) {
      if (!keysExactly(item, ['cell', 'val']) || item.val !== MINE ||
          !Number.isSafeInteger(item.cell) || !restCells.includes(item.cell) ||
          seenConclusions.has(item.cell))
        return null;
      seenConclusions.add(item.cell);
    }
    if (seenConclusions.size !== restCells.length) return null;
    const expectedFinal = initial.slice();
    for (const cell of restCells) expectedFinal[cell] = MINE;
    if (!same(finalInfo.after, expectedFinal) ||
        !same(traceAfter, expectedFinal) ||
        expectedFinal[proof.target.cell] !== MINE)
      return null;

    const groups = groupAtoms.map((atom, index) => ({
      index, kind: atom.kind, cells: atom.cells.slice(), value: atom.value,
      side: atom.side, exact: atom.exact,
      color: MINE_FILL_COLORS.groups[index],
      fact: { ...atom.fact },
      ...(atom.kind === 'clue' ? {
        clueCell: atom.clue.cell,
        clueValue: atom.clue.value,
        known: atom.known,
        source: {
          ...atom.source, cells: atom.source.cells.slice(),
          clue: { ...atom.source.clue }, all: atom.source.all.slice(),
        },
      } : {}),
    }));
    const whole = {
      index: lastIndex, step: finalStep, clue: base.clue,
      clueCell: base.clue.cell, clueValue: base.clue.value,
      cells: base.cells.slice(), value: base.value, known: base.known,
      exact: true,
      source: {
        ...base.source, cells: base.source.cells.slice(),
        clue: { ...base.source.clue }, all: base.source.all.slice(),
      },
    };
    const rest = {
      index: lastIndex, step: finalStep, cells: restCells.slice(),
      value: finalBound.value, side: finalBound.side,
      color: MINE_FILL_COLORS.rest,
    };
    const sumSteps = [...usedSum].sort((a, b) => a - b).map(index => {
      const info = stepInfos[index];
      return {
        index, id: info.step.id, cells: info.step.bound.cells.slice(),
        value: info.step.bound.value, side: info.step.bound.side,
        from: info.step.rule.from.map(ref => ({ ...ref })),
      };
    });
    return {
      kind: 'mine-fill', N, n, initial, expected: expectedFinal, adj,
      target: proof.target, clues: proof.clues, entries, steps,
      traceSteps: [Array.from({ length: steps.length }, (_, index) => index)],
      whole, groups, rest, sumSteps,
      usedSteps: [...usedSum].sort((a, b) => a - b),
    };
  }

  function renderMineFill(proof, info, options = {}) {
    const writer = options.writer || View.createProofWriter({
      N: info.N, clues: info.clues, target: info.target,
    });
    const reserved = [
      ...info.groups.map(group => ({
        cells: group.cells.slice(), color: group.color,
      })),
      { cells: info.rest.cells.slice(), color: info.rest.color },
    ];
    const before = info.initial.slice();
    const conclusions = info.rest.cells.map(cell => ({ cell, val: MINE }));
    const card = writer.card({
      number: 1,
      before,
      conclusions,
      reserved,
      describe: api => {
        const countPhrase = group => {
          if (!group.exact && group.cells.length === 1)
            return `${api.group(group.cells)}至多有 ${group.value} 颗雷`;
          return api.count({
            cells: group.cells,
            side: group.exact ? 'exact' : 'max',
            value: group.value,
          });
        };
        const flagsText = known => known > 0
          ? `周围已有 ${known} 颗已知旗` : '周围没有已知旗';
        const whole = info.whole;
        const restRef = api.group(info.rest.cells);
        const targetRef = api.cell(info.target.cell);
        const targetLetter = api.letter(info.target.cell);
        const joinRefs = refs => refs.length <= 1 ? (refs[0] || '') :
          refs.slice(0, -1).join('、') + '和' + refs[refs.length - 1];
        const groupRefs = info.groups.map(group => api.group(group.cells));
        const partitionText = joinRefs([...groupRefs, restRef]);
        const groupLines = info.groups.map(group => {
          if (group.kind === 'capacity') {
            return `${api.group(group.cells)}一共 ${group.cells.length} 格，每格至多一颗雷，所以${countPhrase(group)}。`;
          }
          return `${api.clue(group.clueCell)}的读数是 ${group.clueValue}，${flagsText(group.known)}，未翻开的${countPhrase(group)}。`;
        });
        const wholeLine = `${api.clue(whole.clueCell)}的读数是 ${whole.clueValue}，${flagsText(whole.known)}，未翻开的 ${whole.cells.length} 格要放 ${whole.value} 颗雷。`;
        const partitionLine = `这 ${whole.cells.length} 格分成${partitionText}。`;
        const restWord = info.rest.cells.length === 1
          ? `剩下的${restRef}必须放雷`
          : `剩下的${restRef}必须全部放雷`;
        const mainLine = `${restWord}，才够${api.clue(whole.clueCell)}的 ${whole.value} 颗雷。`;
        const conclusionLine = info.rest.cells.length === 1
          ? `所以${targetRef} 是雷。`
          : `所以${restRef}全是雷，${targetRef} 是雷。`;
        const legend = [
          ...info.groups.map(group => `${countPhrase(group)}${group.kind === 'clue'
            ? `（${api.clue(group.clueCell)}）`
            : `（这组只有 ${group.cells.length} 格）`}`),
          `${restRef}：剩下的 ${info.rest.cells.length} 格${info.rest.cells.length === 1 ? '是雷' : '必须全是雷'}`,
          '⚑ 是盘面已知旗；黄框的雷是本卡推出的结论；绿框是目标格',
        ].join('；') + '。';
        return {
          title: info.rest.cells.length === 1
            ? `${targetLetter}是雷`
            : `${restRef}全是雷，${targetLetter}是雷`,
          text: [wholeLine, partitionLine, ...groupLines, mainLine, conclusionLine],
          figureCaption: legend,
        };
      },
    });
    card.before = before.slice();
    card.scope = 'root';
    card.role = 'derive';
    card.traceSteps = info.traceSteps[0].slice();
    card.proof = {
      number: 1,
      scope: 'root',
      role: 'derive',
      atoms: info.sumSteps.length ? ['sum', 'remainder'] : ['remainder'],
      traceSteps: info.traceSteps[0].slice(),
      conclusions: conclusions.map(item => ({ ...item })),
      premises: info.entries.map(entry =>
        entry.step.rule?.type || entry.step.kind),
      cardReferences: [],
    };
    if (!same(Array.from(card.after), info.expected) ||
        !same(Array.from(card.before), info.initial) ||
        card.opts.targetCell !== info.target.cell ||
        card.opts.letters.get(info.target.cell) !== 'A')
      return null;
    const expectedColors = new Map();
    for (const group of info.groups)
      if (group.cells.length >= 2)
        for (const cell of group.cells) expectedColors.set(cell, group.color);
    if (info.rest.cells.length >= 2)
      for (const cell of info.rest.cells) expectedColors.set(cell, info.rest.color);
    if (card.opts.regionColors.size !== expectedColors.size) return null;
    for (const [cell, color] of expectedColors)
      if (card.opts.regionColors.get(cell) !== color) return null;
    for (const clueCell of [info.whole.clueCell,
      ...info.groups.filter(group => group.kind === 'clue')
        .map(group => group.clueCell)]) {
      if (!card.opts.clueBadges.has(clueCell)) return null;
    }
    const plainTitle = stripHtml(card.title);
    const plainText = stripHtml(card.text);
    const plainCaption = stripHtml(card.figureCaption || '');
    const plainAll = [plainTitle, plainText, plainCaption].join('\n');
    if (MINE_FILL_BANNED.test(plainAll) || MINE_FILL_FORMULA.test(plainAll) ||
        COORDINATE_TEXT.test(plainAll) || /[?？]\s*$/.test(plainTitle))
      return null;
    const cards = [card];
    const html = writer.html(proof, cards, options.assumedCells || []);
    const text = writer.text(cards);
    const plainHtml = stripHtml(html);
    if (MINE_FILL_BANNED.test(text) || MINE_FILL_FORMULA.test(text) ||
        COORDINATE_TEXT.test(text) ||
        MINE_FILL_BANNED.test(plainHtml) || MINE_FILL_FORMULA.test(plainHtml) ||
        COORDINATE_TEXT.test(plainHtml))
      return null;
    return { analysis: info, writer, cards, html, text };
  }

  // Readable two-step ordinary-V remainder profile: one clue-difference lower
  // bound (a shared group seen by a lower clue and a larger unknown group seen
  // by a higher clue), then a second clue whose unknown neighbors include that
  // group and whose whole remaining allowance is exactly the derived lower
  // bound, so the target cannot be a mine. Every group size, clue cell and
  // reading is read from the replayed trace; no coordinate or level is matched.
  function analyzeClueRemainderSafe(proof, trace) {
    try { return analyzeClueRemainderSafeUnsafe(proof, trace); }
    catch (_) { return null; }
  }

  function analyzeClueRemainderSafeUnsafe(proof, trace) {
    if (!plain(proof) || proof.version !== 1 || proof.mode !== 'direct' ||
        !plain(proof.root) || proof.root.direct !== true || proof.root.assume !== null ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length !== 2 ||
        !Number.isInteger(proof.N) || proof.N < 1 ||
        hasNonOrdinaryV(proof) || hasChangedClueReading(proof) ||
        !Core.validRows(proof.N, proof.rows, false) ||
        !Core.validTarget(proof.target, proof.N * proof.N) ||
        proof.target.value !== SAFE ||
        !Array.isArray(proof.clues) || proof.clues.length < 3)
      return null;
    const N = proof.N, n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (initial[proof.target.cell] !== UNK) return null;
    if (!same(Array.from(proof.facts || []), initial) ||
        Core.clueEvidenceError(N, proof.rows, initial, proof.clues,
          false, false, false, false, false) !== null)
      return null;
    const traceBefore = vector(trace?.before, n);
    const traceAssumed = vector(trace?.assumed, n);
    const traceAfter = vector(trace?.after, n);
    if (!trace || trace.version !== 1 || trace.scope !== 'root' ||
        trace.status !== 'proved' || !same(trace.target, proof.target) ||
        !same(trace.imports, []) || !same(trace.assumptions, []) ||
        !same(trace.finish, { type: 'goal' }) ||
        !Array.isArray(trace.steps) || trace.steps.length !== 2 ||
        !same(traceBefore, initial) || !same(traceAssumed, initial) || !traceAfter)
      return null;
    const expectedInitial = initial.slice();
    let expected = initial.slice();
    for (let index = 0; index < 2; index++) {
      const entry = trace.steps[index], step = entry?.step;
      const before = vector(entry?.before, n), after = vector(entry?.after, n);
      if (!entry || entry.index !== index || entry.version !== 1 ||
          entry.scope !== 'root' || !Array.isArray(entry.children) || entry.children.length ||
          !step || !same(step, proof.root.steps[index]) ||
          !same(before, expected) || !after ||
          !Array.isArray(entry.facts) || !entry.facts.length)
        return null;
      expected = after;
    }
    if (!same(expected, traceAfter) || expected[proof.target.cell] !== proof.target.value ||
        !same(initial, expectedInitial))
      return null;

    const adj = Core.buildAdj(N), clues = new Map(proof.clues.map(clue => [clue.cell, clue]));
    const steps = proof.root.steps, entries = trace.steps;
    const step1 = steps[0], step2 = steps[1];
    if (step1?.kind !== 'bound' || !boundStep(step1, 'min', step1?.bound?.value) ||
        step1.rule?.type !== 'remainder' || !Array.isArray(step1.rule.from) || step1.rule.from.length !== 2 ||
        (step1.conclusions !== undefined &&
          (!Array.isArray(step1.conclusions) || step1.conclusions.length)))
      return null;
    const [baseRef, partRef] = step1.rule.from;
    if (baseRef?.kind !== 'clue' || baseRef.side !== 'min' ||
        partRef?.kind !== 'clue' || partRef.side !== 'max' ||
        baseRef.cell === partRef.cell || !clues.has(baseRef.cell) || !clues.has(partRef.cell))
      return null;
    const baseClue = clueState(initial, clues.get(baseRef.cell), adj);
    const partClue = clueState(initial, clues.get(partRef.cell), adj);
    if (!baseClue || !partClue || !baseClue.unknown.length || !partClue.unknown.length) return null;
    const E = baseClue.unknown.filter(cell => !partClue.unknown.includes(cell))
      .sort((a, b) => a - b);
    const d = baseClue.need - partClue.need;
    if (!E.length || d <= 0 || step1.bound.value !== d ||
        !sameCells(step1.bound.cells, E))
      return null;
    const baseFact = { cells: baseClue.unknown.slice(), side: 'min', value: baseClue.need };
    const partFact = { cells: partClue.unknown.slice(), side: 'max', value: partClue.need };
    if (!entries[0].facts.some(fact => fact?.kind === 'bound' && fact.id === step1.id &&
        fact.scope === 'root' && same(fact.content, step1.bound)))
      return null;
    if (!Array.isArray(entries[0].premises) || entries[0].premises.length !== 2 ||
        !same(entries[0].premises[0]?.ref, baseRef) ||
        !same(entries[0].premises[0]?.fact, baseFact) ||
        !same(entries[0].premises[1]?.ref, partRef) ||
        !same(entries[0].premises[1]?.fact, partFact))
      return null;

    if (step2?.kind !== 'bound' || !boundStep(step2, 'max', 0) ||
        step2.rule?.type !== 'remainder' || !Array.isArray(step2.rule.from) ||
        step2.rule.from.length !== 2 || !Array.isArray(step2.conclusions) ||
        step2.conclusions.length !== 1 ||
        step2.conclusions[0]?.cell !== proof.target.cell ||
        step2.conclusions[0]?.val !== SAFE)
      return null;
    const restRefs = step2.rule.from;
    const clueIndex = restRefs.findIndex(ref => ref?.kind === 'clue' && ref.side === 'max');
    const boundIndex = restRefs.findIndex(ref => ref?.kind === 'bound' && ref.id === step1.id);
    if (clueIndex < 0 || boundIndex < 0 || clueIndex === boundIndex) return null;
    const restRef = restRefs[clueIndex];
    if (!clues.has(restRef.cell) || restRef.cell === baseRef.cell || restRef.cell === partRef.cell)
      return null;
    const restClue = clueState(initial, clues.get(restRef.cell), adj);
    if (!restClue || !restClue.unknown.length || restClue.need !== d ||
        !restClue.unknown.includes(proof.target.cell) ||
        E.includes(proof.target.cell) || !E.every(cell => restClue.unknown.includes(cell)))
      return null;
    const restFact = { cells: restClue.unknown.slice(), side: 'max', value: restClue.need };
    if (!Array.isArray(entries[1].premises) || entries[1].premises.length !== 2 ||
        !same(entries[1].premises[clueIndex]?.ref, restRef) ||
        !same(entries[1].premises[clueIndex]?.fact, restFact) ||
        !same(entries[1].premises[boundIndex]?.ref, { kind: 'bound', id: step1.id }) ||
        !same(entries[1].premises[boundIndex]?.fact, step1.bound))
      return null;
    if (!entries[1].facts.some(fact => fact?.kind === 'bound' && fact.id === step2.id &&
        fact.scope === 'root' && same(fact.content, step2.bound)))
      return null;
    const finalState = initial.slice();
    finalState[proof.target.cell] = SAFE;
    if (!same(Array.from(entries[1].after), finalState) ||
        !Array.isArray(entries[0].reads) || !Array.isArray(entries[1].reads))
      return null;

    const shared = baseClue.unknown.filter(cell => partClue.unknown.includes(cell))
      .sort((a, b) => a - b);
    const partExtra = partClue.unknown.filter(cell => !baseClue.unknown.includes(cell))
      .sort((a, b) => a - b);
    const baseFlags = baseClue.flags.slice().sort((a, b) => a - b);
    const partFlags = partClue.flags.slice().sort((a, b) => a - b);
    const restFlags = restClue.flags.slice().sort((a, b) => a - b);
    return {
      kind: 'clue-remainder-safe', N, n, initial, expected: finalState, adj,
      target: proof.target, clues: proof.clues, entries, steps,
      base: { index: 0, step: step1, ref: baseRef, clue: clues.get(baseRef.cell),
        state: baseClue, cells: baseClue.unknown.slice(), need: baseClue.need,
        flags: baseFlags, clueValue: clues.get(baseRef.cell).value },
      part: { index: 0, step: step1, ref: partRef, clue: clues.get(partRef.cell),
        state: partClue, cells: partClue.unknown.slice(), need: partClue.need,
        flags: partFlags, clueValue: clues.get(partRef.cell).value },
      E, shared, partExtra, d,
      rest: { index: 1, step: step2, ref: restRef, clue: clues.get(restRef.cell),
        state: restClue, cells: restClue.unknown.slice(), need: restClue.need,
        flags: restFlags, clueValue: clues.get(restRef.cell).value },
    };
  }

  function renderClueRemainderSafe(proof, info, options = {}) {
    const writer = options.writer || View.createProofWriter({
      N: info.N, clues: info.clues, target: info.target,
    });
    const flagPhrase = flags => flags.length === 0 ? '旁边没有已知旗'
      : flags.length === 1 ? '旁边有一面已知旗' : `旁边有 ${flags.length} 面已知旗`;
    const regionRef = (api, cells) => cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
    const reserved1 = [{ cells: info.E.slice(), color: 'shared' }];
    if (info.shared.length > 1)
      reserved1.push({ cells: info.shared.slice(), color: 'blue' });
    const before = info.initial.slice();
    const card1 = writer.card({
      number: 1, before, conclusions: [], reserved: reserved1,
      describe: api => {
        const eToken = regionRef(api, info.E);
        const sToken = info.shared.length ? regionRef(api, info.shared) : null;
        const baseClue = api.clue(info.base.clue.cell);
        const partClue = api.clue(info.part.clue.cell);
        const lines = [];
        if (!info.partExtra.length) {
          lines.push(`${partClue}读数为 ${info.part.clueValue}，${flagPhrase(info.part.flags)}，` +
            `未翻开的邻格正好是${sToken}，恰有 ${info.part.need} 颗雷。`);
          lines.push(`${baseClue}读数为 ${info.base.clueValue}，${flagPhrase(info.base.flags)}，` +
            `未翻开的邻格正好是${sToken}和${eToken}，合起来恰有 ${info.base.need} 颗雷。`);
          if (info.base.flags.length === info.part.flags.length) {
            const lead = info.base.flags.length === 0
              ? '两条线索旁边都没有已知旗'
              : sameCells(info.base.flags, info.part.flags)
                ? '两条线索看到同样的已知旗'
                : '两条线索看到同样多的已知旗';
            lines.push(`${lead}；它们共同看到的${sToken}是同一组格子，里面的雷当然相同。` +
              `${baseClue}的读数比${partClue}多 ${info.base.clueValue - info.part.clueValue}，` +
              `${baseClue}还多看${eToken}，` +
              `所以多出的这 ${info.d} 颗雷只能落在${eToken}，${eToken}至少有 ${info.d} 颗雷。`);
          } else {
            lines.push(`两条线索共同看到的${sToken}是同一组格子，里面的雷当然相同；` +
              `扣掉各自旁边的已知旗后，` +
              `${baseClue}的未知邻格比${partClue}多需要 ${info.d} 颗雷，而${baseClue}还多看${eToken}，` +
              `所以${eToken}至少有 ${info.d} 颗雷。`);
          }
        } else if (info.shared.length) {
          lines.push(`两条线索共同看到的${sToken}是同一组格子，里面的雷当然相同。` +
            `${partClue}读数为 ${info.part.clueValue}，${flagPhrase(info.part.flags)}，` +
            `未翻开的邻格一共恰有 ${info.part.need} 颗雷；${sToken}全在它的邻格里，` +
            `所以${sToken}至多有 ${info.part.need} 颗雷。`);
          lines.push(`${baseClue}读数为 ${info.base.clueValue}，${flagPhrase(info.base.flags)}，` +
            `未翻开的邻格正好是${sToken}和${eToken}，合起来恰有 ${info.base.need} 颗雷；` +
            `${sToken}最多只能放 ${info.part.need} 颗，所以${eToken}至少还要有 ${info.d} 颗雷。`);
        } else {
          lines.push(`${partClue}读数为 ${info.part.clueValue}，${flagPhrase(info.part.flags)}，` +
            `未翻开的邻格恰有 ${info.part.need} 颗雷。`);
          lines.push(`${baseClue}读数为 ${info.base.clueValue}，${flagPhrase(info.base.flags)}，` +
            `未翻开的邻格${eToken}恰有 ${info.base.need} 颗雷，且与${partClue}的未知邻格不重叠，` +
            `所以${eToken}至少有 ${info.d} 颗雷。`);
        }
        const title = info.E.length === 1
          ? `${api.cell(info.E[0])}是雷`
          : api.count({ cells: info.E.slice(), side: 'min', value: info.d });
        return { title, text: lines };
      },
    });
    card1.before = before.slice();
    setWriter(info, card1, [0], ['remainder'], []);

    const reserved2 = [{ cells: info.E.slice(), color: 'shared' }];
    const conclusions = [{ cell: info.target.cell, val: SAFE }];
    const card2 = writer.card({
      number: 2, before: before.slice(), conclusions, reserved: reserved2,
      describe: api => {
        const eToken = regionRef(api, info.E);
        const targetToken = api.cell(info.target.cell);
        const restClue = api.clue(info.rest.clue.cell);
        return {
          title: `${targetToken}为空`,
          text: [
            `${restClue}读数为 ${info.rest.clueValue}，${flagPhrase(info.rest.flags)}，` +
              `未翻开的邻格中恰有 ${info.rest.need} 颗雷。`,
            `上一张卡已经说明${eToken}里至少有 ${info.d} 颗雷；` +
              `${restClue}未翻开的邻格中恰有 ${info.rest.need} 颗雷，` +
              `所以其余未翻开的邻格里不能再有雷，${targetToken}为空。`,
          ],
        };
      },
    });
    card2.before = before.slice();
    setWriter(info, card2, [1], ['remainder', 'count.fill'], conclusions);

    const cards = [card1, card2];
    if (!same(Array.from(card1.after), info.initial) ||
        !same(Array.from(card2.after), info.expected) ||
        card2.opts.letters.get(info.target.cell) !== 'A')
      return null;
    for (const card of cards) {
      const plainText = stripHtml(card.title) + '\n' + stripHtml(card.text);
      if (BANNED.test(plainText) || PLAIN_FORMULA.test(plainText) ||
          /雷位|占去|上界/.test(plainText) ||
          /[?？]\s*$/.test(stripHtml(card.title)))
        return null;
    }
    const html = writer.html(proof, cards, options.assumedCells || []);
    const text = writer.text(cards);
    if (BANNED.test(text) || PLAIN_FORMULA.test(text) ||
        /雷位|占去|上界/.test(stripHtml(text)) ||
        BANNED.test(stripHtml(html)) || PLAIN_FORMULA.test(stripHtml(html)) ||
        /雷位|占去|上界/.test(stripHtml(html)))
      return null;
    return { analysis: info, writer, cards, html, text };
  }

  function analyze(proof, trace, options = {}) {
    const info = analyzeRelay(proof, trace) || analyzeMineFill(proof, trace) ||
      analyzeClueRemainderSafe(proof, trace);
    if (!info) return null;
    if (options && own(options, 'input') && options.input !== undefined)
      validateInputBinding(proof, options.input,
        { allowRules: info.kind !== 'mine-fill' && info.kind !== 'clue-remainder-safe' });
    return info;
  }

  function render(proof, trace, options = {}) {
    const info = analyze(proof, trace, options);
    if (!info) return null;
    return info.kind === 'mine-fill'
      ? renderMineFill(proof, info, options)
      : info.kind === 'clue-remainder-safe'
        ? renderClueRemainderSafe(proof, info, options)
        : renderRelay(proof, info, options);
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
