/* Readable cards for the direct cancellation → cap → fill sequence.
 *
 * The first two cards are rebuilt by the existing color-difference view.
 * The final card rebuilds only a verified v2 `remainder` bound whose result
 * fills every remaining unknown cell with mines. All cards share one proof
 * writer: the goal keeps A across the proof, while each figure labels only
 * the cells it actually cites. Every card is checked against its own replay
 * scope, role and before/after board state.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(
      require('./proof_core.js'),
      require('./proof_view.js'),
      require('./proof_color_difference.js'),
      require('./proof_color_difference_view.js')
    );
  } else {
    root.HintProofCancellationZeroFillView = factory(
      root.HintProofCore,
      root.HintProofView,
      root.HintProofColorDifference,
      root.HintProofColorDifferenceView
    );
  }
})(typeof self !== 'undefined' ? self : this,
function (Core, View, ColorDifference, ColorDifferenceView) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const PART_COLORS = ['orange', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime'];
  const REGION_LABELS = ['蓝区', '橙区', '紫区', '青区', '粉区', '金区', '靛区', '绿区'];

  const stable = value => value === null || typeof value !== 'object'
    ? JSON.stringify(value)
    : Array.isArray(value)
      ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort()
        .map(key => JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const sameState = (a, b) => a.length === b.length &&
    a.every((value, cell) => value === b[cell]);
  const canonicalCells = (cells, n) => {
    if (!Array.isArray(cells) ||
        cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n)) return null;
    const sorted = cells.slice().sort((a, b) => a - b);
    return new Set(sorted).size === sorted.length ? sorted : null;
  };
  const refKey = ref => {
    if (!ref || typeof ref !== 'object') return null;
    const normalized = { ...ref };
    if (normalized.kind === undefined) normalized.kind = 'prop';
    return stable(normalized);
  };
  const fail = message => { throw new Error('零填满图卡：' + message); };

  function proofContext(proof, entry) {
    if (!proof || proof.version !== 2 || proof.cancellation !== true ||
        (proof.coloring || 'checker') !== 'checker')
      fail('只支持已校验的 [N] checker 证明');
    const N = proof.N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面行无效');
    const n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    const clues = (proof.clues || []).map(clue => ({ cell: clue.cell, value: clue.value }));
    if (Core.clueEvidenceError(N, proof.rows, initial, clues,
      false, false, false, true, false))
      fail('证据线索与盘面不符');
    if (!entry || (!Array.isArray(entry.before) && !ArrayBuffer.isView(entry.before)))
      fail('缺少重放的 before 状态');
    const before = Array.from(entry.before);
    if (before.length !== n ||
        before.some(value => value !== UNK && value !== SAFE && value !== MINE))
      fail('before 状态无效');
    if (initial.some((value, cell) => value !== UNK && before[cell] !== value))
      fail('before 状态与盘面已知事实冲突');
    const ctx = {
      ...proof, N, n, rows: proof.rows.slice(), facts: initial, clues,
      adj: Core.buildAdj(N), cancellation: true, coloring: 'checker',
    };
    return { ctx, before };
  }

  function countFact(raw, before) {
    if (!raw || !['min', 'max', 'exact'].includes(raw.side) ||
        !Number.isInteger(raw.value)) return null;
    const cells = canonicalCells(raw.cells, before.length);
    if (!cells || cells.some(cell => before[cell] !== UNK) ||
        raw.value < 0 || raw.value > cells.length) return null;
    return { cells, side: raw.side, value: raw.value };
  }

  function inspectRemainder(proof, entry) {
    if (!entry?.step || entry.step.kind !== 'bound' ||
        entry.step.rule?.type !== 'remainder') return null;
    const { before } = proofContext(proof, entry);
    const step = entry.step, target = proof.target;
    if (!target || !Number.isInteger(target.cell) ||
        target.cell < 0 || target.cell >= before.length ||
        target.value !== 1 || before[target.cell] !== UNK ||
        !Array.isArray(step.conclusions) || !step.conclusions.length)
      fail('目标或步骤结论无效');
    if ((step.children || []).length) fail('填满步骤不能包含分支');
    if (!Array.isArray(step.rule.from) || step.rule.from.length < 2)
      fail('填满步骤至少需要整体与一个上限组');
    if (!Array.isArray(entry.premises) ||
        entry.premises.length !== step.rule.from.length)
      fail('填满步骤的 premises 重放不完整');
    for (let i = 0; i < step.rule.from.length; i++) {
      if (refKey(step.rule.from[i]) !== refKey(entry.premises[i]?.ref))
        fail('填满步骤的引用与重放前提不匹配');
    }

    const base = countFact(entry.premises[0].fact, before);
    if (!base || !['min', 'exact'].includes(base.side) || base.value < 1)
      fail('整体必须是未知格的下界或精确雷数');
    const baseRef = entry.premises[0].ref;
    if (baseRef?.kind === 'total') {
      if (!Number.isInteger(proof.total))
        fail('总雷数引用缺少总雷数证据');
      const remaining = proof.total - before.filter(value => value === MINE).length;
      if (base.side !== 'exact' || base.value !== remaining)
        fail('总雷数折算与当前状态不符');
    }

    const groups = [];
    let usedMask = 0n, cap = 0;
    for (const premise of entry.premises.slice(1)) {
      const fact = countFact(premise.fact, before);
      if (!fact || !['max', 'exact'].includes(fact.side))
        fail('扣除项必须是已发表的雷数上限');
      let mask = 0n;
      for (const cell of fact.cells) mask |= 1n << BigInt(cell);
      if (usedMask & mask) fail('扣除组之间不能重叠');
      usedMask |= mask;
      if (!fact.cells.every(cell => base.cells.includes(cell)))
        fail('扣除组必须位于整体格组内');
      cap += fact.value;
      groups.push({ cells: fact.cells.slice(), value: fact.value, ref: premise.ref });
    }

    const outside = base.cells.filter(cell => !(usedMask & (1n << BigInt(cell))));
    const expectedValue = base.value - cap;
    if (!outside.length || !outside.includes(target.cell) ||
        expectedValue !== outside.length)
      fail('整体中扣除各组上限后并不恰好占满其余格');

    const bound = step.bound;
    if (!bound || bound.side !== 'min' ||
        !Number.isInteger(bound.value) || bound.value !== expectedValue ||
        !sameCells(canonicalCells(bound.cells, before.length), outside))
      fail('结论必须说明其余未知格全为雷');

    const partial = step.rule.partial === true || step.partial === true;
    const declared = [], seen = new Set();
    for (const assignment of step.conclusions) {
      if (!assignment || !outside.includes(assignment.cell) ||
          assignment.val !== 1 || seen.has(assignment.cell))
        fail('结论只能把剩余组中的格子定为雷');
      seen.add(assignment.cell);
      declared.push({ cell: assignment.cell, val: 1 });
    }
    if (!seen.has(target.cell)) fail('步骤没有直接推出目标格');
    if (!partial && declared.length !== outside.length)
      fail('完整结论必须列出全部剩余格');
    if (!Array.isArray(entry.facts) || !entry.facts.some(fact =>
      fact?.kind === 'bound' && fact.id === step.id &&
      fact.scope === entry.scope &&
      stable(fact.content) === stable(bound)))
      fail('重放事实中没有当前填满界限');

    if (entry.after !== undefined) {
      if ((!Array.isArray(entry.after) && !ArrayBuffer.isView(entry.after)) ||
          entry.after.length !== before.length)
        fail('after 状态无效');
      const after = before.slice();
      for (const assignment of declared) after[assignment.cell] = assignment.val;
      if (Array.from(entry.after).some((value, cell) => value !== after[cell]))
        fail('after 状态与当前结论不一致');
    }

    return {
      before, target: { cell: target.cell, val: 1 },
      whole: { ...base, ref: baseRef }, groups, outside, conclusions: declared,
    };
  }

  function joinNames(names) {
    if (names.length <= 1) return names[0] || '';
    if (names.length === 2) return names[0] + '和' + names[1];
    return names.slice(0, -1).join('、') + '和' + names[names.length - 1];
  }

  function remainderContent(api, analysis) {
    // Name the target first so it is always A on the final card.
    const target = api.letter(analysis.target.cell);
    const outsideName = analysis.outside.length === 1
      ? api.cell(analysis.outside[0])
      : api.group(analysis.outside);
    const groupNames = analysis.groups.map(group =>
      group.cells.length === 1 ? api.cell(group.cells[0]) : api.group(group.cells));
    const wholeName = analysis.whole.ref?.kind === 'total'
      ? '全盘未翻开格'
      : api.group(analysis.whole.cells);
    const baseLine = analysis.whole.ref?.kind === 'total'
      ? `全盘未翻开格还要放 ${analysis.whole.value} 颗雷。`
      : analysis.whole.side === 'exact'
        ? `这些未翻开格恰有 ${analysis.whole.value} 颗雷。`
        : `这些未翻开格至少还要放 ${analysis.whole.value} 颗雷。`;
    const caps = analysis.groups.map((group, index) =>
      group.value === 0
        ? `${groupNames[index]}没有雷`
        : `${groupNames[index]}至多放 ${group.value} 颗雷`);
    const fillLine = groupNames.length === 1
      ? `即使${groupNames[0]}放满，剩下的格也都必须放雷。`
      : `即使${joinNames(groupNames)}都放满，剩下的格也都必须放雷。`;
    const endLine = analysis.outside.length === 1
      ? `这唯一的格就是${target}，所以${target}是雷。`
      : `这些剩下的格正好占满${outsideName}，所以${outsideName}全是雷，${target}是雷。`;
    return {
      title: `${target}是雷`,
      text: [baseLine, caps.join('；') + '。', fillLine, endLine],
    };
  }

  function assertShadedReferences(card) {
    const colors = new Set(card.opts.regionColors.values());
    const html = card.title + card.text;
    for (let i = 0; i < REGION_LABELS.length; i++) {
      const label = REGION_LABELS[i];
      if (!html.includes(label)) continue;
      const colorNames = ['blue', 'orange', 'violet', 'mint', 'rose', 'gold', 'indigo', 'lime'];
      if (!colors.has(colorNames[i]))
        fail('正文提到的' + label + '未在图上着色');
    }
    for (const match of html.matchAll(/wr-token wr-([a-z]+)/g)) {
      if (!colors.has(match[1]))
        fail('正文引用的色区未在图上着色：' + match[1]);
    }
    for (const group of card.references.groups) {
      if (group.length < 2) continue;
      for (const cell of group) {
        if (!card.opts.regionColors.has(cell))
          fail('颜色组未在图上着色');
      }
    }
  }

  function remainderCard(proof, entry, options = {}) {
    const analysis = inspectRemainder(proof, entry);
    if (!analysis) return null;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const reserved = [];
    if (analysis.outside.length > 1)
      reserved.push({ cells: analysis.outside.slice(), color: 'blue' });
    analysis.groups.forEach((group, index) => {
      if (group.cells.length > 1)
        reserved.push({
          cells: group.cells.slice(),
          color: PART_COLORS[index % PART_COLORS.length],
        });
    });
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: analysis.conclusions,
      reserved,
      css: 'punified-card pcancellation-zero-fill',
      describe: api => remainderContent(api, analysis),
    });
    if (rendered.opts.letters.get(analysis.target.cell) !== 'A')
      fail('最终目标格必须标为 A');
    assertShadedReferences(rendered);
    return { analysis, card: rendered, writer };
  }

  function replayState(value, label) {
    if ((!Array.isArray(value) && !ArrayBuffer.isView(value)) ||
        !value.length)
      fail(label + '状态无效');
    const state = Array.from(value);
    if (state.some(entry => entry !== UNK && entry !== SAFE && entry !== MINE))
      fail(label + '状态含非法格值');
    return state;
  }

  function stepRole(entry) {
    const step = entry?.step;
    if (!step) return null;
    if (step.kind === 'operator' && step.op === ColorDifference.OP_BALANCE)
      return 'balance';
    if (step.kind === 'operator' && step.op === ColorDifference.OP_UPPER_BOUND)
      return 'upper-bound';
    if (step.kind === 'bound' && step.rule?.type === 'remainder')
      return 'zero-fill';
    return null;
  }

  function inspectSequence(proof, entries) {
    const replayed = entries.filter(entry => entry?.step);
    const roles = ['balance', 'upper-bound', 'zero-fill'];
    if (replayed.length !== roles.length)
      fail('零填满视图需要恰好三步：相消、上限、填满余数');
    const scope = proof.root?.scope === undefined ? 'root' : proof.root.scope;
    const initial = Array.from(Core.parseRows(proof.N, proof.rows, false));
    const inspected = [];
    let previousAfter = initial;
    for (let index = 0; index < replayed.length; index++) {
      const entry = replayed[index];
      const role = stepRole(entry);
      if (role !== roles[index])
        fail(`第 ${index + 1} 步角色应为 ${roles[index]}，实际为 ${role || '未知'}`);
      if (entry.scope !== scope)
        fail(`第 ${index + 1} 步 scope 应为 ${scope}，实际为 ${entry.scope}`);
      if (entry.version !== 2)
        fail(`第 ${index + 1} 步必须来自 v2 重放`);
      if ((entry.step.children || []).length)
        fail(`第 ${index + 1} 步不能包含分支`);
      const before = replayState(entry.before, `第 ${index + 1} 步 before`);
      const after = replayState(entry.after, `第 ${index + 1} 步 after`);
      if (!sameState(before, previousAfter))
        fail(`第 ${index + 1} 步的实际 before 与前一步 after 不一致`);
      if (role !== 'zero-fill' && !sameState(before, after))
        fail(`${role} 步骤不应改变盘面定格`);
      inspected.push({ entry, role, before, after });
      previousAfter = after;
    }
    return inspected;
  }

  function render(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries)
      ? traceOrEntries
      : Array.isArray(traceOrEntries?.steps) ? traceOrEntries.steps : [];
    const writer = options.writer || View.createProofWriter(proof);
    const sequence = inspectSequence(proof, entries);
    const items = [];
    const sharedLetters = new Map();
    for (let index = 0; index < sequence.length; index++) {
      const { entry, role, before, after } = sequence[index];
      const number = Number.isInteger(entry.index) ? entry.index + 1 : items.length + 1;
      let kind, op, analysis, card;
      if (role === 'balance' || role === 'upper-bound') {
        const built = ColorDifferenceView.card(proof, entry, { number, writer });
        if (!built) fail('颜色差步骤无法生成图卡');
        kind = built.analysis.kind;
        op = entry.step.op;
        analysis = built.analysis;
        card = built.card;
      } else if (role === 'zero-fill') {
        const built = remainderCard(proof, entry, { number, writer });
        if (!built) fail('余数步骤无法生成图卡');
        kind = 'zero-fill';
        op = 'count.remainder';
        analysis = built.analysis;
        card = built.card;
      } else {
        fail('无法识别当前证明步骤角色');
      }
      if (!sameState(Array.from(analysis.before), before))
        fail(`第 ${index + 1} 张卡没有使用该步的实际 before`);
      if (!sameState(Array.from(card.after), after))
        fail(`第 ${index + 1} 张卡的结论与重放 after 不一致`);
      if (!card.references.singles.includes(proof.target.cell) &&
          card.opts.letters.has(proof.target.cell))
        fail(`第 ${index + 1} 张卡没有引用目标，却给目标标了字母`);
      for (const [cell, letter] of card.opts.letters) {
        if (sharedLetters.has(cell) && sharedLetters.get(cell) !== letter)
          fail(`格 ${cell} 的字母跨卡不一致`);
        sharedLetters.set(cell, letter);
      }
      const html = writer.html(proof, [card], options.assumedCells || []);
      const text = writer.text([card]);
      items.push({
        number, op, kind, role, scope: entry.scope,
        before: before.slice(), after: card.after.slice(),
        analysis, card, html, text,
      });
    }
    return {
      writer,
      items,
      cards: items.map(item => item.card),
      before: items.map(item => item.before),
      after: items.map(item => item.after),
      html: items.map(item => item.html).join(''),
      text: items.map(item => item.text).join('\n'),
    };
  }

  return Object.freeze({
    handles: ColorDifferenceView.handles,
    inspectRemainder, remainderCard, render,
  });
});
