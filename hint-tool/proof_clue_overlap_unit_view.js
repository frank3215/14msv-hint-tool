/* Readable card for a replayed ordinary clue-overlap-unit deduction.
 *
 * The view consumes the authorized clues and the current replay state. It
 * recomputes the shared subgroup and both exclusive subgroups, checks the
 * recorded rule and conclusions, and uses the shared proof writer for all
 * letters, colors, clue badges, HTML, and plain text.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'));
  else
    root.HintProofClueOverlapUnitView = factory(root.HintProofCore, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Core, View) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = 'clue-overlap-unit';
  const fail = message => { throw new Error('共同格排空图卡：' + message); };
  const valuesOf = value =>
    Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;
  const plain = value => String(value).replace(/<[^>]*>/g, '');
  const validState = (state, n) => Array.isArray(state) && state.length === n &&
    state.every(value => value === UNK || value === SAFE || value === MINE);
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);

  function proofContext(proof, entry) {
    if (!proof || ![1, 2].includes(proof.version))
      fail('只支持 v1 或 v2 重放证明');
    if ((proof.version === 2 && proof.mode !== 'direct') ||
        (proof.mode !== undefined && proof.mode !== 'direct') ||
        proof.root?.direct === false)
      fail('只支持直接证明');
    if (proof.total != null ||
        ['conn', 'outside', 'quad', 'triple', 'multi', 'liar', 'wall', 'cross',
          'cancellation', 'domino', 'p', 'e', 'snake', 'balance']
          .some(mode => proof[mode] === true))
      fail('只支持普通数字计数');
    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面行无效');
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (!Array.isArray(proof.clues) || !proof.clues.length)
      fail('缺少授权线索');
    const clues = proof.clues.map(clue => ({ cell: clue?.cell, value: clue?.value }));
    const clueError = Core.clueEvidenceError(N, proof.rows, initial, clues,
      false, false, false, false, false);
    if (clueError) fail(clueError);
    if (!Core.validTarget(proof.target, n) || proof.target.value !== SAFE)
      fail('目标必须是已知结论中的空格');
    const before = valuesOf(entry?.before), after = valuesOf(entry?.after);
    if (!validState(before, n) || !validState(after, n))
      fail('缺少有效的重放前后状态');
    for (let cell = 0; cell < n; cell++)
      if (initial[cell] !== UNK && before[cell] !== initial[cell])
        fail('重放前状态改变了盘面已知事实');
    if (!Array.isArray(entry.reads) || entry.reads.length !== n ||
        entry.reads.some((read, cell) =>
          !read || read.cell !== cell || read.val !== before[cell]))
      fail('重放读取记录与当前 before 不一致');
    if (entry.version !== proof.version)
      fail('重放记录与证明版本不一致');
    return { N, n, initial, clues, before, after };
  }

  function inspect(proof, entry) {
    const step = entry?.step;
    if (!step || step.kind !== 'derive' || step.rule?.type !== OP) return null;
    const context = proofContext(proof, entry);
    const { N, n, clues, before, after } = context;
    const rule = step.rule;
    if ((Array.isArray(step.children) && step.children.length) ||
        (Array.isArray(entry.children) && entry.children.length))
      fail('当前步骤不能包含分支');
    if ((Array.isArray(step.premises) && step.premises.length) ||
        (Array.isArray(entry.premises) && entry.premises.length) ||
        (Array.isArray(entry.refs) && entry.refs.length))
      fail('当前步骤不能引用其他推论');

    const source = clues.find(clue =>
      clue.cell === rule.source?.cell && clue.value === rule.source?.value);
    const clue = clues.find(item =>
      item.cell === rule.clue?.cell && item.value === rule.clue?.value);
    if (!source || !clue || source.cell === clue.cell)
      fail('需要两条不同的授权线索');

    const adj = Core.buildAdj(N);
    const from = Core.clueInfo(before, source, adj);
    const to = Core.clueInfo(before, clue, adj);
    const targetUnknown = new Set(to.U);
    const shared = from.U.filter(cell => targetUnknown.has(cell));
    const sharedSet = new Set(shared);
    const sourceExclusive = from.U.filter(cell => !sharedSet.has(cell));
    const exclusive = to.U.filter(cell => !sharedSet.has(cell));
    const need = source.value - from.m - sourceExclusive.length;
    const targetRemaining = clue.value - to.m;

    if (need < 1 || need > shared.length || targetRemaining !== need ||
        shared.length === to.U.length)
      fail('当前盘面不满足共有格下界恰好用尽目标余量的条件');
    if (rule.m !== to.m || rule.need !== need || !sameCells(rule.S, shared))
      fail('规则记录的共同格或雷数与重放前状态不符');

    const replayConclusions = Array.isArray(step.conclusions) ? step.conclusions : [];
    const expectedRest = new Set(exclusive);
    if (replayConclusions.length !== exclusive.length ||
        replayConclusions.some(item => item?.val !== SAFE || !expectedRest.delete(item.cell)))
      fail('重放结论必须恰好是目标独有未知格全部为空');
    if (!exclusive.includes(proof.target.cell))
      fail('目标格不在本步排空的区域中');

    const expectedAfter = before.slice();
    for (const cell of exclusive) {
      if (expectedAfter[cell] !== UNK) fail('待排空格在 before 中不是未知格');
      expectedAfter[cell] = SAFE;
    }
    if (expectedAfter.some((value, cell) => value !== after[cell]))
      fail('重放 after 与当前结论不一致');

    const sourceKnown = (adj[source.cell] || []).filter(cell => before[cell] === MINE);
    const targetKnown = (adj[clue.cell] || []).filter(cell => before[cell] === MINE);
    if (sourceKnown.length !== from.m || targetKnown.length !== to.m)
      fail('相邻已知雷数不一致');

    return {
      op: OP,
      N,
      n,
      source: { ...source },
      clue: { ...clue },
      target: proof.target.cell,
      before,
      after,
      sourceKnown,
      targetKnown,
      sourceUnknown: from.U.slice(),
      targetUnknown: to.U.slice(),
      sourceExclusive,
      shared,
      exclusive,
      sourceRemaining: source.value - from.m,
      targetRemaining,
      m: to.m,
      need,
      conclusions: exclusive.map(cell => ({ cell, val: SAFE })),
    };
  }

  function namedGroup(api, cells) {
    return cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
  }

  function cardContent(api, info) {
    const exclusiveName = namedGroup(api, info.exclusive);
    const sharedName = namedGroup(api, info.shared);
    const sourceClue = api.clue(info.source.cell);
    const targetClue = api.clue(info.clue.cell);
    const title = info.exclusive.length === 1
      ? `${exclusiveName}是空`
      : `${exclusiveName}全为空`;
    const text = [];

    if (info.sourceKnown.length) {
      text.push(`${sourceClue}周围的${namedGroup(api, info.sourceKnown)}已有 ` +
        `${info.sourceKnown.length} 颗雷，未知邻格里还要有 ${info.sourceRemaining} 颗雷。`);
    } else {
      text.push(`${sourceClue}周围没有已知雷，未知邻格里要有 ${info.sourceRemaining} 颗雷。`);
    }

    if (info.sourceExclusive.length) {
      const sourceOnly = namedGroup(api, info.sourceExclusive);
      text.push(`${sourceClue}独有的${sourceOnly}只有 ${info.sourceExclusive.length} 格，` +
        `全部放雷也凑不够 ${info.sourceRemaining} 颗，` +
        `所以共同的${sharedName}至少要有 ${info.need} 颗雷。`);
    } else {
      text.push(`${sourceClue}的未知邻格全在${sharedName}中，` +
        `因此${sharedName}至少要有 ${info.need} 颗雷。`);
    }

    if (info.targetKnown.length) {
      text.push(`${targetClue}周围的${namedGroup(api, info.targetKnown)}已有 ` +
        `${info.targetKnown.length} 颗雷，未知邻格里也只需要 ${info.targetRemaining} 颗雷。`);
    } else {
      text.push(`${targetClue}周围没有已知雷，未知邻格里也只需要 ${info.targetRemaining} 颗雷。`);
    }

    if (info.exclusive.length === 1) {
      text.push(`${sharedName}已经提供了${targetClue}所需的雷，` +
        `所以另一侧的${exclusiveName}是空。`);
    } else {
      const targetName = api.letter(info.target);
      text.push(`${sharedName}已经提供了${targetClue}所需的雷，` +
        `所以另一侧的${exclusiveName}（包括${targetName}）全为空。`);
    }
    return { title, text };
  }

  function assertCard(rendered, info) {
    if (rendered.after.some((value, cell) => value !== info.after[cell]))
      fail('图卡后的状态与重放 after 不一致');
    if (!rendered.references.clues.includes(info.source.cell) ||
        !rendered.references.clues.includes(info.clue.cell))
      fail('图卡没有为两条授权线索编号');
    if (!rendered.opts.letters.has(info.target))
      fail('目标格没有单格字母');
    for (const group of [info.sourceKnown, info.targetKnown, info.sourceExclusive, info.shared, info.exclusive]) {
      if (group.length === 1 && !rendered.opts.letters.has(group[0]))
        fail('单格没有字母');
      if (group.length <= 1) continue;
      for (const cell of group)
        if (!rendered.opts.regionColors.has(cell))
          fail('多格区域没有完整染色');
    }
    const title = plain(rendered.title);
    if (/绿框|undefined|NaN|\u0001|\u0002/.test(title))
      fail('标题没有直接写出字母或区域的结论');
  }

  function card(proof, entry, options = {}) {
    const info = inspect(proof, entry);
    if (!info) return null;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number,
      before: info.before.slice(),
      conclusions: info.conclusions.map(item => ({ ...item })),
      css: 'punified-card pclue-overlap-unit',
      describe: api => cardContent(api, info),
    });
    rendered.before = info.before.slice();
    assertCard(rendered, info);
    return { analysis: info, card: rendered, writer };
  }

  function renderStep(proof, entry, options = {}) {
    const built = card(proof, entry, options);
    if (!built) return null;
    return {
      ...built,
      html: built.writer.html(proof, [built.card], options.assumedCells || []),
      text: built.writer.text([built.card]),
    };
  }

  function renderTrace(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries)
      ? traceOrEntries
      : Array.isArray(traceOrEntries?.steps) ? traceOrEntries.steps : [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = [];
    for (const entry of entries) {
      if (entry?.step?.kind !== 'derive' || entry.step.rule?.type !== OP) continue;
      const number = Number.isInteger(options.number) ? options.number + items.length :
        Number.isInteger(entry.index) ? entry.index + 1 : items.length + 1;
      const built = card(proof, entry, { ...options, number, writer });
      items.push({
        number,
        op: OP,
        analysis: built.analysis,
        card: built.card,
        html: writer.html(proof, [built.card], options.assumedCells || []),
        text: writer.text([built.card]),
      });
    }
    if (!items.length) return null;
    if (items.length > 2) fail('这种图卡至多展示两张');
    return {
      writer,
      items,
      cards: items.map(item => item.card),
      analyses: items.map(item => item.analysis),
      html: items.map(item => item.html).join(''),
      text: items.map(item => item.text).join('\n'),
    };
  }

  function render(proof, traceOrEntry, options = {}) {
    if (traceOrEntry && !Array.isArray(traceOrEntry) &&
        traceOrEntry.step && !traceOrEntry.steps)
      return renderStep(proof, traceOrEntry, options);
    return renderTrace(proof, traceOrEntry, options);
  }

  function html(proof, traceOrEntries, options = {}) {
    const result = render(proof, traceOrEntries, options);
    return result ? result.html : '';
  }

  function text(proof, traceOrEntries, options = {}) {
    const result = render(proof, traceOrEntries, options);
    return result ? result.text : '';
  }

  return Object.freeze({
    OP,
    handles: op => op === OP,
    inspect,
    analyze: inspect,
    card,
    renderStep,
    renderTrace,
    render,
    html,
    text,
    plain,
  });
});
