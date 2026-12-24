/* Human-readable cards for one replayed [X] count-source step.
 * Dependencies stay limited to Core geometry facts, the shared proofwriter,
 * and the independent X source checker. No proof-wide verifier is called.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_cross_count_source.js'));
  else root.HintProofCrossCountView = factory(root.HintProofCore, root.HintProofView,
    root.HintProofCrossCountSource);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Source) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const OP = 'x.count-source';
  const fail = message => { throw new Error('X 来源图卡：' + message); };
  const handles = op => op === OP;

  const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key =>
        JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const valuesOf = value =>
    Array.isArray(value) || ArrayBuffer.isView(value) ? Array.from(value) : null;
  const fields = (value, keys) => value && typeof value === 'object' && !Array.isArray(value) &&
    Object.keys(value).every(key => keys.includes(key));

  function validState(st, n) {
    return Array.isArray(st) && st.length === n &&
      st.every(value => value === UNK || value === SAFE || value === MINE);
  }

  function proofContext(proof, entry) {
    if (!proof || proof.version !== 2 || proof.cross !== true ||
        proof.multi || proof.liar || proof.wall || proof.cancellation || proof.domino)
      fail('只支持纯 [X] 十字线证明');
    const N = proof.N, n = N * N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面行无效');
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    if (proof.facts !== undefined) {
      const declared = valuesOf(proof.facts);
      if (!validState(declared, n) || declared.some((value, cell) => value !== initial[cell]))
        fail('证书记载的盘面事实与 rows 不符');
    }
    if (!Core.validTarget(proof.target, n)) fail('目标格无效');
    if (!Array.isArray(proof.clues)) fail('缺少授权线索表');
    const baseReach = proof.reach ?? 2;
    if (!Number.isInteger(baseReach)) fail('proof reach 无效');
    const clues = proof.clues.map(clue => {
      if (!clue || !Number.isInteger(clue.cell) || !Number.isInteger(clue.value))
        fail('授权线索格式无效');
      const reach = clue.reach ?? baseReach;
      if (!Number.isInteger(reach)) fail('授权线索 reach 无效');
      return { cell: clue.cell, value: clue.value, cross: true, reach };
    });
    if (Core.clueEvidenceError(N, proof.rows, initial, clues,
      false, false, false, false, true))
      fail('授权线索与盘面不符');

    const before = valuesOf(entry?.before);
    if (!validState(before, n)) fail('缺少有效的重放前状态');
    if (initial.some((value, cell) => value !== UNK && before[cell] !== value))
      fail('重放前状态与盘面已知事实冲突');

    const ctx = {
      ...proof, N, n, rows: proof.rows.slice(), facts: initial, clues,
      cross: true, reach: baseReach, version: 2,
      multi: false, liar: false, wall: false, cancellation: false,
    };
    return { ctx, before, after: valuesOf(entry?.after) };
  }

  function checkReplayShape(entry, proofInfo) {
    const step = entry.step;
    if (!step || step.kind !== 'operator' || !handles(step.op))
      fail('步骤不是 X 计数来源');
    if (!fields(step.args, ['clue']) ||
        !fields(step.args.clue, ['cell', 'value']) ||
        !Number.isInteger(step.args.clue.cell) ||
        !Number.isInteger(step.args.clue.value))
      fail('来源步骤必须只引用一条线索');
    if (!Array.isArray(step.premises) || step.premises.length !== 0 ||
        !Array.isArray(entry.premises) || entry.premises.length !== 0)
      fail('来源步骤不能带前提');
    if (!Array.isArray(step.children) || step.children.length !== 0 ||
        entry.children !== undefined &&
        (!Array.isArray(entry.children) || entry.children.length !== 0))
      fail('来源步骤不能含分支');
    if (!Array.isArray(entry.refs) && entry.refs !== undefined ||
        Array.isArray(entry.refs) && entry.refs.length !== 0)
      fail('来源步骤不能引用其他结论');

    if (!Array.isArray(step.claims) || step.claims.length !== 1)
      fail('来源步骤必须恰有一个结论');
    const claim = step.claims[0], prop = claim?.prop, body = prop?.body;
    if (!Number.isInteger(claim?.id) || claim.id < 1 ||
        !fields(prop, ['theory', 'body']) || prop.theory !== 'count' ||
        !fields(body, ['cells', 'side', 'value']) || body.side !== 'exact' ||
        !Number.isInteger(body.value) || !Array.isArray(body.cells) ||
        body.cells.some(cell => !Number.isInteger(cell)))
      fail('来源步骤只能声明一个普通精确计数');

    if (!Array.isArray(entry.facts) || entry.facts.length !== 1)
      fail('重放事实必须恰含当前计数结论');
    const fact = entry.facts[0];
    if (fact?.kind !== 'prop' || fact.id !== claim.id ||
        typeof entry.scope !== 'string' || fact.scope !== entry.scope ||
        stable(fact.content) !== stable(prop))
      fail('重放事实与当前 claim 不匹配');

    const after = proofInfo.after;
    if (!validState(after, proofInfo.before.length))
      fail('缺少有效的重放后状态');
    if (after.some((value, cell) => value !== proofInfo.before[cell]))
      fail('来源步骤前后不得改变任何格的雷空状态');
    return { claim, fact };
  }

  function inspect(proof, entry) {
    if (!entry?.step || !handles(entry.step.op)) return null;
    const info = proofContext(proof, entry);
    const { claim, fact } = checkReplayShape(entry, info);
    const snapshot = { st: info.before.slice(), version: 2 };
    const checked = Source.check(info.ctx, snapshot, {
      step: entry.step, claims: entry.step.claims, premises: [],
    });
    if (!checked) fail('当前 before 与关键前提未通过 X 来源独立重算');

    const analysis = Source.analyze(info.ctx, snapshot, entry.step.args.clue);
    if (!analysis) fail('无法从授权线索重算十字线');
    const body = claim.prop.body;
    if (!sameCells(body.cells, analysis.cells) || body.value !== analysis.need)
      fail('重算的十字线格组或雷数与声明不符');
    if (entry.reads !== undefined) {
      if (!Array.isArray(entry.reads) ||
          entry.reads.length !== checked.reads.length ||
          entry.reads.some((read, index) =>
            read?.cell !== checked.reads[index].cell ||
            read?.val !== checked.reads[index].val))
        fail('重放 reads 与十字线重算结果不符');
    }
    return {
      op: OP, before: info.before.slice(), after: info.after.slice(),
      clue: { ...analysis.clue }, reach: analysis.reach,
      all: analysis.all.slice(), cells: analysis.cells.slice(),
      flags: analysis.flags.slice(), known: analysis.known,
      count: analysis.count, need: analysis.need,
      reads: checked.reads.map(read => ({ ...read })),
      claim: { id: claim.id, prop: structuredClone(claim.prop) },
      fact: structuredClone(fact),
    };
  }

  function exactWords(count, length) {
    if (count === 0) return length === 1 ? '为空' : '全为空';
    if (count === length) return length === 1 ? '是雷' : '全为雷';
    return `恰有 ${count} 颗雷`;
  }

  function cardContent(api, proof, analysis) {
    const group = api.group(analysis.cells);
    const targetInGroup = analysis.cells.includes(proof.target.cell);
    const title = `${group}${exactWords(analysis.need, analysis.cells.length)}`;
    const clue = api.clue(analysis.clue.cell);
    const lines = [
      `按 [X] 规则，${clue}的数字只数自身横向左右、纵向上下各到第 ${analysis.reach} 格` +
        `的十字线；棋盘边界外的部分裁短。`,
      `除线索格和已知旗外，这条十字线的未定格组成${group}。`,
    ];
    if (targetInGroup) lines.push(`${api.cell(proof.target.cell)}也在这组里。`);
    if (analysis.flags.length) {
      const flags = analysis.flags.map(cell => api.cell(cell)).join('、');
      lines.push(`这条十字线上的已知旗是${flags}。这些旗都是已知雷。`);
    } else {
      lines.push('这条十字线上没有已知旗。');
    }
    if (analysis.flags.length) {
      lines.push(`线索读数是 ${analysis.count}。扣除已知旗，` +
        `${group}${exactWords(analysis.need, analysis.cells.length)}。`);
    } else {
      lines.push(`线索读数是 ${analysis.count}，所以${group}` +
        `${exactWords(analysis.need, analysis.cells.length)}。`);
    }
    return { title, text: lines };
  }

  function assertCardShape(rendered, proof, analysis) {
    const before = analysis.before, after = rendered.after;
    if (!validState(after, before.length) ||
        after.some((value, cell) => value !== before[cell]))
      fail('图卡不得改变来源步骤的盘面状态');
    if (!rendered.references.clues.includes(analysis.clue.cell) ||
        rendered.opts.clueBadges.get(analysis.clue.cell) === undefined)
      fail('图卡没有用线索序号标出 X 线索');
    if (analysis.cells.length > 1) {
      for (const cell of analysis.cells)
        if (!rendered.opts.regionColors.has(cell))
          fail('未知组没有着色');
    }
    for (const cell of analysis.flags)
      if (!rendered.opts.letters.has(cell))
        fail('已知旗没有使用字母标记');
    if (analysis.cells.includes(proof.target.cell) &&
        !rendered.opts.letters.has(proof.target.cell))
      fail('目标在未知组内时必须单列字母');
  }

  function card(proof, entry, options = {}) {
    const analysis = inspect(proof, entry);
    if (!analysis) return null;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: [],
      css: 'punified-card px-count-source',
      describe: api => cardContent(api, proof, analysis),
    });
    assertCardShape(rendered, proof, analysis);
    return { analysis, card: rendered, writer };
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
    let nextNumber = Number.isInteger(options.number) ? options.number : null;
    for (const entry of entries) {
      if (!entry?.step || !handles(entry.step.op)) continue;
      const number = nextNumber !== null ? nextNumber++ :
        Number.isInteger(entry.index) ? entry.index + 1 : items.length + 1;
      const built = card(proof, entry, { ...options, number, writer });
      items.push({
        number, op: built.analysis.op, analysis: built.analysis,
        card: built.card,
        html: writer.html(proof, [built.card], options.assumedCells || []),
        text: writer.text([built.card]),
      });
    }
    return {
      writer, items, cards: items.map(item => item.card),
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

  function html(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.html : '';
  }

  function text(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.text : '';
  }

  return {
    handles, inspect, card, render, renderStep, renderTrace, html, text,
  };
});
