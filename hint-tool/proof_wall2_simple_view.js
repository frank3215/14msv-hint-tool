/* Checked [P] trace -> native board cards and text through the common writer. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_wall2_simple.js'));
  else root.HintProofWall2SimpleView = factory(root.HintProofCore, root.HintProofView,
    root.HintProofWall2Simple);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Simple) {
  'use strict';
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const fail = message => { throw new Error('P 图卡校验失败 ' + message); };
  function inspect(proof, entry) {
    if (!Simple.handles(entry?.step?.op)) return null;
    if (!Core.validRows(proof.N, proof.rows) || !Core.validTarget(proof.target, proof.N * proof.N))
      fail('盘面或目标无效');
    const before = entry.before && Array.from(entry.before);
    const known=Array.from(Core.parseRows(proof.N,proof.rows));
    if(!before||before.length!==known.length||
        before.some((value,cell)=>![0,1,-1].includes(value)||known[cell]!==-1&&value!==known[cell]))
      fail('重放前状态改变了盘面已知事实');
    const snapshot = { st: before, facts: [], scope: entry.scope, version: 2 };
    const checked = Simple.check(proof, snapshot, {
      step: entry.step, claims: entry.step.claims, premises: entry.premises || [],
    });
    if (!checked) fail('授权 P 线索、环上事实或逐格声明不成立');
    if (!same(entry.reads, checked.reads)) fail('读取记录与重新核对不符');
    const conclusions = entry.step.claims.map(claim => ({ ...claim.prop.body }));
    const after = before.slice();
    conclusions.forEach(({ cell, val }) => { after[cell] = val; });
    if (!entry.after || !same(Array.from(entry.after), after))
      fail('步骤后的盘面与声明不符');
    return { ...Simple.analyze(proof, snapshot, entry.step.args.clue),
      before, after, conclusions, op: entry.step.op };
  }
  function content(api, proof, info) {
    const chosen = info.conclusions.find(c => c.cell === proof.target.cell) || info.conclusions[0];
    const letter = api.letter(chosen.cell);
    const clue = api.clue(info.clue.cell);
    const lines = ['[P] 数字表示周围八个位置围成的环上有几组连续雷，盘外位置算空。'];
    if (info.op === Simple.ZERO_SAFE) {
      const group = api.group(info.unknown);
      lines.push(`${clue}的读数是 0，环上没有任何一组雷，所以环上没有雷。`,
        `这些未定格组成${group}，它们全为空。`);
      if (info.unknown.length > 1)
        lines.push(`${letter}也在这组里，所以${letter}为空。`);
    } else {
      const group = api.group(info.arc);
      const order = info.arc.map(cell => api.letter(cell)).join('、');
      lines.push(`环上没有已知雷。环上的全部未定格组成${group}，沿环依次是${order}。`,
        '这条弧两端外侧和其余环上位置都已知为空（盘外也算空），所以两端不会接成一圈。',
        `${clue}要求这条弧有 ${info.clue.value} 组雷。每组至少有一颗雷，` +
          '相邻两组之间至少有一个空格。',
        `这条弧只有 ${info.arc.length} 格，恰好够放 ${info.clue.value} 颗雷和 ` +
          `${info.clue.value - 1} 个间隔空格。每组都只能是一颗雷，` +
          '每个间隔都只能是一个空格，两端都必须是雷。',
        `这一规律见${api.wiki('p-odd-open-arc','开弧上的雷空交替')}。`);
      lines.push(info.arc.length === 1
        ? `${order}是唯一的未定格，所以它是雷。`
        : `因此沿${order}从雷开始，雷、空依次交替，最后也是雷。`);
      lines.push(`${letter}是沿这条弧的第 ${info.arc.indexOf(chosen.cell) + 1} 格，` +
        `所以${letter}${chosen.val ? '是雷' : '为空'}。`);
    }
    return { title: `${letter}${chosen.val ? '是雷' : '为空'}`, text: lines };
  }
  function card(proof, entry, options = {}) {
    const analysis = inspect(proof, entry);
    if (!analysis) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number: options.number ?? (entry.index + 1 || 1),
      before: analysis.before.slice(), conclusions: analysis.conclusions,
      css: 'pwall2-simple-card', describe: api => content(api, proof, analysis),
    });
    if (!same(rendered.after, analysis.after)) fail('图中推得的雷空与重放不符');
    if (!rendered.opts.letters.has(proof.target.cell) &&
        analysis.conclusions.some(c => c.cell === proof.target.cell))
      fail('目标没有单格字母');
    if (!rendered.opts.clueBadges.has(analysis.clue.cell)) fail('线索没有编号');
    return { analysis, card: rendered, writer };
  }
  function render(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries) ? traceOrEntries :
      traceOrEntries?.step ? [traceOrEntries] : traceOrEntries?.steps || [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = entries.filter(entry => Simple.handles(entry?.step?.op))
      .map(entry => card(proof, entry, { ...options, writer }));
    const cards = items.map(item => item.card);
    return { writer, items, cards, html: writer.html(proof, cards), text: writer.text(cards) };
  }
  return Object.freeze({ handles: Simple.handles, inspect, card, render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text });
});
