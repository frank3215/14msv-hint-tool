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
    const base = entry.step.op === Simple.SHARED_CHAIN_SAFE
      ? Simple.analyzeSharedChain(proof, snapshot, entry.step.args)
      : Simple.analyze(proof, snapshot, entry.step.args.clue);
    if (!base) fail('授权 P 线索、环上事实或逐格声明不成立');
    return { ...base,
      before, after, conclusions, op: entry.step.op };
  }
  function sharedChainContent(api, proof, info) {
    const aClue = api.clue(info.a.cell), bClue = api.clue(info.b.cell);
    const name = cells => cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
    const chainName = name(info.chain);
    const eName = api.letter(info.e), flagName = api.letter(info.flag);
    const safeCells = info.conclusions.map(item => item.cell);
    const extra = safeCells.filter(cell => cell !== info.e);
    const targetClaimed = safeCells.includes(proof.target.cell);
    const chosen = targetClaimed ? proof.target.cell : safeCells[0];
    const chosenName = api.letter(chosen);
    const lines = ['[P] 数字表示周围八个位置围成的环上有几组连续雷，盘外位置算空。'];
    lines.push(`${bClue}的环上，未定格的连续段只有${chainName}，` +
      `它的一端紧挨着已知雷${flagName}，其余位置都已知为空（盘外也算空）。`);
    lines.push(`${bClue}的读数是 ${info.b.value} 组；${chainName}在${aClue}的环上` +
      `也是一段连续格，且${aClue}的环被已知空格或盘外空位切开，` +
      `而${aClue}的读数是 ${info.a.value} 组，` +
      `所以${chainName}最多只能形成 ${info.a.value} 组雷。`);
    lines.push(`${flagName}和${chainName}只在${eName}这一端相邻。` +
      `要达到 ${info.b.value} 组，${eName}必须为空，让${flagName}单独成为一组；` +
      `于是${chainName}恰好形成 ${info.a.value} 组雷。`);
    if (extra.length) {
      const extraName = extra.map(cell => api.letter(cell)).join('、');
      lines.push(`${aClue}的 ${info.a.value} 组雷已经全部落在${chainName}里。` +
        `在${aClue}的环上，被${eName}或已知空格、盘外空位与${chainName}隔开的未定格` +
        `全为空：${aClue}要求的雷组已全部在${chainName}里，所以${extraName}全为空。`);
    }
    const safeNames = safeCells.map(cell => api.letter(cell)).join('、');
    lines.push(`所以${safeNames}都为空` +
      (targetClaimed ? `，目标${api.letter(proof.target.cell)}为空。` : '。'));
    lines.push(`两条线索共用这段连续未知格、端旗只多出一组的规律见` +
      `${api.wiki('p-shared-chain-flag-gap', '两环共享链与端旗雷组差')}。`);
    lines.push(`环被已知空格和盘外空位切开后的分组关系见` +
      `${api.wiki('p-segment-group-budget', '被雷占用的分离段各恰有一组雷')}。`);
    return { title: `${chosenName}为空`, text: lines };
  }
  function content(api, proof, info) {
    if (info.op === Simple.SHARED_CHAIN_SAFE) return sharedChainContent(api, proof, info);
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
    if (analysis.op === Simple.SHARED_CHAIN_SAFE) {
      for (const clue of [analysis.a, analysis.b])
        if (!rendered.opts.clueBadges.has(clue.cell)) fail('线索没有编号');
    } else if (!rendered.opts.clueBadges.has(analysis.clue.cell)) {
      fail('线索没有编号');
    }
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
