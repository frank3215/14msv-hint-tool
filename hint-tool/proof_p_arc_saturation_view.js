/* Checked [P] saturation trace -> native cards through the common ProofWriter. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_core.js'), require('./proof_view.js'),
      require('./proof_p_arc_saturation.js'));
  else root.HintProofPArcSaturationView = factory(root.HintProofCore, root.HintProofView,
    root.HintProofPArcSaturation);
})(typeof self !== 'undefined' ? self : this, function (Core, View, Saturation) {
  'use strict';

  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const plain = value => String(value == null ? '' : value).replace(/<[^>]*>/g, '');
  const fail = message => { throw new Error('P 图卡校验失败 ' + message); };
  const RING_NAMES = Object.freeze(['左上', '正上', '右上', '正右', '右下', '正下', '左下', '正左']);

  function inspect(proof, entry) {
    if (!Saturation.handles(entry?.step?.op)) return null;
    if (!Core.validRows(proof.N, proof.rows) || !Core.validTarget(proof.target, proof.N * proof.N))
      fail('盘面或目标无效');
    const before = entry.before && Array.from(entry.before);
    const known = Array.from(Core.parseRows(proof.N, proof.rows));
    if (!before || before.length !== known.length ||
        before.some((value, cell) => ![0, 1, -1].includes(value) ||
          known[cell] !== -1 && value !== known[cell]))
      fail('重放前状态改变了盘面已知事实');
    const snapshot = { st: before, facts: [], scope: entry.scope, version: 2 };
    const checked = Saturation.check(proof, snapshot, {
      step: entry.step, claims: entry.step.claims, premises: entry.premises || [],
    });
    if (!checked) fail('授权 P 线索、环上事实或逐格声明不成立');
    if (!same(entry.reads, checked.reads)) fail('读取记录与重新核对不符');
    const conclusions = entry.step.claims.map(claim => ({ ...claim.prop.body }));
    const after = before.slice();
    conclusions.forEach(({ cell, val }) => { after[cell] = val; });
    if (!entry.after || !same(Array.from(entry.after), after))
      fail('步骤后的盘面与声明不符');
    return {
      ...Saturation.analyze(proof, snapshot, entry.step.args.clue),
      before, after, conclusions, op: entry.step.op,
    };
  }

  function inspectTrace(proof, trace) {
    if (!trace || !Array.isArray(trace.steps) || !trace.steps.length)
      fail('公共渲染必须核对完整 trace，不能只传单个步骤或按算子名筛选');
    if (trace.version !== 2 || trace.status !== 'proved' ||
        trace.finish?.type !== 'goal' || trace.scope !== 'root')
      fail('只支持已证明的根作用域直接 trace');
    if ((trace.imports || []).length || (trace.assumptions || []).length)
      fail('trace 含未解释的导入或假设');
    if (trace.children !== undefined &&
        (!Array.isArray(trace.children) || trace.children.length))
      fail('根 trace 含未解释的子证明');
    if (!Core.validRows(proof.N, proof.rows) || !Core.validTarget(proof.target, proof.N * proof.N))
      fail('盘面或目标无效');
    if (!same(trace.target, proof.target)) fail('trace 目标与证明目标不符');

    const initial = Array.from(Core.parseRows(proof.N, proof.rows));
    if (!trace.before || !same(Array.from(trace.before), initial))
      fail('trace 起点与盘面已知事实不符');
    if (trace.assumed !== undefined &&
        (!Array.isArray(trace.assumed) || !same(Array.from(trace.assumed), initial)))
      fail('trace 假定后的盘面与盘面已知事实不符');
    if (proof.root !== undefined) {
      const rootSteps = proof.root?.steps;
      if (proof.root?.scope !== 'root' || !Array.isArray(rootSteps) ||
          rootSteps.length !== trace.steps.length)
        fail('trace 与证明根节点的作用域或步骤数不符');
      for (let i = 0; i < trace.steps.length; i++) {
        if (!same(trace.steps[i]?.step, rootSteps[i]))
          fail(`trace 第 ${i + 1} 步与证明根节点不符`);
      }
    }

    let cursor = initial;
    const checked = [];
    for (let i = 0; i < trace.steps.length; i++) {
      const entry = trace.steps[i];
      if (!entry || !Saturation.handles(entry.step?.op)) {
        const name = entry?.step?.op || entry?.step?.rule?.type || '未知步骤';
        fail(`trace 第 ${i + 1} 步没有对应的逐格解释：${name}`);
      }
      if (entry.index !== i) fail(`trace 第 ${i + 1} 步索引不连续`);
      if (entry.scope !== trace.scope) fail(`trace 第 ${i + 1} 步越过根作用域`);
      if (!Array.isArray(entry.children) || entry.children.length)
        fail(`trace 第 ${i + 1} 步含未解释的子证明`);
      if (!entry.before || !same(Array.from(entry.before), cursor))
        fail(`trace 第 ${i + 1} 步之前的盘面不连续`);
      const analysis = inspect(proof, entry);
      if (!analysis || !same(analysis.before, cursor))
        fail(`trace 第 ${i + 1} 步没有接续已核对盘面`);
      cursor = analysis.after;
      checked.push({ entry, analysis });
    }

    if (!trace.after || !same(Array.from(trace.after), cursor))
      fail('trace 终点与最后一步盘面不符');
    if (cursor[proof.target.cell] !== proof.target.value)
      fail('完整 trace 没有推出目标格');
    return checked;
  }

  function cutCaption(api, info) {
    const clue = api.clue(info.clue.cell);
    const outside = [], known = [];
    info.ring.forEach((cell, slot) => {
      if (cell < 0) outside.push(RING_NAMES[slot]);
      else if (info.before[cell] === 0) known.push(RING_NAMES[slot]);
    });
    const parts = [];
    if (outside.length) parts.push(`盘外空位在${outside.join('、')}`);
    if (known.length) parts.push(`已知空切口在${known.join('、')}`);
    return '<div class="p-arc-cut-caption" ' +
      'style="max-width:240px;margin-top:6px;font-size:12px;line-height:1.5">' +
      `${clue}的八邻环上，${parts.join('；')}。</div>`;
  }

  function arcSummaries(api, info) {
    return info.arcs.map(arc => {
      const letters = arc.cells.map(cell => api.letter(cell)).join('、');
      if (arc.length === 1) {
        return `${letters}单独一格，最多形成 ${arc.maxGroups} 组雷`;
      }
      const group = api.group(arc.cells);
      return `${group}沿环依次是${letters}，共 ${arc.length} 格，最多形成 ${arc.maxGroups} 组雷`;
    });
  }

  function quantityContent(api, info) {
    const clue = api.clue(info.clue.cell);
    const summaries = arcSummaries(api, info);
    const lines = ['[P] 数字表示周围八个位置围成的环上有几组连续雷，盘外位置算空。'];
    lines.push(`${clue}的读数是 ${info.clue.value}。环上没有已知雷，已知空格或盘外空位把未定格隔成互不相接的几段。` +
      `逐段看，${summaries.join('；')}。`);
    lines.push('相邻两段之间隔着已知空格或盘外空位，各段的雷组不能接在一起。每组雷至少占一格，' +
      '相邻两组之间至少要隔一个空格，所以每段最多能形成上面逐段列出的组数。');
    lines.push(`各段最多组数的合计正好等于${clue}的读数 ${info.clue.value}。` +
      '只要有一段少形成一组，总数就不够，所以每一段都必须达到自己的最多雷组数。');
    return {
      title: '每段都形成最多的雷组',
      text: lines,
      figureCaption: cutCaption(api, info),
    };
  }

  function conclusionContent(api, proof, info) {
    const chosen = info.conclusions.find(c => c.cell === proof.target.cell) || info.conclusions[0];
    const chosenLetter = api.letter(chosen.cell);
    const lines = ['前一步已说明每段都形成最多的雷组。'];
    lines.push('奇数长度段达到最多组数时，每组雷各占一格、相邻两组之间各留一个空格，就正好排满整段。' +
      '两端不能再留空，组内不能多放雷，组间不能多留空格；因此只能从雷开始，按雷、空、雷……交替，并以雷结束。');

    const concluded = new Map(info.conclusions.map(item => [item.cell, item.val]));
    const derived = [];
    for (const arc of info.arcs) {
      if (arc.length % 2 === 0) {
        const group = api.group(arc.cells);
        const letters = arc.cells.map(cell => api.letter(cell)).join('、');
        derived.push(`${group}（沿环依次是${letters}）是偶数长度段，不能用这条交替关系逐格判断雷空`);
        continue;
      }
      const forced = arc.cells.map((cell, index) => ({
        cell,
        val: index % 2 === 0 ? 1 : 0,
      })).filter(item => concluded.get(item.cell) === item.val);
      if (arc.length === 1) {
        derived.push(`${api.letter(arc.cells[0])}${forced.length ? '是雷' : '是单格段'}`);
      } else {
        const group = api.group(arc.cells);
        const unnamed = arc.cells.filter(cell => !forced.some(item => item.cell === cell));
        const remaining = unnamed.length ?
          `（另有${unnamed.map(cell => api.letter(cell)).join('、')}）` : '';
        const assignments = forced.map(item =>
          `${api.letter(item.cell)}${item.val ? '是雷' : '为空'}`).join('、');
        derived.push(`${group}${remaining}${assignments ? `里，${assignments}` : '是奇数长度段'}`);
      }
    }
    lines.push(`${derived.join('；')}。所以${chosenLetter}${chosen.val ? '是雷' : '为空'}。`);
    lines.push(`这一关系的通用说明见${api.wiki('p-arc-max-saturation',
      '奇数段形成最多雷组时雷空交替')}。`);
    return {
      title: `${chosenLetter}${chosen.val ? '是雷' : '为空'}`,
      text: lines,
      figureCaption: cutCaption(api, info),
    };
  }

  function checkCaption(rendered, analysis) {
    const caption = plain(rendered.figureCaption);
    if (analysis.ring.some(cell => cell < 0) && !caption.includes('盘外空位'))
      fail('图下没有明确标出盘外空位切口');
    if (analysis.ring.some(cell => cell >= 0 && analysis.before[cell] === 0) &&
        !caption.includes('已知空切口'))
      fail('图下没有明确标出已知空切口');
  }

  function checkArcLabels(rendered, analysis) {
    for (const arc of analysis.arcs) {
      if (!arc.cells.every(cell => rendered.opts.letters.has(cell)))
        fail('未知段没有逐格标出字母');
      if (arc.length > 1 && !arc.cells.every(cell => rendered.opts.regionColors.has(cell)))
        fail('多格未知段没有完整染色');
    }
    if (!rendered.opts.clueBadges.has(analysis.clue.cell)) fail('线索没有编号');
    checkCaption(rendered, analysis);
  }

  function makeCards(proof, entry, analysis, options = {}) {
    const writer = options.writer || View.createProofWriter(proof);
    const number = options.number ?? (entry.index + 1 || 1);
    const quantity = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: [],
      css: 'p-arc-max-saturation-card',
      describe: api => quantityContent(api, analysis),
    });
    quantity.scope = entry.scope || 'root';
    quantity.role = 'derive';
    if (!same(quantity.after, analysis.before) || quantity.opts.newCells.size)
      fail('第一张图卡不能提前标出最终雷空');
    if (plain(quantity.title) !== '每段都形成最多的雷组')
      fail('第一张图卡标题必须写每段都形成最多的雷组');
    if (/是雷|为空/.test(plain(quantity.title + quantity.text)))
      fail('第一张图卡只能说明每段达到最多雷组，不能提前写出最终雷空');
    checkArcLabels(quantity, analysis);

    const conclusion = writer.card({
      number: number + 1,
      before: analysis.before.slice(),
      conclusions: analysis.conclusions,
      css: 'p-arc-max-saturation-card',
      describe: api => conclusionContent(api, proof, analysis),
    });
    conclusion.scope = entry.scope || 'root';
    conclusion.role = 'derive';
    if (!same(conclusion.after, analysis.after)) fail('图中推得的雷空与重放不符');
    const chosen = analysis.conclusions.find(c => c.cell === proof.target.cell) ||
      analysis.conclusions[0];
    const expectedTitle = `${conclusion.opts.letters.get(chosen.cell)}${chosen.val ? '是雷' : '为空'}`;
    if (plain(conclusion.title) !== expectedTitle)
      fail('标题必须直接写出目标格的雷空结论');
    if (analysis.conclusions.some(c => !conclusion.opts.letters.has(c.cell)))
      fail('每个已推出格都必须有单格字母');
    checkArcLabels(conclusion, analysis);
    return [quantity, conclusion];
  }

  function render(proof, trace, options = {}) {
    const checked = inspectTrace(proof, trace);
    const writer = options.writer || View.createProofWriter(proof);
    const start = Number.isInteger(options.number) ? options.number : 1;
    const items = [];
    checked.forEach(({ entry, analysis }, index) => {
      makeCards(proof, entry, analysis, { ...options, writer, number: start + index * 2 })
        .forEach((card, part) => items.push({ entry, analysis, card, writer, part }));
    });
    const cards = items.map(item => item.card);
    return {
      writer, items, cards,
      info: checked.map(item => item.analysis),
      html: writer.html(proof, cards),
      text: writer.text(cards),
    };
  }

  return Object.freeze({
    handles: Saturation.handles,
    inspect,
    inspectTrace,
    render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text,
  });
});
