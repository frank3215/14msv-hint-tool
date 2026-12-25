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
  const FIXED_RUN_COLORS = Object.freeze(['gold', 'rose', 'indigo', 'lime']);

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
    const outside = [], known = [], fixedSingles = [], fixedGroups = [];
    const mixedFlags = [];
    info.ring.forEach((cell, slot) => {
      if (cell < 0) outside.push(RING_NAMES[slot]);
      else if (info.before[cell] === 0) known.push(RING_NAMES[slot]);
    });
    for (const run of info.fixedRuns) {
      const directions = run.slots.map(slot => RING_NAMES[slot]).join('、');
      if (run.cells.length === 1) fixedSingles.push(directions);
      else fixedGroups.push(`已知雷段在${directions}，是${api.group(run.cells)}`);
    }
    for (const arc of info.arcs) {
      if (!arc.mixed) continue;
      const directions = arc.cells.flatMap((cell, index) =>
        info.before[cell] === 1 ? [RING_NAMES[arc.slots[index]]] : []);
      if (directions.length) mixedFlags.push(directions.join('、'));
    }
    const parts = [];
    if (outside.length) parts.push(`盘外空位在${outside.join('、')}`);
    if (known.length) parts.push(`已知空切口在${known.join('、')}`);
    if (fixedSingles.length) parts.push(`已知雷在${fixedSingles.join('、')}`);
    parts.push(...fixedGroups);
    if (mixedFlags.length)
      parts.push(`含未知格段内的已知雷在${mixedFlags.join('、')}`);
    return '<div class="p-arc-cut-caption" ' +
      'style="max-width:240px;margin-top:6px;font-size:12px;line-height:1.5">' +
      `${clue}的八邻环上，${parts.join('；')}。</div>`;
  }

  function arcSummaries(api, info) {
    return info.arcs.map(arc => {
      if (arc.mixed) {
        const group = api.group(arc.cells);
        const unknownLetters = arc.cells
          .filter(cell => info.before[cell] === -1)
          .map(cell => api.letter(cell)).join('、');
        return `${group}共 ${arc.length} 格（${unknownLetters}是未知格），` +
          `最多形成 ${arc.maxGroups} 组雷`;
      }
      const letters = arc.cells.map(cell => api.letter(cell)).join('、');
      if (arc.length === 1) {
        return `${letters}单独一格，最多形成 ${arc.maxGroups} 组雷`;
      }
      const group = api.group(arc.cells);
      return `${group}沿环依次是${letters}，共 ${arc.length} 格，最多形成 ${arc.maxGroups} 组雷`;
    });
  }

  function fixedRunSummaries(api, info) {
    return info.fixedRuns.map(run => {
      if (run.length === 1) {
        const letter = api.letter(run.cells[0]);
        return `已知雷 ${letter} 被空位隔开，已经固定形成 1 组雷`;
      }
      const group = api.group(run.cells);
      return `已知雷 ${group} 连成一段，整段固定形成 1 组雷`;
    });
  }

  function fixedRunReservations(info) {
    return info.fixedRuns
      .filter(run => run.cells.length > 1)
      .map((run, index) => ({
        cells: run.cells.slice(),
        color: FIXED_RUN_COLORS[index % FIXED_RUN_COLORS.length],
      }));
  }

  function singleMixedArc(info) {
    return info.arcs.length === 1 && info.arcs[0].mixed ? info.arcs[0] : null;
  }

  function quantityTitle(info, singleRegionName = null) {
    const unknownNeeded = info.arcs.reduce((sum, arc) => sum + arc.maxGroups, 0);
    const mixed = info.arcs.some(arc => arc.mixed);
    const onlyMixed = singleMixedArc(info);
    if (onlyMixed && singleRegionName) {
      const needed = `${singleRegionName}必须形成 ${onlyMixed.maxGroups} 组雷`;
      return info.fixedRuns.length
        ? `已知雷段已占 ${info.fixedRuns.length} 组，${needed}`
        : needed;
    }
    if (mixed && info.fixedRuns.length)
      return `已知雷段已占 ${info.fixedRuns.length} 组，含未知格的段必须形成 ${unknownNeeded} 组`;
    if (mixed) return `含未知格的段必须形成 ${unknownNeeded} 组`;
    return `已知雷段已占 ${info.fixedRuns.length} 组，未知段必须形成 ${unknownNeeded} 组`;
  }

  function conclusionTitleFor(conclusions, nameOf) {
    const mines = conclusions.filter(item => item.val === 1).map(item => nameOf(item.cell));
    const safes = conclusions.filter(item => item.val === 0).map(item => nameOf(item.cell));
    const parts = [];
    if (mines.length) parts.push(`${mines.join('、')}是雷`);
    if (safes.length) parts.push(`${safes.join('、')}为空`);
    return parts.join('，');
  }

  function singletonContent(api, info) {
    const clue = api.clue(info.clue.cell);
    const title = conclusionTitleFor(info.conclusions, cell => api.letter(cell));
    const fixed = fixedRunSummaries(api, info);
    const cells = info.arcs.map(arc => arc.cells[0]);
    const letters = cells.map(cell => api.letter(cell)).join('、');
    const lines = [
      '[P] 数字表示周围八个位置围成的环上有几组连续雷，盘外位置算空。',
      `${clue}要求环上共有 ${info.clue.value} 组雷。` +
        (fixed.length ? `${fixed.join('。')}。` : ''),
      cells.length === 1
        ? `其余只有${letters}未定，它被已知空格或盘外空位隔开，最多形成 1 组雷。`
        : `其余未定格${letters}分别被已知空格或盘外空位隔开，每格最多形成 1 组雷。`,
    ];
    const needed = info.fixedRuns.length
      ? `已有的 ${info.fixedRuns.length} 组之外还要有 ${cells.length} 组`
      : `读数要求这些格形成 ${cells.length} 组`;
    lines.push(`${needed}${cells.length > 1 ? '，正好需要这些格各形成 1 组雷' : ''}，` +
      `因此${title}。`);
    return { title, text: lines, figureCaption: cutCaption(api, info) };
  }

  function quantityContent(api, info) {
    const clue = api.clue(info.clue.cell);
    const summaries = arcSummaries(api, info);
    const mixed = info.arcs.some(arc => arc.mixed);
    const onlyMixed = singleMixedArc(info);
    const title = quantityTitle(info, onlyMixed ? api.group(onlyMixed.cells) : null);
    if (info.fixedRuns.length) {
      const fixed = fixedRunSummaries(api, info);
      const lines = ['[P] 数字表示周围八个位置围成的环上有几组连续雷，盘外位置算空。'];
      if (mixed) {
        lines.push(`${clue}的读数是 ${info.clue.value}。已知空格或盘外空位把环截成几段。` +
          `${fixed.join('；')}。`);
        lines.push(`把旗和未知格所在的整段一起看：${summaries.join('；')}。`);
        if (onlyMixed) {
          lines.push('每组雷至少占一格，相邻两组之间至少要隔一个空格，所以最多只能形成上面列出的组数。' +
            `${clue}的读数是 ${info.clue.value}；固定的 ${info.fixedRuns.length} 组之外还要有 ` +
            `${onlyMixed.maxGroups} 组，${api.group(onlyMixed.cells)}就必须形成最多的 ` +
            `${onlyMixed.maxGroups} 组。`);
        } else {
          lines.push('每组雷至少占一格，相邻两组之间至少要隔一个空格，所以这些段都不会超过上面列出的组数。');
          lines.push(`已知雷段固定的组数与这些段最多组数的合计正好等于${clue}的读数 ${info.clue.value}；` +
            '这些段中只要有一段少形成一组，总数就不够，所以每一段都必须达到自己的最多组数。');
        }
      } else {
        lines.push(`${clue}的读数是 ${info.clue.value}。已知空格或盘外空位把环切成互不相接的段。` +
          `${fixed.join('；')}。`);
        lines.push(`逐段看未知格，${summaries.join('；')}。`);
        lines.push('每个已知雷段的两侧都接着已知空格或盘外空位，不能和别的雷接在一起，' +
          '所以每个已知雷段都已经占住 1 组雷。未知段中每组雷至少占一格，' +
          '相邻两组之间至少要隔一个空格，所以每段最多能形成上面逐段列出的组数。');
        lines.push(`已知雷段固定的组数与各未知段最多组数的合计正好等于${clue}的读数 ${info.clue.value}。` +
          '未知段中只要有一段少形成一组，总数就不够，所以每条未知段都必须达到自己的最多雷组数。');
      }
      return {
        title,
        text: lines,
        figureCaption: cutCaption(api, info),
      };
    }
    const lines = ['[P] 数字表示周围八个位置围成的环上有几组连续雷，盘外位置算空。'];
    if (mixed) {
      lines.push(`${clue}的读数是 ${info.clue.value}。已知空格或盘外空位把环截成几段。`);
      lines.push(`把旗和未知格所在的整段一起看：${summaries.join('；')}。`);
      if (onlyMixed) {
        lines.push('每组雷至少占一格，相邻两组之间至少要隔一个空格，所以最多只能形成上面列出的组数。' +
          `${clue}的读数正好是这个上限；少形成一组就不够，所以${api.group(onlyMixed.cells)}` +
          `必须形成最多的 ${onlyMixed.maxGroups} 组。`);
      } else {
        lines.push('每组雷至少占一格，相邻两组之间至少要隔一个空格，所以这些段都不会超过上面列出的组数。');
        lines.push(`这些段最多组数的合计正好等于${clue}的读数 ${info.clue.value}；` +
          '只要有一段少形成一组，总数就不够，所以每一段都必须达到自己的最多组数。');
      }
      return {
        title,
        text: lines,
        figureCaption: cutCaption(api, info),
      };
    }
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
    const mixed = info.arcs.some(arc => arc.mixed);
    const title = info.fixedRuns.length || mixed
      ? conclusionTitleFor(info.conclusions, cell => api.letter(cell))
      : `${chosenLetter}${chosen.val ? '是雷' : '为空'}`;
    const lines = [mixed
      ? '前一步已说明每一段都已形成最多的雷组。'
      : info.fixedRuns.length
        ? '前一步已说明每个已知雷段固定形成一组，各未知段都必须达到自己的最多雷组数。'
        : '前一步已说明每段都形成最多的雷组。'];
    lines.push('奇数长度段达到最多组数时，每组雷各占一格、相邻两组之间各留一个空格，就正好排满整段。' +
      '两端不能再留空，组内不能多放雷，组间不能多留空格；因此只能从雷开始，按雷、空、雷……交替，并以雷结束。');

    const concluded = new Map(info.conclusions.map(item => [item.cell, item.val]));
    const derived = [];
    for (const arc of info.arcs) {
      if (arc.length % 2 === 0) {
        const group = api.group(arc.cells);
        if (arc.mixed) {
          const letters = arc.cells.filter(cell => info.before[cell] === -1)
            .map(cell => api.letter(cell)).join('、');
          derived.push(`${group}中含有未知格${letters}，整段是偶数长度，` +
            '本步按整段的组数上限处理，不套用奇数段的交替排法');
        } else {
          const letters = arc.cells.map(cell => api.letter(cell)).join('、');
          derived.push(`${group}（沿环依次是${letters}）是偶数长度段，` +
            '本步按整段的组数上限处理，不套用奇数段的交替排法');
        }
        continue;
      }
      const unknownCells = arc.cells.filter(cell => info.before[cell] === -1);
      const forced = arc.cells.map((cell, index) => ({
        cell,
        val: index % 2 === 0 ? 1 : 0,
      })).filter(item => info.before[item.cell] === -1 &&
        concluded.get(item.cell) === item.val);
      if (arc.length === 1) {
        derived.push(`${api.letter(arc.cells[0])}${forced.length ? '是雷' : '是单格段'}`);
      } else if (arc.mixed) {
        const group = api.group(arc.cells);
        const unnamed = unknownCells.filter(cell => !forced.some(item => item.cell === cell));
        const remaining = unnamed.length ?
          `（另有${unnamed.map(cell => api.letter(cell)).join('、')}）` : '';
        const assignments = forced.map(item =>
          `${api.letter(item.cell)}${item.val ? '是雷' : '为空'}`).join('、');
        derived.push(`${group}连同段内已有旗按整段排布${remaining}，${assignments}`);
      } else {
        const group = api.group(arc.cells);
        const unnamed = unknownCells.filter(cell => !forced.some(item => item.cell === cell));
        const remaining = unnamed.length ?
          `（另有${unnamed.map(cell => api.letter(cell)).join('、')}）` : '';
        const assignments = forced.map(item =>
          `${api.letter(item.cell)}${item.val ? '是雷' : '为空'}`).join('、');
        derived.push(`${group}${remaining}${assignments ? `里，${assignments}` : '是奇数长度段'}`);
      }
    }
    lines.push(`${derived.join('；')}。所以${chosenLetter}${chosen.val ? '是雷' : '为空'}。`);
    lines.push(mixed
      ? `这一关系的通用说明见${api.wiki('p-mixed-segments',
        '旗和未知格同段时仍按整段计算最多雷组')}。`
      : info.fixedRuns.length
        ? `这一关系的通用说明见${api.wiki('p-fixed-runs', '隔开的旗段与未知格分别形成雷组')}。`
        : `这一关系的通用说明见${api.wiki('p-arc-max-saturation',
          '奇数段形成最多雷组时雷空交替')}。`);
    return {
      title,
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
    if (analysis.fixedRuns.length && !caption.includes('已知雷'))
      fail('图下没有明确标出已知雷');
    if (analysis.arcs.some(arc => arc.mixed &&
        arc.cells.some(cell => analysis.before[cell] === 1)) &&
        !caption.includes('含未知格段内的已知雷'))
      fail('图下没有明确标出混合段内的已知雷');
  }

  function checkArcLabels(rendered, analysis) {
    for (const arc of analysis.arcs) {
      const unknownCells = arc.cells.filter(cell => analysis.before[cell] === -1);
      if (!unknownCells.every(cell => rendered.opts.letters.has(cell)))
        fail('含未知格段没有逐格标出未知格字母');
      if (arc.length > 1 && !arc.cells.every(cell => rendered.opts.regionColors.has(cell)))
        fail('多格含未知段没有完整染色');
    }
    if (!rendered.opts.clueBadges.has(analysis.clue.cell)) fail('线索没有编号');
    checkCaption(rendered, analysis);
  }

  function checkMixedArcs(quantity, conclusion, analysis) {
    for (const arc of analysis.arcs) {
      if (!arc.mixed) continue;
      const colors = [quantity, conclusion].map(card => {
        if (!arc.cells.every(cell => card.opts.regionColors.has(cell)))
          fail('混合段没有在两张卡中完整染色');
        const current = new Set(arc.cells.map(cell => card.opts.regionColors.get(cell)));
        if (current.size !== 1) fail('同一混合段没有染成同一色');
        for (const cell of arc.cells.filter(c => analysis.before[c] === 1)) {
          if (card.opts.newCells.has(cell) || card.after[cell] !== 1)
            fail('混合段内的已有旗被标成了新结论');
        }
        return [...current][0];
      });
      if (colors[0] !== colors[1]) fail('同一混合段在两张卡中的颜色不同');
    }
  }

  function checkFixedRuns(cards, analysis) {
    for (const run of analysis.fixedRuns) {
      if (run.cells.length === 1) {
        if (!cards[0].opts.letters.has(run.cells[0]))
          fail('单格已知雷没有标出字母');
        continue;
      }
      let sharedColor = null;
      for (const card of cards) {
        if (run.cells.some(cell => card.opts.letters.has(cell)))
          fail('多格已知雷段不能逐格标出字母');
        if (!run.cells.every(cell => card.opts.regionColors.has(cell)))
          fail('多格已知雷段没有完整染色');
        const colors = new Set(run.cells.map(cell => card.opts.regionColors.get(cell)));
        if (colors.size !== 1) fail('多格已知雷段没有染成同一色');
        const color = [...colors][0];
        if (sharedColor === null) sharedColor = color;
        else if (sharedColor !== color) fail('多格已知雷段在两卡中没有保持同色');
        for (const arc of analysis.arcs) {
          if (arc.cells.length > 1 &&
              arc.cells.some(cell => card.opts.regionColors.get(cell) === color))
            fail('固定雷段与未知段颜色相同');
        }
        if (run.cells.some(cell =>
          card.opts.newCells.has(cell) || card.after[cell] !== 1))
          fail('已知旗被标成了新结论');
        if (!card.references.groups.some(cells =>
          cells.length === run.cells.length &&
          run.cells.every(cell => cells.includes(cell))))
          fail('多格已知雷段没有作为整段引用');
      }
    }
  }

  function makeCards(proof, entry, analysis, options = {}) {
    const writer = options.writer || View.createProofWriter(proof);
    const number = options.number ?? (entry.index + 1 || 1);
    const mixed = analysis.arcs.some(arc => arc.mixed);
    const onlyMixed = singleMixedArc(analysis);
    const reserved = fixedRunReservations(analysis);
    if (analysis.arcs.length > 0 && analysis.arcs.every(arc => arc.length === 1)) {
      const card = writer.card({
        number,
        before: analysis.before.slice(),
        conclusions: analysis.conclusions,
        reserved,
        css: 'p-arc-max-saturation-card',
        describe: api => singletonContent(api, analysis),
      });
      card.scope = entry.scope || 'root';
      card.role = 'derive';
      if (!same(card.after, analysis.after)) fail('单格段图中的雷空与重放不符');
      const expectedTitle = conclusionTitleFor(analysis.conclusions,
        cell => card.opts.letters.get(cell));
      if (plain(card.title) !== expectedTitle) fail('单格段标题必须直接写出雷空结论');
      checkArcLabels(card, analysis);
      checkFixedRuns([card], analysis);
      return [card];
    }
    const quantity = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: [],
      reserved,
      css: 'p-arc-max-saturation-card',
      describe: api => quantityContent(api, analysis),
    });
    quantity.scope = entry.scope || 'root';
    quantity.role = 'derive';
    if (!same(quantity.after, analysis.before) || quantity.opts.newCells.size)
      fail('第一张图卡不能提前标出最终雷空');
    const mixedColor = onlyMixed && quantity.opts.regionColors.get(onlyMixed.cells[0]);
    const singleRegionName = mixedColor && View.PROOF_REGION_NAMES[mixedColor];
    const expectedQuantityTitle = analysis.fixedRuns.length || mixed
      ? quantityTitle(analysis, singleRegionName)
      : '每段都形成最多的雷组';
    if (plain(quantity.title) !== expectedQuantityTitle)
      fail(`第一张图卡标题必须写${expectedQuantityTitle}`);
    if (/是雷|为空/.test(plain(quantity.title + quantity.text)))
      fail('第一张图卡只能说明每段达到最多雷组，不能提前写出最终雷空');
    checkArcLabels(quantity, analysis);

    const conclusion = writer.card({
      number: number + 1,
      before: analysis.before.slice(),
      conclusions: analysis.conclusions,
      reserved,
      css: 'p-arc-max-saturation-card',
      describe: api => conclusionContent(api, proof, analysis),
    });
    conclusion.scope = entry.scope || 'root';
    conclusion.role = 'derive';
    if (!same(conclusion.after, analysis.after)) fail('图中推得的雷空与重放不符');
    const chosen = analysis.conclusions.find(c => c.cell === proof.target.cell) ||
      analysis.conclusions[0];
    const expectedTitle = analysis.fixedRuns.length || mixed
      ? conclusionTitleFor(analysis.conclusions,
        cell => conclusion.opts.letters.get(cell))
      : `${conclusion.opts.letters.get(chosen.cell)}${chosen.val ? '是雷' : '为空'}`;
    if (plain(conclusion.title) !== expectedTitle)
      fail('标题必须直接写出目标格的雷空结论');
    if (analysis.conclusions.some(c => !conclusion.opts.letters.has(c.cell)))
      fail('每个已推出格都必须有单格字母');
    checkArcLabels(conclusion, analysis);
    checkFixedRuns([quantity, conclusion], analysis);
    checkMixedArcs(quantity, conclusion, analysis);
    return [quantity, conclusion];
  }

  function render(proof, trace, options = {}) {
    const checked = inspectTrace(proof, trace);
    const writer = options.writer || View.createProofWriter(proof);
    const start = Number.isInteger(options.number) ? options.number : 1;
    const items = [];
    let number = start;
    checked.forEach(({ entry, analysis }) => {
      const cards = makeCards(proof, entry, analysis, { ...options, writer, number });
      cards.forEach((card, part) => items.push({ entry, analysis, card, writer, part }));
      number += cards.length;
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
