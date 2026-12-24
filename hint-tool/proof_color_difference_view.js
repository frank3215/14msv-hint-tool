/* [N] color-difference cards: rebuild both checked claims from a verified replay
 * entry; independent of shared algebra and render modules. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'),
      require('./proof_view.js'), require('./proof_color_difference.js'));
  else root.HintProofColorDifferenceView = factory(root.HintEngine, root.HintProofCore,
    root.HintProofView, root.HintProofColorDifference);
})(typeof self !== 'undefined' ? self : this, function (E, Core, View, ColorDifference) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const { OP_BALANCE, OP_UPPER_BOUND, THEORY } = ColorDifference;
  const HANDLED = new Set([OP_BALANCE, OP_UPPER_BOUND]);

  const stable = value => value === null || typeof value !== 'object' ? JSON.stringify(value)
    : Array.isArray(value) ? '[' + value.map(stable).join(',') + ']'
      : '{' + Object.keys(value).sort().map(key => JSON.stringify(key) + ':' + stable(value[key])).join(',') + '}';
  const sameCells = (a, b) => Array.isArray(a) && Array.isArray(b) &&
    a.length === b.length && a.every((cell, index) => cell === b[index]);
  const canonicalCells = (cells, n) => {
    if (!Array.isArray(cells) || cells.some(cell => !Number.isInteger(cell) || cell < 0 || cell >= n)) return null;
    const sorted = cells.slice().sort((a, b) => a - b);
    return new Set(sorted).size === sorted.length ? sorted : null;
  };
  const refKey = ref => {
    if (!ref || typeof ref !== 'object') return null;
    const normalized = { ...ref };
    if (normalized.kind === undefined) normalized.kind = 'prop';
    return stable(normalized);
  };
  const handles = op => HANDLED.has(op);
  const fail = message => { throw new Error('颜色差图卡：' + message); };

  function proofContext(proof, entry) {
    if (!proof || proof.version !== 2 || proof.cancellation !== true || (proof.coloring || 'checker') !== 'checker')
      fail('只支持已校验的 [N] checker 证明');
    const N = proof.N;
    if (!Number.isInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面行无效');
    const n = N * N;
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    const clues = (proof.clues || []).map(clue => ({ cell: clue.cell, value: clue.value }));
    if (Core.clueEvidenceError(N, proof.rows, initial, clues, false, false, false, true, false))
      fail('证据线索与盘面不符');
    if (!entry || !Array.isArray(entry.before) && !ArrayBuffer.isView(entry.before))
      fail('缺少重放的 before 状态');
    const before = Array.from(entry.before);
    if (before.length !== n || before.some(value => value !== UNK && value !== SAFE && value !== MINE))
      fail('before 状态无效');
    if (initial.some((value, cell) => value !== UNK && before[cell] !== value))
      fail('before 状态与盘面已知事实冲突');
    const ctx = { ...proof, N, n, rows: proof.rows.slice(), facts: initial, clues,
      adj: Core.buildAdj(N), cancellation: true, coloring: 'checker' };
    return { ctx, before };
  }

  function checkReplayShape(entry) {
    const step = entry.step;
    if (!step || step.kind !== 'operator' || !handles(step.op)) fail('步骤不是颜色差原子');
    if ((step.children || []).length) fail('原子步骤不能包含分支');
    if (!Array.isArray(step.claims) || step.claims.length !== 1) fail('原子步骤必须恰有一个命题结论');
    const refs = step.premises;
    const resolved = entry.premises;
    if (!Array.isArray(refs) || !Array.isArray(resolved) || refs.length !== resolved.length)
      fail('重放 premises 与步骤引用数量不符');
    for (let i = 0; i < refs.length; i++) {
      if (refKey(refs[i]) !== refKey(resolved[i]?.ref))
        fail('重放 premises 与步骤引用不匹配');
    }
    const claim = step.claims[0];
    if (!entry.facts || !Array.isArray(entry.facts) || entry.facts.length !== 1)
      fail('重放 facts 必须恰含当前 claim');
    const fact = entry.facts[0];
    if (fact.kind !== 'prop' || fact.id !== claim.id || stable(fact.content) !== stable(claim.prop))
      fail('重放 fact 与当前 claim 不匹配');
    if (entry.after !== undefined) {
      const before = Array.from(entry.before), after = entry.after;
      if ((!Array.isArray(after) && !ArrayBuffer.isView(after)) ||
          after.length !== before.length ||
          Array.from(after).some((value, cell) => value !== before[cell]))
        fail('颜色差原子不应改变盘面定格');
    }
    return claim;
  }

  function inspect(proof, entry) {
    if (!entry?.step || !handles(entry.step.op)) return null;
    const { ctx, before } = proofContext(proof, entry);
    const claim = checkReplayShape(entry);
    const op = entry.step.op;
    const checked = ColorDifference.operators[op].check(
      ctx,
      { st: before, version: 2 },
      { step: entry.step, claims: entry.step.claims, premises: entry.premises }
    );
    if (!checked) fail('当前 before、premises 与 claims 未通过独立重算');

    const prop = claim.prop;
    const descriptor = ColorDifference.displayDescriptor(op, prop);
    if (!descriptor) fail('displayDescriptor 未识别当前 claim');

    if (op === OP_BALANCE) {
      if (descriptor.kind !== 'directed-color-difference') fail('颜色差描述符类型不符');
      const relation = ColorDifference.normalizeColorDifference(prop.body, { st: before }, ctx);
      const positive = canonicalCells(descriptor.positive, ctx.n);
      const negative = canonicalCells(descriptor.negative, ctx.n);
      if (!relation || relation.side !== 'exact' || !positive || !negative ||
          relation.value !== descriptor.difference ||
          !sameCells(relation.positive, positive) || !sameCells(relation.negative, negative))
        fail('displayDescriptor 与当前颜色差主张不匹配');

      const clue = entry.step.args?.clue;
      if (!clue || !Number.isInteger(clue.cell) || clue.value !== 0) fail('颜色差步骤缺少零线索');
      const neighbors = ctx.adj[clue.cell] || [];
      const positiveFlags = neighbors.filter(cell => before[cell] === MINE &&
        E.cancellationSign(ctx.N, cell, 'checker') > 0).sort((a, b) => a - b);
      const negativeFlags = neighbors.filter(cell => before[cell] === MINE &&
        E.cancellationSign(ctx.N, cell, 'checker') < 0).sort((a, b) => a - b);
      if (relation.value !== negativeFlags.length - positiveFlags.length)
        fail('已知旗与有向颜色差不一致');

      return { op, kind: 'balance', before, clue: { cell: clue.cell, value: clue.value },
        relation: { positive: relation.positive.slice(), negative: relation.negative.slice(),
          side: relation.side, value: relation.value },
        positiveFlags, negativeFlags, descriptor };
    }

    if (descriptor.kind !== 'group-upper-bound' || prop?.theory !== 'count' ||
        prop.body?.side !== 'max' || prop.body.value !== descriptor.value)
      fail('上界描述符与当前 count 主张不匹配');
    const cells = canonicalCells(descriptor.cells, ctx.n);
    if (!cells) fail('上界描述符的格组无效');
    const premise = entry.premises[0];
    if (!premise?.prop || premise.prop.theory !== THEORY || !premise.ref ||
        entry.step.premises.length !== 1)
      fail('上界步骤必须引用一条颜色差命题');
    if (refKey(entry.step.premises[0]) !== refKey(premise.ref))
      fail('上界步骤的当前前提引用不一致');
    const relation = ColorDifference.normalizeColorDifference(premise.prop.body, { st: before }, ctx);
    if (!relation) fail('前提颜色差命题无效');
    const derived = ColorDifference.derivedUpperBounds(relation, before)
      .find(bound => bound.value === descriptor.value && sameCells(bound.cells, cells));
    if (!derived) fail('当前盘面重算得不到该颜色组上界');

    return { op, kind: 'upper-bound', before, relation, premiseProp: premise.prop,
      bound: { cells, side: 'max', value: descriptor.value }, descriptor };
  }

  function relationWords(positiveName, positiveCells, negativeName, negativeCells, side, value) {
    if (positiveName && negativeName) {
      if (side === 'exact') {
        if (value > 0) return `${positiveName}比${negativeName}多 ${value} 颗雷`;
        if (value < 0) return `${negativeName}比${positiveName}多 ${-value} 颗雷`;
        return `${positiveName}与${negativeName}雷数相同`;
      }
      if (side === 'min') return value > 0 ? `${positiveName}至少比${negativeName}多 ${value} 颗雷`
        : value < 0 ? `${negativeName}至多比${positiveName}多 ${-value} 颗雷`
          : `${positiveName}的雷数不少于${negativeName}`;
      return value > 0 ? `${positiveName}至多比${negativeName}多 ${value} 颗雷`
        : value < 0 ? `${negativeName}至少比${positiveName}多 ${-value} 颗雷`
          : `${positiveName}的雷数不超过${negativeName}`;
    }

    const name = positiveName || negativeName;
    const cells = positiveName ? positiveCells : negativeCells;
    const positiveOnly = Boolean(positiveName);
    if (side === 'exact') {
      const mines = positiveOnly ? value : -value;
      if (mines === 0) return cells.length === 1 ? `${name}为空` : `${name}全为空`;
      if (mines === cells.length) return cells.length === 1 ? `${name}是雷` : `${name}全是雷`;
      return `${name}恰有 ${mines} 颗雷`;
    }
    const amount = positiveOnly ? value : -value;
    const word = side === (positiveOnly ? 'min' : 'max') ? '至少' : '至多';
    if (word === '至多' && amount <= 0) return cells.length === 1 ? `${name}为空` : `${name}全为空`;
    if (word === '至少' && amount >= cells.length) return cells.length === 1 ? `${name}是雷` : `${name}全是雷`;
    return `${name}${word}有 ${amount} 颗雷`;
  }

  function balanceNames(api, analysis) {
    const { positive, negative } = analysis.relation;
    return {
      positiveName: positive.length ? api.group(positive) : null,
      negativeName: negative.length ? api.group(negative) : null,
    };
  }

  function colorLegend(positive, negative) {
    const regions = [];
    if (positive.length > 1) regions.push('蓝区是浅色未定组');
    if (negative.length > 1) regions.push('橙区是深色未定组');
    return '棋盘格按浅、深两色相间排列。' +
      (regions.length ? regions.join('，') + '。' : '');
  }

  function flagWords(api, cells) {
    return cells.length
      ? `有 ${cells.map(cell => api.cell(cell)).join('、')}（${cells.length} 颗）`
      : '没有';
  }

  function balanceContent(api, analysis) {
    const { positive, negative, side, value } = analysis.relation;
    const { positiveName, negativeName } = balanceNames(api, analysis);
    const title = relationWords(positiveName, positive, negativeName, negative, side, value);
    const clue = api.clue(analysis.clue.cell);
    const wiki = api.wiki('n-zero-color', '零线索两色雷数相同');
    const flags = `它旁边，已知浅色雷${flagWords(api, analysis.positiveFlags)}，` +
      `已知深色雷${flagWords(api, analysis.negativeFlags)}。`;
    const conclusion = `因此，未定组中${title}。`;
    const direction = side !== 'exact' ? conclusion : value > 0
      ? `深色已知雷比浅色多 ${value} 颗，所以浅色未知格要多补 ${value} 颗雷。${conclusion}`
      : value < 0
        ? `浅色已知雷比深色多 ${-value} 颗，所以深色未知格要多补 ${-value} 颗雷。${conclusion}`
        : `浅色和深色的已知雷一样多，所以两色未知格的雷数相同。${conclusion}`;
    const lines = [
      colorLegend(positive, negative),
      `${clue}是零线索；按${wiki}这条规则，在 [N] 相消下它周围浅、深两色总雷数相同。${flags}`,
      direction,
    ];
    return { title, text: lines };
  }

  function remainingCount(fact, before) {
    if (!fact || !['exact', 'min', 'max'].includes(fact.side) || !Number.isInteger(fact.value)) return null;
    const all = canonicalCells(fact.cells, before.length);
    if (!all) return null;
    const cells = all.filter(cell => before[cell] === UNK);
    const knownMines = all.filter(cell => before[cell] === MINE).length;
    const remaining = fact.value - knownMines;
    if (fact.side === 'exact' && (remaining < 0 || remaining > cells.length)) return null;
    if (fact.side === 'min' && remaining > cells.length) return null;
    if (fact.side === 'max' && remaining < 0) return null;
    const value = fact.side === 'min' ? Math.max(0, remaining)
      : fact.side === 'max' ? Math.min(cells.length, remaining) : remaining;
    return { cells, side: fact.side, value };
  }

  function finishPremises(entry, before) {
    const refs = entry.step.premises, resolved = entry.premises;
    if (!Array.isArray(refs) || !Array.isArray(resolved) || refs.length !== resolved.length || refs.length < 2)
      fail('终点步骤的 premises 重放不完整');
    return resolved.map((premise, index) => {
      if (refKey(refs[index]) !== refKey(premise?.ref)) fail('终点步骤的 premises 引用不匹配');
      if (!premise.fact) fail('终点步骤缺少雷数前提');
      if (premise.prop && premise.prop.theory !== 'count') fail('终点步骤含非雷数命题');
      const fromFact = remainingCount(premise.fact, before);
      if (!fromFact) fail('终点步骤的雷数前提无效');
      if (premise.prop) {
        const fromProp = remainingCount(premise.prop.body, before);
        if (!fromProp || fromProp.side !== fromFact.side || fromProp.value !== fromFact.value ||
            !sameCells(fromProp.cells, fromFact.cells))
          fail('终点步骤的前提事实与命题不一致');
      }
      return { ref: premise.ref, count: fromFact };
    });
  }

  function finishHasTarget(entry, before, target) {
    const step = entry.step;
    if ((step.children || []).length) fail('终点唯一交集步骤不能包含分支');
    if (!Array.isArray(step.claims) || !step.claims.length ||
        !Array.isArray(entry.facts) || entry.facts.length !== step.claims.length)
      fail('终点步骤的重放 claim 或 fact 数量不符');
    const facts = new Map(), assignments = new Map(), ids = new Set();
    for (const fact of entry.facts) {
      if (fact?.kind !== 'prop' || !Number.isInteger(fact.id) || facts.has(fact.id))
        fail('终点步骤的 facts 无效');
      facts.set(fact.id, fact);
    }
    for (const claim of step.claims) {
      const prop = claim?.prop, body = prop?.body;
      if (!Number.isInteger(claim?.id) || ids.has(claim.id) || prop?.theory !== 'bool' ||
          !body || !Number.isInteger(body.cell) || body.cell < 0 || body.cell >= before.length ||
          ![0, 1].includes(body.val) || assignments.has(body.cell) || before[body.cell] !== UNK)
        fail('终点步骤含无效 bool 结论');
      const fact = facts.get(claim.id);
      if (!fact || fact.id !== claim.id || stable(fact.content) !== stable(prop))
        fail('重放 fact 与终点 claim 不匹配');
      ids.add(claim.id);
      assignments.set(body.cell, body.val);
    }
    if (entry.after !== undefined) {
      const after = Array.from(entry.after);
      if (after.length !== before.length) fail('终点 after 长度无效');
      for (let cell = 0; cell < before.length; cell++)
        if (after[cell] !== (assignments.has(cell) ? assignments.get(cell) : before[cell]))
          fail('终点 after 与 bool 结论不一致');
    }
    return assignments.get(target.cell) === 1;
  }

  function inspectFinish(proof, entry, balanceEntry) {
    if (!entry?.step || entry.step.op !== 'bool.unique-intersection') return null;
    const { ctx, before } = proofContext(proof, entry);
    const target = proof.target;
    if (!target || !Number.isInteger(target.cell) || target.cell < 0 || target.cell >= ctx.n ||
        target.value !== 1 || entry.step.kind !== 'operator' || entry.step.args?.val !== 0)
      return null;
    if (!finishHasTarget(entry, before, target)) return null;
    const premises = finishPremises(entry, before);
    const unknown = before.flatMap((value, cell) => value === UNK ? [cell] : []);
    if (!unknown.length) return null;
    const whole = premises.find(premise => premise.count.side === 'exact' &&
      premise.count.value === unknown.length - 1 && sameCells(premise.count.cells, unknown));
    if (!whole || !balanceEntry?.step || balanceEntry.step.op !== OP_BALANCE) return null;
    const balance = inspect(proof, balanceEntry);
    if (!balance || balance.kind !== 'balance' || !balance.relation.negative.length) return null;
    const negative = balance.relation.negative;
    const source = premises.find(premise => premise.ref?.kind === 'prop' &&
      sameCells(premise.count.cells, negative) &&
      premise.count.side !== 'min' && premise.count.value < negative.length);
    if (!source) return null;
    if (source.count.side === 'min' || source.count.value >= negative.length) return null;
    if (negative.includes(target.cell)) fail('终点目标位于负色组内，不能推出它必有雷');
    return {
      op: 'bool.unique-intersection',
      kind: 'finish',
      before,
      target: { cell: target.cell, val: 1 },
      negative: negative.slice(),
      premiseRef: source.ref,
    };
  }

  function upperParts(analysis) {
    const { before, relation, bound } = analysis;
    const positive = relation.positive.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
    const negative = relation.negative.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
    const fixedPositive = relation.positive.filter(cell => before[cell] === MINE).length;
    const fixedNegative = relation.negative.filter(cell => before[cell] === MINE).length;
    const residual = relation.value - fixedPositive + fixedNegative;
    const boundedPositive = sameCells(bound.cells, positive);
    const boundedNegative = sameCells(bound.cells, negative);
    if (!boundedPositive && !boundedNegative) fail('上界格组不是当前未知同色组的一部分');
    return { positive, negative, residual, fixedMines: fixedPositive + fixedNegative,
      boundedPositive, boundedName: boundedPositive ? 'positive' : 'negative',
      other: boundedPositive ? negative : positive };
  }

  function upperContent(api, analysis) {
    const { relation, bound } = analysis;
    const parts = upperParts(analysis);
    const { positive, negative, residual, fixedMines, boundedPositive } = parts;
    const positiveName = positive.length ? api.group(positive) : null;
    const negativeName = negative.length ? api.group(negative) : null;
    const boundedName = boundedPositive ? positiveName : negativeName;
    if (!boundedName) fail('上界格组缺少图上名称');
    const emptyCount = bound.cells.length - bound.value;
    const title = emptyCount === bound.cells.length
      ? (bound.cells.length === 1 ? `${boundedName}为空` : `${boundedName}全为空`)
      : `${boundedName}至少有 ${emptyCount} 个空格`;

    const premiseWords = relationWords(positiveName, positive, negativeName, negative, relation.side, residual);
    const wiki = api.wiki('n-zero-color', '零线索两色雷数相同');
    const premiseLine = `沿用前面由${wiki}证出的颜色差，` +
      (fixedMines > 0 ? '扣去已经确定的雷后，' : '') + `${premiseWords}。`;
    const otherName = boundedPositive ? negativeName : positiveName;
    const capLine = otherName
      ? (parts.other.length === 1
        ? `${otherName}最多是一颗雷，所以${boundedName}也至多有 ${bound.value} 颗雷。`
        : `即使${otherName}这 ${parts.other.length} 格全是雷，${boundedName}也至多有 ${bound.value} 颗雷。`)
      : `另一色已经没有未知格，这条颜色差直接给出${boundedName}至多有 ${bound.value} 颗雷。`;
    const resultLine = bound.value === 0
      ? `所以${bound.cells.length === 1 ? `${boundedName}为空` : `${boundedName}全为空`}。`
      : `所以${boundedName}至少有 ${emptyCount} 个空格。`;
    return { title, text: [colorLegend(positive, negative), premiseLine, capLine, resultLine] };
  }

  function finishContent(api, analysis, reference) {
    const target = api.letter(analysis.target.cell);
    const orange = api.group(analysis.negative);
    return {
      title: `${target}是雷`,
      text: [
        '全盘剩下的未翻开格中只有 1 个空格。',
        `由${reference ? reference(analysis.premiseRef) : '前面的结论'}，${orange}至少有 1 个空格。`,
        `这唯一的空格就在${orange}中，其他未翻开格全是雷。`,
        `所以${target}是雷。`,
      ],
    };
  }

  function reservedGroups(analysis) {
    const reserved = [];
    if (analysis.kind === 'balance') {
      if (analysis.relation.positive.length > 1)
        reserved.push({ cells: analysis.relation.positive, color: 'blue' });
      if (analysis.relation.negative.length > 1)
        reserved.push({ cells: analysis.relation.negative, color: 'orange' });
    } else {
      const parts = upperParts(analysis);
      if (parts.positive.length > 1) reserved.push({ cells: parts.positive, color: 'blue' });
      if (parts.negative.length > 1) reserved.push({ cells: parts.negative, color: 'orange' });
    }
    return reserved;
  }

  function assertShadedColorReferences(card) {
    const colors = new Set(card.opts.regionColors.values());
    const html = card.title + card.text;
    for (const [label, color] of [['蓝区', 'blue'], ['橙区', 'orange']]) {
      if (html.includes(label) && !colors.has(color)) fail('正文提到的' + label + '未在图上着色');
    }
    for (const match of html.matchAll(/wr-token wr-([a-z]+)/g)) {
      if (!colors.has(match[1])) fail('正文引用的色区未在图上着色：' + match[1]);
    }
    for (const group of card.references.groups) {
      if (group.length < 2) continue;
      for (const cell of group) {
        if (!card.opts.regionColors.has(cell)) fail('颜色组未在图上着色');
      }
    }
  }

  function card(proof, entry, options = {}) {
    const analysis = inspect(proof, entry);
    if (!analysis) return null;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const writer = options.writer || View.createProofWriter(proof);
    const reserved = reservedGroups(analysis);
    const rendered = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: [],
      reserved,
      css: 'punified-card pcolor-difference ' +
        (analysis.kind === 'balance' ? 'pcolor-difference-balance' : 'pcolor-difference-upper-bound'),
      describe: api => analysis.kind === 'balance'
        ? balanceContent(api, analysis)
        : upperContent(api, analysis),
    });
    assertShadedColorReferences(rendered);
    return { analysis, card: rendered, writer };
  }

  function finishCard(proof, entry, options = {}) {
    const analysis = inspectFinish(proof, entry, options.balanceEntry);
    if (!analysis) return null;
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number,
      before: analysis.before.slice(),
      conclusions: [analysis.target],
      reserved: [{ cells: analysis.negative, color: 'orange' }],
      css: 'punified-card pcolor-difference pcolor-difference-finish',
      describe: api => finishContent(api, analysis, options.reference),
    });
    assertShadedColorReferences(rendered);
    return { analysis, card: rendered, writer };
  }

  function renderStep(proof, entry, options = {}) {
    const built = card(proof, entry, options);
    if (!built) return null;
    return { ...built, html: built.writer.html(proof, [built.card], options.assumedCells || []),
      text: built.writer.text([built.card]) };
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
      const html = built.writer.html(proof, [built.card], options.assumedCells || []);
      const text = built.writer.text([built.card]);
      items.push({ number, op: built.analysis.op, analysis: built.analysis, card: built.card, html, text });
    }
    return { writer, items, cards: items.map(item => item.card),
      analyses: items.map(item => item.analysis),
      html: items.map(item => item.html).join(''), text: items.map(item => item.text).join('\n') };
  }

  function render(proof, traceOrEntry, options = {}) {
    if (traceOrEntry && !Array.isArray(traceOrEntry) && traceOrEntry.step && !traceOrEntry.steps)
      return renderStep(proof, traceOrEntry, options);
    return renderTrace(proof, traceOrEntry, options);
  }

  return { handles, inspect, card, finishCard, render, renderStep, renderTrace };
});
