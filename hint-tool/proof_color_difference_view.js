/* [N] color-difference cards: rebuild both checked claims from a verified replay
 * entry; independent of shared algebra and render modules. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./proof_core.js'),
      require('./proof_view.js'), require('./proof_color_difference.js'), {
        get Certificate() { return require('./proof_certificate.js'); },
        get State() { return require('./proof_state.js'); },
        get Operators() { return require('./proof_operators.js'); },
      });
  } else {
    root.HintProofColorDifferenceView = factory(root.HintEngine, root.HintProofCore,
      root.HintProofView, root.HintProofColorDifference, {
        get Certificate() { return root.HintProofCertificate; },
        get State() { return root.HintProofState; },
        get Operators() { return root.HintProofOperators; },
      });
  }
})(typeof self !== 'undefined' ? self : this, function (E, Core, View, ColorDifference, Checkers) {
  'use strict';

  const { UNK, SAFE, MINE } = Core;
  const { OP_BALANCE, OP_UPPER_BOUND, OP_LOWER_BOUND, THEORY } = ColorDifference;
  const HANDLED = new Set([OP_BALANCE, OP_UPPER_BOUND, OP_LOWER_BOUND]);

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
  // Physical checker color is fixed by row+column parity for every board size.
  // The N view marks the current source's light cells orange and dark cells
  // blue; single-cell groups keep their letter names through the writer.
  const parityOf = (N, cell) => ((Math.floor(cell / N) + cell % N) & 1) === 0 ? 'light' : 'dark';
  const parityColor = (N, cell) => parityOf(N, cell) === 'light' ? 'orange' : 'blue';
  const relationParityConsistent = (N, relation) =>
    relation.positive.length + relation.negative.length > 0 &&
    relation.positive.every(cell => parityOf(N, cell) === 'light') &&
    relation.negative.every(cell => parityOf(N, cell) === 'dark');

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

    if (op === OP_UPPER_BOUND) {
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

    if (op === OP_LOWER_BOUND) {
      if (descriptor.kind !== 'group-lower-bound' || prop?.theory !== 'count' ||
          prop.body?.side !== 'min' || prop.body.value !== descriptor.value)
        fail('下界描述符与当前 count 主张不匹配');
      const cells = canonicalCells(descriptor.cells, ctx.n);
      if (!cells) fail('下界描述符的格组无效');
      const premise = entry.premises[0];
      if (!premise?.prop || premise.prop.theory !== THEORY || !premise.ref ||
          entry.step.premises.length !== 1)
        fail('下界步骤必须引用一条颜色差命题');
      if (refKey(entry.step.premises[0]) !== refKey(premise.ref))
        fail('下界步骤的当前前提引用不一致');
      const relation = ColorDifference.normalizeColorDifference(premise.prop.body, { st: before }, ctx);
      if (!relation) fail('前提颜色差命题无效');
      const derived = ColorDifference.derivedLowerBounds(relation, before)
        .find(bound => bound.value === descriptor.value && sameCells(bound.cells, cells));
      if (!derived) fail('当前盘面重算得不到该颜色组下界');

      return { op, kind: 'lower-bound', before, relation, premiseProp: premise.prop,
        bound: { cells, side: 'min', value: descriptor.value },
        parity: relationParityConsistent(ctx.N, relation), descriptor };
    }

    fail('未知颜色差原子：' + op);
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
    if (!boundedPositive && !boundedNegative) fail('差值界限格组不是当前未知同色组的一部分');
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

  // Annotate the physical checker colors used by the N view. The tokens are
  // only a color legend; cell references in the prose still go through
  // api.group/api.letter, and every coloured cell is computed from r+c parity.
  function parityLegendLine(N, cells, lead = '') {
    const hasLight = cells.some(cell => parityOf(N, cell) === 'light');
    const hasDark = cells.some(cell => parityOf(N, cell) === 'dark');
    const parts = [];
    if (hasLight)
      parts.push('<span class="wr-token wr-orange">橙色格</span>是' + lead + '浅色格（含旗）');
    if (hasDark)
      parts.push('<span class="wr-token wr-blue">蓝色格</span>是' + lead + '深色格（含旗）');
    return '棋盘格按浅、深两色相间排列；' + (parts.length ? parts.join('，') + '。' : '');
  }

  function lowerContent(api, analysis, N) {
    const { relation, bound } = analysis;
    const parts = upperParts(analysis);
    const { positive, negative, residual, fixedMines, boundedPositive } = parts;
    const positiveName = positive.length ? api.group(positive) : null;
    const negativeName = negative.length ? api.group(negative) : null;
    const boundedName = boundedPositive ? positiveName : negativeName;
    if (!boundedName) fail('下界格组缺少图上名称');
    const title = bound.value === bound.cells.length
      ? (bound.cells.length === 1 ? `${boundedName}是雷` : `${boundedName}全是雷`)
      : `${boundedName}至少有 ${bound.value} 颗雷`;
    const premiseWords = relationWords(positiveName, positive, negativeName, negative,
      relation.side, residual);
    const premiseLine = '沿用前面证出的颜色差，' +
      (fixedMines > 0 ? '扣去已经确定的雷后，' : '') + `${premiseWords}。`;
    const otherName = boundedPositive ? negativeName : positiveName;
    const lowerRule = api.wiki('n-difference-lower-bound', '比另一组多几颗雷，就至少有几颗雷');
    const where = bound.cells.length === 1 ? `${boundedName}这一格` : `${boundedName}里`;
    const lowerLine = `${otherName ? '这多出的' : '这'} ${bound.value} 颗雷` +
      `都要在${where}，所以${boundedName}至少有 ${bound.value} 颗雷（${lowerRule}）。`;
    const resultLine = bound.value === bound.cells.length
      ? `这组只有 ${bound.cells.length} 格，所以${bound.value === 1
        ? `${boundedName}是雷` : `这 ${bound.cells.length} 格全是雷`}。`
      : `这组不止 ${bound.value} 格，所以还不能说组内每一格都是雷。`;
    return {
      title,
      text: [
        analysis.parity ? parityLegendLine(N, [...positive, ...negative]) : colorLegend(positive, negative),
        premiseLine, lowerLine, resultLine,
      ],
      ...(analysis.parity
        ? { figureCaption: '橙色格是浅色格（含旗），蓝色格是深色格（含旗）。' } : {}),
    };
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
    } else if (analysis.kind === 'lower-bound') {
      const parts = upperParts(analysis);
      if (parts.positive.length > 1)
        reserved.push({ cells: parts.positive, color: analysis.parity ? 'orange' : 'blue' });
      if (parts.negative.length > 1)
        reserved.push({ cells: parts.negative, color: analysis.parity ? 'blue' : 'orange' });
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
        (analysis.kind === 'balance' ? 'pcolor-difference-balance' :
          analysis.kind === 'lower-bound' ? 'pcolor-difference-lower-bound' : 'pcolor-difference-upper-bound'),
      describe: api => analysis.kind === 'balance'
        ? balanceContent(api, analysis)
        : analysis.kind === 'lower-bound' ? lowerContent(api, analysis, proof.N)
          : upperContent(api, analysis),
    });
    if (analysis.kind === 'lower-bound' && analysis.parity) {
      const colors = new Map();
      for (const cell of [...analysis.relation.positive, ...analysis.relation.negative])
        colors.set(cell, parityColor(proof.N, cell));
      rendered.opts.regionColors = colors;
    }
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

  /*
   * Complete [N] checker chains are explained as whole proofs, never as a
   * selected subset of atomic cards. Each elementary stage ends when a checked
   * step fixes new cells; all preceding steps in that stage are folded into the
   * same conclusion card and remain listed in recordIndices.
   */
  const CHAIN_OPS = new Set([OP_BALANCE, OP_UPPER_BOUND, OP_LOWER_BOUND,
    'group-parity.combine', 'group-parity.tight']);
  const CHAIN_MODES = ['conn', 'outside', 'quad', 'triple', 'multi', 'liar', 'wall',
    'cross', 'domino', 'p', 'e', 'snake', 'balance'];
  const CHAIN_BANNED_TEXT = /名额|容量|份雷|计数扣减|联立|坐标|格号|反证|分类|假设|枚举|undefined|NaN|\u0001|\u0002/;
  const CHAIN_BANNED_TITLE = /[？?]|计数|扣减|方法|推理|联立|枚举|反证|分类|假设/;
  const PLAIN_FORMULA = /[=≤≥+−×÷]/;

  const isObject = value => !!value && typeof value === 'object' && !Array.isArray(value);
  const stripTags = value => String(value || '').replace(/<[^>]*>/g, '');
  const sortedCells = cells => Array.from(cells).sort((a, b) => a - b);
  const sameState = (a, b) => a.length === b.length && a.every((value, cell) => value === b[cell]);
  // Stable, type-aware comparison for complete traces. Undefined-valued keys
  // remain observable, and typed arrays compare with ordinary arrays.
  const canonical = value => {
    if (value === undefined) return 'undefined';
    if (value === null || typeof value !== 'object') {
      if (typeof value === 'number' && Number.isNaN(value)) return 'NaN';
      return JSON.stringify(value);
    }
    if (ArrayBuffer.isView(value) || Array.isArray(value))
      return '[' + Array.from(value).map(canonical).join(',') + ']';
    return '{' + Object.keys(value).sort()
      .map(key => JSON.stringify(key) + ':' + canonical(value[key])).join(',') + '}';
  };
  const sameCanonical = (a, b) => canonical(a) === canonical(b);
  const stateArray = (value, n) => {
    if ((!Array.isArray(value) && !ArrayBuffer.isView(value)) || value.length !== n) return null;
    const state = Array.from(value);
    return state.every(entry => entry === UNK || entry === SAFE || entry === MINE) ? state : null;
  };
  const checker = name => {
    const api = Checkers?.[name];
    if (!api) fail('缺少完整链依赖：' + name);
    return api;
  };
  const hasOnlyKeys = (value, allowed) => isObject(value) &&
    Object.keys(value).every(key => allowed.includes(key));
  const scopedRef = ref => {
    if (!isObject(ref) || !hasOnlyKeys(ref, ['kind', 'scope', 'id']) ||
        !['prop', 'bound'].includes(ref.kind) || ref.scope !== 'root' ||
        !Number.isSafeInteger(ref.id) || ref.id < 1) return null;
    return { kind: ref.kind, scope: ref.scope, id: ref.id };
  };
  const claimRef = step => step.claims[0].prop?.theory === 'bound'
    ? { kind: 'bound', scope: 'root', id: step.claims[0].id }
    : { kind: 'prop', scope: 'root', id: step.claims[0].id };
  const sameRef = (a, b) => refKey(a) === refKey(b);
  const factKey = fact => `${fact.kind}\u0000${fact.scope}\u0000${fact.id}`;
  const stepName = step => step.kind === 'operator' ? step.op
    : step.kind === 'bound' || step.kind === 'derive' ? step.rule?.type : null;
  const stepRefs = step => step.kind === 'operator' ? step.premises || []
    : step.kind === 'bound' ? step.rule.from || []
      : step.kind === 'derive' ? [step.rule.from] : [];
  const isGoalFinish = finish => hasOnlyKeys(finish, ['type']) && finish.type === 'goal';

  function checkStepShape(step) {
    if (!isObject(step)) fail('完整链含非对象步骤');
    if (step.kind === 'operator') {
      if (!hasOnlyKeys(step, ['kind', 'op', 'premises', 'args', 'claims', 'children']) ||
          !CHAIN_OPS.has(step.op) || !isObject(step.args) ||
          !Array.isArray(step.premises) || !Array.isArray(step.claims) || step.claims.length !== 1 ||
          !Array.isArray(step.children) || step.children.length !== 0)
        fail('完整链含不支持、带分支或格式无效的算子步骤');
      if (step.op === OP_BALANCE) {
        if (!hasOnlyKeys(step.args, ['clue']) || step.premises.length !== 0 ||
            !isObject(step.args.clue) || !hasOnlyKeys(step.args.clue, ['cell', 'value']) ||
            step.args.clue.value !== 0) fail('颜色差步骤的参数或前提无效');
      } else if (step.op === OP_UPPER_BOUND) {
        if (Object.keys(step.args).length !== 0 || step.premises.length !== 1)
          fail('颜色差上界步骤的参数或前提数量无效');
      } else if (step.op === OP_LOWER_BOUND) {
        if (Object.keys(step.args).length !== 0 || step.premises.length !== 1)
          fail('颜色差下界步骤的参数或前提数量无效');
      } else if (step.op === 'group-parity.combine') {
        // Raw clue readers have a different rule schema and cannot be smuggled
        // into this [N] checker chain.
        if (!hasOnlyKeys(step.args, ['clues']) || !Array.isArray(step.args.clues) ||
            step.args.clues.length !== 0 || step.premises.length === 0)
          fail('奇偶合并步骤含有未授权的线索读取');
      } else if (Object.keys(step.args).length !== 0 || step.premises.length === 0) {
        fail('奇偶收紧步骤的参数或前提数量无效');
      }
      return 'operator';
    }
    if (step.kind === 'derive') {
      if (!hasOnlyKeys(step, ['kind', 'rule', 'conclusions']) ||
          !hasOnlyKeys(step.rule, ['type', 'from']) || step.rule.type !== 'count-fill' ||
          step.rule.partial === true || !scopedRef(step.rule.from) ||
          !Array.isArray(step.conclusions) || !step.conclusions.length)
        fail('完整链含不支持的推导步骤');
      return 'count-fill';
    }
    if (step.kind === 'bound') {
      if (!hasOnlyKeys(step, ['kind', 'id', 'bound', 'rule', 'conclusions', 'presentation']) ||
          !Number.isSafeInteger(step.id) || step.id < 1 ||
          !hasOnlyKeys(step.bound, ['cells', 'side', 'value']) ||
          !hasOnlyKeys(step.rule, ['type', 'from']) ||
          !['source', 'remainder'].includes(step.rule.type) ||
          !Array.isArray(step.rule.from))
        fail('完整链含不支持的计数界限步骤');
      if (step.rule.type === 'source') {
        if (step.rule.from.length !== 1 || !hasOnlyKeys(step.rule.from[0], ['kind']) ||
            step.rule.from[0].kind !== 'total' || step.conclusions !== undefined)
          fail('总数来源步骤必须只读取已授权的总雷数');
      } else if (step.rule.from.length < 2 || !Array.isArray(step.conclusions) ||
          !step.conclusions.length) {
        fail('余数步骤必须列出重放结论');
      }
      return step.rule.type;
    }
    fail('完整链含未支持类型的步骤');
  }

  function validateProofHeader(proof) {
    if (!isObject(proof) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.cancellation !== true || (proof.coloring || 'checker') !== 'checker')
      fail('只接受已校验的 [N] checker 完整直接证明');
    for (const name of CHAIN_MODES)
      if (proof[name] !== undefined && proof[name] !== false)
        fail('完整链不得同时启用其他规则：' + name);
    const root = proof.root;
    if (!hasOnlyKeys(root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
        root.scope !== 'root' || root.direct !== true ||
        !Array.isArray(root.imports) || root.imports.length !== 0 ||
        !Array.isArray(root.assumptions) || root.assumptions.length !== 0 ||
        !isGoalFinish(root.finish) || !Array.isArray(root.steps) || !root.steps.length)
      fail('只接受没有导入、假设或分支的闭合 v2 根直证');
    if (proof.total != null &&
        (!Number.isSafeInteger(proof.total) || proof.total < 0 || proof.total >= proof.N * proof.N))
      fail('证明的总雷数无效');
    if (!Array.isArray(proof.clues) || !proof.clues.length)
      fail('完整链缺少授权零线索');
    const seen = new Set();
    for (const clue of proof.clues) {
      if (!isObject(clue) || !hasOnlyKeys(clue, ['cell', 'value']) ||
          !Number.isSafeInteger(clue.cell) || clue.cell < 0 || clue.cell >= proof.N * proof.N ||
          clue.value !== 0 || seen.has(clue.cell))
        fail('完整链只接受互不重复的授权零线索');
      seen.add(clue.cell);
    }
    for (const step of root.steps) checkStepShape(step);
    return root;
  }

  function verifyFullChain(proof, suppliedTrace) {
    if (!isObject(proof)) fail('完整链证明为空');
    const Certificate = checker('Certificate');
    let verified;
    try {
      verified = Certificate.verifyProof(structuredClone(proof));
    } catch (error) {
      fail('Certificate.verifyProof 异常：' + (error?.message || error));
    }
    if (!verified?.ok || !isObject(verified.trace))
      fail('Certificate.verifyProof 拒绝完整证明：' + (verified?.errors || ['未返回 trace']).join('；'));

    const root = validateProofHeader(proof);
    const N = proof.N, n = N * N;
    if (!Number.isSafeInteger(N) || N < 1 || !Core.validRows(N, proof.rows, false))
      fail('盘面尺寸或行无效');
    const initial = Array.from(Core.parseRows(N, proof.rows, false));
    const context = proofContext(proof, { before: initial }).ctx;
    const trace = verified.trace;
    if (trace.version !== 2 || trace.status !== 'proved' || trace.scope !== 'root' ||
        !isGoalFinish(trace.finish) || !sameCanonical(trace.target, proof.target) ||
        !Array.isArray(trace.imports) || trace.imports.length !== 0 ||
        !Array.isArray(trace.assumptions) || trace.assumptions.length !== 0 ||
        trace.children !== undefined && (!Array.isArray(trace.children) || trace.children.length !== 0) ||
        !Array.isArray(trace.steps) || trace.steps.length !== root.steps.length ||
        !sameState(stateArray(trace.before, n) || [], initial) ||
        !sameState(stateArray(trace.assumed, n) || [], initial) ||
        !stateArray(trace.after, n))
      fail('公共重放没有给出完整的根直证 trace');

    if (suppliedTrace !== undefined && suppliedTrace !== null) {
      if (Array.isArray(suppliedTrace)) {
        if (!sameCanonical(suppliedTrace, trace.steps))
          fail('提供的步骤不是完整的公共重放步骤');
      } else if (!sameCanonical(suppliedTrace, trace)) {
        fail('提供的 trace 与公共重放的完整 trace 不一致');
      }
    }

    const State = checker('State'), Operators = checker('Operators');
    let state = State.createState(context, initial, { scope: 'root', version: 2 });
    if (!state) fail('无法建立独立重放状态');
    const published = new Map(), usedClues = new Set(), records = [];
    let expectedBefore = initial.slice(), totalUses = 0;
    for (let index = 0; index < trace.steps.length; index++) {
      const entry = trace.steps[index], step = root.steps[index];
      if (!isObject(entry) || entry.index !== index || entry.scope !== 'root' ||
          entry.version !== 2 || !sameCanonical(entry.step, step) ||
          !Array.isArray(entry.children) || entry.children.length !== 0 ||
          !Array.isArray(entry.premises) || !Array.isArray(entry.facts) ||
          !Array.isArray(entry.refs) || !Array.isArray(entry.reads))
        fail(`第 ${index + 1} 步与完整根 trace 不一一对应`);
      const before = stateArray(entry.before, n), after = stateArray(entry.after, n);
      if (!before || !after || !sameState(before, expectedBefore))
        fail(`第 ${index + 1} 步的 before 状态不连续`);
      const refs = stepRefs(step);
      for (const ref of refs) {
        if (ref?.kind === 'total') {
          if (!(step.kind === 'bound' && step.rule.type === 'source' && proof.total != null))
            fail(`第 ${index + 1} 步越权读取了总雷数`);
          totalUses++;
          continue;
        }
        if (ref?.kind === 'clue')
          fail(`第 ${index + 1} 步试图把普通线索直接当作计数前提`);
        const normalized = scopedRef(ref);
        if (!normalized || !published.has(factKey(normalized)))
          fail(`第 ${index + 1} 步引用了不在先前链上的事实`);
      }

      const effect = Operators.inspectOperator(context, state, step);
      if (!effect) fail(`第 ${index + 1} 步未通过独立算子检查`);
      if (!sameCanonical(effect.after, after) ||
          !sameCanonical(effect.facts || [], entry.facts) ||
          !sameCanonical(effect.resolved || effect.premises || [], entry.premises) ||
          !sameCanonical(effect.refs || [], entry.refs) ||
          !sameCanonical(effect.reads || [], entry.reads))
        fail(`第 ${index + 1} 步的重放效果与 trace 不一致`);
      // [N] checker 线索只在 n.color-balance 中读取，并且只允许读取
      // 证据授权的零线索本身及其邻域里盘面原本已知的旗。任何已翻开数字格
      // 都不能作为普通八邻读数进入这条链。
      const clueCells = new Set(proof.clues.map(clue => clue.cell));
      for (const read of entry.reads) {
        if (!isObject(read) || !Number.isSafeInteger(read.cell) ||
            read.cell < 0 || read.cell >= n || ![UNK, SAFE, MINE].includes(read.val))
          fail(`第 ${index + 1} 步含无效读取记录`);
        if (initial[read.cell] !== SAFE) continue;
        const ownBalanceRead = step.kind === 'operator' && step.op === OP_BALANCE &&
          read.cell === step.args.clue.cell && read.val === 0;
        const ownTotalRead = step.kind === 'bound' && step.rule.type === 'source' &&
          proof.total != null && read.val === 0;
        // source(total) 只看盘面状态来数已有旗和未翻开格；已翻开数字格
        // 在这里只是安全状态，数字本身从不进入推导。
        if ((!ownBalanceRead || !clueCells.has(read.cell)) && !ownTotalRead)
          fail(`第 ${index + 1} 步读取了未授权的普通数字格`);
      }
      for (const fact of effect.facts || []) {
        const key = factKey(fact);
        if (published.has(key)) fail(`第 ${index + 1} 步重复发表事实`);
        published.set(key, { kind: fact.kind, scope: fact.scope, id: fact.id,
          content: fact.content || fact.bound });
      }
      if (step.op === OP_BALANCE) usedClues.add(step.args.clue.cell);
      const next = State.commitChecked(state, effect);
      if (!next || !sameState(State.snapshot(next).st, after))
        fail(`第 ${index + 1} 步提交后的状态与 trace 不一致`);
      state = next;
      expectedBefore = after;
      records.push({ index, entry, kind: stepName(step), effect });
    }
    if (!sameState(expectedBefore, stateArray(trace.after, n)) ||
        trace.after[proof.target.cell] !== proof.target.value)
      fail('完整链结束状态没有推出目标');
    for (const clue of proof.clues)
      if (!usedClues.has(clue.cell)) fail('完整链含有未参与计算的授权线索');
    if (usedClues.size !== proof.clues.length) fail('完整链读取了证据之外的线索');
    if ((proof.total == null) !== (totalUses === 0) ||
        proof.total != null && totalUses !== 1)
      fail('总雷数来源与证明记录不一致');
    return { verified, trace, root, context, initial, records };
  }

  function assignmentsBetween(before, after) {
    const assignments = [];
    for (let cell = 0; cell < before.length; cell++) {
      if (before[cell] === after[cell]) continue;
      if (before[cell] !== UNK || ![SAFE, MINE].includes(after[cell]))
        fail('完整链的定格步骤改变了非未知格或写入非法值');
      assignments.push({ cell, val: after[cell] });
    }
    return assignments;
  }

  function sameAssignments(actual, expected) {
    const normalize = list => list.map(item => ({ cell: item?.cell, val: item?.val }))
      .sort((a, b) => a.cell - b.cell);
    return sameCanonical(normalize(actual), normalize(expected));
  }

  function projectRelation(relation, before) {
    const positive = relation.positive.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
    const negative = relation.negative.filter(cell => before[cell] === UNK).sort((a, b) => a - b);
    const fixedPositive = relation.positive.filter(cell => before[cell] === MINE).length;
    const fixedNegative = relation.negative.filter(cell => before[cell] === MINE).length;
    return {
      positive, negative,
      fixedPositive, fixedNegative,
      residual: relation.value - fixedPositive + fixedNegative,
      side: relation.side,
    };
  }

  function uniqueParityValue(size, parity) {
    const allowed = [];
    for (let value = 0; value <= size; value++)
      if ((value & 1) === parity) allowed.push(value);
    return allowed.length === 1 ? allowed[0] : null;
  }

  function buildSegments(records) {
    const segments = [];
    let start = 0;
    for (let index = 0; index < records.length; index++) {
      const { entry } = records[index], step = entry.step;
      const terminal = step.kind === 'derive' && step.rule.type === 'count-fill' ||
        step.kind === 'bound' && step.rule.type === 'remainder' &&
          Array.isArray(step.conclusions) && step.conclusions.length > 0;
      const changed = !sameState(stateArray(entry.before, entry.before.length),
        stateArray(entry.after, entry.after.length));
      if (changed !== terminal)
        fail(`第 ${index + 1} 步不是唯一允许改变盘面的步骤`);
      if (!terminal) continue;
      const entries = records.slice(start, index + 1).map(record => record.entry);
      const before = stateArray(entries[0].before, entries[0].before.length);
      const after = stateArray(entries.at(-1).after, entries.at(-1).after.length);
      const conclusions = assignmentsBetween(before, after);
      if (!conclusions.length || !sameAssignments(step.conclusions, conclusions))
        fail(`第 ${index + 1} 步的定格结论与 before/after 不符`);
      const signature = entries.map(record => stepName(record.step)).join('>');
      const kind = signature === `${OP_BALANCE}>${OP_UPPER_BOUND}>count-fill`
        ? 'elementary'
        : signature === `${OP_BALANCE}>${OP_LOWER_BOUND}>count-fill`
          ? 'lower-fill'
        : signature === 'group-parity.combine>group-parity.tight>count-fill'
          ? 'parity-fill'
          : signature === `source>${OP_BALANCE}>group-parity.combine>group-parity.tight>remainder`
            ? 'total-parity-remainder' : null;
      if (!kind) fail('完整链含当前视图不能逐步解释的原子组合：' + signature);
      segments.push({ kind, start, end: index, indices: entries.map((_, offset) => start + offset),
        entries, before: before.slice(), after: after.slice(), conclusions });
      start = index + 1;
    }
    if (start !== records.length || !segments.length)
      fail('完整链没有以已校验的定格步骤收尾');
    return segments;
  }

  function analyzeElementary(proof, segment) {
    const [balanceEntry, upperEntry, fillEntry] = segment.entries;
    const balance = inspect(proof, balanceEntry);
    const upper = inspect(proof, upperEntry);
    if (!balance || balance.kind !== 'balance' || !upper || upper.kind !== 'upper-bound')
      fail('初等颜色差链的独立检查失败');
    if (!sameState(balance.before, segment.before) || !sameState(upper.before, segment.before))
      fail('颜色差链在填格前不得改变盘面');
    if (!sameRef(upperEntry.step.premises[0], claimRef(balanceEntry.step)))
      fail('颜色差上界必须直接引用前一条颜色差');
    if (!sameRef(fillEntry.step.rule.from, claimRef(upperEntry.step)))
      fail('填格必须直接引用前一条上界');
    if (!sameCanonical(balance.relation, upper.relation) || upper.bound.side !== 'max' ||
        upper.bound.value !== 0 ||
        !sameCanonical(sortedCells(segment.conclusions.map(item => item.cell)), upper.bound.cells) ||
        segment.conclusions.some(item => item.val !== SAFE))
      fail('颜色差上界没有把整组确定为空格');
    return { kind: segment.kind, balance, upper, conclusions: segment.conclusions };
  }

  function analyzeLowerFill(proof, segment) {
    const [balanceEntry, lowerEntry, fillEntry] = segment.entries;
    const balance = inspect(proof, balanceEntry);
    const lower = inspect(proof, lowerEntry);
    if (!balance || balance.kind !== 'balance' || !lower || lower.kind !== 'lower-bound')
      fail('初等颜色差下界链的独立检查失败');
    if (!sameState(balance.before, segment.before) || !sameState(lower.before, segment.before))
      fail('颜色差下界链在填格前不得改变盘面');
    if (!sameRef(lowerEntry.step.premises[0], claimRef(balanceEntry.step)))
      fail('颜色差下界必须直接引用前一条颜色差');
    if (!sameRef(fillEntry.step.rule.from, claimRef(lowerEntry.step)))
      fail('填格必须直接引用前一条下界');
    if (!sameCanonical(balance.relation, lower.relation))
      fail('颜色差下界没有沿用前一条颜色差');
    if (!relationParityConsistent(proof.N, balance.relation) ||
        balance.positiveFlags.some(cell => parityOf(proof.N, cell) !== 'light') ||
        balance.negativeFlags.some(cell => parityOf(proof.N, cell) !== 'dark'))
      fail('颜色差组与棋盘浅深色不一致');
    const relation = balance.relation;
    if (relation.value === 0) fail('雷数相同的颜色差不能推出正下界');
    const morePositive = relation.value > 0;
    const moreCells = sortedCells(morePositive ? relation.positive : relation.negative);
    if (lower.bound.side !== 'min' || lower.bound.value !== moreCells.length ||
        lower.bound.value !== Math.abs(relation.value) ||
        !sameCells(lower.bound.cells, moreCells) ||
        !sameCanonical(sortedCells(segment.conclusions.map(item => item.cell)), moreCells) ||
        segment.conclusions.some(item => item.val !== MINE))
      fail('下界没有把较多一组确定为全雷');
    return {
      kind: segment.kind,
      balance,
      lower,
      relation,
      positiveFlags: balance.positiveFlags,
      negativeFlags: balance.negativeFlags,
      morePositive,
      moreCells,
      value: lower.bound.value,
      conclusions: segment.conclusions,
    };
  }

  function analyzeParityFill(proof, segment, balances) {
    const [combineEntry, tightEntry, fillEntry] = segment.entries;
    if (combineEntry.step.args.clues.length !== 0 || combineEntry.step.premises.length !== 1)
      fail('奇偶合并只接受一条已发表的计数前提');
    const sourceRef = scopedRef(combineEntry.step.premises[0]);
    if (!sourceRef || sourceRef.kind !== 'prop')
      fail('奇偶合并必须引用前面的颜色差命题');
    const prior = balances.get(factKey(sourceRef));
    if (!prior || prior.index >= segment.start)
      fail('奇偶合并引用的颜色差不在前面链上');
    const projected = projectRelation(prior.analysis.relation, combineEntry.before);
    const remaining = [...projected.positive, ...projected.negative].sort((a, b) => a - b);
    const parity = combineEntry.step.claims[0].prop;
    const parityCells = canonicalCells(parity?.body?.cells, segment.before.length);
    const parityValue = ((projected.residual % 2) + 2) % 2;
    if (parity?.theory !== 'group-parity' || !parityCells ||
        !sameCanonical(parityCells, remaining) || parity.body.value !== parityValue)
      fail('奇偶合并没有对应颜色差里剩下的未定格');
    if (!sameRef(tightEntry.step.premises[0], claimRef(combineEntry.step)) ||
        tightEntry.step.premises.length !== 1)
      fail('奇偶收紧必须先引用刚得到的奇偶事实');
    const tight = tightEntry.step.claims[0].prop;
    const tightCells = canonicalCells(tight?.body?.cells, segment.before.length);
    const uniqueValue = uniqueParityValue(remaining.length, parityValue);
    if (tight?.theory !== 'count' || tight.body.side !== 'exact' || !tightCells ||
        !sameCanonical(tightCells, remaining) ||
        uniqueValue === null || tight.body.value !== uniqueValue ||
        tight.body.value !== 0 && tight.body.value !== tightCells.length)
      fail('奇偶收紧没有由奇偶与格数唯一确定整组');
    const expectedValue = tight.body.value === 0 ? SAFE : MINE;
    if (!sameRef(fillEntry.step.rule.from, claimRef(tightEntry.step)) ||
        !sameCanonical(sortedCells(segment.conclusions.map(item => item.cell)), tightCells) ||
        segment.conclusions.some(item => item.val !== expectedValue))
      fail('奇偶链的填格结论与收紧结果不符');
    const removedPositive = prior.analysis.relation.positive
      .filter(cell => combineEntry.before[cell] === SAFE);
    const removedNegative = prior.analysis.relation.negative
      .filter(cell => combineEntry.before[cell] === SAFE);
    const removed = [...prior.analysis.relation.positive, ...prior.analysis.relation.negative]
      .filter(cell => !remaining.includes(cell));
    if (removed.some(cell => combineEntry.before[cell] === UNK))
      fail('颜色差链剩余格不能消去仍未定格的格');
    return {
      kind: segment.kind, balance: prior.analysis, projected,
      removedPositive, removedNegative, parity,
      tight: { cells: tightCells, value: tight.body.value },
      conclusions: segment.conclusions,
    };
  }

  function analyzeTotalRemainder(proof, segment, balances) {
    const [sourceEntry, balanceEntry, combineEntry, tightEntry, remainderEntry] = segment.entries;
    const sourceStep = sourceEntry.step;
    if (proof.total == null || sourceStep.kind !== 'bound' ||
        sourceStep.rule.type !== 'source' || sourceStep.bound.side !== 'exact')
      fail('总数来源必须来自证明中已授权的总雷数');
    const initialBefore = stateArray(sourceEntry.before, sourceEntry.before.length);
    const unknown = initialBefore.flatMap((value, cell) => value === UNK ? [cell] : []);
    const flags = initialBefore.filter(value => value === MINE).length;
    if (!sameCanonical(sourceStep.bound.cells, unknown) ||
        sourceStep.bound.value !== proof.total - flags)
      fail('总数来源没有对应盘面全部未翻开格');

    const balanceRef = scopedRef({ kind: 'prop', scope: 'root',
      id: balanceEntry.step.claims[0].id });
    const prior = balances.get(factKey(balanceRef));
    const balance = inspect(proof, balanceEntry);
    if (!prior || prior.index !== segment.start + 1 || !balance || balance.kind !== 'balance' ||
        balance.relation.side !== 'exact')
      fail('总数链中的零线索颜色差无效');
    const relationCells = [...balance.relation.positive, ...balance.relation.negative];
    if (relationCells.some(cell => !sourceStep.bound.cells.includes(cell)))
      fail('颜色差格组不在全盘未翻开格内');

    const sourceRef = { kind: 'bound', scope: 'root', id: sourceStep.id };
    const combinePremises = combineEntry.step.premises;
    if (combineEntry.step.args.clues.length !== 0 || combinePremises.length !== 2 ||
        !combinePremises.some(ref => sameRef(ref, sourceRef)) ||
        !combinePremises.some(ref => sameRef(ref, claimRef(balanceEntry.step))))
      fail('总数链的奇偶合并必须只使用总数来源和零线索颜色差');
    const remaining = new Set(sourceStep.bound.cells);
    for (const cell of relationCells) {
      if (!remaining.delete(cell)) fail('全盘与颜色差格组不能正确相消');
    }
    const remainingCells = sortedCells(remaining);
    const wholeParity = ((sourceStep.bound.value % 2) + 2) % 2;
    const relationParity = ((balance.relation.value % 2) + 2) % 2;
    const expectedParity = wholeParity ^ relationParity;
    const parityProp = combineEntry.step.claims[0].prop;
    const parityCells = canonicalCells(parityProp?.body?.cells, segment.before.length);
    if (parityProp?.theory !== 'group-parity' || !parityCells ||
        !sameCanonical(parityCells, remainingCells) || parityProp.body.value !== expectedParity)
      fail('奇偶合并没有对应全盘余下的格子');

    if (tightEntry.step.premises.length !== 1 ||
        !sameRef(tightEntry.step.premises[0], claimRef(combineEntry.step)))
      fail('奇偶收紧必须直接使用刚合并的余下组');
    const tightProp = tightEntry.step.claims[0].prop;
    const tightCells = canonicalCells(tightProp?.body?.cells, segment.before.length);
    const uniqueValue = uniqueParityValue(remainingCells.length, expectedParity);
    if (tightProp?.theory !== 'count' || tightProp.body.side !== 'exact' || !tightCells ||
        !sameCanonical(tightCells, remainingCells) ||
        uniqueValue === null || tightProp.body.value !== uniqueValue)
      fail('收紧后的余下组没有由奇偶与格数唯一确定');

    const partRef = claimRef(tightEntry.step);
    const remainderStep = remainderEntry.step;
    if (remainderStep.bound.side !== 'max' || remainderStep.bound.value !== 0 ||
        remainderStep.rule.from.length !== 2 ||
        !sameRef(remainderStep.rule.from[0], sourceRef) ||
        !sameRef(remainderStep.rule.from[1], partRef) ||
        tightProp.body.value !== sourceStep.bound.value)
      fail('余数步骤没有从全盘雷数扣除刚收紧的余下组');
    const leftCells = canonicalCells(remainderStep.bound.cells, segment.before.length);
    if (!leftCells || leftCells.some(cell => !sourceStep.bound.cells.includes(cell) ||
        tightCells.includes(cell) || !relationCells.includes(cell)) ||
        !sameCanonical(sortedCells(segment.conclusions.map(item => item.cell)), leftCells) ||
        segment.conclusions.some(item => item.val !== SAFE))
      fail('余数结论必须只把颜色关系中选出的剩余格确定为空');
    return {
      kind: segment.kind,
      source: { cells: sourceStep.bound.cells.slice(), value: sourceStep.bound.value,
        flags, total: proof.total },
      balance, relationCells: relationCells.slice(), remainingCells,
      parity: parityProp, tight: { cells: tightCells, value: tightProp.body.value },
      remainder: { cells: leftCells, conclusions: segment.conclusions },
    };
  }

  function analyzeChain(proof, suppliedTrace) {
    const chain = verifyFullChain(proof, suppliedTrace);
    const segments = buildSegments(chain.records);
    const balances = new Map();
    for (const record of chain.records) {
      if (record.entry.step.op !== OP_BALANCE) continue;
      const analysis = inspect(proof, record.entry);
      if (!analysis || analysis.kind !== 'balance') fail('完整链中的颜色差步骤未通过独立检查');
      balances.set(factKey({ kind: 'prop', scope: 'root', id: record.entry.step.claims[0].id }),
        { index: record.index, analysis, entry: record.entry });
    }
    for (const segment of segments) {
      if (segment.kind === 'elementary')
        segment.analysis = analyzeElementary(proof, segment);
      else if (segment.kind === 'lower-fill')
        segment.analysis = analyzeLowerFill(proof, segment);
      else if (segment.kind === 'parity-fill')
        segment.analysis = analyzeParityFill(proof, segment, balances);
      else
        segment.analysis = analyzeTotalRemainder(proof, segment, balances);
    }

    const finalSegment = segments.at(-1);
    if (!finalSegment.conclusions.some(item =>
      item.cell === proof.target.cell && item.val === proof.target.value))
      fail('最后一张完整链卡没有直接定格目标');
    const ancestors = checker('Certificate').directGoalSteps(chain.trace, proof.target);
    const ancestorIndices = new Set(ancestors.map(entry => entry.index));
    const totalIndices = segments.flatMap((segment, index) =>
      segment.kind === 'total-parity-remainder' ? [index] : []);
    if (totalIndices.length > 1) fail('完整链含多段互不衔接的总数链');
    const linkedByState = totalIndices.length === 1;
    if (!linkedByState && ancestors.length !== chain.trace.steps.length)
      fail('完整链含有不参与目标推导的额外步骤');
    if (linkedByState) {
      const totalIndex = totalIndices[0];
      if (totalIndex !== 0 || ![1, 2].includes(segments.length))
        fail('总数链只能位于链首，后接同一线索的一次重算');
      if (segments.length === 1 && ancestors.length !== chain.trace.steps.length)
        fail('总数链含有不参与目标推导的额外步骤');
      if (segments.length === 2 &&
          (ancestors.length !== finalSegment.indices.length ||
           finalSegment.indices.some(index => !ancestorIndices.has(index))))
        fail('完整链最后阶段没有完整进入目标依赖链');
    }

    if (linkedByState && segments.length === 2) {
      const first = segments[0], next = segments[1];
      if (next.kind !== 'elementary' ||
          first.analysis.balance.clue.cell !== next.analysis.balance.clue.cell)
        fail('总数链定格后必须用同一零线索重算颜色差');
      const earlier = first.analysis.balance.relation;
      const later = next.analysis.balance.relation;
      const laterBefore = stateArray(next.entries[0].before, next.entries[0].before.length);
      const expectedPositive = earlier.positive.filter(cell => laterBefore[cell] === UNK);
      const expectedNegative = earlier.negative.filter(cell => laterBefore[cell] === UNK);
      const changed = first.conclusions.map(item => item.cell);
      const relationCells = [...earlier.positive, ...earlier.negative];
      if (!changed.length || changed.some(cell => !relationCells.includes(cell)) ||
          !sameCanonical(later.positive, expectedPositive) ||
          !sameCanonical(later.negative, expectedNegative) ||
          later.value !== earlier.value)
        fail('前一段的定格结果没有进入后面的颜色差');
    }
    return { ...chain, segments };
  }

  function proofRef(number) {
    return `<button type="button" class="proof-ref" data-proof-ref="${number}" ` +
      `aria-label="跳转到结论 ${number}">结论 ${number}</button>`;
  }

  function parityWords(value) {
    return ((value % 2) + 2) % 2 === 0 ? '双数' : '单数';
  }

  function conclusionTitle(api, conclusions) {
    const cells = sortedCells(conclusions.map(item => item.cell));
    const value = conclusions[0]?.val;
    if (value !== SAFE && value !== MINE || cells.some(cell =>
      conclusions.find(item => item.cell === cell)?.val !== value))
      fail('完整链卡片的结论不是同一种定格');
    const name = cells.length === 1 ? api.letter(cells[0]) : api.group(cells);
    if (value === SAFE) return cells.length === 1 ? `${name}为空` : `${name}全为空`;
    return cells.length === 1 ? `${name}是雷` : `${name}全是雷`;
  }

  function chainBalanceText(api, balance) {
    const { positive, negative, value } = balance.relation;
    const names = balanceNames(api, balance);
    const clue = api.clue(balance.clue.cell);
    const rule = api.wiki('n-zero-color', '零线索两色雷数相同');
    const lines = [
      colorLegend(positive, negative),
      `${clue}是零线索。按 [N] 的${rule}，它周围浅、深两色的雷一样多。`,
    ];
    const light = balance.positiveFlags.length, dark = balance.negativeFlags.length;
    if (!light && !dark) {
      lines.push('两色都没有旗，所以两色未定格中的雷也一样多。');
    } else {
      const flags = cells => cells.length === 0 ? '没有旗'
        : cells.length === 1 ? `${api.cell(cells[0])}是一颗已知雷`
          : `${api.group(cells)}已有 ${cells.length} 颗雷`;
      lines.push(`浅色中，${flags(balance.positiveFlags)}；深色中，${flags(balance.negativeFlags)}。`);
      if (value === 0) {
        lines.push('两色的旗一样多，所以两色未定格中的雷也一样多。');
      } else {
        const fewer = value > 0 ? '浅色' : '深色';
        lines.push(`${fewer}的旗少 ${Math.abs(value)} 颗，要由这一色的未定格补齐。`);
        if (names.positiveName && names.negativeName)
          lines.push(`${value > 0 ? names.positiveName : names.negativeName}比` +
            `${value > 0 ? names.negativeName : names.positiveName}多 ${Math.abs(value)} 颗雷。`);
      }
    }
    return lines;
  }

  function elementaryContent(api, segment, targetCell) {
    const { balance, upper } = segment.analysis;
    const relation = balance.relation;
    const boundedPositive = sameCells(upper.bound.cells, relation.positive);
    const boundedNegative = sameCells(upper.bound.cells, relation.negative);
    if (!boundedPositive && !boundedNegative)
      fail('初等链上界不对应颜色关系的一侧');
    const bounded = boundedPositive ? relation.positive : relation.negative;
    const other = boundedPositive ? relation.negative : relation.positive;
    const boundedName = bounded.length === 1 ? api.letter(bounded[0]) : api.group(bounded);
    const otherName = other.length ? api.group(other) : null;
    const target = api.letter(targetCell);
    const title = bounded.length === 1 ? `${boundedName}为空` : `${boundedName}全为空`;
    const limit = upper.bound.value === 0
      ? '一颗雷也放不下' : `至多只有 ${upper.bound.value} 颗雷`;
    const capLine = !otherName
      ? `另一色已经没有未定格，${boundedName}${limit}。`
      : other.length === 1
        ? `${otherName}最多是一颗雷，所以${boundedName}${limit}。`
        : upper.bound.value === 0
          ? `即使${otherName}这 ${other.length} 格全放雷，${boundedName}仍一颗雷也放不下。`
          : `即使${otherName}这 ${other.length} 格全放雷，${boundedName}也至多只有 ${upper.bound.value} 颗雷。`;
    const lines = [
      `目标是${target}。`,
      ...chainBalanceText(api, balance),
      capLine,
      `所以${title}。`,
    ];
    if (upper.bound.cells.includes(targetCell) && upper.bound.cells.length > 1)
      lines.push(`${target}也在这组里，所以${target}为空。`);
    else if (!upper.bound.cells.includes(targetCell))
      lines.push(`目标 ${target} 在另一色未定格中。`);
    return { title, text: lines };
  }

  function lowerFillContent(api, segment, targetCell, N) {
    const analysis = segment.analysis;
    const { balance, relation, positiveFlags, negativeFlags,
      morePositive, moreCells, value } = analysis;
    const positive = relation.positive, negative = relation.negative;
    const positiveName = positive.length ? api.group(positive) : null;
    const negativeName = negative.length ? api.group(negative) : null;
    const moreName = morePositive ? positiveName : negativeName;
    if (!moreName) fail('下界链的较多一组缺少图上名称');
    const target = api.letter(targetCell);
    const title = conclusionTitle(api, segment.conclusions);
    const flagWords = cells => cells.length === 0 ? '没有旗'
      : cells.length === 1 ? `${api.letter(cells[0])}是一颗已知雷`
      : `${cells.map(cell => api.letter(cell)).join('、')}是 ${cells.length} 颗已知雷`;
    const sourceCells = [...positive, ...negative, ...positiveFlags, ...negativeFlags];
    const lines = [
      `目标是${target}。`,
      parityLegendLine(N, sourceCells, '当前零线索读到的'),
      `${api.clue(balance.clue.cell)}是零线索。按 [N] 的` +
        `${api.wiki('n-zero-color', '零线索两色雷数相同')}，它周围浅、深两色的雷一样多。`,
      `浅色中，${flagWords(positiveFlags)}；深色中，${flagWords(negativeFlags)}。`,
    ];
    if (relation.value > 0)
      lines.push(`浅色的旗少 ${relation.value} 颗，要由浅色未定格补齐。`);
    else if (relation.value < 0)
      lines.push(`深色的旗少 ${-relation.value} 颗，要由深色未定格补齐。`);
    lines.push(`${relationWords(positiveName, positive, negativeName, negative,
      relation.side, relation.value)}。`);
    const lowerRule = api.wiki('n-difference-lower-bound', '比另一组多几颗雷，就至少有几颗雷');
    const where = moreCells.length === 1 ? `${moreName}这一格` : `${moreName}里`;
    lines.push(`这多出的 ${value} 颗雷都要在${where}，所以${moreName}至少有 ${value} 颗雷（${lowerRule}）。`);
    if (moreCells.length === 1) {
      lines.push(`${moreName}只有这一格，所以${moreName}是雷。`);
    } else {
      lines.push(`${moreName}正好只有 ${value} 格，所以这 ${value} 格全是雷。`);
      lines.push(`目标${target}也在这组里，所以${target}是雷。`);
    }
    return {
      title,
      text: lines,
      figureCaption: '橙色格是当前零线索读到的浅色格（含旗），蓝色格是深色格（含旗）。',
    };
  }

  function parityFillContent(api, segment, targetCell, priorNumber) {
    const analysis = segment.analysis;
    const relation = analysis.balance.relation;
    const projected = analysis.projected;
    const remaining = [...projected.positive, ...projected.negative].sort((a, b) => a - b);
    const remainingName = remaining.length === 1
      ? api.letter(remaining[0]) : api.group(remaining);
    const target = api.letter(targetCell);
    const clue = api.clue(analysis.balance.clue.cell);
    const prior = priorNumber
      ? `由${proofRef(priorNumber)}，前面染色的格子都为空。`
      : '前面染色的格子都为空。';
    const parity = ((projected.residual % 2) + 2) % 2;
    const title = conclusionTitle(api, segment.conclusions);
    const tight = analysis.tight;
    const tightLine = remaining.length === 1
      ? `${remainingName}只有一格，雷数只能是零或一；${parityWords(parity)}只能对应` +
        `${tight.value === 0 ? '零' : '一'}，所以${tight.value === 0
          ? `${remainingName}为空` : `${remainingName}是雷`}。`
      : `${remainingName}一共 ${remaining.length} 格，雷数只能是零到 ${remaining.length}；` +
        `能符合${parityWords(parity)}的只有一个数，所以${tight.value === 0
          ? `${remainingName}全为空` : tight.value === remaining.length
            ? `${remainingName}全是雷` : `${remainingName}恰有 ${tight.value} 颗雷`}。`;
    return {
      title,
      text: [
        `目标是${target}。`,
        prior + `${clue}周围只剩${remainingName}未定。`,
        ...(remaining.length === 1
          ? [tight.value === 1
            ? `两色的雷仍要一样多。${remainingName}所在的一色还差一颗雷，所以${remainingName}是雷。`
            : `两色已有的雷一样多，所以${remainingName}为空。`]
          : [ `${clue}周围两色的雷仍要一样多；剩下未定格中的雷数是${parityWords(parity)}。`,
            tightLine ]),
      ],
    };
  }

  function totalRemainderContent(api, segment, targetCell) {
    const analysis = segment.analysis;
    const source = analysis.source;
    const relation = analysis.balance.relation;
    const target = api.letter(targetCell);
    const clue = api.clue(analysis.balance.clue.cell);
    const remainingName = api.group(analysis.remainingCells);
    const leftCells = analysis.remainder.cells;
    const leftName = leftCells.length === 1 ? api.letter(leftCells[0]) : api.group(leftCells);
    const title = leftCells.length === 1 ? `${leftName}为空` : `${leftName}全为空`;
    const wholeParity = parityWords(source.value);
    const relationParity = parityWords(relation.value);
    const remainingParity = parityWords(source.value - relation.value);
    const relationLine = relation.value === 0
      ? `线索两侧的雷数相同，两色合起来必是双数。`
      : `线索两侧的雷数相差 ${Math.abs(relation.value)} 颗，两色合起来是${relationParity}。`;
    const tight = analysis.tight;
    const tightLine = analysis.remainingCells.length === 1
      ? `${remainingName}只有一格，雷数是${remainingParity}，所以${tight.value === 0
          ? `${remainingName}为空` : `${remainingName}是雷`}。`
      : `${remainingName}只有 ${analysis.remainingCells.length} 格，雷数是${remainingParity}，所以` +
        `${tight.value === 0 ? `${remainingName}全为空`
          : tight.value === analysis.remainingCells.length
            ? `${remainingName}全是雷` : `${remainingName}恰有 ${tight.value} 颗雷`}。`;
    return {
      title,
      text: [
        `目标是${target}。`,
        `全盘一共要放 ${source.total} 颗雷；盘上已有 ${source.flags} 颗旗，` +
          `所以所有未翻开格中还要放 ${source.value} 颗雷。`,
        ...chainBalanceText(api, analysis.balance),
        `除${clue}周围的两色未定格外，其余未定格是${remainingName}。`,
        `全盘还要放的雷数是${wholeParity}；${relationLine}` +
          `因此${remainingName}中的雷数是${remainingParity}。`,
        tightLine,
        `全盘还要放的 ${source.value} 颗雷已经全在${remainingName}里，` +
          `所以位于${remainingName}外的${leftName}为空。`,
      ],
    };
  }

  function chainReserved(segment) {
    if (segment.kind === 'lower-fill') {
      const relation = segment.analysis.relation;
      const reserved = [];
      if (relation.positive.length > 1)
        reserved.push({ cells: relation.positive, color: 'orange' });
      if (relation.negative.length > 1)
        reserved.push({ cells: relation.negative, color: 'blue' });
      return reserved;
    }
    const reserved = [];
    const relation = segment.analysis.balance.relation;
    if (relation.positive.length > 1)
      reserved.push({ cells: relation.positive, color: 'blue' });
    if (relation.negative.length > 1)
      reserved.push({ cells: relation.negative, color: 'orange' });
    if (segment.analysis.balance.positiveFlags.length > 1)
      reserved.push({ cells: segment.analysis.balance.positiveFlags, color: 'gold' });
    if (segment.analysis.balance.negativeFlags.length > 1)
      reserved.push({ cells: segment.analysis.balance.negativeFlags, color: 'mint' });
    if (segment.kind === 'total-parity-remainder' &&
        segment.analysis.remainingCells.length > 1)
      reserved.push({ cells: segment.analysis.remainingCells, color: 'violet' });
    return reserved;
  }

  function assertChainCard(proof, trace, card, recordIndices, segment) {
    if (!card || !Array.isArray(recordIndices) || !recordIndices.length ||
        recordIndices.some((index, offset) => !Number.isInteger(index) || index < 0 ||
          index >= trace.steps.length || offset > 0 && index !== recordIndices[offset - 1] + 1))
      fail('完整链图卡的 recordIndices 必须非空、连续且有效');
    if (!sameCanonical(card.recordIndices, recordIndices))
      fail('完整链图卡没有保留完整 recordIndices');
    const first = trace.steps[recordIndices[0]];
    const final = trace.steps[recordIndices.at(-1)];
    if (!sameCanonical(card.before, first.before) || !sameCanonical(card.after, final.after))
      fail('完整链图卡的 before/after 与归属步骤时序不符');
    const newCells = sortedCells(card.opts.newCells);
    const conclusions = sortedCells(segment.conclusions.map(item => item.cell));
    if (!sameCanonical(newCells, conclusions))
      fail('完整链图卡提前或漏标了本阶段定格的格子');
    const plainTitle = stripTags(card.title);
    const plainText = stripTags(card.text + (card.figureCaption || ''));
    if (CHAIN_BANNED_TITLE.test(plainTitle) || /[？?]/.test(plainTitle) ||
        CHAIN_BANNED_TEXT.test(plainTitle + plainText) || PLAIN_FORMULA.test(plainTitle + plainText) ||
        /第\s*\d+\s*[行列]|\(\s*\d+\s*[,，]\s*\d+\s*\)/.test(plainTitle + plainText))
      fail('完整链图卡含禁用词、算式、问句或坐标');
    if (!card.opts.letters.size || card.opts.letters.get(proof.target.cell) !== 'A' ||
        !card.references.singles.includes(proof.target.cell))
      fail('完整链每张卡都必须用绿框字母 A 标出目标');
    if (!card.references.clues.length)
      fail('完整链图卡没有引用授权线索编号');
    const allowedClues = new Set(proof.clues.map(clue => clue.cell));
    if (card.references.clues.some(cell => !allowedClues.has(cell)) ||
        [...card.opts.clueBadges.keys()].sort((a, b) => a - b).some((cell, index) =>
          card.references.clues.slice().sort((a, b) => a - b)[index] !== cell))
      fail('完整链图卡读取了授权列表之外的线索');
    assertShadedColorReferences(card);
    if (card.scope !== 'root' || card.role !== 'derive')
      fail('完整链图卡必须属于根直证');
  }

  function renderChain(proof, suppliedTrace, options = {}) {
    const chain = analyzeChain(proof, suppliedTrace);
    const writer = options.writer || View.createProofWriter(proof);
    const firstNumber = Number.isInteger(options.number) ? options.number : 1;
    let nextNumber = firstNumber;
    const cards = [], items = [];
    for (let index = 0; index < chain.segments.length; index++) {
      const segment = chain.segments[index];
      const number = nextNumber++;
      let prior = null;
      if (segment.kind === 'parity-fill') {
        // The balance fact consumed by group-parity.combine belongs to an
        // earlier card.  Match its published id instead of guessing geometry.
        const combineEntry = segment.entries[0];
        const sourceRef = scopedRef(combineEntry.step.premises[0]);
        const owner = chain.segments.findIndex(candidate => candidate.indices.some(stepIndex => {
          const entry = chain.trace.steps[stepIndex];
          return entry.step.kind === 'operator' && entry.step.op === OP_BALANCE &&
            claimRef(entry.step) && sameRef(claimRef(entry.step), sourceRef);
        }));
        prior = owner >= 0 && owner < index
          ? firstNumber + owner : null;
        if (!prior) fail('奇偶链找不到前面颜色差所属的图卡');
      }
      const reserved = chainReserved(segment);
      let describe;
      if (segment.kind === 'elementary') {
        describe = api => elementaryContent(api, segment, proof.target.cell);
      } else if (segment.kind === 'lower-fill') {
        describe = api => lowerFillContent(api, segment, proof.target.cell, proof.N);
      } else if (segment.kind === 'parity-fill') {
        describe = api => parityFillContent(api, segment, proof.target.cell, prior);
      } else {
        describe = api => totalRemainderContent(api, segment, proof.target.cell);
      }
      const rendered = writer.card({
        number,
        before: segment.before.slice(),
        conclusions: segment.conclusions.map(item => ({ ...item })),
        reserved,
        css: `punified-card pcolor-difference pcolor-difference-chain pcolor-difference-${segment.kind}`,
        describe,
      });
      if (segment.kind === 'lower-fill') {
        const colors = new Map();
        const sourceCells = [
          ...segment.analysis.relation.positive,
          ...segment.analysis.relation.negative,
          ...segment.analysis.positiveFlags,
          ...segment.analysis.negativeFlags,
        ];
        for (const cell of sourceCells) colors.set(cell, parityColor(proof.N, cell));
        rendered.opts.regionColors = colors;
      }
      rendered.before = segment.before.slice();
      rendered.scope = 'root';
      rendered.role = 'derive';
      rendered.recordIndices = segment.indices.slice();
      assertChainCard(proof, chain.trace, rendered, segment.indices, segment);
      cards.push(rendered);
      items.push({
        number, entries: segment.entries.slice(), analysis: segment.analysis,
        segment, card: rendered, writer,
      });
    }
    const covered = cards.flatMap(card => card.recordIndices).slice().sort((a, b) => a - b);
    if (covered.length !== chain.trace.steps.length ||
        covered.some((index, offset) => index !== offset))
      fail('完整链图卡没有恰好覆盖全部重放步骤一次');
    const analysis = {
      chain: true,
      initial: chain.initial.slice(),
      before: Array.from(chain.trace.before),
      after: Array.from(chain.trace.after),
      target: { ...proof.target },
      traceSteps: chain.trace.steps.length,
      segments: chain.segments,
      cardCount: cards.length,
      trace: chain.trace,
    };
    return {
      analysis, writer, cards, items,
      html: writer.html(proof, cards, options.assumedCells || []),
      text: writer.text(cards),
    };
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

  function usesLegacyTrace(traceOrEntry) {
    const entries = Array.isArray(traceOrEntry)
      ? traceOrEntry : Array.isArray(traceOrEntry?.steps) ? traceOrEntry.steps : null;
    if (!entries) return false;
    if (!entries.length) return true;
    const names = entries.map(entry => stepName(entry?.step));
    return names.every(name => name === OP_BALANCE || name === OP_UPPER_BOUND) ||
      names.at(-1) === 'bool.unique-intersection' &&
        names.every(name => name === OP_BALANCE || name === OP_UPPER_BOUND ||
          name === 'bool.unique-intersection');
  }

  function render(proof, traceOrEntry, options = {}) {
    if (traceOrEntry && !Array.isArray(traceOrEntry) && traceOrEntry.step && !traceOrEntry.steps)
      return renderStep(proof, traceOrEntry, options);
    const rootNames = Array.isArray(proof?.root?.steps)
      ? proof.root.steps.map(step => stepName(step)) : null;
    const legacyRoot = rootNames === null ||
      rootNames.every(name => name === OP_BALANCE || name === OP_UPPER_BOUND) ||
      rootNames.at(-1) === 'bool.unique-intersection';
    if (legacyRoot && usesLegacyTrace(traceOrEntry))
      return renderTrace(proof, traceOrEntry, options);
    return renderChain(proof, traceOrEntry, options);
  }

  return Object.freeze({
    handles, inspect, card, finishCard,
    analyzeChain, inspectChain: analyzeChain,
    render, renderStep, renderTrace, renderChain,
    html: (proof, trace, options) => render(proof, trace, options)?.html ?? null,
    text: (proof, trace, options) => render(proof, trace, options)?.text ?? null,
  });
});
