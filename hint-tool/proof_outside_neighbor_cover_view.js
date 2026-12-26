/*
 * Readable presentation for one [O] four-neighbour cover certificate.
 *
 * The view consumes only a replayed bool.outside-neighbor-cover entry.  It
 * reconstructs the target's orthogonal neighbours, checks every premise and
 * writes the checked relations with the shared proof writer.  No original
 * clue outside proof.clues is read, and no search or enumeration is used.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./proof_core.js'), require('./outside_rules.js'), require('./proof_view.js'));
  } else {
    root.HintProofOutsideNeighborCoverView = factory(root.HintProofCore, root.HintOutside, root.HintProofView);
  }
})(typeof self !== 'undefined' ? self : this, function (Core, Outside, View) {
  'use strict';
  const OP = 'bool.outside-neighbor-cover';
  const DIRECTION_ORDER = ['上', '左', '下', '右'];
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const fail = message => { throw new Error('O 四邻覆盖图卡：' + message); };

  function handles(op) {
    return op === OP;
  }

  function validFact(fact, n) {
    if (!fact || !Array.isArray(fact.cells) || !fact.cells.length ||
        fact.cells.some((cell, i) => !Number.isInteger(cell) || cell < 0 || cell >= n ||
          i > 0 && cell <= fact.cells[i - 1]) ||
        !['min', 'max', 'exact'].includes(fact.side) ||
        !Number.isInteger(fact.value) || fact.value < 0 || fact.value > fact.cells.length) return false;
    return true;
  }

  function directionOf(target, cell, N) {
    if (cell === target - N) return '上';
    if (cell === target - 1) return '左';
    if (cell === target + 1) return '右';
    if (cell === target + N) return '下';
    return null;
  }

  function orderedCells(cells, target, N) {
    return cells.slice().sort((a, b) => {
      const da = DIRECTION_ORDER.indexOf(directionOf(target, a, N));
      const db = DIRECTION_ORDER.indexOf(directionOf(target, b, N));
      return da - db || a - b;
    });
  }

  function inspect(proof, entry) {
    if (!handles(entry?.step?.op)) return null;
    const N = proof?.N;
    if (proof?.outside !== true || !Number.isInteger(N) || N < 3 ||
        !Array.isArray(proof.rows) || proof.rows.length !== N ||
        !Array.isArray(proof.clues)) fail('缺少 [O] 盘面或授权线索');
    const before = entry.before == null ? null : Array.from(entry.before);
    if (!before || before.length !== N * N ||
        before.some(value => value !== -1 && value !== 0 && value !== 1))
      fail('缺少重放前的完整状态');
    const initial = Array.from(Core.parseRows(N, proof.rows));
    for (let cell = 0; cell < before.length; cell++)
      if (initial[cell] !== -1 && before[cell] !== initial[cell])
        fail('重放前状态改变了盘面的已知事实');

    const step = entry.step;
    if (step.kind !== undefined && step.kind !== 'operator') fail('证书步骤不是原子算子');
    if (!step.args || Object.keys(step.args).length) fail('四邻覆盖算子不应带额外参数');
    if (!Array.isArray(step.claims) || step.claims.length !== 1) fail('证书应只推出一个格子');
    const claim = step.claims[0]?.prop;
    if (claim?.theory !== 'bool' || !claim.body ||
        !Number.isInteger(claim.body.cell) || claim.body.val !== 0)
      fail('结论不是单格为空');
    const target = claim.body.cell;
    if (target < 0 || target >= before.length || before[target] !== -1)
      fail('目标格在重放前必须未定');

    const geometry = Outside.geometry(N), clueAdj = Core.buildAdj(N);
    const orth = geometry.adj[target];
    if (geometry.edge(target) || orth.length !== 4)
      fail('内部雷的四邻出口规则只适用于板内格');
    const resolved = entry.premises;
    if (!Array.isArray(resolved) || resolved.length > 4)
      fail('缺少逐项覆盖四邻的计数前提');
    if (Array.isArray(step.premises) && step.premises.length !== resolved.length)
      fail('重放前提数量与证书步骤不一致');

    const reads = new Set();
    const open = new Set(orth);
    const premises = [];
    let nextId = 1;
    for (let i = 0; i < resolved.length; i++) {
      const item = resolved[i], ref = item?.ref, fact = item?.fact, prop = item?.prop || null;
      if (!ref || !validFact(fact, before.length)) fail('第 ' + nextId + ' 个计数前提无效');
      if (Array.isArray(step.premises) && !same(ref, step.premises[i]))
        fail('第 ' + nextId + ' 个前提引用与证书不一致');
      if (prop && (prop.theory !== 'count' || !validFact(prop.body, before.length) || !same(prop.body, fact)))
        fail('第 ' + nextId + ' 个前提与已发布的计数结论不一致');
      if (fact.side === 'min') fail('四邻覆盖需要至多一雷的界，不能用下界代替');
      if (!fact.cells.includes(target)) fail('计数前提没有包含目标格');
      const fixedMines = fact.cells.filter(cell => before[cell] === 1);
      const remainingValue = fact.value - fixedMines.length;
      if (remainingValue !== 1) fail('计数前提扣除已知雷后必须只剩一颗雷');
      const covered = orth.filter(cell => before[cell] === -1 && fact.cells.includes(cell));
      if (!covered.length) fail('第 ' + nextId + ' 个计数前提没有挡住目标的任何未知邻格');

      if (ref.kind === 'clue') {
        const matches = proof.clues.filter(item => item && item.cell === ref.cell);
        if (matches.length !== 1 || before[ref.cell] !== 0) fail('引用了证据之外的线索');
        const clue = matches[0];
        const near = clueAdj[ref.cell];
        const expected = {
          cells: near.filter(cell => before[cell] === -1).sort((a, b) => a - b),
          side: 'exact',
          value: clue.value - near.filter(cell => before[cell] === 1).length,
        };
        if (!same(expected, fact)) fail('线索前提与重放前状态或授权读数不符');
      } else if (ref.kind === 'total') {
        if (!Number.isInteger(proof.total)) fail('引用了未被证据授权的总雷数');
        const expected = {
          cells: before.flatMap((value, cell) => value === -1 ? [cell] : []),
          side: 'exact',
          value: proof.total - before.filter(value => value === 1).length,
        };
        if (!same(expected, fact)) fail('总雷数前提与重放前状态不一致');
      } else if (ref.kind === 'prop' && (!prop || prop.theory !== 'count')) {
        fail('计数前提缺少可引用的已发表命题');
      } else if (ref.kind !== 'prop' && prop && prop.theory !== 'count') {
        fail('前提不是计数结论');
      }

      for (const cell of fact.cells) if (before[cell] === -1) open.delete(cell);
      const support = ref.kind === 'total' ? before.map((_, cell) => cell) :
        ref.kind === 'clue' ? clueAdj[ref.cell] : fact.cells;
      for (const cell of support) if (before[cell] !== -1) reads.add(cell);
      premises.push({
        ref,
        prop,
        fact,
        fixedMines,
        remaining: {
          cells: fact.cells.filter(cell => before[cell] === -1),
          side: fact.side,
          value: remainingValue,
        },
        covered: orderedCells(covered, target, N),
      });
      nextId++;
    }

    const safe = orderedCells(orth.filter(cell => before[cell] === 0), target, N);
    for (const cell of safe) {
      open.delete(cell);
      reads.add(cell);
    }
    if (open.size) fail('仍有未知正交邻格没有被至多一雷的前提挡住');

    const expectedReads = [...reads].sort((a, b) => a - b).map(cell => ({ cell, val: before[cell] }));
    if (entry.reads !== undefined) {
      const actual = (Array.isArray(entry.reads) ? entry.reads : [])
        .map(item => ({ cell: item.cell, val: item.val }))
        .sort((a, b) => a.cell - b.cell);
      if (!same(actual, expectedReads)) fail('读取记录与本地重算不一致');
    }
    const conclusions = [{ cell: target, val: 0 }];
    const after = before.slice();
    after[target] = 0;
    if (Array.isArray(entry.after) && !same(Array.from(entry.after), after))
      fail('重放后状态与目标为空不一致');

    return {
      op: OP,
      target,
      before,
      after,
      conclusions,
      orth,
      safe,
      premises,
      reads: expectedReads,
    };
  }

  function sourceLabel(item, api, options) {
    if (item.ref.kind === 'clue') return api.clue(item.ref.cell);
    if (item.ref.kind === 'total') return '总雷数';
    if (typeof options.reference === 'function') {
      const label = options.reference(item.ref);
      if (label) return String(label);
    }
    return '前面的计数结论';
  }

  function content(api, proof, info, options) {
    const target = info.target;
    // Register the target first so the highlighted cell keeps A throughout.
    const targetShort = api.letter(target);
    const targetShown = api.cell(target);
    const direction = cell => directionOf(target, cell, proof.N);
    const position = cell => {
      const side = direction(cell);
      return side === '上' || side === '下' ? side + '方' : side + '侧';
    };
    const clues = new Set(proof.clues.map(clue => clue.cell));
    const wiki = api.wiki('outside-neighbor-cover', '内部雷没有四邻出口');
    const zeroPremise = info.premises.length === 0;
    const lines = [
      `按 [O] 的「${wiki}」，板内的一颗雷必须在上下左右四格中至少有一格也是雷，` +
      `才能沿正交雷路接到棋盘边缘。`,
    ];

    if (info.safe.length) {
      const safeClauses = info.safe.map((cell, i) => {
        const isClue = !zeroPremise && clues.has(cell);
        const name = isClue ? api.clue(cell) : api.cell(cell);
        return `${position(cell)}${i === 0 ? (isClue ? '是' : '有') : '是'}${name}`;
      });
      const count = info.safe.length;
      const cellsWord = count === 1 ? '这一格' : count === 2 ? '这两格' : '这些格';
      const dirsWord = count === 1 ? '这个方向' : count === 2 ? '这两个方向' : '这些方向';
      const safeSummary = zeroPremise && count === 4
        ? '这四格全是空'
        : `${cellsWord}已知安全，${dirsWord}没有雷`;
      lines.push(`${targetShort}的${safeClauses.join('，')}；${safeSummary}。`);
    }

    for (const item of info.premises) {
      const source = sourceLabel(item, api, options);
      const group = api.group(item.remaining.cells);
      const relation = item.remaining.side === 'exact' ? '恰有 1 颗雷' : '至多有 1 颗雷';
      const introduced = item.fixedMines.length
        ? `由${source}并扣去其中的已知雷，${group}${relation}。`
        : `由${source}，${group}${relation}。`;
      const coveredLong = item.covered.map(cell => `${position(cell)}${api.cell(cell)}`);
      const coveredShort = item.covered.map(cell => api.cell(cell));
      const pairings = coveredShort.map((name, i) =>
        `${i === 0 ? `${targetShort}不能和` : '也不能和'}${name}同时为雷`).join('，');
      lines.push(`${introduced}${targetShort}与${coveredLong.join('、')}都在${group}里，所以${pairings}。`);
    }

    if (zeroPremise) {
      lines.push(
        `${targetShort}在棋盘内部，四邻都没有雷，接不上任何正交雷路，` +
        api.concludeCells({ items: info.conclusions }));
    } else {
      const safeDirections = DIRECTION_ORDER.filter(d => info.safe.some(cell => direction(cell) === d));
      const coveredDirections = DIRECTION_ORDER.filter(d =>
        info.orth.some(cell => info.before[cell] === -1 && direction(cell) === d));
      const sides = [];
      if (safeDirections.length) sides.push(`${safeDirections.join('、')}方向是已知安全格`);
      if (coveredDirections.length)
        sides.push(`${coveredDirections.join('、')}方向上的格不能与${targetShort}同时为雷`);
      lines.push(
        `${targetShort}的${sides.join('，')}。未定的邻格本身仍可能是雷，` +
        `但这些邻格没有一格能与${targetShort}同时接成雷路。` +
        api.concludeCells({ items: info.conclusions }),
      );
    }
    return { title: `${api.letter(info.target)}为空`, text: lines };
  }

  function card(proof, entry, options = {}) {
    const info = inspect(proof, entry);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const rendered = writer.card({
      number: options.number ?? (entry.index + 1 || 1),
      before: info.before,
      conclusions: info.conclusions,
      css: 'poutside-cover-card',
      describe: api => content(api, proof, info, options),
    });
    if (!same(Array.from(rendered.after), info.after)) fail('图卡的雷空状态与重放不一致');
    if (!rendered.opts.letters.has(info.target)) fail('本步结论格没有单独字母');
    for (const item of info.premises) {
      if (item.ref.kind === 'clue' && !rendered.opts.clueBadges.has(item.ref.cell))
        fail('已用线索没有编号');
    }
    return { analysis: info, card: rendered, writer };
  }

  function render(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries) ? traceOrEntries :
      traceOrEntries?.step ? [traceOrEntries] : traceOrEntries?.steps || [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = entries.filter(entry => handles(entry?.step?.op)).map((entry, index) =>
      card(proof, entry, {
        ...options,
        number: options.number ?? (entry.index + 1 || index + 1),
        writer,
      }));
    const cards = items.map(item => item.card);
    return { writer, items, cards, html: writer.html(proof, cards), text: writer.text(cards) };
  }

  return Object.freeze({
    OP,
    handles,
    inspect,
    card,
    render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text,
  });
});
