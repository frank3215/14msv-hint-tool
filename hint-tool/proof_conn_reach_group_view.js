/*
 * Checked single-connector cards for a two-mine-limited group.
 *
 * The view independently recomputes the relaxed graph, its known-mine
 * components, and the intersection of the target's G-neighbours with every
 * component's G-boundary. The card shows those sets directly and never lists
 * mine pairs or runs a search per candidate partner.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_conn_reach_group.js'), require('./proof_view.js'));
  else root.HintProofConnReachGroupView = factory(root.HintProofConnReachGroup, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Reach, View) {
  'use strict';

  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const fail = text => { throw new Error('单格连接者上界图卡：' + text); };
  const adjacent = (N, a, b) => Math.max(
    Math.abs(Math.floor(a / N) - Math.floor(b / N)),
    Math.abs(a % N - b % N)) === 1;

  function neighbors(N, cell) {
    const n = N * N, row = Math.floor(cell / N), col = cell % N, out = [];
    for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = row + dr, c = col + dc;
      if (r < 0 || r >= N || c < 0 || c >= N) continue;
      const next = r * N + c;
      if (next >= 0 && next < n) out.push(next);
    }
    return out;
  }

  function handles(op) {
    return op === Reach.OPERATOR;
  }

  function relaxedComponents(N, open) {
    const seen = new Set(), result = [];
    for (const start of [...open].sort((a, b) => a - b)) {
      if (seen.has(start)) continue;
      const part = [], queue = [start];
      seen.add(start);
      for (let at = 0; at < queue.length; at++) {
        const cell = queue[at];
        part.push(cell);
        for (const next of neighbors(N, cell)) {
          if (!open.has(next) || seen.has(next)) continue;
          seen.add(next);
          queue.push(next);
        }
      }
      result.push(part.sort((a, b) => a - b));
    }
    return result;
  }

  function validateBoard(proof, before) {
    const N = proof?.N;
    if (!Number.isSafeInteger(N) || N < 1 || !Array.isArray(proof.rows) ||
        proof.rows.length !== N || proof.rows.some(row => typeof row !== 'string' || row.length !== N) ||
        !Array.isArray(before) || before.length !== N * N ||
        before.some(value => value !== -1 && value !== 0 && value !== 1))
      fail('缺少盘面或重放前状态');
    for (let cell = 0; cell < before.length; cell++) {
      const ch = proof.rows[Math.floor(cell / N)][cell % N];
      if (ch !== '.' && ch !== 'F' && ch !== '?' && !/^[0-9A-Z]$/.test(ch)) fail('盘面字符无效');
      const known = ch === 'F' ? 1 : ch === '?' || /^[0-9A-Z]$/.test(ch) ? 0 : null;
      if (known !== null && before[cell] !== known) fail('重放前状态改变了盘面已知事实');
    }
  }

  function analyze(proof, before, fact, target) {
    const N = proof.N;
    const knownInGroup = fact.cells.filter(cell => before[cell] === 1).length;
    const group = fact.cells.filter(cell => before[cell] === -1).sort((a, b) => a - b);
    const groupSet = new Set(group);
    const budget = fact.value - knownInGroup;
    const upper = fact.side === 'max' ? Math.min(budget, group.length) : budget;
    const otherAllowance = upper - 1;
    const knownMines = before.flatMap((value, cell) => value === 1 ? [cell] : []);
    const open = new Set(before.flatMap((value, cell) =>
      value === 1 || value === -1 && !groupSet.has(cell) ? [cell] : []));
    const openNeighbors = neighbors(N, target).filter(cell => open.has(cell));
    const blocks = relaxedComponents(N, open)
      .filter(part => part.some(cell => before[cell] === 1));
    const near = group.filter(cell => cell !== target && adjacent(N, target, cell));
    const touchesAll = new Set(group.filter(cell => cell !== target));
    for (const block of blocks) {
      const touches = new Set();
      for (const cell of group) {
        if (cell === target) continue;
        if (block.some(other => adjacent(N, cell, other))) touches.add(cell);
      }
      for (const cell of [...touchesAll]) if (!touches.has(cell)) touchesAll.delete(cell);
      if (!touchesAll.size) break;
    }
    const commonCells = [...touchesAll].sort((a, b) => a - b);
    const connectors = otherAllowance >= 1
      ? near.filter(cell => touchesAll.has(cell)) : [];
    return {
      group,
      knownInGroup,
      budget,
      upper,
      otherAllowance,
      knownMines,
      open,
      openNeighbors,
      blocks,
      near,
      common: commonCells,
      connectors,
    };
  }

  function inspect(proof, entry) {
    if (!handles(entry?.step?.op)) return null;
    validateBoard(proof, entry.before);
    const ctx = { ...proof, conn: proof.conn === true };
    const snapshot = { st: entry.before.slice(), facts: [], scope: entry.scope, version: 2 };
    const checked = Reach.check(ctx, snapshot, {
      step: entry.step,
      claims: entry.step.claims,
      premises: entry.premises || [],
    });
    if (!checked) fail('前提、单格连接交集或逐格结论未通过独立重算');
    if (entry.reads !== undefined) {
      const expected = checked.reads.slice().sort((a, b) => a.cell - b.cell);
      const actual = entry.reads.slice().sort((a, b) => a.cell - b.cell);
      if (!same(actual, expected)) fail('读取记录与独立重算不一致');
    }
    const fact = entry.premises?.[0]?.fact;
    const conclusion = entry.step.claims?.[0]?.prop?.body;
    if (!fact || !conclusion || conclusion.val !== 0) fail('缺少格组上界或空结论');
    const target = conclusion.cell;
    const after = entry.before.slice();
    after[target] = 0;
    if (!Array.isArray(entry.after) || !same(Array.from(entry.after), after))
      fail('重放后状态与目标为空不一致');
    const analysis = analyze(proof, entry.before, fact, target);
    if (analysis.openNeighbors.length || !analysis.blocks.length ||
        analysis.upper < 1 || analysis.upper > 2 || analysis.connectors.length)
      fail('单格连接交集重算与独立结论不一致');
    return {
      fact,
      target,
      before: entry.before.slice(),
      after,
      conclusions: [conclusion],
      ...analysis,
    };
  }

  function rawCount(entry) {
    const step = entry?.step;
    if (step?.bound) return step.bound;
    const body = step?.claims?.[0]?.prop?.body;
    return step?.claims?.[0]?.prop?.theory === 'count' ? body : null;
  }

  function clueNeighbors(proof, before, clueCell) {
    const cells = [], flags = [];
    for (let cell = 0; cell < before.length; cell++) {
      if (!adjacent(proof.N, clueCell, cell)) continue;
      if (before[cell] === -1) cells.push(cell);
      else if (before[cell] === 1) flags.push(cell);
    }
    return { cells: cells.sort((a, b) => a - b), flags: flags.sort((a, b) => a - b) };
  }

  function countPremises(proof, entries, linkEntry) {
    const targetFact = linkEntry.premises?.[0]?.fact;
    const ref = linkEntry.premises?.[0]?.ref;
    const creator = entries.find(entry => entry.scope === (ref?.scope ?? linkEntry.scope) &&
      entry.index < linkEntry.index &&
      (entry.facts || []).some(fact => fact.kind === ref?.kind && fact.id === ref.id));
    if (!creator || !same(rawCount(creator), targetFact))
      fail('找不到当前作用域中生成该格组的实际步骤');
    const before = creator.before;
    validateBoard(proof, before);
    const flags = before.flatMap((value, cell) => value === 1 ? [cell] : []);
    const type = creator.step?.rule?.type || creator.step?.op;
    const premises = creator.premises || [];
    if ((type === 'source' || type === 'count.source') &&
        premises.length === 1 && premises[0].ref.kind === 'total' &&
        same(premises[0].fact, targetFact) && Number.isInteger(proof.total) &&
        targetFact.value === proof.total - flags.length &&
        same(targetFact.cells, before.flatMap((value, cell) => value === -1 ? [cell] : [])))
      return { creator, before, outer: targetFact, flags, totalOnly: true };
    if (type !== 'remainder' && type !== 'count.remainder')
      fail('当前计数来源不属于本视图可解释的总雷数或余组');
    const base = premises.find(entry => {
      const fact = entry.fact;
      return fact?.side === 'exact' && Number.isInteger(proof.total) &&
        fact.cells.length === before.filter(value => value === -1).length &&
        fact.cells.every(cell => before[cell] === -1) &&
        fact.value === proof.total - flags.length;
    });
    if (!base) fail('找不到全盘未知格的来源计数');
    let clueInfo = null;
    for (const part of premises) {
      const fact = part.fact;
      if (!fact || fact.side !== 'exact' || same(fact, base.fact)) continue;
      for (const clue of proof.clues || []) {
        const near = clueNeighbors(proof, before, clue.cell);
        if (same(near.cells, fact.cells) && clue.value - near.flags.length === fact.value) {
          clueInfo = { clue, part: fact, near };
          break;
        }
      }
      if (clueInfo) break;
    }
    if (!clueInfo) fail('找不到与未知邻格对应的证据线索');
    return {
      creator,
      before,
      base: base.fact,
      part: clueInfo.part,
      outer: targetFact,
      clue: clueInfo.clue,
      clueFlags: clueInfo.near.flags,
      flags,
    };
  }

  function countTitle(api, fact) {
    const word = fact.value === 1 ? '一' : fact.value === 2 ? '两' : String(fact.value);
    return `${api.group(fact.cells)}${fact.side === 'max' ? '至多有' : '恰有'}${word}颗雷`;
  }

  function countText(api, proof, info, target) {
    if (info.totalOnly) return [
      `盘面共有 ${proof.total} 颗雷，目前已确定 ${info.flags.length} 颗雷。` +
      `剩下的未知格${api.group(info.outer.cells)}恰有 ${info.outer.value} 颗雷，${api.letter(target)}在这组中。`,
    ];
    const remainder = info.outer.value;
    const inner = api.group(info.part.cells);
    const outer = api.group(info.outer.cells);
    const clue = api.clue(info.clue.cell);
    const targetName = api.letter(target);
    return [
      `盘面共有 ${proof.total} 颗雷，目前已确定 ${info.flags.length} 颗雷，所以全部未知格共还要放 ${info.base.value} 颗雷；${targetName}也在这里面。`,
      `${clue}的读数是 ${info.clue.value}，周围已有 ${info.clueFlags.length} 颗已确定的雷，因此它的未知邻格${inner}恰有 ${info.part.value} 颗雷。`,
      `${inner}数完后，剩下的${outer}恰有 ${remainder} 颗雷。`,
    ];
  }

  function linkDescription(api, info) {
    const targetName = api.letter(info.target);
    const blockNames = info.blocks.map(block => api.group(block));
    const wiki = api.wiki('c-single-connector', '一格须兼顾全部连接');
    const lines = [
      `[C] 要求所有雷连成一片。暂时允许上一步含${targetName}的格组以外的未知格都能经过，` +
      `让雷路有尽量多的选择。这时包含已知雷的可经过区域有 ${blockNames.length} 片：${blockNames.join('、')}；` +
      `各片中的已知雷都必须接入同一片雷区。`,
    ];
    if (info.openNeighbors.length) fail('目标仍邻接放宽图中的格，不能使用本卡');
    if (info.otherAllowance === 0) {
      lines.push(
        `${targetName}在该格组外没有可通行邻格；该格组中至多能放 ${info.upper} 颗未知雷，` +
        `除${targetName}外没有同组雷格能把${targetName}接到全部已知雷，所以${targetName}必为空。`);
      return lines;
    }
    const nearText = info.near.length
      ? `该格组中与${targetName}相邻的可选格是${api.group(info.near)}。`
      : `${targetName}没有同组邻格。`;
    const commonText = info.common.length
      ? `同时挨着每一片雷区的可选格是${api.group(info.common)}。`
      : '没有一格能同时挨着这些雷区。';
    lines.push(
      `${targetName}在该格组外没有可通行邻格；该格组中至多能放 ${info.upper} 颗未知雷。` +
      `按「${wiki}」，${targetName}要接入全部已知雷，除${targetName}外最多只剩一个同组雷格；` +
      `这一格必须同时挨着${targetName}和上面的每一片区域。`,
      nearText + commonText,
      `两组没有共同格，没有一格能同时接住${targetName}和全部已知雷，所以${targetName}必为空。`);
    return lines;
  }

  function card(proof, entry, options = {}) {
    const info = inspect(proof, entry);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const number = Number.isInteger(options.number) ? options.number :
      Number.isInteger(entry.index) ? entry.index + 1 : 1;
    const rendered = writer.card({
      number,
      before: info.before.slice(),
      conclusions: info.conclusions,
      css: 'punified-card pconn-reach-group',
      describe: api => ({
        title: `${api.letter(info.target)}为空`,
        text: linkDescription(api, info),
      }),
    });
    if (!rendered.opts.letters.has(info.target)) fail('目标格没有单格字母');
    for (const block of info.blocks) {
      if (block.length > 1 && !block.every(cell => rendered.opts.regionColors.has(cell)))
        fail('已知雷放宽块没有完整着色');
    }
    const displayed = info.otherAllowance >= 1 ? [info.near, info.common] : [];
    for (const group of displayed) {
      if (group.length > 1 && !group.every(cell => rendered.opts.regionColors.has(cell)))
        fail('交集格组没有完整着色');
      if (group.length === 1 && !rendered.opts.letters.has(group[0]))
        fail('交集单格没有字母标记');
    }
    if (!same(rendered.after, info.after)) fail('图卡结论状态与重放不一致');
    rendered.before = info.before.slice();
    rendered.scope = entry.scope;
    rendered.role = 'step';
    return { analysis: info, card: rendered, writer };
  }

  function countCard(proof, entries, linkEntry, number, writer) {
    const info = inspect(proof, linkEntry);
    const premises = countPremises(proof, entries, linkEntry);
    const rendered = writer.card({
      number,
      before: premises.before.slice(),
      conclusions: [],
      css: 'punified-card premainder pconn-reach-count',
      describe: api => ({
        title: countTitle(api, premises.outer),
        text: countText(api, proof, premises, info.target),
      }),
    });
    if (!premises.totalOnly && !rendered.references.clues.includes(premises.clue.cell))
      fail('计数卡没有使用证据线索序号');
    for (const group of [premises.part?.cells, premises.outer.cells].filter(Boolean)) {
      if (group.length > 1 && !group.every(cell => rendered.opts.regionColors.has(cell)))
        fail('计数卡格组没有完整着色');
    }
    rendered.before = premises.before.slice();
    rendered.scope = premises.creator.scope;
    rendered.role = 'step';
    rendered.countConclusion = structuredClone(premises.outer);
    return { analysis: premises, card: rendered };
  }

  function preparationCard(proof, entry, number, writer) {
    validateBoard(proof, entry.before);
    const rule = entry.step.rule;
    if (entry.step.kind !== 'derive' || rule?.type !== 'clue-unit')
      fail('先行定格步骤不属于本视图支持的线索定格');
    const clue = (proof.clues || []).find(item =>
      item.cell === rule.clue?.cell && item.value === rule.clue?.value);
    if (!clue) fail('先行定格没有授权线索');
    const near = clueNeighbors(proof, entry.before, clue.cell);
    const conclusions = entry.step.conclusions || [];
    if (!conclusions.length || !same(conclusions.map(item => item.cell).sort((a,b)=>a-b), near.cells) ||
        !conclusions.every(item => item.val === 1) ||
        clue.value - near.flags.length !== near.cells.length)
      fail('先行线索没有推出全部未知邻格为雷');
    const rendered = writer.card({
      number, before: entry.before.slice(), conclusions,
      describe: api => ({
        title: `${api.group(near.cells)}全是雷`,
        text: `${api.clue(clue.cell)}周围已有 ${near.flags.length} 颗已确定的雷，还要 ${near.cells.length} 颗雷。` +
          `未知邻格只有${api.group(near.cells)}这 ${near.cells.length} 格，所以这些格全是雷。`,
      }),
    });
    if (!same(rendered.after, Array.from(entry.after))) fail('先行图卡状态与重放不符');
    rendered.before = entry.before.slice();
    rendered.scope = entry.scope;
    rendered.role = 'step';
    return rendered;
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
    let nextNumber = Number.isInteger(options.number) ? options.number : 1;
    const items = [];
    for (const entry of entries) {
      if (!entry?.step || !handles(entry.step.op)) continue;
      if (!items.length) {
        const countInfo = countPremises(proof, entries, entry);
        for (const prepare of entries.filter(item => item.scope === countInfo.creator.scope &&
            item.index < countInfo.creator.index &&
            (item.step.conclusions || []).some(out => item.before[out.cell] !== out.val))) {
          const number = nextNumber++;
          items.push({
            number, kind: 'preparation', entry: prepare,
            card: preparationCard(proof, prepare, number, writer),
          });
        }
        const firstNumber = nextNumber++;
        const count = countCard(proof, entries, entry, firstNumber, writer);
        items.push({
          number: firstNumber,
          kind: 'count',
          analysis: count.analysis,
          entry: count.analysis.creator,
          card: count.card,
        });
      }
      const number = nextNumber++;
      const built = card(proof, entry, { ...options, number, writer });
      items.push({
        number,
        kind: 'connector',
        op: Reach.OPERATOR,
        analysis: built.analysis,
        entry,
        card: built.card,
      });
    }
    for (const item of items) {
      item.html = writer.html(proof, [item.card], options.assumedCells || []);
      item.text = writer.text([item.card]);
    }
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

  function html(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.html : '';
  }

  function text(proof, traceOrEntry, options = {}) {
    const rendered = render(proof, traceOrEntry, options);
    return rendered ? rendered.text : '';
  }

  return {
    handles,
    inspect,
    analyze,
    card,
    renderStep,
    renderTrace,
    render,
    html,
    text,
  };
});
