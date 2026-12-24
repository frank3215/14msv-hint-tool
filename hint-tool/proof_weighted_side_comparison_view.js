/*
 * Human-readable cards for proof_weighted_side_comparison.js.
 *
 * The module only reads replay entries and authorized clues, then delegates
 * every drawing and state update to the shared proof writer.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_view.js'),
      require('./proof_weighted_side_comparison.js'), require('./proof_certificate.js'));
  else root.HintProofWeightedSideComparisonView = factory(root.HintEngine,
    root.HintProofView, root.HintProofWeightedSideComparison, root.HintProofCertificate);
})(typeof self !== 'undefined' ? self : this, function (E, View, Side, Certificate) {
  'use strict';

  const BANNED = /名额|容量|额度|份雷|配额|空位|雷位|联立后必然|反证|反设|假设|分类|枚举|矛盾/;
  const ARITHMETIC = /[=+÷×−≤≥]/;
  const sorted = cells => [...cells].sort((a, b) => a - b);
  const weightAt = (N, cell) => E.mineWeight(Math.floor(cell / N), cell % N, true);
  const groupName = (api, cells) => cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
  const join = (api, cells) => cells.length === 1 ? api.cell(cells[0]) : api.group(cells);
  const sameRef = (a, b) => !!a && !!b &&
    a.kind === b.kind && a.scope === b.scope && a.id === b.id;

  function handles(op) {
    return op === Side.OP_PARITY || op === Side.OP_FILL;
  }

  function clueSentence(api, ctx, info) {
    const badge = api.clue(info.cell);
    if (!info.knownMines.length) {
      return info.need === 0
        ? `${badge}的读数是 ${info.value}，未知邻格一格雷也不能有。`
        : `${badge}的读数是 ${info.value}，未知邻格还要计 ${info.need}。`;
    }
    const known = info.knownMines.map(cell => {
      const weight = weightAt(ctx.N, cell);
      return `${weight === 2 ? '染色' : ''}已知雷${api.cell(cell)}（计 ${weight}）`;
    }).join('、');
    return info.need === 0
      ? `${badge}的读数是 ${info.value}，眼前已有${known}，未知邻格一格雷也不能有。`
      : `${badge}的读数是 ${info.value}，眼前已有${known}，未知邻格还要计 ${info.need}。`;
  }

  function parityFact(api, cells, value) {
    if (cells.length === 1) return `${api.cell(cells[0])}${value ? '是雷' : '为空'}`;
    if (cells.length === 2) {
      return `${api.group(cells)}${value ? '一雷一空' : '同为空或同为雷'}`;
    }
    return `${api.group(cells)}有${value ? '奇' : '偶'}数颗雷`;
  }

  function parityCard(ctx, entry, number, writer, before) {
    const clues = entry.step.args?.clues;
    if (!Array.isArray(clues) || clues.length !== 2) return null;
    const basis = Side.analyzeParity(ctx, { st: before }, clues[0], clues[1]);
    if (!basis || !basis.exclusiveOrdinary.length) return null;
    const reserved = [];
    if (basis.commonOrdinary.length > 1)
      reserved.push({ cells: basis.commonOrdinary, color: 'shared' });
    if (basis.exclusiveOrdinary.length > 1)
      reserved.push({ cells: basis.exclusiveOrdinary, color: 'blue' });
    const card = writer.card({
      number,
      before: before.slice(),
      conclusions: [],
      reserved,
      css: 'pweighted pweighted-side-parity',
      describe: api => {
        const a = api.clue(basis.first.cell), b = api.clue(basis.second.cell);
        const commonOrd = join(api, basis.commonOrdinary);
        const firstOnly = basis.firstOnlyOrdinary.length
          ? join(api, basis.firstOnlyOrdinary) : '';
        const secondOnly = basis.secondOnlyOrdinary.length
          ? join(api, basis.secondOnlyOrdinary) : '';
        const fact = parityFact(api, basis.exclusiveOrdinary, basis.parity);
        const title = fact;
        const texts = [
          '在 [M] 规则下，染色格里的雷在线索中计 2，普通格里的雷计 1。染色雷总计偶数，线索的奇偶只由普通雷决定。',
        ];
        if (basis.first.knownMines.length || basis.second.knownMines.length)
          texts.push(`${clueSentence(api, ctx, basis.first)}${clueSentence(api, ctx, basis.second)}`);
        else texts.push(`${a}读数是 ${basis.first.value}，${b}读数是 ${basis.second.value}；两边普通雷数的奇偶${basis.parity ? '不同' : '相同'}。`);
        if (basis.commonOrdinary.length) {
          texts.push(`${a}和${b}共同看到的普通格${commonOrd}在两条线索里出现次数相同，比较时可以略去。`);
        }
        if (basis.exclusiveOrdinary.length === 1) {
          const only = basis.exclusiveOrdinary[0];
          const side = firstOnly ? `${a}独有的普通格` : `${b}独有的普通格`;
          texts.push(`去掉共同普通格后，只多出${side}${api.cell(only)}。两边普通雷数的奇偶${basis.parity ? '不同' : '相同'}，所以${api.cell(only)}${basis.parity ? '必为雷' : '必为空'}。`);
        } else if (basis.exclusiveOrdinary.length === 2 &&
            basis.firstOnlyOrdinary.length === 1 && basis.secondOnlyOrdinary.length === 1) {
          texts.push(`去掉共同普通格后，${a}独有的普通格是${firstOnly}，${b}独有的普通格是${secondOnly}；两格合起来是${api.group(basis.exclusiveOrdinary)}。两边普通雷数的奇偶${basis.parity ? '不同' : '相同'}，所以${api.group(basis.exclusiveOrdinary)}${basis.parity ? '一雷一空' : '同为空或同为雷'}。`);
        } else {
          texts.push(`去掉共同普通格后，两边独有的普通格合起来是${api.group(basis.exclusiveOrdinary)}，其中有${basis.parity ? '奇' : '偶'}数颗雷。`);
        }
        texts.push(`普通格相消的理由见${api.wiki('m-weighted-side-comparison', '两侧染色格，一边全雷、一边全空')}。`);
        return { title, text: texts };
      },
    });
    return { card, writer, basis };
  }

  function fillTitle(api, ctx, conclusions) {
    const ordered = conclusions.slice().sort((a, b) =>
      a.cell === ctx.target.cell ? -1 : b.cell === ctx.target.cell ? 1 : a.cell - b.cell);
    const target = ordered.find(item => item.cell === ctx.target.cell);
    if (!target) return api.conclusionTitle({ items: ordered });
    if (ordered.length === 1) return `${api.letter(target.cell)}${target.val ? '是雷' : '为空'}`;
    const targetText = `${api.letter(target.cell)}${target.val ? '是雷' : '为空'}`;
    const others = ordered.filter(item => item !== target);
    const allSame = others.every(item => item.val === target.val);
    const otherText = allSame
      ? `${api.group(others.map(item => item.cell))}${target.val ? '全为雷' : '全为空'}`
      : api.conclusionTitle({ items: others });
    return `${targetText}；${otherText}`;
  }

  function fillCard(ctx, entry, number, writer, before) {
    const clues = entry.step.args?.clues;
    if (!Array.isArray(clues) || clues.length !== 2) return null;
    const basis = Side.analyzeFill(ctx, { st: before }, clues[0], clues[1]);
    if (!basis) return null;
    const conclusions = (entry.step.claims || []).filter(claim =>
      claim.prop?.theory === 'bool').map(claim => ({
      cell: claim.prop.body.cell, val: claim.prop.body.val,
    }));
    if (!conclusions.length) return null;
    const reserved = [];
    if (basis.parityCells.length > 1) reserved.push({ cells: basis.parityCells, color: 'blue' });
    if (basis.common.length > 1) reserved.push({ cells: basis.common, color: 'shared' });
    if (basis.highColoured.length > 1) reserved.push({ cells: basis.highColoured, color: 'violet' });
    if (basis.lowColoured.length > 1) reserved.push({ cells: basis.lowColoured, color: 'orange' });
    const card = writer.card({
      number,
      before: before.slice(),
      conclusions,
      reserved,
      css: 'pweighted pweighted-side-fill',
      describe: api => {
        const title = fillTitle(api, ctx, conclusions);
        const highClue = api.clue(basis.high.cell), lowClue = api.clue(basis.low.cell);
        const highName = groupName(api, basis.highColoured);
        const lowName = groupName(api, basis.lowColoured);
        const highFill = basis.highColoured.length === 1
          ? `${highName}是雷也只计 ${basis.gap}`
          : `${highName}全部放雷也只计 ${basis.gap}`;
        const highMust = basis.highColoured.length === 1
          ? `${highName}必须是雷`
          : `${highName}必须全放雷`;
        const lowMust = basis.lowColoured.length === 1
          ? `${lowName}必须为空`
          : `${lowName}一格雷也不能有`;
        const texts = [];
        if (basis.high.knownMines.length || basis.low.knownMines.length)
          texts.push(`${clueSentence(api, ctx, basis.high)}${clueSentence(api, ctx, basis.low)}`);
        if (basis.common.length) {
          texts.push(`两条线索共同看到的未知格${join(api, basis.common)}，每一格在两边计法相同，可以一起略去。`);
        } else {
          texts.push('两条线索没有共同看到的未知格，可以直接比较各自独有的格子。');
        }
        if (basis.bothOrdinary) {
          const pair = join(api, basis.parityCells);
          texts.push(`前面已经知道${pair}同为空或同为雷，它们对两条线索的计法相同，也一并略去。`);
        } else if (basis.parityCells.length === 1) {
          const lone = api.cell(basis.parityCells[0]);
          texts.push(`前面已经知道${lone}为空，它不贡献雷数。`);
        }
        texts.push(`只看两边独有的染色格：${highClue}比${lowClue}多计 ${basis.gap}。${highFill}，正好是两条线索多出的读数，所以${highMust}，${lowMust}。`);
        texts.push(`因此${title}。`);
        texts.push(`两侧染色格定雷空的理由见${api.wiki('m-weighted-side-comparison', '两侧染色格，一边全雷、一边全空')}。`);
        return { title, text: texts };
      },
    });
    return { card, writer, basis };
  }

  function asEntries(input) {
    if (!input) return null;
    if (Array.isArray(input)) return input;
    if (Array.isArray(input.steps)) return input.steps;
    if (Array.isArray(input.trace?.steps)) return input.trace.steps;
    return input.step ? [input] : null;
  }

  function inspect(proof, traceOrEntries, options = {}) {
    const entries = asEntries(traceOrEntries);
    if (!proof || proof.version !== 2 || proof.multi !== true || !entries?.length) return null;
    const ctx = { ...proof, adj: proof.adj };
    const writer = options.writer || View.createProofWriter(proof);
    const cards = [];
    const facts = [];
    // A per-step hook may receive only the fill entry. Recover its preceding
    // facts from public replay, rather than trusting submitted premise values.
    if (entries.length === 1 && entries[0]?.step?.premises?.length) {
      const checked = Certificate?.verifyProof(proof);
      if (!checked?.ok) return null;
      let found = false;
      function prefix(trace) {
        for (const entry of trace.steps || []) {
          if (entry.scope === entries[0].scope && entry.index === entries[0].index) {
            if (JSON.stringify(entry.step) === JSON.stringify(entries[0].step)) found = true;
            return found;
          }
          if (entry.scope === entries[0].scope) {
            for (const claim of entry.step.claims || [])
              facts.push({ kind: 'prop', scope: entry.scope, id: claim.id, content: claim.prop });
          }
          for (const child of entry.children || [])
            if (prefix(child)) return true;
        }
        return false;
      }
      if (!prefix(checked.trace)) return null;
    }
    for (let index = 0; index < entries.length; index++) {
      const entry = entries[index];
      if (!entry?.step || !handles(entry.step.op) || entry.step.kind !== 'operator') return null;
      const before = Array.from(entry.before || []);
      if (before.length !== proof.N * proof.N) return null;
      const rawPremises = entry.step.premises || [];
      const resolvedPremises = entry.premises || [];
      if (rawPremises.length !== resolvedPremises.length ||
          rawPremises.some((ref, position) => !sameRef(ref, resolvedPremises[position]?.ref)))
        return null;
      const snapshot = { st: before, facts: facts.slice(), scope: entry.scope, version: 2 };
      const checked = entry.step.op === Side.OP_PARITY
        ? Side.checkParity(ctx, snapshot, {
          step: entry.step, claims: entry.step.claims || [], premises: resolvedPremises,
        })
        : Side.checkFill(ctx, snapshot, {
          step: entry.step, claims: entry.step.claims || [], premises: resolvedPremises,
        });
      if (!checked) return null;
      const result = entry.step.op === Side.OP_PARITY
        ? parityCard(ctx, entry, (options.number || 1) + index, writer, before)
        : fillCard(ctx, entry, (options.number || 1) + index, writer, before);
      if (!result) return null;
      result.card.before = entry.before.slice();
      result.card.scope = entry.scope;
      result.card.role = index === entries.length - 1 ? 'derive-end' : 'derive';
      cards.push(result.card);
      for (const claim of entry.step.claims || [])
        facts.push({ kind: 'prop', scope: entry.scope, id: claim.id, content: claim.prop });
    }
    return { writer, cards };
  }

  function render(proof, traceOrEntries, options = {}) {
    const checked = inspect(proof, traceOrEntries, options);
    if (!checked) return null;
    const cards = checked.cards.map((card, index) => ({
      ...card, number: Number.isInteger(options.number) ? options.number + index : card.number,
    }));
    const text = checked.writer.text(cards);
    const html = checked.writer.html(proof, cards);
    return { writer: checked.writer, cards, html, text };
  }

  function assertPlain(rendered, proof) {
    if (!rendered?.cards?.length) throw new Error('缺少可读证明卡');
    for (const card of rendered.cards) {
      const title = card.title.replace(/<[^>]*>/g, '');
      const text = String(card.text || '').replace(/<[^>]*>/g, '');
      if (/[?？]/.test(title))
        throw new Error('事实标题不能写成问句');
      if (BANNED.test(title) || BANNED.test(text) || /若|如果|搜索/.test(text))
        throw new Error('证明卡含有抽象计数术语或非直接说明');
      if (ARITHMETIC.test(title) || ARITHMETIC.test(text))
        throw new Error('证明卡不能写成算式');
      if (/undefined|NaN|\u0001|\u0002/.test(title + text + String(card.after)))
        throw new Error('证明卡含未解析引用或无效值');
      if (proof?.target && card.references?.singles?.includes(proof.target.cell) &&
          card.opts?.letters?.get(proof.target.cell) !== 'A')
        throw new Error('目标格必须显示为 A');
      for (const group of card.references?.groups || []) {
        if (group.length > 1 && !group.every(cell => card.opts?.regionColors?.has(cell)))
          throw new Error('多格结论或比较组必须整组染色');
      }
      for (const clue of card.references?.clues || []) {
        if (!card.opts?.clueBadges?.has(clue))
          throw new Error('引用线索必须显示序号');
      }
    }
  }

  return Object.freeze({
    handles, inspect, render, assertPlain, clueSentence,
  });
});
