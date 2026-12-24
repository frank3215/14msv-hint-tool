/* Independent readable B parity view. Only real public replay facts enter;
 * shared render dispatch and Wiki registration remain the parent's work.
 */
(function(root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_view.js'),
      require('./proof_balance_count_view.js'), require('./proof_balance_count_source.js'),
      require('./proof_core.js'));
  else root.HintProofBalanceParityView = factory(root.HintProofView,
    root.HintProofBalanceCountView, root.HintProofBalanceCountSource, root.HintProofCore);
})(typeof self !== 'undefined' ? self : this, function(View, Reader, Source, Core) {
  'use strict';
  const same = (a, b) => a.length === b.length && a.every((c, i) => c === b[i]);
  const sorted = a => a.slice().sort((a, b) => a - b);
  const is = (r, op, theory) => r?.entry.step.op === op && r.prop.theory === theory;
  const stable = x => x && typeof x === 'object' ? Array.isArray(x) ?
    '[' + x.map(stable).join(',') + ']' : '{' + Object.keys(x).sort()
      .map(k => JSON.stringify(k) + ':' + stable(x[k])).join(',') + '}' : JSON.stringify(x);
  const object = x => !!x && typeof x === 'object' && !Array.isArray(x);
  const fields = (x, keys) => object(x) && Object.keys(x).every(k => keys.includes(k));
  const empty = x => Array.isArray(x) && x.length === 0;
  const noChildren = x => x === undefined || empty(x);
  const mixed = ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e', 'snake',
    'domino', 'quad', 'triple', 'conn', 'outside'];
  const ops = new Set(['count.source', Source.OP, 'group-parity.combine',
    'group-parity.tight', 'count.compare', 'n.difference-upper-bound',
    'count.remainder', 'count.fill']);
  const claimTheory = op => op === 'group-parity.combine' ? 'group-parity' :
    op === Source.OP || op === 'count.compare' ? 'color-difference' :
      op === 'count.fill' ? 'bool' : 'count';
  const proofKeys = ['version', 'N', 'rows', 'facts', 'clues', 'target', 'root', 'mode',
    'balance', 'total', ...mixed, 'coloring', 'reach', 'stats', 'verified', 'verifyErrors'];
  const traceKeys = ['scope', 'version', 'before', 'assumed', 'after', 'imports',
    'assumptions', 'steps', 'finish', 'status', 'target', 'children'];
  const entryKeys = ['index', 'step', 'scope', 'version', 'before', 'after', 'premises',
    'reads', 'refs', 'facts', 'provider', 'variant', 'trust', 'children'];
  const vector = (x, n) => Array.isArray(x) && x.length === n &&
    x.every(v => [-1, 0, 1].includes(v));
  const goal = x => fields(x, ['type']) && x.type === 'goal';

  // This view requires the whole direct certificate and the whole successful
  // public replay. Reader.readReplay deliberately also accepts fragments and
  // arrays; those inputs are not sufficient at this presentation boundary.
  function completeReplay(proof, trace) {
    if (!fields(proof, proofKeys) || proof.version !== 2 || proof.mode !== 'direct' ||
        proof.balance !== true || proof.total != null ||
        mixed.some(k => proof[k] !== undefined && proof[k] !== false) ||
        proof.coloring !== undefined && proof.coloring !== 'checker' ||
        proof.reach !== undefined || proof.verified === false ||
        proof.verifyErrors !== undefined && !empty(proof.verifyErrors) ||
        !Core.validRows(proof.N, proof.rows) ||
        !Core.validTarget(proof.target, proof.N * proof.N)) return null;
    const n = proof.N * proof.N, root = proof.root;
    if (!vector(proof.facts, n) ||
        !same(proof.facts, Array.from(Core.parseRows(proof.N, proof.rows))) ||
        proof.facts[proof.target.cell] !== -1 ||
        !Array.isArray(proof.clues) ||
        proof.clues.some(q => !fields(q, ['cell', 'value'])) ||
        Core.clueEvidenceError(proof.N, proof.rows, proof.facts, proof.clues,
          false, false, false, false, false, {}) !== null ||
        !fields(root, ['scope', 'direct', 'imports', 'assumptions', 'steps', 'finish']) ||
        root.scope !== 'root' || root.direct !== true || !empty(root.imports) ||
        !empty(root.assumptions) || !goal(root.finish) ||
        !Array.isArray(root.steps) || !root.steps.length ||
        !fields(trace, traceKeys) || trace.scope !== root.scope || trace.version !== 2 ||
        trace.status !== 'proved' || !empty(trace.imports) || !empty(trace.assumptions) ||
        !noChildren(trace.children) || !goal(trace.finish) ||
        stable(trace.target) !== stable(proof.target) ||
        !vector(trace.before, n) || !vector(trace.assumed, n) || !vector(trace.after, n) ||
        !same(trace.before, proof.facts) || !same(trace.assumed, trace.before) ||
        !Array.isArray(trace.steps) || trace.steps.length !== root.steps.length) return null;
    let before = trace.before;
    for (let i = 0; i < root.steps.length; i++) {
      const step = root.steps[i], entry = trace.steps[i];
      if (!fields(step, ['kind', 'op', 'args', 'premises', 'claims', 'children']) ||
          step.kind !== 'operator' || !ops.has(step.op) || !object(step.args) ||
          !empty(step.children) || !Array.isArray(step.premises) ||
          !Array.isArray(step.claims) || step.claims.length !== 1 ||
          !fields(entry, entryKeys) || entry.index !== i || entry.scope !== root.scope ||
          entry.version !== 2 || stable(entry.step) !== stable(step) ||
          !empty(entry.children) || !vector(entry.before, n) || !vector(entry.after, n) ||
          !same(entry.before, before) || !Array.isArray(entry.premises) ||
          entry.premises.length !== step.premises.length ||
          !entry.premises.every((p, j) => stable(p.ref) === stable(step.premises[j])) ||
          !Array.isArray(entry.facts) || entry.facts.length !== step.claims.length) return null;
      const after = before.slice();
      for (const c of step.claims) {
        if (!fields(c, ['id', 'prop']) || !Number.isSafeInteger(c.id) || c.id < 1 ||
            !fields(c.prop, ['theory', 'body']) || c.prop.theory !== claimTheory(step.op) ||
            !object(c.prop.body) ||
            !entry.facts.some(f => f.kind === 'prop' && f.scope === root.scope &&
              f.id === c.id && stable(f.content) === stable(c.prop))) return null;
        if (c.prop.theory === 'bool') {
          const b = c.prop.body;
          if (!fields(b, ['cell', 'val']) || !Number.isInteger(b.cell) ||
              b.cell < 0 || b.cell >= n || ![0, 1].includes(b.val) ||
              after[b.cell] !== -1 && after[b.cell] !== b.val) return null;
          after[b.cell] = b.val;
        }
      }
      if (!same(after, entry.after)) return null;
      before = entry.after;
    }
    if (!same(before, trace.after) || trace.after[proof.target.cell] !== proof.target.value)
      return null;
    return Reader.readReplay(proof, trace);
  }
  function analyze(proof, trace) {
    try {
      const replay = completeReplay(proof, trace);
      return replay ? analyzeReplay(proof, replay) : null;
    } catch (_) { return null; }
  }
  function analyzeReplay(proof, replay) {
    const { target } = proof;
    if (target.value !== 1) return null;
    const fill = replay.records.find(r => is(r, 'count.fill', 'bool') &&
      r.prop.body.cell === target.cell && r.prop.body.val === 1);
    const remainder = fill?.premises.find(r => is(r, 'count.remainder', 'count'));
    const source = remainder?.premises.find(r => is(r, 'count.source', 'count') &&
      r.prop.body.side === 'exact');
    const upper = remainder?.premises.find(r => is(r, 'n.difference-upper-bound', 'count'));
    const difference = upper?.premises.find(r => is(r, 'count.compare', 'color-difference'));
    const line = difference?.premises.find(r => is(r, Source.OP, 'color-difference'));
    const tight = difference?.premises.find(r => is(r, 'group-parity.tight', 'count'));
    const parity = tight?.premises.find(r => is(r, 'group-parity.combine', 'group-parity'));
    if (!source || !line || !tight || !parity ||
        !parity.premises.includes(source) || !parity.premises.includes(line)) return null;
    const b = source.prop.body, H = tight.prop.body.cells;
    const G = b.cells.filter(c => c !== target.cell);
    if (!b.cells.includes(target.cell) || !G.length || H.length !== 2 ||
        tight.prop.body.side !== 'exact' || tight.prop.body.value !== 1 ||
        parity.prop.body.value !== 1 || !same(parity.prop.body.cells, H) ||
        !same(upper.prop.body.cells, G) || upper.prop.body.side !== 'max') return null;
    const args = line.entry.step.args;
    if (args.a.kind !== args.b.kind || args.a.index === args.b.index) return null;
    const lines = [args.a, args.b].map(q => Source.lineCells(proof.N, q.kind, q.index));
    const targetLine = lines.find(cells => cells.includes(target.cell));
    const otherLine = lines.find(cells => !cells.includes(target.cell));
    const targetLineRef = { ...[args.a, args.b][lines.indexOf(targetLine)] };
    const otherLineRef = { ...[args.a, args.b][lines.indexOf(otherLine)] };
    const before = line.entry.before;
    if (!targetLine || !otherLine || targetLine.filter(c => before[c] === -1).length !== 1 ||
        otherLine.some(c => before[c] === 1) ||
        !same(otherLine.filter(c => before[c] === -1), sorted([...G, ...H]))) return null;
    const flags = targetLine.filter(c => before[c] === 1);
    const f = flags.length;
    if (!f || b.value !== f + 1 || upper.prop.body.value !== f) return null;
    const d = difference.prop.body;
    const directed = same(d.positive, G) && same(d.negative, [target.cell]) ? d.value :
      same(d.negative, G) && same(d.positive, [target.cell]) ? -d.value : null;
    if (directed !== f - 1) return null;
    const authorized = source.entry.step.premises.find(p => p.kind === 'clue');
    const clue = proof.clues.find(c => c.cell === authorized?.cell &&
      (authorized.value === undefined || c.value === authorized.value));
    if (!clue) return null;
    const ordered = [source, line, parity, tight, difference, upper, remainder, fill];
    if (new Set(ordered.map(r => r.entry)).size !== replay.entries.length) return null;
    return { ...replay, target, G, H, flags, f, clue, source, line, parity, tight,
      difference, upper, remainder, fill, targetLine: targetLineRef, otherLine: otherLineRef,
      countedMines: [...flags.map(() => ({ source: 'flag', symbol: '⚑' })),
        ...Array.from({ length: b.value }, () => ({ source: 'clue', symbol: '💣' }))],
      axis: args.a.kind === 'row' ? '横行' : '竖列' };
  }
  // A quantity illustration only: none of these symbols assign a board cell.
  function countedFigure(a, flagLine, clue, A, blue) {
    const pairs = [];
    for (let i = 0; i < a.countedMines.length; i += 2) {
      const part = a.countedMines.slice(i, i + 2), lone = part.length === 1;
      const symbols = part.map(m => `<span class="b-counted-mine" data-source="${m.source}" ` +
        `style="color:${m.source === 'flag' ? '#63d890' : '#ffff99'}">${m.symbol}</span>`).join(' ');
      pairs.push(`<span class="b-counted-pair${lone ? ' b-counted-lone' : ''}" ` +
        `style="display:inline-block;border:1px ${lone ? 'dashed #ffcf4d' : 'solid #77808c'};` +
        `border-radius:5px;padding:2px 4px;white-space:nowrap">（${symbols}）</span>`);
    }
    return `<div class="b-counted-figure" style="max-width:230px;margin-top:8px;line-height:1.6;font-size:12px">` +
      `<b>已数出的雷</b><br><div style="display:flex;flex-wrap:wrap;gap:6px;align-items:center;margin:4px 0;font-size:17px">` +
      pairs.join(' ') + `</div>⚑：${flagLine}的旗。<br>` +
      `💣：${clue}在${A}与${blue}中数出的雷。<br>` +
      `只表示数量，不标雷的位置。</div>`;
  }
  function render(proof, trace, options = {}) {
    const a = analyze(proof, trace);
    if (!a) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const { G, H, f, target } = a;
    const definitions = [
      {
        records: [a.source, a.line, a.parity, a.tight], last: a.tight,
        describe(api) {
          const blue = api.group(G), ends = api.group(H), A = api.letter(target.cell);
          const flagLine = api.boardLine(a.targetLine), otherLine = api.boardLine(a.otherLine);
          const clue = api.clue(a.clue.cell);
          return { title: `${ends}恰有1颗雷`, text: [
            `${flagLine}只有旗与${A}能是雷；${otherLine}只有${blue}与${ends}能是雷。` +
              `其他已知空格不计雷。[B]使两条${a.axis}雷数相同，合起来必是偶数颗雷。`,
            `${clue}在${A}与${blue}中数出${a.source.prop.body.value}颗雷，` +
              `这些格与${flagLine}的旗互不重叠。图下把已数出的雷逐两颗分组，末尾还单独一颗。`,
            `还没数到的只有${ends}，因此${ends}也须有奇数颗雷。` +
              `${ends}只有两格，所以恰有1颗雷。这就是` +
              `${api.wiki('b-paired-lines-parity', '两条同雷数的线，剩下两格恰有一颗雷')}。`,
          ], figureCaption: countedFigure(a, flagLine, clue, A, blue) };
        },
      },
      {
        records: [a.difference], last: a.difference,
        describe(api) {
          const blue = api.group(G), ends = api.group(H), A = api.letter(target.cell);
          const title = f === 1 ? `${blue}与${A}雷数相同` : `${blue}比${A}多${f - 1}颗雷`;
          return { title, text: [
            `有${A}的${a.axis}由${f}颗旗雷与${A}组成；另一条${a.axis}由${blue}与${ends}组成。`,
            `${ends}恰有1颗雷。两条${a.axis}雷数相同，双方各去掉1颗雷后，` +
              (f === 1 ? `剩下${blue}与${A}的雷数相同。` :
                `${blue}的雷数就与${A}加上余下${f - 1}颗旗雷相同。`),
          ] };
        },
      },
      {
        records: [a.upper, a.remainder, a.fill], last: a.fill,
        describe(api) {
          const blue = api.group(G), A = api.letter(target.cell);
          return { title: `${A}是雷`, text: [
            `${A}只有一格，至多有1颗雷。` +
              (f === 1 ? `前一步说明${blue}与${A}雷数相同，所以${blue}至多有1颗雷。` :
                `前一步说明${blue}比${A}多${f - 1}颗雷，所以${blue}至多有${f}颗雷。`),
            `${api.clue(a.clue.cell)}看到${A}与${blue}合起来还要${f + 1}颗雷。` +
              `${blue}至多有${f}颗雷，余下的1颗雷只能在${A}，因此${A}是雷。`,
          ] };
        },
      },
    ];
    const cards = definitions.map((d, index) => {
      const entry = d.last.entry;
      const conclusions = entry.step.claims.filter(c => c.prop.theory === 'bool')
        .map(c => ({ cell: c.prop.body.cell, val: c.prop.body.val }));
      const card = writer.card({ number: index + 1, before: entry.before, conclusions,
        reserved: [{ cells: G, color: 'blue' }, { cells: H, color: 'orange' }],
        describe: d.describe });
      if (!same(card.after, entry.after)) throw new Error('B 奇偶图卡与公共重放状态不符');
      card.scope = entry.scope; card.role = 'derive';
      card.proof = { number: card.number, scope: entry.scope, role: 'derive',
        atoms: d.records.map(r => r.entry.step.op),
        conclusions: d.records.map(r => r.ref),
        premises: [...new Map(d.records.flatMap(r => r.premises.map(p =>
          [p.key, p.ref]))).values()], cardReferences: index ? [index] : [] };
      return card;
    });
    return { analysis: a, writer, cards, html: writer.html(proof, cards), text: writer.text(cards) };
  }
  return Object.freeze({ analyze, render });
});
