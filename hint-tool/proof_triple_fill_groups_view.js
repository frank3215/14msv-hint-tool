/* Reader cards for a direct triple-group fill proof.
 *
 * The cards use only the public layout/writer API. A clue that leaves e
 * empty cells and e disjoint groups that each need an empty cell reads as:
 * the groups use all e empty cells, so every remaining clue neighbor is a
 * mine. No card adds mine caps or writes an arithmetic formula.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./engine.js'), require('./proof_core.js'), require('./proof_view.js'));
  else root.HintProofTripleFillGroupsView = factory(root.HintEngine, root.HintProofCore, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (E, Core, ProofView) {
  'use strict';

  const UNK = -1;
  const CN = ['零', '一', '两', '三', '四', '五', '六', '七', '八', '九', '十'];
  const numberWord = value => CN[value] || String(value);
  const sorted = cells => Array.from(cells).sort((a, b) => a - b);
  const sameCells = (a, b) => a.length === b.length && a.every((cell, i) => cell === b[i]);

  function lineWord(N, cells) {
    const rows = cells.map(cell => Math.floor(cell / N));
    if (rows.every(row => row === rows[0])) return '横向';
    const cols = cells.map(cell => cell % N);
    if (cols.every(col => col === cols[0])) return '纵向';
    return '斜向';
  }

  function analyze(proof) {
    // This view interprets the selected clue as an ordinary eight-neighbor
    // mine count. Additional geometric rules do not change that reading.
    if (!proof || proof.triple !== true || proof.multi || proof.liar || proof.wall ||
        proof.cancellation || proof.cross || proof.p || proof.e ||
        proof.version !== 1 || !proof.root?.direct ||
        !Array.isArray(proof.root.steps) || proof.root.steps.length < 2 ||
        !Array.isArray(proof.rows) || !Number.isInteger(proof.N) ||
        !proof.target || proof.target.value !== 1) return null;
    const N = proof.N, st = Array.from(Core.parseRows(N, proof.rows));
    const target = proof.target.cell;
    if (!Number.isInteger(target) || target < 0 || target >= st.length || st[target] !== UNK) return null;
    const steps = proof.root.steps, finalStep = steps.at(-1);
    if (finalStep.kind !== 'bound' || finalStep.rule?.type !== 'remainder' ||
        finalStep.bound?.side !== 'min' || finalStep.bound.value !== finalStep.bound.cells.length ||
        finalStep.rule.from?.[0]?.kind !== 'clue' || finalStep.rule.from[0].side !== 'min') return null;
    const clueCell = finalStep.rule.from[0].cell;
    const clue = (proof.clues || []).find(item => item.cell === clueCell);
    if (!clue) return null;
    const adj = Core.buildAdj(N);
    const unknown = sorted(adj[clueCell].filter(cell => st[cell] === UNK));
    const knownMines = adj[clueCell].filter(cell => st[cell] === 1);
    const need = clue.value - knownMines.length;
    if (need < 0 || need > unknown.length) return null;
    const emptyTotal = unknown.length - need;
    const sourceSteps = steps.slice(0, -1);
    if (sourceSteps.length !== emptyTotal || sourceSteps.length < 1) return null;
    const refs = finalStep.rule.from.slice(1);
    if (refs.length !== sourceSteps.length ||
        refs.some((ref, i) => ref.kind !== 'bound' || ref.id !== sourceSteps[i].id)) return null;
    const blocks = new Set(E.tripleBlocks(N).map(cells => sorted(cells).join(',')));
    const covered = new Set(), groups = [];
    for (const step of sourceSteps) {
      if (step.kind !== 'bound' || step.rule?.type !== 'source' ||
          step.rule.from?.[0]?.kind !== 'triple' || step.bound?.side !== 'max') return null;
      const block = sorted(step.rule.from[0].cells);
      if (!blocks.has(block.join(','))) return null;
      const cells = sorted(step.bound.cells);
      const expected = block.filter(cell => st[cell] === UNK);
      if (!sameCells(cells, expected) || step.bound.value !== cells.length - 1) return null;
      if (cells.some(cell => covered.has(cell) || !unknown.includes(cell))) return null;
      cells.forEach(cell => covered.add(cell));
      groups.push({
        cells, block,
        knownMines: block.filter(cell => st[cell] === 1),
      });
    }
    const rest = sorted(finalStep.bound.cells);
    if (!sameCells(rest, unknown.filter(cell => !covered.has(cell))) || !rest.includes(target)) return null;
    const conclusions = finalStep.conclusions || [];
    if (!sameCells(sorted(conclusions.map(item => item.cell)), rest) ||
        conclusions.some(item => item.val !== 1)) return null;
    return { N, st, clue, knownMines, need, unknown, emptyTotal, groups, rest, target };
  }

  function renderCards(proof) {
    const info = analyze(proof);
    if (!info) return null;
    const writer = ProofView.createProofWriter(proof);
    const cards = [];

    cards.push(writer.card({
      number: 1,
      before: info.st,
      conclusions: [],
      css: 'ptriple-fill-groups ptriple-fill-groups-empty',
      describe: r => {
        const names = info.groups.map(group => r.group(group.cells));
        const title = info.groups.every(group => group.cells.length > 1)
          ? (info.groups.length === 1
            ? `${names[0]}中至少有一格为空`
            : `${names.join('、')}各至少有一格为空`)
          : info.groups.map((group, i) => group.cells.length === 1
            ? `${names[i]}为空`
            : `${names[i]}中至少有一格为空`).join('；');
        const lines = info.groups.map((group, i) => {
          const name = names[i];
          const direction = lineWord(info.N, group.block);
          if (!group.knownMines.length) {
            return `${name}连成一条${direction}三格线。按 [T] 无三连，这三格不能全是雷，所以其中至少有一格为空。`;
          }
          const mines = group.knownMines.map(cell => r.letter(cell));
          if (group.cells.length === 1) {
            return `${name}与${mines.join('、')}在同一条${direction}三格线上。${mines.join('、')}已经有雷，${name}若也是雷就会成为三连，所以${name}为空。`;
          }
          return `${name}与${mines.join('、')}在同一条${direction}三格线上。${mines.join('、')}已经有雷，${name}中若再有两颗雷就会成为三连，所以${name}中至少有一格为空。`;
        });
        if (info.groups.length > 1) lines.push('这些格组互不重叠，每组至少占去一个空格。');
        return { title, text: lines };
      },
    }));

    const orderedRest = [info.target, ...info.rest.filter(cell => cell !== info.target)];
    cards.push(writer.card({
      number: 2,
      before: info.st,
      conclusions: info.rest.map(cell => ({ cell, val: 1 })),
      css: 'ptriple-fill-groups ptriple-fill-groups-result',
      describe: r => {
        const restNames = orderedRest.map(cell => r.letter(cell));
        const title = restNames.length === 1
          ? `${restNames[0]}是雷`
          : `${restNames.join('、')} 全是雷`;
        const groupNames = info.groups.map(group => r.group(group.cells));
        const clue = r.clue(info.clue.cell);
        const shown = groupNames.length
          ? `${groupNames.join('、')}和 ${restNames.join('、')}`
          : restNames.join('、');
        const emptyWord = info.emptyTotal === 1 ? '一个空格' : `${numberWord(info.emptyTotal)}个空格`;
        const fact = info.knownMines.length
          ? `${clue} 看到${shown}，共${numberWord(info.unknown.length)}格。线索旁已有${numberWord(info.knownMines.length)}颗已知雷，这些格里还要${numberWord(info.need)}颗雷，所以只有${emptyWord}。`
          : `${clue} 看到${shown}，共${numberWord(info.unknown.length)}格。其中恰有${numberWord(info.need)}颗雷，所以只有${emptyWord}。`;
        const consumed = info.groups.length === 1
          ? `上一张卡已证明${groupNames[0]}${info.groups[0].cells.length === 1 ? '为空' : '中至少有一格为空'}。唯一的空格就在其中。`
          : `上一张卡已证明${groupNames.join('、')}各至少有一格为空。这些格组互不重叠，${emptyWord}都在这些组里。`;
        const all = restNames.join('、');
        const conclusion = restNames.length === 1
          ? `${all}不能为空，所以${all}是雷。`
          : `${all} 都不能为空，所以 ${all} 全是雷。`;
        return { title, text: [fact, consumed + conclusion] };
      },
    }));

    return {
      info,
      cards,
      html: writer.html(proof, cards, []),
      text: writer.text(cards),
    };
  }

  return Object.freeze({ analyze, renderCards, render: renderCards });
});
