/* Checked [E] prefix trace -> writer cards. The view independently replays the
 * step's state, reads and declarations before explaining each ray.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_eye_prefix.js'), require('./proof_view.js'));
  else root.HintProofEyePrefixView = factory(root.HintProofEyePrefix, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Prefix, View) {
  'use strict';

  const names = ['上', '左', '下', '右'];
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const fail = text => { throw new Error('E 前缀图卡：' + text); };

  function inspect(proof, entry) {
    if (!Prefix.handles(entry?.step?.op)) return null;
    const N = proof?.N, before = entry.before && Array.from(entry.before);
    if (!Number.isSafeInteger(N) || N < 1 ||
        !Array.isArray(proof.rows) || proof.rows.length !== N ||
        proof.rows.some(row => typeof row !== 'string' || row.length !== N) ||
        !before || before.length !== N * N ||
        !proof.target || !Number.isSafeInteger(proof.target.cell) ||
        proof.target.cell < 0 || proof.target.cell >= N * N ||
        (proof.target.value !== 0 && proof.target.value !== 1)) fail('缺少盘面、目标或重放前状态');
    for (let cell = 0; cell < before.length; cell++) {
      const ch = proof.rows[Math.floor(cell / N)][cell % N];
      if (ch !== '.' && ch !== 'F' && ch !== '?' && !/^[0-9A-Z]$/.test(ch))
        fail('盘面字符无效');
      const known = ch === 'F' ? 1 : ch === '?' || /^[0-9A-Z]$/.test(ch) ? 0 : null;
      if (known !== null && before[cell] !== known) fail('重放前状态改变了盘面已知事实');
    }
    const ctx = { ...proof, e: proof.e === true };
    const snapshot = { st: before, facts: [], scope: entry.scope, version: 2 };
    const checked = Prefix.check(ctx, snapshot, {
      step: entry.step, claims: entry.step.claims, premises: entry.premises || [],
    });
    if (!checked) fail('授权线索、盘面已知雷或逐格声明未通过独立重算');
    if (entry.reads !== undefined && !same(entry.reads, checked.reads))
      fail('读取记录与重算不一致');
    const conclusions = entry.step.claims.map(claim => ({ ...claim.prop.body }));
    const after = before.slice();
    conclusions.forEach(({ cell, val }) => { after[cell] = val; });
    if (!entry.after || !same(Array.from(entry.after), after))
      fail('重放后状态与声明不一致');
    return { ...Prefix.analyze(ctx, snapshot, entry.step.args.clue),
      before, after, conclusions, op: entry.step.op };
  }

  function content(api, proof, info) {
    const cells = info.conclusions.map(c => c.cell).sort((a, b) => a - b);
    const target = cells.includes(proof.target.cell) ? proof.target.cell : cells[0];
    // Register the target first so it always keeps letter A.
    const letter = api.letter(target);
    const group = cells.length > 1 ? api.group(cells) : letter;
    const clue = api.clue(info.clue.cell);
    const wiki = api.wiki('e-visible-prefix', '一条方向上必须看见的空格');
    const lines = [
      '[E] 数字格自己算 1 格；沿上、左、下、右只数遇到第一颗雷之前的连续空格。',
    ];
    for (let i = 0; i < info.directions.length; i++) {
      const d = info.directions[i];
      if (d.stop !== null) {
        const flag = api.letter(d.stop);
        lines.push(d.maxVisible === 0
          ? `${names[i]}方紧接数字就是已知雷${flag}，最多看到 0 格。`
          : `${names[i]}方到已知雷${flag}之前最多看到 ${d.maxVisible} 格。`);
      } else {
        lines.push(d.maxVisible === 0
          ? `${names[i]}方紧接盘边，没有格子。`
          : `${names[i]}方到盘边共有 ${d.maxVisible} 格。`);
      }
    }
    for (let i = 0; i < info.directions.length; i++) {
      const d = info.directions[i];
      if (!d.forced.length) continue;
      const otherNames = names.filter((_, k) => k !== i).join('、');
      const otherCeiling = info.maximum - d.maxVisible;
      lines.push(
        `不看${names[i]}方时，数字自己，加上${otherNames.replace(/、/g, '方、')}方能看到的格子，` +
        `合起来最多只有 ${otherCeiling} 格。` +
        `${clue}的读数是 ${info.clue.value}，所以${names[i]}方最前面的 ${d.required} 格必须被看见；` +
        '其中尚未确定的格都为空。',
      );
    }
    if (cells.length > 1) {
      lines.push(`这些新空格都在${group}中，${letter}也是其中一格，所以${letter}为空。`);
    } else {
      lines.push(`所以${letter}为空。`);
    }
    lines.push(`这条方向上的规律见${wiki}。`);
    return {
      title: cells.length > 1 ? `${group}全为空` : `${letter}为空`,
      text: lines,
    };
  }

  function card(proof, entry, options = {}) {
    const info = inspect(proof, entry);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const cells = info.conclusions.map(c => c.cell);
    const rendered = writer.card({
      number: options.number ?? (entry.index + 1 || 1),
      before: info.before,
      conclusions: info.conclusions,
      css: 'peye-prefix-card',
      reserved: cells.length > 1 ? [{ cells, color: 'blue' }] : [],
      describe: api => content(api, proof, info),
    });
    for (const cell of cells) rendered.opts.regionColors.set(cell, 'blue');
    if (!same(rendered.after, info.after)) fail('图中的雷空状态与重放不符');
    if (cells.includes(proof.target.cell) && !rendered.opts.letters.has(proof.target.cell))
      fail('目标格没有单独字母');
    if (!rendered.opts.clueBadges.has(info.clue.cell)) fail('授权线索没有编号');
    return { analysis: info, card: rendered, writer };
  }

  function render(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries) ? traceOrEntries :
      traceOrEntries?.step ? [traceOrEntries] : traceOrEntries?.steps || [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = entries.filter(entry => Prefix.handles(entry?.step?.op))
      .map(entry => card(proof, entry, { ...options, writer }));
    const cards = items.map(item => item.card);
    return { writer, items, cards, html: writer.html(proof, cards), text: writer.text(cards) };
  }

  return Object.freeze({
    handles: Prefix.handles,
    inspect,
    card,
    render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text,
  });
});
