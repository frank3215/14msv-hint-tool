/* Reader-facing cards for independently checked [S] local atoms. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_snake_local.js'), require('./proof_view.js'));
  else root.HintProofSnakeLocalView = factory(root.HintProofSnakeLocal, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Local, View) {
  'use strict';

  const handles = op => op === Local.DEGREE_SAFE || op === Local.ONLY_PARTNER;
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const fail = text => { throw new Error('S 局部图卡：' + text); };

  function inspect(proof, entry) {
    if (!handles(entry?.step?.op)) return null;
    const N = proof?.N;
    const before = entry.before && Array.from(entry.before);
    if (!Number.isSafeInteger(N) || N < 1 ||
        !Array.isArray(proof.rows) || proof.rows.length !== N ||
        proof.rows.some(row => typeof row !== 'string' || row.length !== N) ||
        !before || before.length !== N * N) fail('缺少盘面或重放前状态');
    for (let cell = 0; cell < before.length; cell++) {
      const ch = proof.rows[Math.floor(cell / N)][cell % N];
      const known = ch === 'F' ? 1 : ch === '?' || /^[0-9A-Z]$/.test(ch) ? 0 : null;
      if (known === null && ch !== '.') fail('盘面字符无效');
      if (known !== null && before[cell] !== known) fail('重放前状态改变了盘面已知事实');
    }
    const snapshot = { st: before, facts: [], scope: entry.scope, version: 2 };
    const checked = Local.operators[entry.step.op].check(proof, snapshot, {
      step: entry.step, claims: entry.step.claims, premises: entry.premises || [],
    });
    if (!checked) fail('蛇规则、已知事实或声明未通过独立重算');
    if (entry.reads !== undefined && !same(entry.reads, checked.reads))
      fail('读取记录与重算不一致');
    const conclusions = entry.step.claims.map(claim => ({ ...claim.prop.body }));
    const after = before.slice();
    for (const { cell, val } of conclusions) after[cell] = val;
    if (!entry.after || !same(Array.from(entry.after), after))
      fail('重放后状态与声明不一致');
    return { ...Local.analyze(proof, snapshot, entry.step.op, entry.step.args.mine),
      before, after, conclusions };
  }

  function content(api, proof, info) {
    const cells = info.conclusions.map(claim => claim.cell);
    const target = cells.includes(proof.target?.cell) ? proof.target.cell : cells[0];
    const letter = api.letter(target);
    const result = cells.length > 1 ? api.group(cells) : letter;
    const mine = api.cell(info.mine);
    if (info.op === Local.DEGREE_SAFE) {
      const partners = api.group(info.partners);
      const conclusion = result + (cells.length > 1 ? '全为空' : '为空');
      const text = [
        '按 [S]，每颗雷最多只能有两个正交雷邻。',
        mine + '是雷，' + partners + '是它的两个正交雷邻，所以' + conclusion + '。',
      ];
      if (cells.length > 1) text.push(letter + '在这组中，所以' + letter + '为空。');
      return { title: conclusion, text };
    }
    const safe = info.neighbors.filter(cell => info.before[cell] === 0);
    const empty = safe.length > 1 ? api.group(safe) : safe.length ? api.cell(safe[0]) : null;
    const text = [
      '按 [S]，每颗雷至少要有一个正交雷邻。',
      mine + '是雷。' + (empty ? '它的正交邻格中，' + empty +
        (safe.length > 1 ? '都已知为空。' : '已知为空。') : ''),
      '只剩' + result + '还未定，所以' + result + '是雷。',
    ];
    return { title: result + '是雷', text };
  }

  function card(proof, entry, options = {}) {
    const info = inspect(proof, entry);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const cells = info.conclusions.map(claim => claim.cell);
    const support = info.op === Local.DEGREE_SAFE ? info.partners :
      info.neighbors.filter(cell => info.before[cell] === 0);
    const reserved = [];
    if (cells.length > 1) reserved.push({ cells, color: 'blue' });
    if (support.length > 1) reserved.push({ cells: support, color: 'orange' });
    const rendered = writer.card({
      number: options.number ?? (entry.index + 1 || 1),
      before: info.before, conclusions: info.conclusions, css: 'psnake-local-card',
      reserved, describe: api => content(api, proof, info),
    });
    return { analysis: info, card: rendered, writer };
  }

  function render(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries) ? traceOrEntries :
      traceOrEntries?.step ? [traceOrEntries] : traceOrEntries?.steps || [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = entries.filter(entry => handles(entry?.step?.op))
      .map(entry => card(proof, entry, { ...options, writer }));
    const cards = items.map(item => item.card);
    return { writer, items, cards, html: writer.html(proof, cards), text: writer.text(cards) };
  }

  return { handles, inspect, card, render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text };
});
