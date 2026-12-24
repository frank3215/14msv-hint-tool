/* Reader-facing cards for independently checked [E] visible extremes. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports)
    module.exports = factory(require('./proof_eye_extreme.js'), require('./proof_view.js'));
  else root.HintProofEyeExtremeView = factory(root.HintProofEyeExtreme, root.HintProofView);
})(typeof self !== 'undefined' ? self : this, function (Extreme, View) {
  'use strict';
  const names = ['上', '左', '下', '右'];
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const fail = text => { throw new Error('E 极值图卡：' + text); };
  function inspect(proof, entry) {
    if (!Extreme.handles(entry?.step?.op)) return null;
    const before = entry.before && Array.from(entry.before);
    const ctx = { ...proof, e: proof.e === true };
    if (!Array.isArray(proof.rows) || proof.rows.length !== proof.N ||
        !before || before.length !== proof.N * proof.N) fail('缺少盘面或重放前状态');
    for (let cell = 0; cell < before.length; cell++) {
      const ch = proof.rows[Math.floor(cell / proof.N)]?.[cell % proof.N];
      const known = ch === 'F' ? 1 : ch === '?' || /^[0-9A-Z]$/.test(ch) ? 0 : null;
      if (known !== null && before[cell] !== known) fail('重放前状态改变了盘面已知事实');
    }
    const s = { st: before, facts: [], scope: entry.scope, version: 2 };
    const checked = Extreme.check(ctx, s, {
      step: entry.step, claims: entry.step.claims, premises: entry.premises || [],
    });
    if (!checked) fail('授权线索、已知事实或声明未通过独立重算');
    if (entry.reads !== undefined && !same(entry.reads, checked.reads))
      fail('读取记录与重算不一致');
    const conclusions = entry.step.claims.map(c => ({ ...c.prop.body }));
    const after = before.slice();
    conclusions.forEach(({ cell, val }) => { after[cell] = val; });
    if (!entry.after || !same(Array.from(entry.after), after)) fail('重放后状态与声明不一致');
    return { ...Extreme.analyze(ctx, s, entry.step.args.clue),
      before, after, conclusions, op: entry.step.op };
  }
  function content(api, proof, info) {
    const mine = info.op === Extreme.OP_END_MINE;
    const result = info.conclusions.map(c => c.cell);
    // Always name the target on its own, even when the conclusion has a group.
    const target = result.includes(proof.target.cell) ? proof.target.cell : result[0];
    const letter = api.letter(target);
    const group = result.length > 1 ? api.group(result) : letter;
    const clue = api.clue(info.clue.cell);
    const lines = [`[E] 数字含线索格自己，沿上、左、下、右只数第一颗雷之前的连续空格。`];
    const gapProof = mine && info.clue.value > info.minimum;
    if (gapProof) {
      // First show every direction's visible known cells, then state how many
      // cells the forced direction can see at most, and finally why passing
      // its first unknown cell would exceed that limit.
      for (let i = 0; i < info.directions.length; i++) {
        const d = info.directions[i];
        if (d.gapMine && result.includes(d.end)) continue;
        if (d.end === null) {
          lines.push(`${names[i]}方到盘边共 ${d.knownSafe.length} 格` +
            (d.knownSafe.length ? '，已知全为空。' : '。'));
        } else if (info.before[d.end] === 1) {
          const prefix = d.knownSafe.length
            ? `${names[i]}方紧接数字的 ${d.knownSafe.length} 格已知为空，`
            : `${names[i]}方`;
          lines.push(prefix + (d.knownSafe.length ? '再往前是' : '第一格是') +
            `已知雷${api.letter(d.end)}。`);
        } else {
          const head = d.knownSafe.length
            ? `${names[i]}方紧接数字的 ${d.knownSafe.length} 格已知为空，`
            : `${names[i]}方`;
          const next = d.knownSafe.length ? '下一格未定' : '第一格未定';
          lines.push(head + next + (d.gapSafe.length
            ? `，后面紧接 ${d.gapSafe.length} 格已知为空。` : '。'));
        }
      }
      for (let i = 0; i < info.directions.length; i++) {
        const d = info.directions[i];
        if (!d.gapMine || !result.includes(d.end)) continue;
        const x = api.letter(d.end);
        const others = info.directions
          .map((o, j) => ({ o, j }))
          .filter(({ o, j }) => j !== i && o.knownSafe.length);
        const otherSafe = others.reduce((sum, { o }) => sum + o.knownSafe.length, 0);
        const seen = 1 + otherSafe;
        const limit = info.clue.value - seen;
        const otherText = others.length
          ? `其余方向紧接数字的已知空格（${others.map(({ o, j }) =>
            `${names[j]}方 ${o.knownSafe.length} 格`).join('、')}）已经先看到 ${otherSafe} 格`
          : '其余方向紧接数字都没有已知空格';
        lines.push(`除${names[i]}方外，${otherText}，加上数字自己共 ${seen} 格；` +
          `${clue}的读数是 ${info.clue.value}，所以${names[i]}方最多只能看 ${limit} 格。`);
        const total = d.knownSafe.length + 1 + d.gapSafe.length;
        const beforeText = d.knownSafe.length
          ? `紧接数字的 ${d.knownSafe.length} 格已知为空，下一格${x}未定，`
          : `第一格${x}未定，`;
        const seenText = d.knownSafe.length
          ? `前面 ${d.knownSafe.length} 格、${x}和后面 ${d.gapSafe.length} 格`
          : `${x}和后面 ${d.gapSafe.length} 格`;
        lines.push(`${names[i]}方${beforeText}${x}后面紧接 ${d.gapSafe.length} 格已知为空；` +
          `视线越过${x}就会看到${seenText}，共 ${total} 格，超过最多能看的 ${limit} 格。` +
          `所以视线只能在${x}停下，${x}是雷。`);
      }
      if (result.length > 1) {
        lines.push(`${group}中的各格分别是相应方向必须停下的雷，所以${group}全是雷。`);
        lines.push(`${letter}在这组里，所以${letter}是雷。`);
      }
      lines.push(api.wiki('e-known-empty-gap', '已知空格逼出前面的雷'));
      return { title: `${group}${result.length > 1 ? '全是雷' : '是雷'}`, text: lines };
    }
    for (let i = 0; i < info.directions.length; i++) {
      const d = info.directions[i];
      if (mine) {
        if (d.end === null) {
          lines.push(`${names[i]}方到盘边共 ${d.knownSafe.length} 格` +
            (d.knownSafe.length ? '，已知全为空。' : '。'));
        } else {
          const prefix = d.knownSafe.length
            ? `${names[i]}方紧接数字的 ${d.knownSafe.length} 格已知为空，`
            : `${names[i]}方`;
          lines.push(prefix + (info.before[d.end] === 1
            ? `${d.knownSafe.length ? '再往前是' : '第一格是'}已知雷${api.letter(d.end)}。`
            : `${d.knownSafe.length ? '下一格' : '第一格'}未定。`));
        }
      } else {
        const stop = d.flag !== null ? `已知雷${api.letter(d.flag)}之前` : '盘边';
        lines.push(`${names[i]}方到${stop}共 ${d.visible.length} 格。`);
      }
    }
    if (mine) {
      const known = info.directions.some(d => d.knownSafe.length)
        ? `自己和这些已经连续看到的空格正好有 ${info.minimum} 格`
        : '目前只看到线索格自己';
      lines.push(`${known}，` +
        `${clue}的读数就是 ${info.clue.value}。四个方向都必须到此停止。`,
      `${group}${result.length > 1 ? '中的各格分别' : ''}是相应方向的第一个未定格，` +
        '必须是雷，才能把视线截在这里。');
    } else {
      lines.push(`自己和各方向到已知雷或盘边之前的所有格，一共最多有 ${info.maximum} 格，` +
        `${clue}的读数就是 ${info.clue.value}。这些格必须全部看得到，所以其中未定的${group}全为空。`);
    }
    if (result.length > 1) lines.push(`${letter}在这组里，所以${letter}${mine ? '是雷' : '为空'}。`);
    return { title: `${group}${result.length > 1 ? mine ? '全是雷' : '全为空'
      : mine ? '是雷' : '为空'}`, text: lines };
  }
  function card(proof, entry, options = {}) {
    const info = inspect(proof, entry);
    if (!info) return null;
    const writer = options.writer || View.createProofWriter(proof);
    const cells = info.conclusions.map(c => c.cell);
    const rendered = writer.card({
      number: options.number ?? (entry.index + 1 || 1),
      before: info.before, conclusions: info.conclusions, css: 'peye-extreme-card',
      reserved: cells.length > 1 ? [{ cells, color: 'blue' }] : [],
      describe: api => content(api, proof, info),
    });
    // The writer's group palette handles multi-cell groups. A lone target
    // still belongs to the same blue conclusion region.
    for (const cell of cells) rendered.opts.regionColors.set(cell, 'blue');
    return { analysis: info, card: rendered, writer };
  }
  function render(proof, traceOrEntries, options = {}) {
    const entries = Array.isArray(traceOrEntries) ? traceOrEntries :
      traceOrEntries?.step ? [traceOrEntries] : traceOrEntries?.steps || [];
    const writer = options.writer || View.createProofWriter(proof);
    const items = entries.filter(e => Extreme.handles(e?.step?.op))
      .map(e => card(proof, e, { ...options, writer }));
    const cards = items.map(item => item.card);
    return { writer, items, cards, html: writer.html(proof, cards), text: writer.text(cards) };
  }
  return { handles: Extreme.handles, inspect, card, render,
    html: (proof, trace, options) => render(proof, trace, options).html,
    text: (proof, trace, options) => render(proof, trace, options).text };
});
