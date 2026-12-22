(() => {
  const el = id => document.getElementById(id);
  const grid = el('grid'), status = el('status'), proof = el('proof');
  let revision = 0;
  function show({ N, rules, grid: cells }) {
    const mode = kind => rules.some(r => r.kind === kind);
    const evidence = rules.filter(r => ['conn','outside','quad','triple','total'].includes(r.kind))
      .map(({ kind, value }) => ({ kind, value }));
    const rows = [], targets = [];
    grid.style.gridTemplateColumns = 'repeat(' + N + ',1fr)';
    grid.style.setProperty('--n', N);
    cells.forEach(({ type, value }, cell) => {
      if (type === 'hl') evidence.push({ kind: 'clue', cell, value });
      const digit = type === 'clue' || type === 'hl';
      const code = digit ? HintEngine.clueCode(value, mode('wall')) : ({flag:'F',question:'?'})[type] || '.';
      if (code == null) throw Error('无法识别线索数字，请换一张清晰截图。');
      const r = Math.floor(cell / N);
      rows[r] = (rows[r] || '') + code;
      const target = type === 'target', node = document.createElement(target ? 'button' : 'span');
      node.className = 'ecell t-' + type;
      node.textContent = digit ? value : ({flag:'⚑',question:'?',target:'!'})[type] || '';
      if (target) {
        targets.push(cell);
        node.setAttribute('aria-label','查看游戏提示 ' + targets.length + ' 的证明');
        node.onclick = () => explain(cell);
      }
      grid.append(node);
    });
    function explain(cell) {
      proof.hidden = false;
      if (!evidence.length || mode('none') || evidence.some(e => e.kind === 'total' && !Number.isInteger(e.value))) {
        proof.textContent = '未完整识别高亮证据，无法生成证明。'; return;
      }
      try {
        // Two opposite safe corners each cap their own disjoint pair of sides.
        // Check only the requested target against the screenshot evidence.
        if (evidence.some(e => e.kind === 'outside') && !['multi','liar','wall'].some(mode)) {
          for (const q of evidence.filter(e => e.kind === 'clue' && e.value === 4)) {
            const r = Math.floor(q.cell/N), c = q.cell%N;
            if (r===0 || c===0 || r===N-1 || c===N-1) continue;
            const corners = [q.cell-N-1,q.cell-N+1,q.cell+N+1,q.cell+N-1];
            const i = corners.indexOf(cell);
            if (i<0 || ![1,3].every(k => ['clue','hl','question'].includes(cells[corners[(i+k)%4]].type))) continue;
            proof.textContent = '这个 ! 必为雷。看高亮 4 的九宫格：一条对角线的两个角都已翻开。每个已翻开的角旁边有两个边格，这两个边格至多一个雷，否则小方块里雷与空对角交错，违反 [O]。两对边格互不重叠，合起来至多容下两雷。高亮 4 需要四雷，所以另一条对角线的两个角都必须是雷。';
            return;
          }
        }
        for (const value of [1,0]) {
          const result = HintProver.proveHint({N,rows,evidence,target:{cell,value},
            wall:mode('wall'), multi:mode('multi'), liar:mode('liar')});
          if (result.ok && result.proof?.verified) {
            proof.innerHTML = HintProver.renderProofHtml(result.proof); return;
          }
        }
        proof.textContent = '未能用截图中的高亮证据证明这个提示。';
      } catch (e) { proof.textContent = '证明生成失败：' + e.message; }
    }
    status.textContent = targets.length ? '识别到 ' + targets.length + ' 个游戏提示。点击 ! 查看证明。' :
      '未识别到游戏的提示格。请在游戏中显示绿色提示格后重新截图。';
    if (targets.length === 1) explain(targets[0]);
  }
  async function load(source) {
    const seq = ++revision;
    grid.replaceChildren(); proof.replaceChildren(); proof.hidden = true;
    status.textContent = '正在识别截图…';
    const file = typeof source !== 'string', url = file ? URL.createObjectURL(source) : source;
    let bitmap;
    try {
      const img = new Image(); img.src = url; await img.decode();
      try { bitmap = await createImageBitmap(img,{colorSpaceConversion:'none'}); } catch {}
      if (revision === seq) show(parseHintScreenshot(bitmap || img));
    } catch (e) { if (revision === seq) status.textContent = '截图识别失败：' + e.message; }
    finally { bitmap?.close(); if (file) URL.revokeObjectURL(url); }
  }
  el('file').onchange = e => { if (e.target.files[0]) load(e.target.files[0]); };
  el('demo').onclick = () => load(window.HINT_SAMPLE_DATAURL);
  document.ondragover = e => e.preventDefault();
  document.ondrop = e => { e.preventDefault(); if (e.dataTransfer.files[0]) load(e.dataTransfer.files[0]); };
  document.onpaste = e => { if (e.clipboardData.files[0]) load(e.clipboardData.files[0]); };
})();
