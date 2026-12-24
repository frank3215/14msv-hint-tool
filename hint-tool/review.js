(function () {
  'use strict';

  const $ = id => document.getElementById(id);
  const E = window.HintEngine;
  const sourceName = { proof: '证明归档', manual: '手动记录', autoplay: '自动游玩' };
  const ruleNames = {
    C: '八连通', O: '外部', Q: '无方', M: '多雷', L: '误差', W: '数墙', T: '无三连',
    D: '多米诺', N: '相消', X: '十字线', P: '墙 2', E: '山洞', S: '蛇', B: '行列平衡',
  };
  const variantOrder = Object.keys(ruleNames);
  const variantConflicts = Object.freeze([
    ['P', 'E'],
    ...['M', 'L', 'W', 'N', 'X'].flatMap(ch => [['P', ch], ['E', ch]]),
    ['W', 'M'], ['W', 'L'], ['W', 'N'],
    ['N', 'M'], ['N', 'L'],
    ['X', 'M'], ['X', 'L'], ['X', 'W'], ['X', 'N'], ['X', 'D'],
  ]);
  function canonicalVariant(value) {
    const letters = new Set();
    for (const ch of typeof value === 'string' ? value : '') {
      if (Object.hasOwn(ruleNames, ch)) letters.add(ch);
    }
    if (!letters.size || variantConflicts.some(([a, b]) => letters.has(a) && letters.has(b))) return 'V';
    return variantOrder.filter(ch => letters.has(ch)).join('');
  }
  function variantName(value) {
    const variant = canonicalVariant(value);
    return variant === 'V' ? '普通' : [...variant].map(ch => ruleNames[ch]).join(' + ');
  }
  function evidenceMarks(evidence, key) {
    return Array.isArray(evidence) &&
      evidence.some(item => item?.kind === key || item?.[key] === true);
  }
  const ruleTags = [
    ['conn', 'C'], ['outside', 'O'], ['quad', 'Q'], ['multi', 'M'], ['liar', 'L'],
    ['wall', 'W'], ['triple', 'T'], ['domino', 'D'], ['cancellation', 'N'], ['cross', 'X'],
    ['p', 'P'], ['e', 'E'], ['snake', 'S'], ['balance', 'B'],
  ];
  function variantOfRules(rules) {
    const present = new Set((Array.isArray(rules) ? rules : []).map(rule => rule?.kind));
    const variant = ruleTags.filter(([kind]) => present.has(kind)).map(([, ch]) => ch).join('') || 'V';
    return canonicalVariant(variant);
  }
  function normalizedVariant(p) {
    const letters = new Set();
    if (typeof p?.variant === 'string') {
      for (const ch of p.variant) if (Object.hasOwn(ruleNames, ch)) letters.add(ch);
    }
    const flags = [
      ['conn', 'C', 'useConn'], ['outside', 'O', 'useOutside'], ['quad', 'Q', 'useQuad'],
      ['multi', 'M'], ['liar', 'L'], ['wall', 'W'], ['triple', 'T', 'useTriple'],
      ['domino', 'D', 'useDomino'], ['cancellation', 'N', 'useCancellation'], ['cross', 'X', 'useCross'],
      ['p', 'P', 'useP'], ['e', 'E', 'useE'], ['snake', 'S', 'useSnake'], ['balance', 'B', 'useBalance'],
    ];
    const evidence = Array.isArray(p?.evidence) ? p.evidence : [];
    for (const [key, ch, useKey] of flags) {
      if (p?.[key] === true || (useKey && p?.[useKey] === true) ||
          evidenceMarks(evidence, key)) letters.add(ch);
    }
    const variant = variantOrder.filter(ch => letters.has(ch)).join('') || 'V';
    return canonicalVariant(variant);
  }
  function clueLimit(variant) {
    if (variant.includes('W')) return Infinity;
    if (variant.includes('E')) return 13;
    if (variant.includes('P')) return 4;
    if (variant.includes('X')) return 9;
    if (variant.includes('N')) return 8;
    return (variant.includes('M') ? 12 : 8) + Number(variant.includes('L'));
  }
  function compactBlocked(p) {
    if (p.multi || p.liar || p.wall || /[DNXPESB]/.test(p.variant || '') ||
        /[DNXPESB]/.test(normalizedVariant(p)) ||
        p.domino || p.cancellation || p.cross || p.p || p.e || p.snake || p.balance) return true;
    const evidence = Array.isArray(p.evidence) ? p.evidence : [];
    const kinds = new Set(evidence.map(item => item?.kind));
    if (['domino', 'cancellation', 'cross', 'p', 'e', 'snake', 'balance'].some(kind => kinds.has(kind))) return true;
    return evidence.some(item => item?.kind === 'clue' &&
      (item.domino || item.cancellation || item.cross || item.p || item.e));
  }
  function canSimplify(p) {
    return Boolean(p && p.target != null && Array.isArray(p.evidence) && p.evidence.length && !compactBlocked(p));
  }
  const clueLabel = (value, wall) => wall ? E.wallLabel(value) : String(value);
  const dateFormat = new Intl.DateTimeFormat('zh-CN', {
    year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hour12: false,
  });
  const doneKey = '14msv-reviewed-problems';
  const viewKey = '14msv-review-board-view';
  const coords = (i, n) => '(' + (Math.floor(i / n) + 1) + ',' + (i % n + 1) + ')';
  const number = n => String(n).padStart(3, '0');

  function node(tag, className, content) {
    const el = document.createElement(tag);
    if (className) el.className = className;
    if (content != null) el.textContent = content;
    return el;
  }

  function entries(raw) {
    if (!Array.isArray(raw)) throw new Error('归档格式无法读取。');
    const valid = raw.filter(p => {
      const n = p?.grid?.length;
      const variant = normalizedVariant(p);
      const wall = variant.includes('W');
      const max = clueLimit(variant);
      const rawEvidence = Array.isArray(p?.evidence) ? p.evidence : [];
      const cancellationEvidence = rawEvidence.find(item => item?.kind === 'cancellation' || item?.cancellation === true);
      const crossEvidence = rawEvidence.find(item => item?.kind === 'cross' || item?.cross === true);
      const coloring = cancellationEvidence?.coloring ?? p?.coloring ?? 'checker';
      const reach = crossEvidence?.reach ?? p?.reach ?? 2;
      const parameterOk = (!variant.includes('N') || coloring === 'checker') &&
        (!variant.includes('X') || (Number.isInteger(reach) && reach >= 1 && reach <= Math.max(n || 0, 2)));
      return parameterOk && Array.isArray(p?.grid) && n >= 2 && n <= 16 &&
        p.grid.every(row => typeof row === 'string' && row.length === n &&
          [...row].every(ch => '.?F'.includes(ch) || (E.clueValue(ch, wall) >= 0 && E.clueValue(ch, wall) <= max)));
    });
    return valid.map((p, i) => {
      const n = p.grid.length, cells = p.grid.join('');
      const target = Number.isInteger(p.target) && cells[p.target] === '.' ? p.target : null;
      const variant = normalizedVariant(p);
      const wall = variant.includes('W');
      const clues = Array.isArray(p.clues)
        ? [...new Set(p.clues.filter(c => Number.isInteger(c) && E.clueValue(cells[c], wall) >= 0))] : [];
      const multi = variant.includes('M');
      const liar = variant.includes('L');
      const domino = variant.includes('D');
      const cancellation = variant.includes('N');
      const cross = variant.includes('X');
      const rawEvidence = Array.isArray(p.evidence) ? p.evidence : [];
      const cancellationEvidence = rawEvidence.find(item => item?.kind === 'cancellation' || item?.cancellation === true);
      const crossEvidence = rawEvidence.find(item => item?.kind === 'cross' || item?.cross === true);
      const coloring = cancellation ? (cancellationEvidence?.coloring ?? p.coloring ?? 'checker') : p.coloring;
      const reach = cross ? (crossEvidence?.reach ?? p.reach ?? 2) : p.reach;
      const used = kind => evidenceMarks(rawEvidence, kind) || ({
        conn: p.useConn, outside: p.useOutside, quad: p.useQuad, triple: p.useTriple,
        domino: p.useDomino, cancellation: p.useCancellation, cross: p.useCross,
        p: p.useP, e: p.useE, snake: p.useSnake, balance: p.useBalance, total: p.useTotal,
      })[kind] === true;
      const source = Object.hasOwn(sourceName, p.source) ? p.source : '';
      const timestamp = p.timestamp ? Date.parse(p.timestamp) : NaN;
      const level = typeof p.level === 'string' ? p.level.trim() : '';
      const total = Number.isInteger(p.total) && p.total >= 0 && p.total <= n * n ? p.total : null;
      const rules = [];
      if (multi) rules.push({ kind: 'multi', text: '[M] 多雷：灰格的雷在线索中计 2，总雷数按雷格计', used: false });
      if (liar) rules.push({ kind: 'liar', text: '[L] 误差：实际值为显示值减 1 或加 1', used: false });
      if (wall) rules.push({ kind: 'wall', text: '[W] 数墙：每个数字是一段连续雷的长度', used: false });
      if (variant.includes('C')) rules.push({ kind: 'conn', text: '[C] 八连通', used: used('conn') });
      if (variant.includes('O')) rules.push({kind:'outside',text:'[O] 外部',used:used('outside')});
      if (variant.includes('Q')) rules.push({ kind: 'quad', text: '[Q] 无方', used: used('quad') });
      if (variant.includes('T')) rules.push({ kind: 'triple', text: '[T] 无三连', used: used('triple') });
      if (domino) rules.push({ kind: 'domino', text: '[D] 多米诺', used: used('domino') });
      if (cancellation) rules.push({ kind: 'cancellation', text: '[N] 相消', used: used('cancellation'), coloring });
      if (cross) rules.push({ kind: 'cross', text: '[X] 十字线', used: used('cross'), reach });
      if (variant.includes('P')) rules.push({ kind: 'p', text: '[P] 墙 2', used: used('p') });
      if (variant.includes('E')) rules.push({ kind: 'e', text: '[E] 山洞', used: used('e') });
      if (variant.includes('S')) rules.push({ kind: 'snake', text: '[S] 蛇', used: used('snake') });
      if (variant.includes('B')) rules.push({ kind: 'balance', text: '[B] 行列平衡', used: used('balance') });
      if (total != null) rules.push({ kind: 'total', value: total, text: '[R] 总雷数 ' + total, used: used('total') });
      const evidence = [
        ...clues.map(cell => ({ kind: 'clue', cell, value: E.clueValue(cells[cell], wall) })),
        ...rules.filter(rule => rule.used).map(rule => ({
          kind: rule.kind,
          ...(rule.kind === 'total' ? { value: rule.value } : {}),
          ...(rule.kind === 'cancellation' ? { coloring: rule.coloring } : {}),
          ...(rule.kind === 'cross' ? { shape: 'plus-line', reach: rule.reach } : {}),
        })),
      ];
      const id = JSON.stringify([
        p.timestamp, source, level, variant, total, p.grid, target, clues,
        coloring || '', reach || '', rules.map(r => r.used),
      ]);
      return {
        ...p, variant, multi, liar, wall, domino, cancellation, cross, coloring, reach, source, total,
        target, clues, level, cells, n, id, rules, evidence,
        conn: variant.includes('C'), outside: variant.includes('O'), quad: variant.includes('Q'),
        triple: variant.includes('T'), p: variant.includes('P'), e: variant.includes('E'),
        snake: variant.includes('S'), balance: variant.includes('B'),
        useConn: used('conn'), useOutside: used('outside'),
        useQuad: used('quad'), useTriple: used('triple'),
        useDomino: used('domino'), useCancellation: used('cancellation'),
        useCross: used('cross'), useP: used('p'),
        useE: used('e'), useSnake: used('snake'),
        useBalance: used('balance'), useTotal: used('total'),
        date: Number.isFinite(timestamp) ? dateFormat.format(timestamp) : '日期未记录',
        number: number(valid.length - i),
        label: level || '[' + variant + '] ' + variantName(variant),
      };
    });
  }

  function mount({ available, load, open, renderProof, showTool }) {
    const page = $('reviewPage'), tool = $('toolPage'), list = $('reviewList'), board = $('reviewBoard');
    const search = $('reviewSearch'), source = $('reviewSource'), onlyPending = $('reviewOnlyPending');
    const onlyReduced = $('reviewOnlyReduced'), maskClues = $('reviewMaskClues');
    const article = $('reviewProblem'), proofPanel = $('reviewProofPanel'), proofBox = $('reviewProofBox');
    const hintButton = $('reviewHint'), proofButton = $('reviewProofButton');
    const simplifyButton = $('reviewSimplify'), simplifyStatus = $('reviewSimplifyStatus');
    const reductionSteps = $('reviewReductionSteps'), prevStep = $('reviewReductionPrev'), nextStep = $('reviewReductionNext');
    const toolTitle = document.title;
    const marksByEntry = new Map();
    const reducedMarksByEntry = new Map(), reductionsByEntry = new Map();
    let completed = new Set();
    try {
      const saved = JSON.parse(localStorage.getItem(doneKey));
      if (Array.isArray(saved)) completed = new Set(saved.filter(id => typeof id === 'string'));
    } catch (_) {}
    let savedView = null;
    try { savedView = JSON.parse(localStorage.getItem(viewKey)); } catch (_) {}
    // The board reduction is currently disabled; keep the hidden switch off.
    onlyReduced.checked = false;
    maskClues.checked = savedView?.maskClues ?? true;
    let problems = [], selected = null, loadSeq = 0, error = '', loading = false;
    let marks, squares = [], cursor = 0, mode = 'mine', hintOpen = false, proofLoaded = false, proofTimer;
    let visibleCells, proofCells, viewRows, viewCols, reducedMarks, reduction, reducedStep = null, simplifyWorker;
    let invoker, openedOriginal = false;
    const activeMarks = () => reducedStep === null ? marks : reducedMarks;
    const eligible = () => selected?.target != null && selected.evidence.length > 0;
    const simplifiable = () => eligible() && canSimplify(selected);
    const saveView = () => {
      try {
        localStorage.setItem(viewKey, JSON.stringify({ maskClues: maskClues.checked }));
      } catch (_) {}
    };

    function showMessage(message, retry = false, localLink = false) {
      article.hidden = true;
      $('reviewMessageText').textContent = message;
      $('reviewRetry').hidden = !retry;
      $('reviewLocalLink').hidden = !localLink;
      $('reviewMessage').hidden = false;
    }

    function updateDone() {
      const done = selected && completed.has(selected.id);
      $('reviewDone').textContent = done ? '✓ 已复习 · 撤销' : '标为已复习';
      $('reviewDone').classList.toggle('is-done', Boolean(done));
      $('reviewDoneCount').textContent = problems.filter(p => completed.has(p.id)).length;
    }

    function shownProblems() {
      const query = search.value.toLowerCase().replace(/\s+/g, '').replaceAll('，', ',').replaceAll('（', '(').replaceAll('）', ')');
      return problems.filter(p => {
        if (source.value && p.source !== source.value) return false;
        if (onlyPending.checked && completed.has(p.id)) return false;
        if (query.startsWith('#')) return p.number.startsWith(query.slice(1)) || String(Number(p.number)).startsWith(query.slice(1));
        return !query || [p.number, p.label, p.variant, p.target == null ? '' : coords(p.target, p.n)]
          .some(value => String(value).toLowerCase().replace(/\s+/g, '').includes(query));
      });
    }

    function renderList() {
      if (loading || error || !available) return;
      const shown = shownProblems();
      $('reviewCount').textContent = shown.length + ' / ' + problems.length + ' 题 · 最新在前';
      if (!shown.some(p => p.id === selected?.id)) select(shown[0] || null);
      const rows = shown.map(p => {
        const button = node('button', 'rv-row');
        button.type = 'button';
        button.dataset.id = p.id;
        button.setAttribute('aria-current', p.id === selected?.id ? 'true' : 'false');
        const head = node('span', 'rv-row-head');
        const title = node('span', 'rv-row-title', p.level || (p.target == null ? p.n + '×' + p.n + ' 盘面' : '目标 ' + coords(p.target, p.n)));
        head.append(node('span', 'rv-number mono', '#' + p.number), title, node('span', 'rv-variant mono', p.variant));
        const bottom = node('span', 'rv-row-bottom');
        bottom.append(node('span', '', p.date), node('span', 'rv-source', completed.has(p.id) ? '✓ 已复习' : sourceName[p.source] || '归档'));
        button.append(head, bottom);
        const li = node('li');
        li.append(button);
        return li;
      });
      list.replaceChildren(...rows);
      if (selected) {
        $('reviewMessage').hidden = true;
        article.hidden = false;
      } else {
        showMessage(problems.length ? '没有符合筛选条件的题目。' : '还没有记录难题。回到提示工具，点「记录难题」即可添加。');
      }
    }

    async function refresh() {
      if (!available) {
        $('reviewCount').textContent = '难题保存在本机';
        showMessage('请从本地提示工具打开复习页。', false, true);
        return;
      }
      const seq = ++loadSeq;
      loading = true;
      error = '';
      $('reviewCount').textContent = '正在读取归档…';
      list.setAttribute('aria-busy', 'true');
      if (!selected) showMessage('正在读取难题…');
      try {
        const incoming = entries(await load());
        if (seq !== loadSeq) return;
        problems = incoming;
        if (selected) selected = problems.find(p => p.id === selected.id) || null;
        $('reviewTotal').textContent = problems.length;
        updateDone();
      } catch (e) {
        if (seq !== loadSeq) return;
        error = e.message;
        select(null);
        list.replaceChildren();
        $('reviewCount').textContent = '读取失败';
        showMessage('无法读取难题：' + error, true);
      } finally {
        if (seq === loadSeq) {
          loading = false;
          list.removeAttribute('aria-busy');
          renderList();
        }
      }
    }

    function paintSquare(i) {
      const tile = squares[i];
      if (!tile) return;
      const base = visibleCells[i], goal = i === selected.target;
      const isHintClue = selected.clues.includes(i);
      const raw = maskClues.checked && E.clueValue(base, selected.wall) >= 0 && !isHintClue ? '?' : base;
      const value = E.clueValue(raw, selected.wall);
      const colored = E.mineWeight(Math.floor(i / selected.n), i % selected.n, selected.multi) === 2;
      const mark = raw === '.' && activeMarks().get(i);
      const known = raw === 'F' ? '已知雷' : raw === '?' ? '已知空' : raw === '.' ? '未知' : '线索 ' + clueLabel(value, selected.wall);
      const clue = hintOpen && isHintClue;
      tile.classList.toggle('rv-hint-clue', clue);
      tile.classList.toggle('weight-two', colored);
      tile.dataset.base = raw === 'F' ? 'flag' : raw === '?' ? 'safe' : raw === '.' ? 'unknown' : 'clue';
      tile.dataset.mark = mark || '';
      tile.textContent = raw === 'F' || mark === 'mine' ? '⚑' : raw === '?' || mark === 'safe' ? '×' :
        value >= 0 ? (selected.wall ? E.wallLabel(value, true) : String(value)) : '';
      tile.classList.toggle('wall-segments', selected.wall && value >= 11);
      tile.setAttribute('aria-label', [coords(i, selected.n), goal ? '目标格' : '', known,
        mark === 'mine' ? '已标雷' : mark === 'safe' ? '已标空' : '', clue ? '原提示线索' : '',
        colored ? '染色格，雷在线索中计 2' : ''].filter(Boolean).join('，'));
    }

    function drawBoard() {
      const { n, cells, target } = selected, reduced = reducedStep !== null;
      viewRows = viewCols = Array.from({ length: n }, (_, i) => i);
      proofCells = [...cells];
      // Hiding removed rows/columns is a display concern only: the proof replay
      // keeps the facts hidden inside those lines, so it must not share the
      // array that gets erased below.
      visibleCells = proofCells.slice();
      if (reduced) {
        for (const step of reduction.steps.slice(0, reducedStep)) {
          if (step.kind === 'fact') proofCells[step.cell] = '.';
          else if (step.kind === 'row') viewRows = viewRows.filter(r => r !== step.line);
          else if (step.kind === 'col') viewCols = viewCols.filter(c => c !== step.line);
          else if (step.kind === 'crop') { viewRows = step.rows; viewCols = step.cols; }
        }
        for (let i = 0; i < n * n; i++) {
          const r = Math.floor(i / n), c = i % n;
          if (!viewRows.includes(r) || !viewCols.includes(c)) visibleCells[i] = '.';
        }
      }
      board.parentElement.style.setProperty('--rv-n', viewCols.length);
      board.parentElement.classList.toggle('is-reduced', reduced);
      board.setAttribute('aria-label', viewRows.length + '×' + viewCols.length + (reduced ? ' 简化盘面' : ' 练习盘面'));
      cursor = target ?? Math.max(0, visibleCells.indexOf('.'));
      squares = [];
      const rows = [];
      for (const r of [-1, ...viewRows]) {
        const header = r === -1;
        const row = node('div', 'rv-board-row' + (header ? ' rv-board-top' : ''));
        row.setAttribute('role', 'row');
        const side = node('span', 'rv-axis', header ? '↘' : r + 1);
        side.setAttribute('role', header ? 'columnheader' : 'rowheader');
        side.setAttribute('aria-label', header ? '坐标' : '第 ' + (r + 1) + ' 行');
        row.append(side);
        for (const c of viewCols) {
          if (header) {
            const head = node('span', 'rv-axis', c + 1);
            head.setAttribute('role', 'columnheader');
            head.setAttribute('aria-label', '第 ' + (c + 1) + ' 列');
            row.append(head);
            continue;
          }
          const i = r * n + c, raw = visibleCells[i];
          const tile = node('button', 'rv-square');
          tile.type = 'button';
          tile.dataset.cell = i;
          tile.tabIndex = i === cursor ? 0 : -1;
          tile.setAttribute('role', 'gridcell');
          if (raw !== '.') tile.setAttribute('aria-disabled', 'true');
          if (i === target) tile.classList.add('rv-target');
          squares[i] = tile;
          paintSquare(i);
          row.append(tile);
        }
        rows.push(row);
      }
      board.replaceChildren(...rows);
    }

    function updateMarkCount() {
      const visible = [...activeMarks().keys()].filter(i => squares[i] && visibleCells[i] === '.').length;
      $('reviewMarkCount').textContent = '已标 ' + visible + ' 格';
      $('reviewClear').disabled = visible === 0;
    }

    function toggleHint(visible) {
      hintOpen = visible;
      hintButton.textContent = visible ? '收起原提示' : '查看原提示';
      hintButton.setAttribute('aria-expanded', String(visible));
      $('reviewHintText').hidden = !visible;
      $('reviewClueLegend').hidden = !visible || selected.clues.length === 0;
      if (!visible && !onlyReduced.checked) {
        stopSimplify();
        if (reducedStep !== null) showReduction(null);
      }
      selected.clues.forEach(paintSquare);
      updateReductionUi();
    }

    function closeProof() {
      proofPanel.hidden = true;
      proofButton.setAttribute('aria-expanded', 'false');
      proofButton.textContent = '查看证明';
    }

    function resetProof() {
      closeProof();
      clearTimeout(proofTimer);
      proofTimer = undefined;
      proofLoaded = false;
      proofBox.replaceChildren();
      proofBox.setAttribute('aria-busy', 'false');
    }

    function stopSimplify() {
      simplifyWorker?.terminate();
      simplifyWorker = null;
      simplifyStatus.textContent = '';
    }

    function reducedMineRange() {
      return reducedStep > 0 ? reduction.steps[reducedStep - 1].mineRange : null;
    }

    function updateReductionUi() {
      const isReduced = reducedStep !== null;
      simplifyButton.hidden = true;
      simplifyButton.textContent = simplifyWorker ? '取消简化' : isReduced ? '恢复原盘面' : '简化盘面';
      proofButton.hidden = !eligible() || (onlyReduced.checked && !isReduced);
      $('reviewOpen').hidden = onlyReduced.checked;
      $('reviewReduction').hidden = !isReduced;
      if (!isReduced) return;
      const { n } = selected, { steps } = reduction;
      const size = viewRows.length + '×' + viewCols.length, originalSize = n + '×' + n;
      const finished = reducedStep === steps.length;
      const countFacts = cells => [...cells].filter(c => c !== '.').length - selected.clues.length;
      $('reviewReductionSummary').textContent = (size === originalSize ? size : originalSize + ' → ' + size) +
        ' · 非提示已知格 ' + countFacts(selected.cells) + ' → ' + countFacts(visibleCells) +
        (finished ? ' · 已无法再单项删减' : '');
      const usesConn = selected.evidence.some(e => e.kind === 'conn');
      const mineRange = reducedMineRange();
      const boundary = [];
      if (mineRange) {
        const { flags, safe, unknown } = mineRange;
        boundary.push('盘外：' + flags + ' 格已知雷、' + safe + ' 格已知空、' + unknown + ' 格未知。');
      }
      if (usesConn && size !== originalSize) {
        boundary.push('删行列后仍按相邻格判定八连通，原盘面与简化盘面上的结论均已验证。');
      }
      if (selected.evidence.some(e => e.kind === 'outside') && size !== originalSize) {
        boundary.push('删行列后的 [O] 盘外边界按简化盘面重新判定，简化盘面已重新验证仍唯一确定目标。');
      }
      $('reviewReductionBoundary').textContent = boundary.join(' ');
      reductionSteps.hidden = onlyReduced.checked || steps.length === 0;
      prevStep.disabled = reducedStep === 0;
      nextStep.disabled = finished;
      const step = steps[reducedStep - 1];
      let detail = '删减前的盘面';
      if (step?.kind === 'crop') detail = '裁去外围，保留 ' + size + ' 的范围';
      if (step?.kind === 'row' || step?.kind === 'col') {
        detail = '移除原盘面的第 ' + (step.line + 1) + (step.kind === 'row' ? ' 行' : ' 列');
      }
      if (step?.kind === 'fact') {
        const fact = selected.cells[step.cell];
        detail = (mineRange && !squares[step.cell] ? '盘外' : '') + coords(step.cell, n) + ' 的' +
          (fact === 'F' ? '旗子' : fact === '?' ? '问号'
          : maskClues.checked ? '已知空格' : '线索 ' + clueLabel(E.clueValue(fact, selected.wall), selected.wall)) + '改为未知';
      }
      $('reviewReductionStep').textContent = '第 ' + reducedStep + ' / ' + steps.length + ' 步 · ' + detail;
    }

    function showRules() {
      const mineRange = reducedMineRange();
      const rules = selected.rules.filter(r => reducedStep === null || r.used || ['multi', 'liar', 'wall', 'total'].includes(r.kind));
      $('reviewRules').textContent = rules.map(r => {
        if (r.kind !== 'total' || reducedStep === null) return r.text;
        if (!r.used) return '[R] 原盘总雷数 ' + r.value + '（原提示未用）';
        if (!mineRange) return r.text;
        const { min, max } = mineRange;
        return '[R] 原盘总雷数 ' + r.value + '，盘内 ' + (min === max ? min : min + '–' + max) + ' 雷';
      }).join(' · ') || '普通扫雷规则';
    }

    function showReduction(step) {
      reducedStep = step;
      resetProof();
      drawBoard();
      showBoard(true);
      showRules();
      updateMarkCount();
      updateReductionUi();
    }

    function showBoard(visible, placeholder = '') {
      board.parentElement.hidden = !visible;
      $('reviewMarkPanel').hidden = !visible;
      const message = $('reviewBoardPlaceholder');
      message.textContent = placeholder;
      message.hidden = visible;
      if (!visible) {
        squares = [];
        board.replaceChildren();
      }
    }

    function applyBoardView() {
      if (!selected) return;
      stopSimplify();
      if (!onlyReduced.checked) { showReduction(null); return; }
      if (reduction && simplifiable()) { showReduction(reduction.steps.length); return; }
      showBoard(false, simplifiable() ? '正在生成简化盘面…'
        : eligible() ? '当前证据使用 [D]/[N]/[X]/[P]/[E]/[S]/[B] 或未明确作用规则，不能用通用简化删除行列。关闭「仅显示简化盘面」可查看原盘面。'
          : '这题未记录目标格或原提示。关闭「仅显示简化盘面」可练习原盘面。');
      resetProof();
      updateReductionUi();
      if (simplifiable()) startSimplify();
    }

    function select(problem) {
      selected = problem;
      resetProof();
      stopSimplify();
      hintOpen = false;
      reduction = problem && canSimplify(problem) ? reductionsByEntry.get(problem.id) || null : null;
      reducedStep = null;
      reductionSteps.open = false;
      updateReductionUi();
      if (!problem) return;
      marks = marksByEntry.get(problem.id) || new Map();
      marksByEntry.set(problem.id, marks);
      reducedMarks = reducedMarksByEntry.get(problem.id) || new Map();
      reducedMarksByEntry.set(problem.id, reducedMarks);
      updateDone();
      $('reviewProblemNumber').textContent = '#' + problem.number;
      $('reviewProblemMeta').textContent = [sourceName[problem.source] || '归档', problem.date].join(' · ');
      $('reviewProblemTitle').textContent = problem.label + ' · ' + problem.n + '×' + problem.n;
      $('reviewProblemIntro').textContent = problem.target == null
        ? '这条记录只保存了盘面，可以自己找一格来推。'
        : '判断目标格 ' + coords(problem.target, problem.n) + ' 是雷还是空。';
      $('reviewTargetLegend').hidden = problem.target == null;
      showRules();
      const hints = problem.clues.map(i => coords(i, problem.n) + '=' + clueLabel(E.clueValue(problem.cells[i], problem.wall), problem.wall));
      hints.push(...problem.rules.filter(r => r.used).map(r => r.text));
      $('reviewHintText').textContent = '原提示用到：' + hints.join('、');
      hintButton.hidden = hints.length === 0;
      $('reviewActionStatus').textContent = hints.length ? '' : '这条记录没有保存原提示。';
      toggleHint(false);
      applyBoardView();
    }

    function mark(i) {
      if (visibleCells[i] !== '.') return;
      const marks = activeMarks();
      if (mode === 'erase' || marks.get(i) === mode) marks.delete(i);
      else marks.set(i, mode);
      paintSquare(i);
      updateMarkCount();
    }

    function moveCursor(i) {
      squares[cursor].tabIndex = -1;
      cursor = i;
      squares[cursor].tabIndex = 0;
    }

    function route(initial = false) {
      const active = location.hash === '#review';
      tool.hidden = active;
      page.hidden = !active;
      document.title = active ? '复习难题 · 14 Minesweeper Variants' : toolTitle;
      if (active) {
        $('reviewTitle').focus({ preventScroll: true });
        window.scrollTo(0, 0);
        if (selected && onlyReduced.checked && !reduction) applyBoardView();
        refresh();
      } else {
        if (simplifyWorker) {
          stopSimplify();
          updateReductionUi();
        }
        showTool(openedOriginal);
        if (!initial) {
          const focus = openedOriginal ? $('mainBoardHeading') : invoker || $('reviewEntry');
          focus.focus({ preventScroll: true });
          focus.scrollIntoView({ block: openedOriginal ? 'start' : 'nearest' });
        }
        openedOriginal = false;
      }
    }

    for (const link of tool.querySelectorAll('a[href="#review"]')) {
      link.addEventListener('click', () => { invoker = link; });
    }
    $('reviewEntry').hidden = false;
    window.addEventListener('hashchange', () => {
      if ((location.hash === '#review') !== !page.hidden) route();
    });
    search.addEventListener('input', renderList);
    source.addEventListener('change', renderList);
    onlyPending.addEventListener('change', renderList);
    onlyReduced.addEventListener('change', () => { saveView(); applyBoardView(); });
    maskClues.addEventListener('change', () => {
      saveView();
      squares.forEach((_, i) => paintSquare(i));
      if (reducedStep !== null) updateReductionUi();
    });
    $('reviewRetry').addEventListener('click', refresh);
    list.addEventListener('click', e => {
      const button = e.target.closest('.rv-row');
      const p = button && problems.find(problem => problem.id === button.dataset.id);
      if (!p) return;
      if (selected?.id !== p.id) {
        select(p);
        list.querySelector('[aria-current="true"]')?.setAttribute('aria-current', 'false');
        button.setAttribute('aria-current', 'true');
      }
      if (window.matchMedia('(max-width: 760px)').matches) {
        $('reviewProblemTitle').focus({ preventScroll: true });
        article.scrollIntoView({ block: 'start' });
      }
    });
    $('reviewDone').addEventListener('click', () => {
      if (completed.has(selected.id)) completed.delete(selected.id);
      else completed.add(selected.id);
      try { localStorage.setItem(doneKey, JSON.stringify([...completed])); } catch (_) {}
      const focusMoves = onlyPending.checked && completed.has(selected.id);
      updateDone();
      renderList();
      if (focusMoves) onlyPending.focus();
    });
    for (const control of article.querySelectorAll('[data-mark]')) {
      control.addEventListener('click', () => {
        mode = control.dataset.mark;
        for (const button of article.querySelectorAll('.rv-modes button')) {
          button.setAttribute('aria-pressed', String(button === control));
        }
      });
    }
    board.addEventListener('focusin', e => {
      if (e.target.matches('.rv-square')) moveCursor(Number(e.target.dataset.cell));
    });
    board.addEventListener('click', e => {
      const cell = e.target.closest('.rv-square');
      if (cell) mark(Number(cell.dataset.cell));
    });
    board.addEventListener('keydown', e => {
      if (!e.target.matches('.rv-square')) return;
      const n = selected.n, r = Math.floor(cursor / n), c = cursor % n;
      const y = viewRows.indexOf(r), x = viewCols.indexOf(c);
      const next = {
        ArrowUp: (viewRows[y - 1] ?? r) * n + c, ArrowDown: (viewRows[y + 1] ?? r) * n + c,
        ArrowLeft: r * n + (viewCols[x - 1] ?? c), ArrowRight: r * n + (viewCols[x + 1] ?? c),
      }[e.key];
      if (next == null) return;
      e.preventDefault();
      squares[next].focus();
    });
    $('reviewClear').addEventListener('click', () => {
      const marks = activeMarks();
      const indexes = [...marks.keys()];
      marks.clear();
      indexes.forEach(paintSquare);
      updateMarkCount();
      board.querySelector('[tabindex="0"]')?.focus();
    });
    hintButton.addEventListener('click', () => toggleHint(!hintOpen));
    function startSimplify() {
      const fail = message => {
        stopSimplify();
        updateReductionUi();
        if (onlyReduced.checked) showBoard(false, message + ' 关闭「仅显示简化盘面」可查看原盘面。');
        else simplifyStatus.textContent = message;
      };
      try {
        if (!canSimplify(selected)) {
          fail('当前提示证据包含会随删行列改变含义的规则，或没有明确作用规则，不能交给通用盘面简化。');
          return;
        }
        const worker = new Worker('review_model.js?v=8');
        simplifyWorker = worker;
        worker.onmessage = ({ data }) => {
          if (simplifyWorker !== worker) return;
          if (data.error) { fail(data.error); return; }
          stopSimplify();
          reduction = data.result;
          reductionsByEntry.set(selected.id, reduction);
          showReduction(reduction.steps.length);
        };
        worker.onerror = e => {
          if (simplifyWorker !== worker) return;
          e.preventDefault();
          fail('无法运行盘面简化，请刷新页面后重试。');
        };
        if (!onlyReduced.checked) simplifyStatus.textContent = '正在验证可删的行列和已知格…';
        updateReductionUi();
        const { grid, target, evidence, multi, liar, wall } = selected;
        worker.postMessage({ grid, target, evidence, multi, liar, wall });
      } catch (_) { fail('无法启动盘面简化，请刷新页面后重试。'); }
    }
    simplifyButton.addEventListener('click', () => {
      if (simplifyWorker) {
        stopSimplify();
        updateReductionUi();
      } else if (reducedStep !== null) showReduction(null);
      else if (reduction) showReduction(reduction.steps.length);
      else startSimplify();
    });
    prevStep.addEventListener('click', () => {
      showReduction(reducedStep - 1);
      if (prevStep.disabled) nextStep.focus();
    });
    nextStep.addEventListener('click', () => {
      showReduction(reducedStep + 1);
      if (nextStep.disabled) prevStep.focus();
    });
    $('reviewCloseProof').addEventListener('click', () => { closeProof(); proofButton.focus(); });
    function compactProofProblem(p) {
      // 简化后的紧凑盘面才是读者看到的盘面，证明也应直接建立在它上面。
      // 其它已知格（非提示线索、旗子）只保留为安全/雷事实，不再保留线索读数。
      // D/N/X/P/E 的格关系或读数随删行列改变，S/B 是整盘约束；紧凑盘面不能沿用同一证明。
      if (reducedMineRange() || compactBlocked(p)) return null;
      const height = viewRows.length, width = viewCols.length;
      const kinds = new Set(p.evidence.map(e => e.kind));
      // [O] 的板外边界随盘面形状变化，[Q] 的 2×2 方块也不能靠补雷/空保形；
      // 总雷数简化依赖盘外剩余的已知格，也不在紧凑盘面上重报。
      if (kinds.has('total')) return null;
      if (height !== width && (kinds.has('outside') || kinds.has('quad'))) return null;
      const N = Math.max(height, width);
      const mapCell = cell => {
        const y = viewRows.indexOf(Math.floor(cell / p.n)), x = viewCols.indexOf(cell % p.n);
        return y >= 0 && x >= 0 ? y * N + x : -1;
      };
      const target = mapCell(p.target);
      if (target < 0) return null;
      const evidence = p.evidence.map(e => e.kind === 'clue' ? { ...e, cell: mapCell(e.cell) } : e);
      if (evidence.some(e => e.kind === 'clue' && e.cell < 0)) return null;
      const clueCells = new Set(p.evidence.filter(e => e.kind === 'clue').map(e => e.cell));
      const rows = viewRows.map(r => viewCols.map(c => {
        const i = r * p.n + c, ch = proofCells[i];
        return ch >= '0' && ch <= '9' && !clueCells.has(i) ? '?' : ch;
      }).join('') + '?'.repeat(N - width));
      while (rows.length < N) rows.push('?'.repeat(N));
      return { problem: { ...p, grid: rows, target }, evidence, padded: height !== width };
    }
    proofButton.addEventListener('click', () => {
      if (!proofPanel.hidden) { closeProof(); return; }
      const p = selected;
      const simplified = reducedStep !== null;
      const compact = simplified ? compactProofProblem(p) : null;
      const grid = compact ? compact.problem.grid : simplified
        ? p.grid.map((_, r) => proofCells.slice(r * p.n, (r + 1) * p.n).join(''))
        : p.grid;
      const proofProblem = compact ? compact.problem : { ...p, grid };
      const proofEvidence = compact ? compact.evidence : p.evidence;
      proofPanel.hidden = false;
      proofButton.setAttribute('aria-expanded', 'true');
      proofButton.textContent = '收起证明';
      const compactConn = simplified && p.evidence.some(e => e.kind === 'conn') &&
        (viewRows.length !== p.n || viewCols.length !== p.n);
      $('reviewProofTitle').textContent = compact ? (compact.padded ? '简化盘面的形式化证明（补足方形）' : '简化盘面的形式化证明')
        : compactConn || reducedMineRange() ? '简化事实的形式化证明（按原棋盘）'
        : simplified ? '简化盘面的形式化证明' : '形式化证明';
      $('reviewProofTitle').focus({ preventScroll: true });
      proofPanel.scrollIntoView({ block: 'start' });
      if (proofLoaded || proofBox.getAttribute('aria-busy') === 'true') return;
      proofBox.setAttribute('aria-busy', 'true');
      proofBox.textContent = '正在生成并校验证明…';
      const timer = setTimeout(async () => {
        const current = () => proofTimer === timer;
        try {
          const result = await renderProof(proofBox, proofProblem, proofEvidence, current);
          if (current()) proofLoaded = !!result;
        } catch (e) {
          if (proofTimer === timer) proofBox.textContent = '无法显示证明：' + e.message;
        } finally {
          if (proofTimer === timer) proofBox.setAttribute('aria-busy', 'false');
        }
      }, 30);
      proofTimer = timer;
    });
    $('reviewOpen').addEventListener('click', () => {
      try {
        open(selected);
        openedOriginal = true;
        location.hash = '';
      } catch (e) { $('reviewActionStatus').textContent = e.message; }
    });
    route(true);
    return { refreshIfOpen: () => { if (!page.hidden) refresh(); } };
  }

  window.HintReview = { mount, normalizedVariant, variantOfRules };
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = { entries, normalizedVariant, variantOfRules, variantName, clueLimit, compactBlocked, canSimplify };
  }
})();
