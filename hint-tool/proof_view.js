/* Common proof card layout, board figures, and region notation. */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory(require('./engine.js'), require('./proof_core.js'));
  } else {
    root.HintProofView = factory(root.HintEngine, root.HintProofCore);
  }
})(typeof self !== 'undefined' ? self : this, function (E, Core) {
  'use strict';
  const { MINE, SAFE, UNK, cellName, valText } = Core;

  const PATH_COLORS = [
    ['蓝', '#4ea3ff'], ['橙', '#ff9f43'], ['青', '#2fe0c8'], ['紫', '#c08cff'],
    ['粉', '#ff87b3'], ['绿', '#93d65b'], ['黄', '#e9c85b'], ['灰', '#b7c4d5'],
  ];
  function caseBadge(i) { return String.fromCharCode(0x2460 + i); }

  function escHtml(s) {
    return String(s).replace(/[&<>"']/g, m => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[m]));
  }

  function baseChar(proof, i) {
    const row = proof.rows[Math.floor(i / proof.N)];
    return row[i % proof.N];
  }

  function evidenceSet(proof) {
    const st = new Set();
    for (const c of proof.clues) st.add(c.cell);
    return st;
  }

  // Each card assigns its own letters starting from A, in the order the cards introduce
  // the cells (earlier = more important). A cell is not forced to keep a letter across cards.
  function labeler(cells) {
    const map = new Map();
    for (const c of cells) {
      if (c == null || map.has(c)) continue;
      const k = map.size;
      map.set(c, String.fromCharCode(65 + (k % 26)) + (k >= 26 ? String(Math.floor(k / 26)) : ''));
    }
    return {
      map,
      of: (c) => {
        if (!map.has(c)) {
          const k = map.size;
          map.set(c, String.fromCharCode(65 + (k % 26)) + (k >= 26 ? String(Math.floor(k / 26)) : ''));
        }
        return map.get(c);
      },
    };
  }

  const SCENARIO_COLORS = [
    { key: 'red', label: '红', value: '#ff453a' },
    { key: 'green', label: '绿', value: '#30d158' },
    { key: 'blue', label: '蓝', value: '#0a84ff' },
  ];

  function scenarioCellList(value, index) {
    if (Array.isArray(value)) return value.slice();
    if (value instanceof Set) return [...value];
    throw new Error(`第${index + 1}种方案的雷位无效`);
  }

  function normalizeScenarioMines(value) {
    if (value === undefined) return [];
    if (!Array.isArray(value))
      throw new Error('scenarioMines 必须是逐种方案列出的雷位数组');
    return value.map((entry, index) => {
      let cells, label = null;
      if (Array.isArray(entry) || entry instanceof Set) {
        cells = scenarioCellList(entry, index);
      } else if (entry && typeof entry === 'object') {
        const raw = entry.cells ?? entry.mines;
        cells = scenarioCellList(raw, index);
        if (entry.label !== undefined && entry.label !== null)
          label = String(entry.label);
      } else {
        throw new Error(`第${index + 1}种方案的雷位无效`);
      }
      if (cells.some(cell => !Number.isInteger(cell)))
        throw new Error(`第${index + 1}种方案含有无效格号`);
      const sortedCells = cells.slice().sort((a, b) => a - b);
      if (new Set(sortedCells).size !== sortedCells.length)
        throw new Error(`第${index + 1}种方案重复列出同一格`);
      return { number: index + 1, cells: sortedCells, label };
    });
  }

  function scenarioDotsConfig(value) {
    if (value === undefined || value === null || value === false) return null;
    if (value === true) return {};
    if (Array.isArray(value)) return { labels: value };
    if (typeof value === 'object') {
      if (value.enabled === false) return null;
      return value;
    }
    throw new Error('scenarioDots 必须是布尔值、标签数组或配置对象');
  }

  function scenarioDotsPlan(proof, state, opts) {
    const config = scenarioDotsConfig(opts.scenarioDots);
    if (!config) return null;
    const scenarios = normalizeScenarioMines(opts.scenarioMines);
    if (!scenarios.length) return null;
    const totalCells = proof.N * proof.N;
    for (const scenario of scenarios) {
      for (const cell of scenario.cells) {
        if (cell < 0 || cell >= totalCells)
          throw new Error(`第${scenario.number}种方案含越界格 ${cell}`);
        if (baseChar(proof, cell) === 'F' || state[cell] === MINE) continue;
        if (baseChar(proof, cell) !== '.' || state[cell] !== UNK)
          throw new Error(`第${scenario.number}种方案不能把已知格 ${cell} 标成候选雷`);
      }
    }
    if (config.labels !== undefined && !Array.isArray(config.labels))
      throw new Error('scenarioDots.labels 必须是标签数组');
    if (Array.isArray(config.labels) && config.labels.length !== scenarios.length)
      throw new Error('scenarioDots.labels 必须与方案数量一致');
    const labels = scenarios.map((scenario, index) => {
      let configured = config.labels?.[index];
      if (configured && typeof configured === 'object') configured = configured.label;
      const label = scenario.label ?? (configured === undefined || configured === null
        ? `第${index + 1}种` : String(configured));
      if (!label.trim()) throw new Error(`第${index + 1}种方案缺少图例编号`);
      return label;
    });
    const boards = [];
    for (let offset = 0; offset < scenarios.length; offset += SCENARIO_COLORS.length) {
      const group = scenarios.slice(offset, offset + SCENARIO_COLORS.length)
        .map((scenario, index) => ({
          ...scenario,
          label: labels[scenario.number - 1],
          color: SCENARIO_COLORS[index],
        }));
      const byCell = new Map();
      for (const scenario of group) {
        for (const cell of scenario.cells) {
          if (baseChar(proof, cell) !== '.' || state[cell] !== UNK) continue;
          if (!byCell.has(cell)) byCell.set(cell, []);
          byCell.get(cell).push(scenario);
        }
      }
      boards.push({
        number: boards.length + 1,
        indices: group.map(scenario => scenario.number),
        group,
        byCell,
      });
    }
    return {
      total: scenarios.length,
      boards,
      caption: config.caption ?? config.title ??
        '圆点表示该颜色方案在该格有雷；同一格可并列多种颜色。',
    };
  }

  function weightBadgeMarkup() {
    return '<span class="pweight-badge" data-weight-badge="2" aria-label="重格：每颗雷计两次" style="position:absolute;right:0;bottom:0;padding:0 1px;border-radius:2px;background:rgba(10,10,10,.78);color:#fff;box-shadow:0 0 0 1px rgba(255,255,255,.55);font:700 7px/8px ui-sans-serif,system-ui,sans-serif;z-index:7;pointer-events:none">×2</span>';
  }

  function weightLegendMarkup(N) {
    const swatch = (heavy, label) => {
      const cls = heavy ? 'pc blank weight-two' : 'pc blank';
      return `<span style="display:inline-flex;align-items:center;gap:3px;white-space:nowrap"><span class="pfig" style="display:inline-grid;grid-template-columns:1fr;padding:1px;border:1px solid #333;border-radius:2px;background:#000"><span class="${cls}" style="width:16px;height:16px;font:700 7px/1 ui-sans-serif,system-ui,sans-serif;${heavy ? 'color:#fff;text-shadow:0 0 2px #000;' : 'font-size:0;'}">${heavy ? '×2' : ''}</span></span><span>${escHtml(label)}</span></span>`;
    };
    return `<div class="pweight-legend" data-weight-legend="1" style="display:flex;flex-wrap:wrap;gap:3px 8px;max-width:${N * 25 + 11}px;margin-top:5px;font:600 10px/1.4 ui-sans-serif,system-ui,sans-serif;color:#b5b5b5">` +
      swatch(true, '重格：每颗雷计两次') +
      swatch(false, '普通格：每颗雷计一次') + '</div>';
  }

  // Render one miniature board figure of `state`.
  function renderFigure(proof, state, opts) {
    opts = opts || {};
    if (proof.displayFacts?.size) {
      state = state.slice();
      for (const [cell,val] of proof.displayFacts) if (state[cell] === -1) state[cell] = val;
    }
    const N = proof.N;
    // Local arrangement cards crop to the smallest window containing the
    // relevant clue rings/facts. Cell indices stay global, so letters, colors
    // and fact references remain identical to the full-board notation.
    let crop = null;
    if (opts.crop != null) {
      const c = opts.crop;
      if (!c || !Number.isInteger(c.r0) || !Number.isInteger(c.c0) ||
          !Number.isInteger(c.r1) || !Number.isInteger(c.c1) ||
          c.r0 < 0 || c.c0 < 0 || c.r1 >= N || c.c1 >= N ||
          c.r0 > c.r1 || c.c0 > c.c1)
        throw new Error('局部盘面裁切范围无效');
      crop = c;
    }
    const localClues = opts.localClues != null
      ? new Set(opts.localClues) : null;
    const scenarioPlan = scenarioDotsPlan(proof, state, opts);
    const scenarioOnlyBoard = opts.scenarioOnly === true && scenarioPlan &&
      scenarioPlan.boards.length === 1 ? scenarioPlan.boards[0] : null;
    const scenarioDotsMarkup = (marks, cell) => marks?.length
      ? `<span class="pscenario-dots" style="position:absolute;right:1px;bottom:1px;display:flex;gap:1px;align-items:center;line-height:0;pointer-events:none;z-index:7">` +
        marks.map(scenario => `<span class="pscenario-dot" data-scenario="${scenario.number}" data-cell="${cell}" data-scenario-color="${scenario.color.key}" aria-label="${escHtml(scenario.color.label)}点：${escHtml(scenario.label)}在此格有雷" style="display:block;width:4px;height:4px;border-radius:50%;background:${scenario.color.value};box-shadow:0 0 0 1px rgba(0,0,0,.6)"></span>`).join('') +
        '</span>'
      : '';
    const scenarioLegendMarkup = board => board.group.map(scenario =>
      `<span data-scenario-legend="${scenario.number}" style="display:inline-flex;align-items:center;gap:3px;white-space:nowrap">` +
      `<span aria-hidden="true" style="display:inline-block;width:6px;height:6px;border-radius:50%;background:${scenario.color.value};box-shadow:0 0 0 1px rgba(0,0,0,.6)"></span>` +
      `<span style="color:${scenario.color.value};font-weight:700">${escHtml(scenario.label)}</span></span>`).join('');
    const evSet = evidenceSet(proof);
    const letters = opts.letters || new Map();
    const clueBadges = opts.clueBadges || new Map();
    const useCells = opts.useCells || new Set();
    const newCells = opts.newCells || new Set();
    const badCells = opts.badCells || new Set();
    const focusCells = opts.focusCells || new Set();
    const cutsetCells = opts.cutsetCells || new Set();
    const sharedCells = opts.sharedCells || new Set();
    const routeColors = new Map();
    if (opts.routeSets) {
      opts.routeSets.forEach((set, idx) => {
        for (const c of set) {
          if (!routeColors.has(c)) routeColors.set(c, []);
          routeColors.get(c).push(PATH_COLORS[idx % PATH_COLORS.length][1]);
        }
      });
    }
    const routePaths = Array.isArray(opts.routePaths) ? opts.routePaths : [];
    const hasRoutePaths = routePaths.length > 0;
    const assumedSet = new Set(opts.assumedCells || []);
    // Bottleneck "≥1" regions. If a region's cells form a filled axis-aligned rectangle
    // (e.g. a 2x1 pair), draw one big purple "≥1" overlay; otherwise outline each cell.
    const rawRegions = [];
    if (opts.cutsetRegions) for (const reg of opts.cutsetRegions) rawRegions.push(reg);
    if (cutsetCells.size) rawRegions.push([...cutsetCells]);
    const seenReg = new Set();
    const regionCells = new Set();
    const regionRects = [];
    // "groupRegions" are pigeonhole groups shown as a purple "≥1" box even when a member
    // cell has just been assigned (e.g. clue-cut: S={A,B} has ≥1 mine, and A just became a mine).
    for (const grp of (opts.groupRegions || [])) {
      if (!grp || grp.length < 2) continue;
      const cells = grp.slice();
      const key = cells.slice().sort((a, b) => a - b).join(',');
      if (seenReg.has(key)) continue;
      seenReg.add(key);
      let r0 = N, r1 = -1, c0 = N, c1 = -1;
      for (const c of cells) {
        const r = Math.floor(c / N), cc = c % N;
        if (r < r0) r0 = r; if (r > r1) r1 = r;
        if (cc < c0) c0 = cc; if (cc > c1) c1 = cc;
      }
      if ((r1 - r0 + 1) * (c1 - c0 + 1) === cells.length) regionRects.push({ r0, r1, c0, c1, label: null });
      else for (const c of cells) regionCells.add(c);
    }
    const cutsetLabels = opts.cutsetLabels || new Map(); // sorted-cell-key -> single group letter
    const groupBadge = new Map();
    for (const reg of rawRegions) {
      if (!reg || reg.length < 2) continue;
      const cells = reg.filter(c => state[c] === UNK);
      if (cells.length !== reg.length) continue; // region resolved/changed: stop showing it
      const key = cells.slice().sort((a, b) => a - b).join(',');
      if (seenReg.has(key)) continue;
      seenReg.add(key);
      const label = cutsetLabels.get(key) || null;
      let r0 = N, r1 = -1, c0 = N, c1 = -1;
      for (const c of cells) {
        const r = Math.floor(c / N), cc = c % N;
        if (r < r0) r0 = r; if (r > r1) r1 = r;
        if (cc < c0) c0 = cc; if (cc > c1) c1 = cc;
      }
      if ((r1 - r0 + 1) * (c1 - c0 + 1) === cells.length) regionRects.push({ r0, r1, c0, c1, label });
      else {
        for (const c of cells) regionCells.add(c);
        if (label) groupBadge.set(cells.slice().sort((a, b) => a - b)[0], label);
      }
    }
    const r0 = crop ? crop.r0 : 0, c0 = crop ? crop.c0 : 0;
    const r1 = crop ? crop.r1 : N - 1, c1 = crop ? crop.c1 : N - 1;
    const width = c1 - c0 + 1;
    let html = `<div class="pfig" style="grid-template-columns:repeat(${width},1fr)${opts.lineSets || hasRoutePaths ? ';position:relative' : ''}">`;
    for (let r = r0; r <= r1; r++) for (let c = c0; c <= c1; c++) {
      const i = r * N + c;
      const ch = baseChar(proof, i);
      const st = state[i];
      let cls = 'pc', txt = '';
      const clue = E.clueValue(ch, proof.wall);
      const shownClue = clue >= 0 && (!localClues || localClues.has(i));
      if (shownClue) {
        txt = proof.wall ? E.wallLabel(clue, true) : String(clue); cls += evSet.has(i) ? ' hl' : ' known';
        if (proof.wall && clue >= 11) cls += ' wall-segments' + (txt.includes('\n') ? ' wall-stacked' : '');
      } else if (clue >= 0) {
        // A visible number that is not one of this card's clues is only a
        // known-safe board fact. Showing "?" keeps it from looking like an
        // extra clue silently used by the local enumeration.
        txt = '?'; cls += ' q';
      } else if (ch === '?') {
        txt = '?'; cls += ' q';
      } else if (ch === 'F') {
        txt = '⚑'; cls += ' flag';
      } else if (st === MINE) {
        txt = '雷'; cls += ' mine';
      } else if (st === SAFE) {
        txt = '空'; cls += ' safe';
      } else {
        txt = ''; cls += ' blank';
      }
      if (opts.targetCell === i) {
        cls += ' target';
        if (st === UNK) txt = '!';
      }
      // This is a label for the entire outlined region, not a cell assignment.
      if (opts.caseRegion?.anchor === i && st === UNK) txt = opts.caseRegion.label;
      if (sharedCells.has(i)) cls += ' shared';
      if (opts.regionColors?.has(i)) cls += ' wr wr-' + opts.regionColors.get(i);
      if (opts.pathReached?.has(i)) cls += ' preached';
      if (opts.pathFrontier?.has(i)) cls += ' pfrontier';
      if (regionCells.has(i)) cls += ' cutset';
      if (useCells.has(i)) cls += ' use';
      if (focusCells.has(i)) cls += ' focus';
      if (newCells.has(i)) cls += ' new';
      if (badCells.has(i)) cls += ' bad';
      if (assumedSet.has(i)) cls += ' assumed';
      if (opts.boundCells?.has(i)) cls += ' pbound';
      let badges = '';
      if (shownClue && clueBadges.has(i)) badges += `<span class="pbadge c${opts.insetClueBadges || proof.wall ? ' pinset' : ''}">${escHtml(clueBadges.get(i))}</span>`;
      let letter = letters.get(i);
      if (letter == null && groupBadge.has(i)) letter = groupBadge.get(i);
      if (letter != null) badges += `<span class="pbadge">${escHtml(letter)}</span>`;
      const regionMark = opts.regionMarks?.get(i);
      if (regionMark) badges += `<span class="pregmark${opts.caseMarks ? ' pcase-mark' : ''}">${escHtml(regionMark)}</span>`;
      const heavyCell = E.mineWeight(r, c, proof.multi) === 2;
      if (heavyCell) cls += ' weight-two';
      if (opts.weightBadges && heavyCell) badges += weightBadgeMarkup();
      const colors = routeColors.get(i);
      // Only add this fallback if no cell marker or group outline already identifies the cell.
      if (opts.outlineUnmarkedLetters !== false && letters.has(i) && cls === 'pc blank' && !colors &&
          !regionRects.some(({ r0, r1, c0, c1 }) => r0 <= r && r <= r1 && c0 <= c && c <= c1)) {
        cls += ' pcountref';
      }
      const route = colors ? `<span class="proute" aria-hidden="true" style="box-shadow:${colors.map((color, j) => `inset 0 0 0 ${j + 1}px ${color}`).join(',')}"></span>` : '';
      const regionLabel = opts.regionLabels?.get(i);
      const title = regionLabel ? ` title="${escHtml(regionLabel)} ${cellName(N, i)}"` : '';
      const layers = (opts.countRegions || []).filter(g => g.cells.includes(i));
      const tint = layers.length ? layers[0].color + '33' : '';
      const regionTitle = layers.length ? ` title="${escHtml(layers[0].label)} ${cellName(N,i)}"` : title;
      const scenarioDots = scenarioOnlyBoard
        ? scenarioDotsMarkup(scenarioOnlyBoard.byCell.get(i), i) : '';
      const cellBody = `${badges}${escHtml(txt)}${route}${scenarioDots}`;
      const body = hasRoutePaths
        ? `<span class="proute-content" style="position:relative;z-index:6;display:flex;align-items:center;justify-content:center;width:100%;height:100%;pointer-events:none;text-shadow:0 1px 2px rgba(0,0,0,.85)">${cellBody}</span>`
        : cellBody;
      html += `<div class="${cls}" style="grid-row:${r - r0 + 1};grid-column:${c - c0 + 1}${tint ? ';background:' + tint : ''}"${regionTitle}>${body}</div>`;
    }
    for (const rect of regionRects) {
      const labHtml = rect.label ? `<span class="pcutletter">${escHtml(rect.label)}</span>` : '';
      html += `<div class="pcutset" style="grid-row:${rect.r0 + 1}/${rect.r1 + 2};grid-column:${rect.c0 + 1}/${rect.c1 + 2}">${labHtml}<span class="pcutcnt">≥1</span></div>`;
    }
    (opts.quadTops || []).forEach((top, i) => {
      const r = Math.floor(top / N) + 1, c = top % N + 1;
      if (r < 1 || r >= N || c < 1 || c >= N) return;
      html += `<div class="pquadbox" style="grid-row:${r}/${r + 2};grid-column:${c}/${c + 2}"><span>${i + 1}</span></div>`;
    });
    for (const [index, cells] of (opts.lineSets || []).entries()) {
      const from = cells[0], to = cells.at(-1), color = opts.lineColors?.[index] || '#eed64c';
      const x = 16.5 + 25 * (from % N), y = 16.5 + 25 * Math.floor(from / N);
      const dx = 25 * (to % N - from % N), dy = 25 * (Math.floor(to / N) - Math.floor(from / N));
      const length = Math.hypot(dx, dy);
      html += `<span class="ptriple-line" data-from="${from}" data-to="${to}" data-color="${color}" aria-hidden="true" style="position:absolute;left:${x}px;top:${y}px;width:${length}px;height:2px;background:${color};opacity:.8;transform:rotate(${Math.atan2(dy, dx)}rad);transform-origin:0 50%;pointer-events:none;z-index:5"></span>`;
    }
    for (const path of routePaths) {
      const cells = Array.isArray(path.cells) ? path.cells : [];
      const color = path.color || PATH_COLORS[0][1];
      const pathId = path.id || '';
      for (let index = 1; index < cells.length; index++) {
        const from = cells[index - 1], to = cells[index];
        if (!Number.isInteger(from) || !Number.isInteger(to) ||
            from < 0 || from >= N * N || to < 0 || to >= N * N) continue;
        const x = 16.5 + 25 * (from % N), y = 16.5 + 25 * Math.floor(from / N);
        const dx = 25 * (to % N - from % N), dy = 25 * (Math.floor(to / N) - Math.floor(from / N));
        const length = Math.hypot(dx, dy);
        html += `<span class="proute-seg" data-route-path="${escHtml(pathId)}" data-from="${from}" data-to="${to}" data-color="${escHtml(color)}" aria-hidden="true" style="position:absolute;left:${x}px;top:${y}px;width:${length}px;height:2.5px;background:${escHtml(color)};opacity:.9;transform:rotate(${Math.atan2(dy, dx)}rad);transform-origin:0 50%;pointer-events:none;z-index:4;border-radius:2px"></span>`;
      }
    }
    for (const line of (opts.boardLines || [])) {
      const row = line.kind === 'row' ? `${line.index + 1}/${line.index + 2}` : `1/${N + 1}`;
      const col = line.kind === 'col' ? `${line.index + 1}/${line.index + 2}` : `1/${N + 1}`;
      html += `<span class="pboard-line" data-kind="${line.kind}" data-index="${line.index}" aria-label="${line.label}" style="grid-row:${row};grid-column:${col};position:relative;box-sizing:border-box;border:1.5px solid ${line.color};border-radius:3px;pointer-events:none;z-index:5"></span>`;
    }
    for(const [a,b] of opts.blockedEdges||[]){
      const x=16.5+12.5*(a%N+b%N),y=16.5+12.5*(Math.floor(a/N)+Math.floor(b/N));
      html+=`<span class="pedge-cut" data-from="${a}" data-to="${b}" aria-hidden="true" style="left:${x}px;top:${y}px">×</span>`;
    }
    const mainFigure = html + '</div>' +
      (opts.weightLegend ? weightLegendMarkup(N) : '');
    if (!scenarioPlan) return mainFigure;
    if (scenarioOnlyBoard) {
      const board = scenarioOnlyBoard;
      const legend = scenarioLegendMarkup(board);
      const caption = scenarioPlan.caption
        ? `<div class="pscenario-caption" style="max-width:${N * 25 + 11}px;font:600 10.5px/1.4 ui-sans-serif,system-ui,sans-serif;color:#b8c2cc">${escHtml(scenarioPlan.caption)}</div>`
        : '';
      return `<div class="pscenario-compare pscenario-single" data-scenario-count="${scenarioPlan.total}" data-scenario-boards="1" style="display:flex;flex-direction:column;gap:5px;align-items:flex-start">` +
        `<div class="pscenario-board pscenario-merged" data-scenario-board="${board.number}" data-scenario-indices="${board.indices.join(',')}" style="display:flex;flex-direction:column;gap:5px;align-items:flex-start">` +
        mainFigure +
        `<div class="pscenario-legend" style="display:flex;flex-wrap:wrap;gap:3px 8px;max-width:${N * 25 + 11}px;font:600 10.5px/1.4 ui-sans-serif,system-ui,sans-serif">${legend}</div>` +
        '</div>' + caption + '</div>';
    }

    const renderScenarioBoard = board => {
      let boardHtml = `<div class="pfig" style="grid-template-columns:repeat(${N},1fr)">`;
      for (let i = 0; i < N * N; i++) {
        const r = Math.floor(i / N), c = i % N;
        const ch = baseChar(proof, i);
        const st = state[i];
        const clue = E.clueValue(ch, proof.wall);
        let cls = 'pc', txt = '';
        if (clue >= 0) {
          txt = proof.wall ? E.wallLabel(clue, true) : String(clue);
          cls += evSet.has(i) ? ' hl' : ' known';
          if (proof.wall && clue >= 11) cls += ' wall-segments' + (txt.includes('\n') ? ' wall-stacked' : '');
        } else if (ch === '?') {
          txt = '?'; cls += ' q';
        } else if (ch === 'F') {
          txt = '⚑'; cls += ' flag';
        } else if (st === MINE) {
          txt = '雷'; cls += ' mine';
        } else if (st === SAFE) {
          txt = '空'; cls += ' safe';
        } else {
          cls += ' blank';
        }
        if (opts.targetCell === i) {
          cls += ' target';
          if (st === UNK) txt = '!';
        }
        if (clue >= 0 && useCells.has(i)) cls += ' use';
        const heavyCell = E.mineWeight(r, c, proof.multi) === 2;
        if (heavyCell) cls += ' weight-two';
        let badges = '';
        if (clueBadges.has(i))
          badges += `<span class="pbadge c${opts.insetClueBadges || proof.wall ? ' pinset' : ''}">${escHtml(clueBadges.get(i))}</span>`;
        if (opts.weightBadges && heavyCell) badges += weightBadgeMarkup();
        const dots = scenarioDotsMarkup(board.byCell.get(i), i);
        boardHtml += `<div class="${cls}" style="grid-row:${r + 1};grid-column:${c + 1}">${badges}${escHtml(txt)}${dots}</div>`;
      }
      return boardHtml + '</div>';
    };

    const boardsHtml = scenarioPlan.boards.map(board => {
      const legend = scenarioLegendMarkup(board);
      return `<div class="pscenario-board" data-scenario-board="${board.number}" data-scenario-indices="${board.indices.join(',')}" style="display:flex;flex-direction:column;gap:5px;align-items:flex-start">` +
        renderScenarioBoard(board) +
        `<div class="pscenario-legend" style="display:flex;flex-wrap:wrap;gap:3px 8px;max-width:${N * 25 + 11}px;font:600 10.5px/1.4 ui-sans-serif,system-ui,sans-serif">${legend}</div>` +
        '</div>';
    }).join('');
    return `<div class="pscenario-compare" data-scenario-count="${scenarioPlan.total}" data-scenario-boards="${scenarioPlan.boards.length}" style="display:flex;flex-direction:column;gap:7px;align-items:flex-start">` +
      `<div class="pscenario-original" data-scenario-role="original">${mainFigure}</div>` +
      `<div class="pscenario-caption" style="max-width:${N * 25 + 11}px;font:600 10.5px/1.4 ui-sans-serif,system-ui,sans-serif;color:#b8c2cc">${escHtml(scenarioPlan.caption)}</div>` +
      `<div class="pscenario-boards" style="display:flex;flex-wrap:wrap;gap:8px;align-items:flex-start">${boardsHtml}</div>` +
      '</div>';
  }

  function cardHtml(fig, text, cls, footer = '', textStyle = '') {
    const style = textStyle ? ` style="${escHtml(textStyle)}"` : '';
    return `<div class="pstep${cls ? ' ' + cls : ''}"><div class="pstep-fig">${fig}</div><div class="pstep-text"${style}>${text}</div>${footer}</div>`;
  }

  function conclusionHeading(number, outcome, label = '结论') {
    const role = String(label || '结论').trim() || '结论';
    if (typeof outcome !== 'string' || !outcome.trim()) throw new Error(`${role} ${number} 缺少推导结果`);
    return `<b class="pstep-title">${escHtml(role)} ${number}：${outcome}</b>`;
  }

  function conclusionCard(figure, number, outcome, lines, className, details = '', textStyle = '', label = '结论') {
    const text = Array.isArray(lines) ? lines.join('<br>') : lines;
    return cardHtml(figure, conclusionHeading(number, outcome, label) + '<br>' + text, className, details, textStyle)
      .replace(/^<div class="pstep/, `<div data-proof-number="${number}" class="pstep`);
  }

  // A local-arrangement conclusion card has no full-board .pstep-fig: every
  // figure inside it is a deliberately cropped local board supplied in the
  // body. The title/text still come from the shared writer.
  function localCardHtml(number, outcome, bodyHtml, className = '', textStyle = '') {
    const style = textStyle ? ` style="${escHtml(textStyle)}"` : '';
    return `<div data-proof-number="${number}" class="pstep pwall-local-card${className ? ' ' + className : ''}">` +
      `<div class="pstep-text"${style}>${conclusionHeading(number, outcome)}<br>${bodyHtml}</div></div>`;
  }

  function assignmentTitle(conclusions, nameGroup) {
    return [SAFE, MINE].map(val => {
      const cells = conclusions.filter(c => c.val === val).map(c => c.cell);
      return cells.length && `${nameGroup(cells)} ${cells.length === 1 ? '必' : '全'}为${valText(val)}`;
    }).filter(Boolean).join('；');
  }

  function lettersList(cells, lab) {
    return cells.map(c => `<b>${escHtml(lab.of(c))}</b>`).join('、');
  }

  function countWords(fact, val=MINE) {
    const fixed=fixedCountWords(fact);
    if(fixed)return fixed;
    const prefix=fact.side==='exact'?'恰有':(fact.side==='min')===(val===MINE)?'至少有':'至多有';
    return `${prefix} ${val===MINE?fact.value+' 颗雷':(fact.cells.length-fact.value)+' 个空格'}`;
  }

  function fixedCountWords(fact){
    if(!fact.cells.length)return '';
    if(fact.side!=='min'&&fact.value===0)return fact.cells.length===1?'为空':'均为空';
    if(fact.side!=='max'&&fact.value===fact.cells.length)return fact.cells.length===1?'有雷':'全为雷';
    return '';
  }

  function sumOf(cells, nameCell) { return cells.map(nameCell).join(' + ') || '0'; }

  function scaledSum(cells, k, nameSum) {
    const s = nameSum(cells);
    return k === 1 ? s : `${k} × ${cells.length === 1 ? s : `(${s})`}`;
  }

  function linearNotation(nameCell, region) {
    const parts = region ? region.summands
      : terms => terms.map(([c, k]) => k === 1 ? nameCell(c) : `${k} × ${nameCell(c)}`);
    const sum = terms => parts(terms).join(' + ') || '0';
    const negation = form => ({ terms: form.terms.map(([c, k]) => [c, -k]), min: -form.min });
    const expression = terms => {
      const pos = terms.filter(([, k]) => k > 0);
      const neg = terms.filter(([, k]) => k < 0).map(([c, k]) => [c, -k]);
      const sub = parts(neg);
      const minus = sub.length > 1 ? `(${sub.join(' + ')})` : sub[0];
      return pos.length ? sum(pos) + (neg.length ? ` − ${minus}` : '') : neg.length ? `−${minus}` : '0';
    };
    const formula = (form, equal = false) => {
      const pos = form.terms.filter(([, k]) => k > 0);
      const neg = form.terms.filter(([, k]) => k < 0);
      if (!pos.length && neg.length) return `${sum(negation(form).terms)} ${equal ? '=' : '≤'} ${-form.min}`;
      if (!equal && form.min === 0 && neg.length) return `${sum(pos)} ≥ ${sum(neg.map(([c, k]) => [c, -k]))}`;
      return `${expression(form.terms)} ${equal ? '=' : '≥'} ${form.min}`;
    };
    return { negation, expression, formula };
  }

  const WEIGHTED_GROUP_COLORS = ['violet', 'mint', 'rose', 'gold', 'indigo', 'lime'];
  const PROOF_REGION_NAMES = {
    violet: '紫区', mint: '青区', rose: '粉区', gold: '金区', indigo: '靛区', lime: '绿区',
    blue: '蓝区', orange: '橙区', shared: '条纹区',
  };
  const regionToken = (color, text = PROOF_REGION_NAMES[color], target = false) =>
    `<span class="wr-token wr-${color}${target ? ' wr-target' : ''}">${escHtml(text)}</span>`;
  const FORMULA_COLORS = ['blue', 'orange', 'violet', 'mint', 'gold', 'shared', 'rose', 'indigo', 'lime'];
  const unitTerms = cells => cells.map(c => [c, 1]);

  // Partition by coefficient in every source and membership in every result.
  // Cells of one region can then be combined and cancelled as one operand.
  function formulaRegions(forms, target, palette = FORMULA_COLORS, options = {}) {
    const normalize = options.normalize || ((_, k) => k);
    const traces = new Map();
    forms.forEach((terms, i) => {
      for (const [c, k] of terms) {
        if (!traces.has(c)) traces.set(c, []);
        traces.get(c).push(`${i}:${normalize(c, k)}`);
      }
    });
    const regions = new Map(), byCell = new Map();
    for (const [c, signature] of traces) {
      const key = signature.join(',') + (c === target && options.isolateTarget ? ':target' : '');
      if (!regions.has(key)) regions.set(key, { cells: [], index: regions.size });
      const region = regions.get(key);
      region.cells.push(c);
      byCell.set(c, region);
    }
    const regionColors = new Map(), regionMarks = new Map(), seenColors = new Set();
    const arranged = [...regions.values()];
    if (options.rank) arranged.sort((a, b) => options.rank(a.cells) - options.rank(b.cells));
    for (const region of arranged) {
      const { index, cells } = region;
      const singleTarget = cells.length === 1 && cells[0] === target;
      const prefer = options.color?.(cells);
      const color = options.color
        ? (prefer && !seenColors.has(prefer) ? prefer : palette.find(c => !seenColors.has(c)) || palette[index % palette.length])
        : palette[index % palette.length];
      seenColors.add(color);
      const mark = regions.size <= palette.length ? PROOF_REGION_NAMES[color][0] : String(index + 1);
      const name = singleTarget ? (options.targetName || '绿框') : regions.size <= palette.length ? PROOF_REGION_NAMES[color] : `区 ${mark}`;
      Object.assign(region, { color, mark, name, singleTarget });
      region.token = regionToken(color, name, singleTarget);
      cells.forEach(c => {
        regionColors.set(c, color);
        if (!singleTarget) regionMarks.set(c, mark);
      });
    }
    const parts = terms => {
      const buckets = new Map();
      for (const [cell, coeff] of terms) {
        const k = normalize(cell, coeff);
        const region = byCell.get(cell);
        if (!buckets.has(region)) buckets.set(region, { k, size: 0 });
        const part = buckets.get(region);
        if (part.k !== k) throw new Error('区域内的格子在同一算式中系数不一致');
        part.size++;
      }
      return [...buckets].map(([region, { k, size }]) => {
        if (size !== region.cells.length) throw new Error('算式只引用了区域的部分格子');
        return { token: region.token, k };
      });
    };
    const groupParts = cells => parts(unitTerms(cells)).map(p => p.token);
    return {
      figure: { regionColors, regionMarks },
      regions: arranged,
      summands: terms => parts(terms).map(({ k, token }) => k === 1 ? token : `${k} × ${token}`),
      group: cells => groupParts(cells).join('、'),
      sum: cells => groupParts(cells).join(' + ') || '0',
      parts: groupParts,
    };
  }

  function formulaDetails(figure, text, summary = '逐格算式') {
    return `<details class="wr-details"><summary>${summary}</summary><div class="wr-detail-body"><div>${figure}</div><div>${text}</div></div></details>`;
  }

  function caseRegion(cells,label,target) {
    return {boundCells:new Set(cells),caseRegion:{anchor:cells.find(c=>c!==target) ?? cells[0],label}};
  }
  function caseCard(figure,n,title,body,cls='pcase',details='') {
    return cardHtml(figure,`<b class="pcase-title">第 ${n} 步 · ${title}</b><br>`+
      (Array.isArray(body)?body.join('<br>'):body),cls,details);
  }

  // The same checked sets drive both views. Only the folded diagram names individual cells.
  function groupedProofCard(proof, state, opts, number, groups, describe, palette, summary, outcome, split) {
    const region = formulaRegions(groups.map(unitTerms), proof.target.cell, palette);
    const lab = labeler(groups.flat());
    const figure = renderFigure(proof, state, { ...opts, ...region.figure });
    const detail = renderFigure(proof, state, { ...opts, letters: lab.map, outlineUnmarkedLetters: true });
    const text = describe(region.group);
    const detailText = describe(cells => lettersList(cells, lab));
    if (typeof text !== 'string') {
      const setup=caseCard(figure,number,'分类讨论',text.intro,'pformula',formulaDetails(detail,detailText.intro,summary));
      const cases=text.cases.map((body,i)=>{
        const view={...opts,...split.cases[i],newCells:null,pathReached:null,pathFrontier:null};
        const fig=renderFigure(proof,state,{...region.figure,...view});
        const det=renderFigure(proof,state,{...view,letters:lab.map,outlineUnmarkedLetters:true});
        return caseCard(fig,number+i+1,'情况'+caseBadge(i),body,'pformula pcase',formulaDetails(det,detailText.cases[i],summary));
      });
      const mergeFig=renderFigure(proof,split.after,{...region.figure,...split.merge});
      return setup+cases.join('')+conclusionCard(mergeFig,number+1+cases.length,outcome(region.group),text.merge,'pformula');
    }
    const details = formulaDetails(detail, detailText, summary);
    return number == null ? cardHtml(figure, text, 'pconflict pformula', details)
      : conclusionCard(figure, number, outcome(region.group), text, 'pformula', details);
  }

  function logicWriting(r) {
    const total=parts=>parts.reduce((n,p)=>n+p.value,0),relation=p=>p.side==='max'?'≤':p.side==='exact'?'=':'≥';
    const assignment=items=>items.map(x=>r.cell(x.cell)+(x.val?'有雷':'为空')).join('、');
    return {
      // Letters in formulas count mines. State the complementary safe count in words.
      stateCount(fact,val) {return val===SAFE?r.group(fact.cells)+countWords(fact,SAFE):r.count(fact);},
      citeCount({source,fact,val=MINE}) {return `由${source}，${r.stateCount(fact,val)}。`;},
      outsideCut({kind,region,boundary,anchor,other,fact,conflict=false}) {
        if(conflict&&kind==='safe')return `${r.group(region)}内的${r.cell(anchor)}已知为空。要从这里沿四方向走到区外的空格${r.cell(other)}，必须先经过${r.group(boundary)}中的一格。但这 ${boundary.length} 格全是雷，区域没有出口，与 [O] 要求的空格四连通矛盾。`;
        const start=kind==='safe'?`由 [O]，${r.cell(anchor)}必须经四方向空格路径连到${r.cell(other)}。`:
          `由 [O]，${r.cell(anchor)}的雷区必须经四方向雷格路径连到题板外部。`;
        const exit=`路径离开${r.group(region)}时必经过其四邻边界${r.group(boundary)}。`;
        return start+exit+(conflict?`但边界已全部${kind==='safe'?'为雷':'为空'}，路径被阻断，产生矛盾。`:
          `因此边界至少有一个${kind==='safe'?'空格':'雷格'}；扣除已知格，${r.count(fact)}。`);
      },
      projectCount({source,whole,result,plain=false}) {
        const count=p=>plain?r.group(p.cells)+countWords(p):r.count(p);
        const rest=whole.cells.filter(c=>!result.cells.includes(c));
        if(result.side==='min'&&result.value>0&&rest.length&&whole.side!=='max')
          return `由${source}，${count(whole)}。`+
            `除${r.group(result.cells)}外，只剩${r.group(rest)}这 ${rest.length} 格，放不下全部的雷，所以${count(result)}。`;
        return `由${source}，${count(whole)}；取其中的${r.group(result.cells)}，得到${count(result)}。`;
      },
      combineCounts({sources,signs,form,max,items}) {
        const parts=positive=>sources.flatMap((p,i)=>(signs[i]>0)===positive?
          [`${Math.abs(signs[i])===1?'':Math.abs(signs[i])+' × '}${p.source}（未定格${countWords(p.fact)}）`]:[]);
        const sum=positive=>{
          const groups=new Map();for(const [c,k] of form.terms)if((k>0)===positive){
            const weight=Math.abs(k);if(!groups.has(weight))groups.set(weight,[]);groups.get(weight).push(c);
          }
          return [...groups].map(([k,cells])=>(k===1?'':k+' × ')+r.group(cells)+'的雷数').join(' + ')||'0';
        };
        const values=positive=>sources.flatMap((p,i)=>(signs[i]>0)===positive?[String(Math.abs(signs[i])*p.fact.value)]:[]).join(' + ')||'0';
        const expression=sum(true)+(sum(false)==='0'?'':' − ('+sum(false)+')');
        const result=[0,1].flatMap(val=>{const cells=items.filter(a=>a.val===val).map(a=>a.cell);
          return cells.length?[r.group(cells)+(val?'全为雷':'全为空')]:[];}).join('，');
        return [`将${parts(true).join('与')||'0'}相加，减去${parts(false).join('与')||'0'}；`+
          `共享格按出现次数抵消，得到 ${expression} ${sources.every(p=>p.fact.side==='exact')?'=':'≥'} ${values(true)} − (${values(false)}) = ${form.min}。`,
          form.min===max?(form.terms.every(([,k])=>k<0)?`各区雷数非负，因此${result}。`:
            `左边至多为 ${max}；要达到这个界限，正项必须占满、负项必须为零，因此${result}。`):
            `左边至多为 ${max}；所列格子若取相反状态，左边会低于 ${form.min}，因此${result}。`];
      },
      implicationText({when,then}) {return `${r.letter(when.cell)}${when.val?'有雷':'为空'}时，${r.letter(then.cell)}一定${then.val?'有雷':'为空'}`;},
      countImplication({source,fact,implication}) {return `由${source}，${r.count(fact)}；因此${r.implicationText(implication)}。`;},
      chainImplications({sources,first,second}) {return `由${sources.join('、')}，${r.implicationText(first)}，再推出${r.cell(second.then.cell)}${second.then.val?'有雷':'为空'}。`;},
      applyImplication({source,implication}) {return `由${source}，${r.implicationText(implication)}；前提已成立，因此${r.cell(implication.then.cell)}${implication.then.val?'有雷':'为空'}。`;},
      coverImplications({source,fact,implications,result}) {
        const v=implications[0]?.when.val,need=v?fact.value:fact.cells.length-fact.value;
        const covered=new Set(implications.filter(f=>f.when.val===v&&f.then.cell===result.cell&&f.then.val===result.val).map(f=>f.when.cell));
        const outside=fact.cells.filter(c=>!covered.has(c)).length;
        if(fact.side===(v?'max':'min')||outside>=need)throw new Error('条件覆盖不足以满足区域下界');
        return [r.citeCount({source,fact,val:v})+(outside?`其中只有 ${outside} 格未被上述条件覆盖，覆盖范围内至少有 ${need-outside} ${v?'颗雷':'个空格'}。`:'')+
          `覆盖范围内无论哪一格${v?'有雷':'为空'}，都推出同一结论。`,
          r.concludeCells({items:[result]})];
      },
      clueDebit({clue,value,known=[],derived=[],assumed=[],unknown,items}) {
        const all=[...known,...derived,...assumed];
        if(new Set(all).size!==all.length||unknown.some(c=>all.includes(c)))throw new Error('线索扣数来源重复或与未定格重叠');
        const named=(cells,text)=>cells.length===1?`${r.cell(cells[0])}${text}`:`${r.group(cells)}${text}`;
        const parts=[];
        if(known.length)parts.push(named(known,'是盘面已知雷'));
        if(derived.length)parts.push(named(derived,'是此前推出的雷'));
        if(assumed.length)parts.push(assumed.length===1?`本分支条件下${r.cell(assumed[0])}有雷`:
          `本分支条件下${r.group(assumed)}有雷`);
        const need=value-all.length;
        const fact={cells:unknown,side:'exact',value:need};
        const lead=parts.length?parts.join('，')+(parts.length===1?'，扣除后':`，合计占 ${all.length} 颗雷，扣除后`):'';
        return `由${r.clue(clue)}（数值 ${value}），${lead}${r.count(fact)}。`;
      },
      deductCount({source,whole,parts,result,formula=false,compact=false,reasons=[],capSource,partSource}) {
        if(!formula&&parts.length===1&&result.cells.length) {
          const part=parts[0],partition=[...part.cells,...result.cells],scope=new Set(whole.cells);
          const complete=scope.size===whole.cells.length&&new Set(partition).size===partition.length&&
            partition.length===scope.size&&partition.every(c=>scope.has(c))&&
            [whole,part,result].every(p=>Number.isInteger(p.value)&&p.value>=0&&p.value<=p.cells.length);
          const full=complete&&['min','exact'].includes(whole.side)&&['max','exact'].includes(part.side)&&
            ['min','exact'].includes(result.side)&&result.value===result.cells.length&&
            whole.value===part.value+result.cells.length;
          const empty=complete&&['max','exact'].includes(whole.side)&&['min','exact'].includes(part.side)&&
            ['max','exact'].includes(result.side)&&result.value===0&&whole.value===part.value;
          if(full||empty) {
            const basis=capSource||partSource;
            return `由${source}，${r.group(whole.cells)}${countWords(whole)}。`+
              `其中${basis?'由'+basis+'可知，':''}${r.group(part.cells)}${countWords(part)}，`+
              `另外只剩${r.group(result.cells)}这 ${result.cells.length} 格，所以${r.group(result.cells)}${result.cells.length===1?(full?'是雷':'为空'):(full?'全是雷':'全是空')}。`;
          }
        }
        if(partSource&&parts.length===1&&result.side==='exact'&&result.value===1)
          return `${partSource}看到的 ${parts[0].value} 颗雷都在${r.group(parts[0].cells)}，${source}也能看到它们。`+
            `${source}需要 ${whole.value} 颗雷，多出的那一颗就在只有它能看到的${r.group(result.cells)}中。`;
        if(capSource&&parts.length===1)return `由${capSource}，与${source}共享的未定邻格${countWords(parts[0])}；`+
          `${source}的未定邻格${countWords(whole)}，因此不共享的${r.count(result)}。`;
        if(compact)return `由${source}，未定邻格${countWords(whole)}；其余邻格`+
          `${reasons.length?'按'+reasons.join('、')+'，':''}${parts.every(p=>p.side==='exact')?'恰有':'至多有'} ${parts.map(p=>p.value).join(' + ')||'0'}${parts.length>1?' = '+total(parts):''} 颗雷，`+
          `因此${r.count(result)}。`;
        if(formula)return `${r.sum(result.cells)} ${relation(result)} ${whole.value} − (${parts.map(p=>p.value).join(' + ')||'0'}) = ${whole.value-total(parts)}。`;
        return `由${source}，${r.count(whole)}；${parts.length?'结合'+parts.map(r.count).join('、')+'，':''}扣减得到${r.count(result)}。`;
      },
      concludeCells({items,prefix='因此'}) {
        if(!items.length||items.some(x=>![0,1].includes(x.val)))throw new Error('单格结论无效');
        const result=items.length>1&&items.every(x=>x.val===items[0].val)?r.group(items.map(x=>x.cell))+(items[0].val?'全为雷':'全为空'):assignment(items);
        return `${prefix}${result}。`;
      },
      conclusionTitle({items,conditions=[]}) {
        const result=r.concludeCells({items,prefix:''}).replace(/。$/,'');
        return (conditions.length?assignment(conditions)+'时，':'')+result;
      },
      countForces({source,fact,conditions=[],items,compact=false}) {
        if(fact.side!=='exact'||!items.length||conditions.some(x=>!fact.cells.includes(x.cell)||![0,1].includes(x.val))||new Set(conditions.map(x=>x.cell)).size!==conditions.length||items.some(x=>!fact.cells.includes(x.cell)||conditions.some(y=>x.cell===y.cell)))throw new Error('精确计数的条件或结论无效');
        const left=fact.cells.length-conditions.length,need=fact.value-conditions.filter(x=>x.val===1).length;
        if(items.some(x=>x.val!== (need===0?0:need===left?1:-1)))throw new Error('条件不足以推出所列格子');
        if(fact.value===0||fact.value===fact.cells.length)
          return `${source?'由'+source+'，':''}${r.group(fact.cells)}${fact.value?'全是雷':'全是空'}。`+
            `所以${items.map(x=>r.cell(x.cell)+(x.val?'是雷':'是空')).join('、')}。`;
        if(compact&&need===0){
          const mines=conditions.filter(x=>x.val===1);
          return `由${source}，${mines.length?'剩余雷数已被'+r.group(mines.map(x=>x.cell))+'占满':'剩余雷数为 0'}，因此${assignment(items)}。`;
        }
        return `${source?'由'+source+'，'+r.count(fact)+'；':''}因此，${conditions.length?assignment(conditions)+'时，':''}${assignment(items)}。`;
      },
      assumeCells({items}) {return `若${assignment(items)}：`;},
      mergeCases({cells,single=false,excluded=0}) {return excluded?
        r.group(cells)+`的所有情况均已覆盖；排除 ${excluded} 种矛盾情况，剩余情况均推出同一结论。`:
        r.group(cells)+(single?'有雷、为空两种情况均推出同一结论。':'的所有可能雷数均已覆盖，每种情况都推出同一结论。');},
      excludeCountCase({cells,count,single=false}) {return r.group(cells)+(single?(count?'有雷':'为空'):`有 ${count} 颗雷`)+ '会产生矛盾，因此该情况不可能。';},
      tripleConflict({line,mines}) {
        if(line.length!==3||mines.length!==3||line.some(c=>!mines.includes(c)))throw new Error('没有形成三雷相连');
        return `${r.line(line)}上的${r.group(mines)}全有雷，违反无三连。`;
      },
      boundCountConflict({fact,mines,unknown}) {
        if(fact.side!=='min'&&mines.length>fact.value)return `${r.count(fact)}，但已有 ${mines.length} 颗雷，矛盾。`;
        if(fact.side!=='max'&&mines.length+unknown.length<fact.value)return `${r.count(fact)}，但已知雷与剩余未定格合计至多 ${mines.length+unknown.length} 颗雷，矛盾。`;
        throw new Error('区域计数没有矛盾');
      },
      layoutCase({mines,empty}) {return `${r.group(mines)}有雷，${r.group(empty)}为空。`;},
      localLayout({cells,sources,items,layoutCount}) {
        if(!Number.isInteger(layoutCount)||layoutCount<1||!items.length||
          new Set(items.map(a=>a.cell)).size!==items.length||
          items.some(a=>!cells.includes(a.cell)||![0,1].includes(a.val)))throw new Error('局部排法结论无效');
        if(layoutCount===1&&items.length===cells.length)return r.uniqueLayout({cells,sources,items});
        const groups=[1,0].flatMap(val=>{const group=items.filter(a=>a.val===val).map(a=>a.cell);
          return group.length?[(group.length===1?r.cell(group[0]):r.group(group))+(val?'有雷':'为空')]:[];});
        return `由${sources.join('、')}，这 ${cells.length} 格${layoutCount===1?'只有一种排法，其中':
          `共有 ${layoutCount} 种合法排法；每种排法中，`}${groups.join('，')}。`;
      },
      uniqueLayout({cells,sources,items}) {
        if(items.length!==cells.length||new Set(items.map(a=>a.cell)).size!==cells.length||
          items.some(a=>!cells.includes(a.cell)||![0,1].includes(a.val)))throw new Error('唯一排法没有完整赋值');
        const groups=[1,0].flatMap(val=>{const group=items.filter(a=>a.val===val).map(a=>a.cell);
          return group.length?[(group.length===1?r.cell(group[0]):r.group(group))+(val?'有雷':'为空')]:[];});
        return `由${sources.join('、')}，这 ${cells.length} 格只有一种排法：${groups.join('，')}。`;
      },
      clueConflict({clue,value,mines,unknown}) {
        if(mines.length>value)return `${r.clue(clue)}只允许 ${value} 颗雷，但${r.group(mines)}已有 ${mines.length} 颗雷。`;
        if(mines.length+unknown.length>=value)throw new Error('线索没有容量矛盾');
        return `${r.clue(clue)}需要 ${value} 颗雷，已有${r.group(mines)}共 ${mines.length} 颗雷，剩余${r.group(unknown)}只有 ${unknown.length} 格；合计至多 ${mines.length+unknown.length} 颗雷，无法满足线索。`;
      },
      fullGroupDemand({fact,groups}) {
        const covered=new Set(groups.flat()),capacity=groups.reduce((n,g)=>n+g.length-1,0);
        if(covered.size!==fact.cells.length||fact.cells.some(c=>!covered.has(c))||groups.flat().length!==covered.size||fact.value<=capacity)throw new Error('全雷分组没有完整覆盖需求');
        const spaces=fact.cells.length-fact.value;
        return `${r.count(fact)}，分成${groups.map(r.group).join('、')}。这些格${spaces===0?'全是雷':`最多只有 ${spaces} 个空格，而这里有 ${groups.length} 组；空格只能落在其中 ${spaces} 组里`}，所以至少有一组全是雷。`;
      },
      fullGroupCover({fact,groups,target}) {
        const covered=new Set(groups.flatMap(g=>g.group)),capacity=fact.cells.filter(c=>!covered.has(c)).length+groups.reduce((n,g)=>n+g.group.length-1,0);
        if(fact.value<=capacity)throw new Error('雷数不足以保证至少一组全雷');
        return [`${r.count(fact)}，分成${groups.map(g=>r.group(g.group)).join('、')}，因此至少一组全为雷。`,
          ...groups.map(g=>`${r.group(g.group)}全为雷时，由${r.line(g.cells)}，${r.cell(target)}为空。`),`至少一组全雷，且每组全雷都排空目标，因此目标必为空。`];
      },
      clueDifferenceCapacity({sources,exclusive,delta,cap,line,items}) {
        if(cap?.kind==='domino-run') {
          const high=sources[1],low=sources[0];
          return [
            `在 [D] 多米诺规则下，${r.group(line)}不能三格全为雷：若三格全雷，中间格就有两个正交相邻的雷搭档，而每颗雷只能有一个搭档。因此${r.count({cells:exclusive[1],side:'max',value:cap.value})}。`,
            `${r.clue(high.clue.cell)}与${r.clue(low.clue.cell)}共同看到的格子完全相同，两边公共格里的雷数一样；${r.clue(high.clue.cell)}比${r.clue(low.clue.cell)}多出的 ${delta} 颗雷，只能来自${r.group(exclusive[1])}。这组至多 ${cap.value} 颗雷，于是恰好占满 ${cap.value} 颗。`,
            `公共格两边相同，高值线索多出的雷既已全部落在${r.group(exclusive[1])}，低值线索独有的${r.group(exclusive[0])}就一颗雷也不能有。${r.concludeCells({items})}`
          ];
        }
        const debits=sources.map(s=>s.known?`${s.clue.value} − ${s.known}`:String(s.clue.value));
        return [`由${r.clue(sources[1].clue.cell)}减去${r.clue(sources[0].clue.cell)}，消去公共邻格并扣除盘面已知雷：${r.group(exclusive[1])}的雷数 = ${delta} + ${r.group(exclusive[0])}的雷数（差额为 (${debits[1]}) − (${debits[0]}) = ${delta}）。`,
          `由${r.line(line)}，${r.count({cells:exclusive[1],side:'max',value:cap.value})}；两式比较，${r.count({cells:exclusive[0],side:'max',value:0})}。`,r.concludeCells({items})];
      },
      // [D] 正向配对闭包的三张原子卡。标题只写结论，正文讲清配对前提。
      dominoPartnerMine({mine, partner, neighbors}) {
        const rest = neighbors.filter(c => c !== partner);
        return {
          title: `${r.cell(partner)}必为雷`,
          text: [
            `在 [D] 多米诺规则下，每颗雷只能有一个正交搭档。${r.cell(mine)}是已知雷，它的正交邻格里只有${r.cell(partner)}尚未确定，其余${rest.length ? r.group(rest) + '都已知安全' : '邻格都已知安全'}。`,
            `这颗雷必须有搭档，唯一能当搭档的就是${r.cell(partner)}，所以${r.cell(partner)}必为雷。`,
          ],
        };
      },
      dominoPartnerSafe({mine, partner, cells}) {
        return {
          title: cells.length === 1 ? `${r.cell(cells[0])}为空` : `${r.group(cells)}全为空`,
          text: [
            `在 [D] 多米诺规则下，每颗雷只能有一个正交搭档。${r.cell(mine)}是已知雷，${r.cell(partner)}已经是它的正交雷邻，搭档就此确定。`,
            `因此${r.cell(mine)}的其他未知正交邻格${r.group(cells)}都不能再是雷，必为空。`,
          ],
        };
      },
      dominoRunCap({block, center, cells}) {
        const rest = cells[0];
        return {
          title: `${r.cell(rest)}为空`,
          text: [
            `${r.group(block)}构成一个 [D] 三格块：中心格${center != null ? r.cell(center) : ''}加它的两个正交邻居，直三连或 L 形都算，斜向三连不算。`,
            `块中已有两颗雷，只剩${r.cell(rest)}未定。若${r.cell(rest)}也是雷，三格全雷，中心格就会有两个正交相邻的雷搭档，违反“每颗雷只能有一个正交搭档”。`,
            `所以${r.cell(rest)}必为空。`,
          ],
        };
      },
      // [D] 直接容量算子的五张卡：标题只写结论，正文讲唯一搭档/名额不足/容量占满。
      dominoNoPartnerSafe({target, neighbors}) {
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            `在 [D] 多米诺规则下，每颗雷都必须有一个正交搭档。${r.cell(target)}的正交邻格${r.group(neighbors)}都已确认安全。`,
            `若${r.cell(target)}是雷，它身边没有任何能当搭档的雷，因此${r.cell(target)}必为空。`,
          ],
        };
      },
      dominoSharedPartnerSafe(rule) {
        const { target, partners, cover, mine, group } = rule;
        const cand = partners.length === 1 ? r.cell(partners[0]) : r.group(partners);
        if (Array.isArray(cover)) {
          const pairs = partners.map((p, i) => `${r.cell(p)}邻接${r.cell(cover[i])}`).join('；');
          return {
            title: `${r.cell(target)}必为空`,
            text: [
              `${r.cell(target)}的未知正交邻只有${cand}，其余正交邻都已知安全。`,
              `这些候选分别贴着尚未配对的已知雷：${pairs}。`,
              `每个候选若为雷，就只能成为对应已知雷的唯一搭档，不能再与${r.cell(target)}配对；所以${r.cell(target)}没有合法搭档，必为空。`,
              `通用结构见${r.wiki('domino-shared-partner', '共享搭档候选')}。`,
            ],
          };
        }
        const pool = r.group(group);
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            `${r.cell(mine)}是还没有搭档的已知雷，它的未知正交邻${pool}中恰有一颗是搭档。`,
            `${r.cell(target)}的未知正交邻只有${cand}，而这些格全部在${r.cell(mine)}的搭档候选里；它们若有雷，就已经是${r.cell(mine)}的搭档，不能再和${r.cell(target)}配对。`,
            `所以${r.cell(target)}没有能配对的邻格，必为空。`,
            `通用结构见${r.wiki('domino-shared-partner', '共享搭档候选')}。`,
          ],
        };
      },
      dominoReverseSharedPartnerSafe({target, mine, group, blocked}) {
        const groupCells = group || [];
        const groupText = r.group(groupCells);
        const single = groupCells.length === 1;
        const mineText = r.cell(mine);
        const targetText = r.cell(target);
        const blockedText = (blocked && blocked.length)
          ? `另外，${blocked.map(c => r.cell(c)).join('、')}贴着另一颗已知雷，按每颗雷只能有一个正交搭档，${blocked.length === 1 ? '它' : '它们'}不能再与${mineText}配对，所以不算${mineText}的搭档；`
          : '';
        if (single) {
          return {
            title: `${targetText}必为空`,
            text: [
              `${groupText}是${mineText}唯一还能当搭档的未定格，它挨着${targetText}；${mineText}是还没有搭档的已知雷，${blockedText}所以${groupText}必为雷，并与${mineText}配成一对。`,
              `${groupText}的其余正交邻格都不能再是雷；它挨着${targetText}，而${targetText}与${mineText}不是同一格，所以${targetText}必为空。`,
              `通用结构见${r.wiki('domino-shared-partner', '共享搭档候选')}。`,
            ],
          };
        }
        return {
          title: `${targetText}必为空`,
          text: [
            `${groupText}中的每一格都挨着${targetText}；${mineText}是还没有搭档的已知雷，${blockedText}它的搭档雷必在${groupText}中。`,
            `${groupText}中的某一格就是${mineText}的搭档雷；它已经与${mineText}配成一对，所以它的其余正交邻格都不能再是雷。`,
            `这颗搭档雷挨着${targetText}，而${targetText}与${mineText}不是同一格；它唯一搭档已经是${mineText}，所以${targetText}不能再是雷，必为空。`,
            `通用结构见${r.wiki('domino-shared-partner', '共享搭档候选')}。`,
          ],
        };
      },
      dominoPathShieldSafe({clue, target, U, need, A, viableA, blockedA, shieldPair, contactSafe, flagMate}) {
        const cs = cells => cells.map(c => r.cell(c)).join('、');
        const intro = `${r.clue(clue.cell)}的未知邻格${r.group(U)}恰有 ${need} 颗雷，这几格在棋盘上首尾相接成一条链；分叉点是链端${r.cell(A)}。`;
        let mineBranch = `若${r.cell(A)}是雷：`;
        if (blockedA && blockedA.length)
          mineBranch += `${cs(blockedA)}已经贴着另一颗已知雷，若再与${r.cell(A)}配对就会有两个雷邻，所以不能选；`;
        mineBranch += `它只能与${cs(viableA)}配对，而这两格都正交贴着${r.cell(target)}。配对一旦确定，贴着${r.cell(target)}的那颗雷已有唯一搭档，${r.cell(target)}便不能再是雷。`;
        let safeBranch = `若${r.cell(A)}不是雷：`;
        if (flagMate) {
          safeBranch += `${r.cell(flagMate.cell)}必须是雷，并与已知旗${r.cell(flagMate.flag)}配对（否则那面旗会同时挨两颗雷）；`;
          if (contactSafe && contactSafe.length)
            safeBranch += `与它相邻的${cs(contactSafe)}受“不同矩形不能相触”限制只能为空；`;
        }
        safeBranch += `为凑齐 ${need} 颗雷，${cs(shieldPair)}必须同为雷并彼此配对，其中贴着${r.cell(target)}的一格已经有搭档，${r.cell(target)}照样被封死。`;
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            intro,
            mineBranch,
            safeBranch,
            `两条配对路径都在${r.cell(target)}身旁放了一颗“已有搭档”的雷，所以${r.cell(target)}必为空。配对容量见${r.wiki('domino-partner-capacity', '搭档唯一与容量')}。`,
          ],
        };
      },
      dominoRunTwoSealSafe({clueBig, clueSmall, target, run, middle, ends, corners, needRun}) {
        const cs = cells => cells.map(c => r.cell(c)).join('、');
        const [e, x, f] = run;
        const [g, h] = corners;
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            `${r.clue(clueBig.cell)}比${r.clue(clueSmall.cell)}多看到的独有三格${cs(run)}上恰好有 ${needRun} 颗雷（两条线索的公共格计数相消）。`,
            `分两种情况看中间格${r.cell(x)}：若${r.cell(x)}是雷，两端${r.cell(e)}、${r.cell(f)}中恰有一颗也是雷并与它正交相邻，于是${r.cell(x)}的唯一搭档被占，它又紧贴${r.cell(target)}，${r.cell(target)}不能再放雷。`,
            `若${r.cell(x)}不是雷，则${r.cell(e)}、${r.cell(f)}必须都是雷；${r.cell(g)}贴着${r.cell(e)}、${r.cell(h)}贴着${r.cell(f)}，它们若去配${r.cell(target)}就会同时挨着两颗雷，所以${r.cell(target)}的三个候选邻格${cs([x, g, h])}全都不能成为它的搭档。`,
            `两种情况都封死${r.cell(target)}，故${r.cell(target)}必为空。`,
          ],
        };
      },
      dominoCornerSupportSafe({target, bridge, support, base, clue}) {
        const [c, d] = support;
        const [e, f] = base;
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            `${r.clue(clue.cell)}只看到${r.group(base)}，还需 1 颗，所以二者恰有一颗雷；它们不能彼此配对。`,
            `因此${r.cell(e)}若为雷只能配${r.cell(c)}，${r.cell(f)}若为雷只能配${r.cell(d)}。`,
            `${r.cell(target)}是角格，若与${r.cell(bridge)}配对，会同时封死${r.cell(c)}、${r.cell(d)}；若与${r.cell(c)}配对，也会占住${r.cell(c)}并封住${r.cell(d)}。两种情况都让${r.group(base)}中的雷找不到搭档，所以${r.cell(target)}必为空。`,
          ],
        };
      },
      dominoPairClueCap({target, partner, clue, need}) {
        const clueName = r.clue(clue.cell);
        const targetName = r.cell(target);
        const partnerName = r.cell(partner);
        const determined = clue.value - need;
        const determinedText = determined === 0 ? '周围没有已确定的雷' : `周围已有 ${determined} 颗确定的雷`;
        return {
          title: `${targetName}必为空`,
          text: [
            `${clueName}读数是 ${clue.value}，${determinedText}；它的未知格还要 ${need} 颗雷。`,
            `${targetName}和${partnerName}都是${clueName}的未知邻格，因此它们不能同时有雷。`,
            `[D] 每颗雷必须上下左右紧挨着另一颗雷。${targetName}的上下左右除了${partnerName}都已知为空；${partnerName}又不能与${targetName}同时有雷，所以${targetName}必为空。`,
          ],
        };
      },
      // [D] 搭档集合规则：候选搭档全部在线索未知格内，这些未知格还要 0 或 1 颗雷。
      dominoPartnerSetCap({target, partners, clue, need}) {
        const P = Array.isArray(partners) && partners.length ? partners : [];
        const clueName = r.clue(clue.cell);
        const targetName = r.cell(target);
        const cand = P.length === 1 ? r.cell(P[0]) : r.group(P);
        const determined = clue.value - need;
        const determinedText = determined === 0 ? '周围没有已确定的雷' : `周围已有 ${determined} 颗确定的雷`;
        const candCells = P.length === 1 ? cand : `${cand}中的每一格`;
        const cannotShare = P.length === 1 ? `${cand}不能` : `${candCells}都不能`;
        return {
          title: `${targetName}必为空`,
          text: [
            `${clueName}读数是 ${clue.value}，${determinedText}；它的未知格还要 ${need} 颗雷。`,
            `${targetName}和${candCells}都是${clueName}的未知邻格，因此${cannotShare}与${targetName}同时有雷。`,
            `[D] 每颗雷必须上下左右紧挨着另一颗雷。${targetName}的上下左右除了${cand}都已知为空；${cannotShare}与${targetName}同时有雷，所以${targetName}必为空。`,
          ],
        };
      },
      dominoUniqueExitMine({target, x, clue, U, need}) {
        const rest=U.filter(c=>c!==target&&c!==x);
        return {
          title: `${r.cell(target)}必为雷`,
          text: [
            `${r.clue(clue.cell)}的未知邻格是${r.group(U)}，还需 ${need} 颗雷。其中${r.cell(x)}只有${r.cell(target)}这一个未知正交邻格，其他正交邻格都已知安全。`,
            `${r.cell(x)}里的雷必然带出${r.cell(target)}里的雷；这两格中至少有一颗雷，因为${rest.length?`其余只剩${r.group(rest)}这 ${rest.length} 格，`:'它们就是全部未知邻格，'}眼前还需要 ${need} 颗雷。`,
            `两格中必有的雷在${r.cell(target)}本身，或通过搭档关系带出${r.cell(target)}里的雷，所以${r.cell(target)}必为雷。`,
          ],
        };
      },
      // [D-E] 共享上界→名额缺口→闭合搭档对唯一出口：缺口组必须有雷，锚格不能孤雷，
      // 故唯一出口格必雷。整条链无反证、无分类。
      dominoQuotaOverflow({capClue, clue, S, B, anchor, exit, capNeed, cap, need, gap}) {
        return {
          title: `${r.cell(exit)}必为雷`,
          text: [
            `${r.clue(capClue.cell)}扣除已知雷后还需 ${capNeed} 颗；两条线索共有的${r.group(S)}只有 ${S.length} 格，分到的雷不会超过 ${cap} 颗。`,
            `${r.clue(clue.cell)}还需 ${need} 颗，共有格至多贡献 ${cap} 颗，剩下的名额只能由它独有的${r.group(B)}承担，所以这一组至少有 ${gap} 颗雷。`,
            `${r.cell(anchor)}除${r.cell(exit)}外的正交邻格都已安全，它若为雷，搭档只能是${r.cell(exit)}，自己不能单独成雷；缺口组的雷只能由唯一出口${r.cell(exit)}承载，因此${r.cell(exit)}必为雷。`,
            `这一步的通用结构（共有格上界挤出缺口、闭合搭档对只剩一个出口）见${r.wiki('domino-quota-overflow', '名额溢出与配对出口')}。`,
          ],
        };
      },
      dominoPartnerSubsetSafe({mine, clue, S, need, cells}) {
        return {
          title: cells.length === 1 ? `${r.cell(cells[0])}必为空` : `${r.group(cells)}必为空`,
          text: [
            `${r.cell(mine)}是已知雷，${r.clue(clue.cell)}也看得到它；扣除已知雷后，${r.clue(clue.cell)}还需 ${need} 颗雷，而它剩下的未知邻格${r.group(S)}全是${r.cell(mine)}的未知正交邻格。`,
            `这些格中至少有一颗雷，所以${r.cell(mine)}的搭档必在${r.group(S)}里；它在${r.group(S)}之外的未知正交邻格${r.group(cells)}就不能再是雷，必为空。`,
          ],
        };
      },
      dominoResidualRunFill({clue, block, U, K, cap, O, need}) {
        return {
          title: O.length === 1 ? `${r.cell(O[0])}必为雷` : `${r.group(O)}必为雷`,
          text: [
            `${r.clue(clue.cell)}的未知邻格${r.group(U)}还需 ${need} 颗雷。${r.group(block)}是一个 [D] 三格块，三格不能全雷，所以块里的未知格${r.group(K)}至多贡献 ${cap} 颗雷。`,
            `块外的${r.group(O)}每格至多一颗雷；这两部分容量相加正好等于还缺的 ${need} 颗，容量必须占满，因此${r.group(O)}全为雷。`,
          ],
        };
      },
      // [D] 拐角锚定：L 三格需 2 雷，Y 的唯一可配对出口被低线索名额封住，拐角 T 必雷。
      dominoElbowAnchor({anchor, x, y, p, high, low, U, lowNeed}) {
        return {
          title: `${r.cell(anchor)}必为雷`,
          text: [
            `${r.clue(high.cell)}扣除已知雷后，未知邻格${r.group(U)}恰需 2 颗雷；这三格构成一个 L 形，${r.cell(anchor)}是拐角，另外两格是${r.cell(x)}与${r.cell(y)}。`,
            `${r.cell(y)}除拐角${r.cell(anchor)}外，唯一未定的正交邻格是${r.cell(p)}，另外两个正交邻都已安全。${r.clue(low.cell)}只剩 ${lowNeed} 个名额，又同时看到${r.cell(y)}与${r.cell(p)}，这两格不能同雷，所以${r.cell(y)}若为雷，搭档只能是${r.cell(anchor)}。`,
            `L 三格要占 2 颗雷：${r.cell(x)}单独至多承担 1 颗，而${r.cell(y)}一旦有雷就必须带上${r.cell(anchor)}，因此拐角${r.cell(anchor)}必为雷。`,
          ],
        };
      },
      // [D] L 角排除：配对线索逼 X/Z 恰一雷，容量线索封住 A/X 成对，X 必空。
      dominoLCornerSafe({x, a, z, pairClue, capClue, U1, need2}) {
        return {
          title: `${r.cell(x)}必为空`,
          text: [
            `${r.clue(pairClue.cell)}扣除已知雷后，未知邻格恰为${r.group(U1)}，还需 1 颗，所以${r.cell(x)}与${r.cell(z)}恰有一颗雷。`,
            `${r.cell(x)}在 2×2 角块里只与${r.cell(a)}、${r.cell(z)}正交相邻，块外的两个正交邻都已安全；它若为雷，搭档只能在这两格中。`,
            `${r.cell(x)}与${r.cell(z)}恰一雷，因此${r.cell(x)}为雷时${r.cell(z)}必空，搭档只能是${r.cell(a)}；但${r.clue(capClue.cell)}只剩 ${need2} 个名额，又同时看到${r.cell(a)}与${r.cell(x)}，容不下这一对，所以${r.cell(x)}必为空。`,
          ],
        };
      },
      // [D] 通道雷：已知雷的搭档容量压低 K，通道组 O 必须补雷；桥 D 被低线索逼得只能配 T。
      dominoChannelMine({mine, high, low, target, bridge, alt, K, O, R, needH, lower, needL}) {
        const capacityLine = R.length
          ? `通道组除去${r.cell(target)}、${r.cell(bridge)}后只剩${r.group(R)}，至多 ${R.length} 颗，少于至少要补的 ${lower} 颗。`
          : `通道组里除${r.cell(target)}、${r.cell(bridge)}外没有别的格子，要补的 ${lower} 颗只能落在这两格上。`;
        return {
          title: `${r.cell(target)}必为雷`,
          text: [
            `${r.cell(mine)}是已知雷；它在${r.clue(high.cell)}邻域内的未知正交邻格${r.group(K)}至多贡献 1 颗雷，因为它只能有一个正交搭档。`,
            `${r.clue(high.cell)}还需 ${needH} 颗雷，所以它其余的未知邻格${r.group(O)}至少要贡献 ${lower} 颗。`,
            `桥格${r.cell(bridge)}除${r.cell(target)}、${r.cell(alt)}外的正交邻都已安全；${r.clue(low.cell)}只剩 ${needL} 个名额且同时看到${r.cell(bridge)}与${r.cell(alt)}，封住了这两格配对，因此${r.cell(bridge)}若为雷只能与${r.cell(target)}成对。`,
            capacityLine + `而桥格有雷必带上目标，所以${r.cell(target)}必为雷。`,
          ],
        };
      },
      // [D] 饱和 L 块单口外溢：统一封锁不变量——饱和两雷的配对必在中心或唯一出口
      // 留下一颗搭档已定的雷；目标同时贴着这两格，故不能为雷。卡片不列配对分支。
      dominoLSpillSafe({clue, block, center, arm, p, target, U, need, r: knownInBlock}) {
        const knownPart = knownInBlock > 0 ? `块内另有 ${knownInBlock} 颗已知雷，` : '';
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            `${r.clue(clue.cell)}扣除已知雷后还需 ${need} 颗；它的未知邻格${r.group(U)}恰好是 [D] L 三格块${r.group(block)}中尚未确定的格子，${knownPart}合计这块恰有两颗雷，饱和了。`,
            `${r.cell(arm)}是块中的一条臂，除拐角${r.cell(center)}外，块外只有${r.cell(p)}这一个未定的正交邻格，其余正交邻都已安全。`,
            `两颗雷完成配对后，${r.cell(center)}与${r.cell(p)}中至少有一颗是搭档已经确定的雷（搭档在块内，或就是${r.cell(p)}）。${r.cell(target)}同时正交挨着这两格，它若也是雷，就会成为这颗雷的第二个正交雷邻，违反“每颗雷只能有一个正交搭档”，所以${r.cell(target)}必为空。`,
          ],
        };
      },
      // [D-A] 推广版外溢：直三连或 L 均可；饱和来源可为单线索、两线索差值或已知雷计数。
      dominoRunSpillSafe(rule) {
        const { shape, block, center, arm, p, target, r: knownInBlock, saturation: sat } = rule;
        const shapeWord = shape === 'straight' ? '直三连' : 'L 形';
        const knownPart = knownInBlock > 0 ? `块内已有 ${knownInBlock} 颗已知雷，` : '';
        const knownMine = sat.source === 'clue' && Array.isArray(sat.U)
          ? block.find(c => !sat.U.includes(c)) : null;
        // 常见的“线索已看到块内一颗旗，剩余两格恰一雷”：两条配对路都会把中心或出口
        // 变成搭档已定的雷，而目标同时贴着这两格。这里直接画出两条路，不再用容量术语。
        const twoPartnerPaths = shape === 'L' && sat.source === 'clue' && knownInBlock === 1 &&
          sat.need === 1 && knownMine != null && Array.isArray(sat.U) && sat.U.length === 2 &&
          sat.U.includes(center) && sat.U.includes(arm);
        if (twoPartnerPaths) {
          return {
            title: `${r.cell(target)}必为空`,
            text: [
              `${r.clue(sat.clue.cell)}已经看到${r.cell(knownMine)}，它剩下的未知邻格${r.group(sat.U)}还要放 1 颗雷，所以${r.cell(arm)}与${r.cell(center)}恰有一颗雷。`,
              `${r.cell(center)}若是雷，就和${r.cell(knownMine)}成对；${r.cell(arm)}若是雷，${r.cell(center)}必空，而${r.cell(arm)}除${r.cell(center)}和线索外只剩${r.cell(p)}能配对。`,
              `因此${r.cell(center)}与${r.cell(p)}中必有一颗已经有搭档的雷。${r.cell(target)}同时挨着这两格；它若也是雷，就会让那颗雷多一个正交雷邻，所以${r.cell(target)}必为空。`,
            ],
          };
        }
        const straightSaturatedTriple = shape === 'straight' && sat.source === 'clue' &&
          knownInBlock === 0 && sat.need === 2 && Array.isArray(sat.U) &&
          block.length === 3 && block.every(c => sat.U.includes(c));
        if (straightSaturatedTriple) {
          return {
            title: `${r.cell(target)}必为空`,
            text: [
              `${r.clue(sat.clue.cell)}只看到${r.group(block)}这个直三连块；它的 2 个雷名额已经饱和，三格中恰有两颗雷。`,
              `${r.cell(arm)}是三格块的一端，块外只有${r.cell(p)}还能和它配对。若${r.cell(center)}是雷，另一颗雷必与它相邻，${r.cell(center)}已经有搭档；若${r.cell(center)}不是雷，另外两端都是雷，${r.cell(arm)}只能和${r.cell(p)}配对。`,
              `所以${r.cell(center)}与${r.cell(p)}中至少有一颗是已有搭档的雷。${r.cell(target)}同时挨着这两格，若它也是雷，就会让其中一颗雷多出一个正交雷邻，因此${r.cell(target)}必为空。`,
              `“饱和”的具体含义见${r.wiki('domino-partner-capacity', '名额饱和')}。`,
            ],
          };
        }
        const saturatedLClue = shape === 'L' && sat.source === 'clue' && knownInBlock === 0 &&
          sat.need === 2 && Array.isArray(sat.U) && sat.U.length === 3 &&
          sat.U.includes(center) && sat.U.includes(arm);
        if (saturatedLClue) {
          return {
            title: `${r.cell(target)}必为空`,
            text: [
              `${r.clue(sat.clue.cell)}看到的${r.group(sat.U)}正好是这个 L 形块${r.group(block)}的三个未定格；线索还需 2 颗，所以块中恰有两颗雷。`,
              `${r.cell(arm)}是一条臂，${r.cell(center)}是拐角。若${r.cell(center)}是雷，另一颗雷必是块内与它相邻的臂，${r.cell(center)}已经有搭档；若${r.cell(center)}不是雷，两颗雷只能落在两条臂上，${r.cell(arm)}在块外只剩${r.cell(p)}能配对，所以${r.cell(p)}已经有搭档。`,
              `${r.cell(target)}同时贴着${r.cell(center)}和${r.cell(p)}；这两格中至少有一格是已配对的雷。${r.cell(target)}若也是雷，就会成为它的第二个正交雷邻，所以${r.cell(target)}必为空。`,
            ],
          };
        }
        if (sat.source === 'partner-deduction') {
          return {
            title: `${r.cell(target)}必为空`,
            text: [
              `${r.cell(sat.mine)}是已知雷，它的搭档只能在${r.group(sat.P)}中，而且恰有一颗；这些格都被${r.clue(sat.clue.cell)}看到。`,
              `${r.clue(sat.clue.cell)}在${r.group(sat.U)}中还需 ${sat.need} 颗，扣掉搭档组的这一颗后，剩余名额正好落在${r.group(sat.residual)}；${knownPart}这块合计恰有两颗雷。`,
              `${r.cell(arm)}除${r.cell(center)}外只剩${r.cell(p)}这个未知出口。块内两颗雷配对后，${r.cell(center)}与${r.cell(p)}中至少一颗已经有搭档；${r.cell(target)}同时挨着它们，不能再成为这颗雷的第二个正交邻，所以${r.cell(target)}必为空。`,
            ],
          };
        }
        let satLine;
        if (sat.source === 'clue') {
          satLine = `${r.clue(sat.clue.cell)}扣除已知雷后还需 ${sat.need} 颗，它的未知邻格${r.group(sat.U)}恰好是这个 ${shapeWord} 块${r.group(block)}中尚未确定的格子；${knownPart}合计这块恰有两颗雷，已经饱和。`;
        } else if (sat.source === 'difference') {
          satLine = `${r.clue(sat.high.cell)}比${r.clue(sat.low.cell)}多出的未知邻格恰为${r.group(sat.D)}，两条线索作差要求这里放 ${sat.delta} 颗雷；${knownPart}合计这块恰有两颗雷，已经饱和。`;
        } else {
          satLine = `${r.group(block)}中已有两颗已知雷、其余格子都已安全，这块恰好饱和为两颗雷。`;
        }
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            satLine,
            `${r.cell(arm)}是这个 ${shapeWord} 块的一条臂，除中心${r.cell(center)}外，块外只有${r.cell(p)}这一个未定的正交邻格，其余正交邻都已安全。`,
            `两颗雷完成配对后，${r.cell(center)}与${r.cell(p)}中至少有一颗是搭档已经确定的雷。${r.cell(target)}同时正交挨着这两格，它若也是雷，就会成为这颗雷的第二个正交雷邻，违反“每颗雷只能有一个正交搭档”，所以${r.cell(target)}必为空。`,
          ],
        };
      },
      // [D-B] 链饱和：全未知格是简单链，配额 k=3m-1 逼出唯一的 MM. 重复排布。
      dominoChainSaturation({ chain, m, k, total: totalMines, knownMines, endpoints, gaps }) {
        const gapLine = gaps.length
          ? `间隔的${r.group(gaps)}必为空。`
          : '链上没有间隔格。';
        return {
          title: gaps.length ? '链两端必雷、间隔点必空' : '链两端必为雷',
          text: [
            `当前全部未定格${r.group(chain)}连成一条可转弯的简单正交链，共 ${k} 格；链外的正交邻格都已安全，链上雷的搭档只能在链内。`,
            `全盘共 ${totalMines} 颗雷、已有 ${knownMines} 颗已知雷，所以这条链里恰有 ${2 * m} 颗雷，即 ${m} 对搭档；而 ${k}=3×${m}−1，链中恰有 ${m - 1} 个空格。`,
            `雷必须两两相邻成对，${m} 对雷占 ${2 * m} 格，剩下的 ${m - 1} 个空格只能把对与对隔开：沿链的唯一排法是“雷雷空”重复、最后以“雷雷”收尾。因此两端${r.group(endpoints)}必为雷，${gapLine}`,
          ],
        };
      },
      // [D-C] 搭档组配额填满：不交候选组各占一雷，扣账后 R 恰好占满或排空。
      dominoPartnerQuotaFill({ total: totalMines, known: knownCount, m, q, mode, groups, R }) {
        const allMine = mode === 'all-mine';
        const title = R.length === 1
          ? `${r.cell(R[0])}${allMine ? '必为雷' : '必为空'}`
          : `${r.group(R)}${allMine ? '必为雷' : '必为空'}`;
        const groupLine = groups.map(g =>
          `${r.cell(g.mine)}的全部未知正交邻${r.group(g.P)}`).join('；');
        return {
          title,
          text: [
            `有 ${m} 颗已知雷（${groups.map(g => r.cell(g.mine)).join('、')}）都没有已知雷邻，它们的未知正交邻分别是${groupLine}；这些候选组两两不交，每组按搭档规则恰有一颗雷。`,
            `全盘共 ${totalMines} 颗雷、当前已有 ${knownCount} 颗已知雷，扣掉上述 ${m} 组各一颗后，剩余未定格${r.group(R)}还需 ${q} 颗雷。`,
            allMine
              ? `剩余需求 ${q} 正好等于${r.group(R)}的格数，这些格必须全部占满，所以${r.group(R)}全为雷。`
              : `剩余需求为 0，${r.group(R)}中不能再有雷，必全部为空。`,
          ],
        };
      },
      // [D-D1] 多不交块容量缺口 + 块外余量：去掉目标后容量仍不够，目标必雷。
      dominoBlockCapFill({ clue, target, blocks, K, r: mineR, cap, sumCap, U, R, need }) {
        const blockLine = blocks.map((b, i) =>
          `${r.group(b)}中属于线索邻域的${r.group(K[i])}，块内${mineR[i] === 0 ? '无已知雷' : '有 ' + mineR[i] + ' 颗已知雷'}，至多再放 ${cap[i]} 颗`).join('；');
        const restCount = R.length - 1;
        const restLine = restCount === 0
          ? `块外余量只有${r.cell(target)}自己`
          : `块外余量是${r.group(R)}；就算${r.cell(target)}之外的 ${restCount} 格全是雷`;
        return {
          title: `${r.cell(target)}必为雷`,
          text: [
            `${r.clue(clue.cell)}扣除已知雷后，未知邻格${r.group(U)}还需 ${need} 颗雷。`,
            `${blockLine}；这些块两两不交，合起来在各自未知部分里至多贡献 ${sumCap} 颗雷。`,
            `${restLine}，总容量也只有 ${sumCap + restCount} 颗，仍少于线索需要的 ${need} 颗。`,
            `因此${r.cell(target)}必须是雷。`,
          ],
        };
      },
      // [D-D2] 锚雷搭档被唯一名额的线索占用，线索其余未知邻全空。
      dominoAnchorPartnerFill({ mine, clue, P, U, need, cells }) {
        return {
          title: cells.length === 1 ? `${r.cell(cells[0])}必为空` : `${r.group(cells)}必为空`,
          text: [
            `${r.cell(mine)}是已知雷，且没有已知雷正交邻；它的全部未知正交邻${r.group(P)}中恰有一颗是搭档。`,
            `${r.clue(clue.cell)}看得到${r.cell(mine)}，扣除已知雷后只剩 ${need} 个名额；而${r.group(P)}都在它的未知邻格${r.group(U)}内。`,
            `那颗搭档雷必须占掉这唯一名额，所以${r.group(cells)}都不能再是雷，必为空。`,
          ],
        };
      },
      // [D-D3] 非包含作差饱和 L 块，再走单臂唯一出口外溢。
      dominoDiffLSpillSafe(rule) {
        const { high, low, A, B, delta, block, center, arm, p, target, capA } = rule;
        const lowExtra = B.length ? `低值线索独有的${r.group(B)}也一颗雷不能有。` : '';
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            `${r.clue(high.cell)}与${r.clue(low.cell)}的公共未知邻格抵消后，高值线索独有的${r.group(A)}恰是 L 形 [D] 三格块${r.group(block)}；两条线索的余量差为 ${delta}，正好等于这块最多容纳的 ${capA} 颗，所以这块恰有两颗雷。${lowExtra}`,
            `${r.cell(arm)}是块的一条臂，除中心${r.cell(center)}外，块外只有${r.cell(p)}这一个未定的正交邻格，其余正交邻都已安全。`,
            `两颗雷配对后，${r.cell(center)}与${r.cell(p)}中至少有一颗是搭档已定的雷；${r.cell(target)}同时正交挨着这两格，它若也是雷就会成为第二个正交雷邻，所以${r.cell(target)}必为空。`,
          ],
        };
      },
      // [D-D4] 每个搭档候选都被一条 need≤1 且同时看到 T、p 的线索覆盖。
      dominoPartnerCoverCap({ target, P, covers }) {
        const coverLine = covers.map(c =>
          `${r.cell(c.p)}由${r.clue(c.clue.cell)}看管（只剩 ${c.need} 个名额）`).join('；');
        return {
          title: `${r.cell(target)}必为空`,
          text: [
            `${r.cell(target)}的未知正交邻是${r.group(P)}，其余正交邻都已安全；若${r.cell(target)}是雷，搭档必是其中一格。`,
            `每个候选都有线索封住：${coverLine}。这些线索同时看到${r.cell(target)}与对应候选，且扣除已知雷后至多剩 1 个名额。`,
            `${r.cell(target)}一成对，对应线索就会数到两颗新增雷、超过名额，所以${r.cell(target)}必为空。`,
          ],
        };
      },
      // [D-D5] 封闭 3×2 梯：短边恰一雷，配对占槽逼对边两格全空。
      dominoLadderEdgeSafe({ clue, pair, middle, edge }) {
        return {
          title: `${r.group(edge)}必为空`,
          text: [
            `${r.clue(clue.cell)}扣除已知雷后，未知邻格恰为相邻的${r.group(pair)}，还需 1 颗雷，所以这条短边${r.group(pair)}中恰有一颗雷。`,
            `${r.group(pair)}、${r.group(middle)}、${r.group(edge)}连成一个三层两列的封闭梯，共六格；梯外每个正交邻格都已安全，梯内雷的搭档只能在梯里找（配对容量见${r.wiki('domino-partner-capacity', '搭档唯一与容量')}）。`,
            `短边那颗雷的同边另一格已经为空，它只能和中排${r.group(middle)}中对应的一格配对；这颗中排雷的搭档就此确定，它朝向对边的邻格和同排另一格都不能再是雷。`,
            `于是对边${r.group(edge)}的每一格，正交邻里都没有可配对的雷：它们若为雷就会成为没有搭档的孤雷，违反“每颗雷恰有一个正交搭档”，所以${r.group(edge)}全为空。`,
          ],
        };
      },
      // [D-D6] 总雷配额等于各配对封闭分量容量之和，各区饱和，恒定格直接定格。
      dominoTotalRegionFill({ total: totalMines, known, need, capSum, regions, witnesses }) {
        const forcedMine = witnesses.flatMap(w => w.forcedMine);
        const forcedSafe = witnesses.flatMap(w => w.forcedSafe);
        const titleParts = [];
        if (forcedMine.length) titleParts.push(`${r.group(forcedMine)}必为雷`);
        if (forcedSafe.length) titleParts.push(`${r.group(forcedSafe)}必为空`);
        const capLine = regions.map(reg => {
          const flagLine = reg.flags.length
            ? `；其中${r.group(reg.flags)}是尚无搭档的已知雷，也必须在区内配对`
            : '';
          return `${r.group(reg.cells)}按“每颗雷恰有一个正交搭档”的配对容量至多容纳 ${reg.cap} 颗未知雷${flagLine}`;
        }).join('；');
        const satLine = witnesses.map(w => {
          if (w.forcedMine.length || w.forcedSafe.length) {
            const parts = [];
            if (w.forcedMine.length) parts.push(`${r.group(w.forcedMine)}必为雷`);
            if (w.forcedSafe.length) parts.push(`${r.group(w.forcedSafe)}必为空`);
            return `${r.group(w.region)}饱和到唯一的满容量排法，${parts.join('、')}`;
          }
          return null;
        }).filter(Boolean).join('；');
        return {
          title: titleParts.join('、') || '各封闭区占满容量',
          text: [
            `全盘共 ${totalMines} 颗雷，当前已有 ${known} 颗已知雷，剩下的未定格中还要放 ${need} 颗。`,
            `${capLine}；这些配对封闭区互不连通，容量相加正好是 ${capSum}，与还需的 ${need} 颗相等。`,
            `因此每个区都必须恰好放到容量上限，不能多也不能少。${satLine ? satLine + '。' : '各区在满容量下仍有多种排法，但目标格的归属已由下面的饱和排法锁定。'}`,
          ],
        };
      },
      // [D-D7] 线索邻域去掉目标后的配对容量仍不足，目标必雷。
      // 容量是搜索器独立枚举重算的；witness 把上界拆成读者可直接数的“绑定叶格 + 三格块”。
      dominoClueCapMine({ clue, target, U, need, cap, witness }) {
        const R = U.filter(c => c !== target);
        const leaves = witness?.leaves || [];
        const block = witness?.explainable ? witness.blocks[0] : null;
        const title = `${r.cell(target)}必为雷`;
        if (block && leaves.length) {
          const L = cells => cells.map(c => r.cell(c)).join('、');
          const leafText = leaves.length === 1
            ? `${r.cell(leaves[0])}除了${r.cell(target)}外，正交邻格都已是线索或安全格，它若为雷，搭档只能是${r.cell(target)}`
            : `${L(leaves)}除了${r.cell(target)}外，正交邻格都已是线索或安全格，它们若为雷，搭档只能是${r.cell(target)}`;
          const bText = `${L(block.cells)}三格相连，${r.cell(block.center)}同时挨着另外两格；这三格不能全雷，否则${r.cell(block.center)}会有两个搭档，所以这块至多 2 颗雷`;
          return {
            title,
            text: [
              `${r.clue(clue.cell)}扣除已知雷后，未知邻格是${L(U)}，还需 ${need} 颗雷。`,
              `${leafText}；${bText}。`,
              `所以${L(R)}里，三格块最多承担 2 颗，${L(leaves)}的雷又必须和${r.cell(target)}绑定出现；这些位置合起来最多 ${cap} 颗，比线索需要的 ${need} 颗少 ${need - cap} 颗。缺的名额只能落在${r.cell(target)}，故${r.cell(target)}必为雷。搭档容量口径见${r.wiki('domino-partner-capacity', '搭档唯一与容量')}。`,
            ],
          };
        }
        return {
          title,
          text: [
            `${r.clue(clue.cell)}扣除已知雷后，未知邻格${r.group(U)}还需 ${need} 颗雷。`,
            `${r.group(R)}的每颗雷都要有唯一正交搭档，三格相连块也不能三格全雷；按这些配对限制逐格计入，${r.group(R)}最多只能容纳 ${cap} 颗雷。`,
            `${cap} 颗少于线索需要的 ${need} 颗，缺少的雷只能由${r.cell(target)}补上，所以${r.cell(target)}必为雷。容量口径见${r.wiki('domino-partner-capacity', '搭档唯一与容量')}。`,
          ],
        };
      },
      // 搭档容量算子：每对“至多一雷”可来自端点贴着已知雷，或来自“已知雷只能配这里”的饥饿链。
      dominoPartnerCapMine(rule) {
        const clue = rule.clue, U = rule.U, need = rule.need, pairs = rule.pairs || [], target = rule.target;
        const pairCells = pairs.flatMap(p => p.cells);
        const free = U.filter(c => !pairCells.includes(c));
        // 逐格点名：任何盘面下都给字母，不依赖“纯色区”是否被自动展开。
        const L = arr => (arr || []).slice().sort((a, b) => a - b).map(c => r.cell(c)).join('、');
        // 先讲无条件的“贴已知雷”接触对，再讲较长的饥饿链，由易到难。
        const rank = p => (p.witness?.kind === 'known-mine-contact' ? 0 : 1);
        const ordered = pairs.slice().sort((a, b) => rank(a) - rank(b));
        const pairBlocks = ordered.map(p => {
          const w = p.witness || {};
          const [pa, pb] = p.cells.slice().sort((x, y) => x - y);
          if (w.kind === 'known-mine-contact') {
            const other = p.cells.find(c => c !== w.endpoint);
            return [`${r.cell(pa)}、${r.cell(pb)}这对相邻未知格（${r.group(p.cells)}）至多一颗雷：${r.cell(w.endpoint)}贴着已知雷${r.cell(w.mine)}，若再和${r.cell(other)}同为雷，它就有两个搭档。`];
          }
          const R = (w.U || []).filter(c => !(w.anchorCand || []).includes(c));
          const Rp = R.filter(c => c !== w.bridge);
          const sealedList = w.exitSealed || [], safeList = w.exitSafe || [];
          const deadParts = [];
          if (sealedList.length) deadParts.push(`${L(sealedList)}已被这对封死`);
          if (safeList.length) deadParts.push(`${L(safeList)}是线索格或已安全格`);
          const deadText = deadParts.length ? `中，${deadParts.join('；')}` : '都不能当搭档';
          const rpClause = Rp.length > 1 ? `剩下的${L(Rp)}只能全是雷` : `剩下的${L(Rp)}只能是雷`;
          const safeRest = (w.anchorSafe || []).length ? `它的邻格${L(w.anchorSafe)}已安全，` : '';
          return [
            `${r.cell(pa)}、${r.cell(pb)}这对相邻未知格（${r.group(p.cells)}）至多一颗雷。若它俩同为雷并互为搭档，其余正交邻都不能再是雷。雷${r.cell(w.anchor)}必须有搭档，${safeRest}搭档只能在${L(w.anchorCand)}中，故恰有一颗；${r.clue(w.supportClue && w.supportClue.cell)}扣掉这颗后还要在${L(R)}中放 ${w.need - 1} 颗，可${r.cell(w.bridge)}已被封死，${rpClause}。`,
            `但${r.cell(w.exit)}的正交邻${deadText}，没有一个能和它配对，这颗雷找不到搭档，所以${r.cell(pa)}、${r.cell(pb)}不可能同为雷。`,
          ];
        });
        const head = `${r.clue(clue.cell)}周围的未知格${r.group(U)}一共要放 ${need} 颗雷。`;
        const otherFree = free.filter(c => c !== target);
        const targetTok = r.cell(target);
        let countLine;
        if (!otherFree.length) {
          countLine = `除${targetTok}外，${pairs.length} 对最多 ${pairs.length} 颗，凑不满线索要的 ${need} 颗；缺的那颗只能是${targetTok}。`;
        } else {
          const freeClause = `${L(otherFree)}${otherFree.length > 1 ? '每格至多一颗' : '至多一颗'}`;
          countLine = `除${targetTok}外，${pairs.length} 对最多 ${pairs.length} 颗，这${pairs.length}对之外的${freeClause}，合计最多 ${rule.capExcept} 颗，凑不满线索要的 ${need} 颗；缺的那颗只能是${targetTok}。`;
        }
        return {
          title: `${r.cell(target)}必为雷`,
          text: [
            head,
            ...pairBlocks.flat(),
            countLine,
            r.wiki('domino-partner-capacity', '搭档唯一与容量'),
          ],
        };
      },
      // [D-N] 局部计数网络：主卡只给收口结论；完整名额扣减放进折叠细节。
      dominoLocalNetworkFill({ target, focus, closure, groups, clues, caps, forcedMine, forcedSafe }) {
        // 聚焦锚点步：只定格一颗锚点雷，为下一步“可行搭档反向共享”做准备。
        // 主卡只给正向结论与下一步预告；逐条名额/块上界全部收进折叠，避免淹没主线。
        if (Number.isInteger(focus)) {
          const partnerLines = groups.map(g =>
            `${r.cell(g.anchor)}的未知正交邻${r.group(g.cells)}中恰有一颗搭档`);
          const clueLines = clues.map(c =>
            `${r.clue(c.cell)}在${r.group(c.cells)}中还需 ${c.need} 颗`);
          const main = [
            `把 ${groups.length} 组“每颗雷恰有一个正交搭档”的名额与 ${clues.length} 条线索的精确雷数沿共享格联合收紧（并计入三格块至多两雷），${r.cell(focus)}在所有合法摆法中都必须是雷。`,
          ];
          if (closure && closure.group && closure.group.length) {
            main.push(`${r.cell(focus)}的可行搭档只剩${r.group(closure.group)}，它们都挨着${r.cell(closure.target)}；下一张卡用这一点封住${r.cell(closure.target)}。`);
          }
          const detailLines = [];
          if (partnerLines.length) detailLines.push(`搭档名额：${partnerLines.join('；')}。`);
          if (clueLines.length) detailLines.push(`线索名额：${clueLines.join('；')}。`);
          const capLines = caps.map(cp => `${r.group(cp.block)}至多 ${cp.cap} 颗雷`);
          if (capLines.length) detailLines.push(`三格块上界：${capLines.join('；')}。`);
          detailLines.push(`这一步是 ${r.wiki('domino-partner-capacity', '搭档唯一与容量')} 的联合名额收紧，只数组与名额，不枚举具体搭配。`);
          const details = `<details class="wr-details"><summary>展开这一步的全部名额依据（${clues.length} 条线索、${caps.length} 条块上界）</summary><div class="wr-detail-body">${detailLines.join('<br>')}</div></details>`;
          return { title: `${r.cell(focus)}必为雷`, text: [...main, details] };
        }
        const tMine = forcedMine.includes(target), tSafe = forcedSafe.includes(target);
        const title = tMine ? `${r.cell(target)}必为雷`
          : tSafe ? `${r.cell(target)}必为空`
          : `${r.group([...forcedMine, ...forcedSafe])}的归属被名额锁定`;
        const partnerLines = groups.map(g =>
          `${r.cell(g.anchor)}的未知正交邻${r.group(g.cells)}中恰有一颗搭档`);
        const clueLines = clues.map(c =>
          `${r.clue(c.cell)}在${r.group(c.cells)}中还需 ${c.need} 颗`);
        const resultParts = [];
        if (forcedMine.length) resultParts.push(`${r.group(forcedMine)}必为雷`);
        if (forcedSafe.length) resultParts.push(`${r.group(forcedSafe)}必为空`);
        const mainLines = [];
        if (partnerLines.length) mainLines.push(partnerLines.join('；') + '。');
        if (clueLines.length) mainLines.push(clueLines.join('；') + '。');
        mainLines.push(`这些搭档名额、线索名额和三格块上界沿共享格互相扣减后，${resultParts.join('、')}。`);

        const capLines = caps.map(cp => `${r.group(cp.block)}至多 ${cp.cap} 颗雷`);
        const detailLines = [];
        if (partnerLines.length) detailLines.push(`搭档唯一：${partnerLines.join('；')}。`);
        if (clueLines.length) detailLines.push(`线索计数：${clueLines.join('；')}。`);
        if (capLines.length) detailLines.push(`三格块上界：${capLines.join('；')}。`);
        detailLines.push(`收口结果：${resultParts.join('、')}。这里使用 ${r.wiki('domino-partner-capacity', '搭档唯一与容量')} 的正向名额传播，只数组和名额，不枚举具体搭配。`);
        const details = `<details class="wr-details"><summary>展开名额传播细节</summary><div class="wr-detail-body">${detailLines.join('<br>')}</div></details>`;
        return { title, text: [...mainLines, details] };
      },
      exclusiveCountRange({sources,regions,known,counts}) {
        const delta=sources[0].value-sources[1].value;
        return [`两条线索的公共区相同。由${r.clue(sources[0].cell)}与${r.clue(sources[1].cell)}，(${r.sum(regions[0])}) − (${r.sum(regions[1])}) = ${sources[0].value} − ${sources[1].value} = ${delta}。`,
          `${r.group(regions[1])}已有 ${known[1].length} 颗盘面已知雷，其余 ${regions[1].length-known[1].length} 格未定；结合公共区与独有区的格数，${r.group(regions[0])}只可能有 ${counts.map(c=>c+known[0].length).join(' 或 ')} 颗雷。`];
      },
      exclusiveCountConclusion({sources,regions,known,count,items}) {
        const raw=count+known[0].length,common=sources[0].value-raw,other=sources[1].value-common;
        return `${r.group(regions[0])}只能有 ${raw} 颗雷；从${r.clue(sources[0].cell)}扣除后，公共区有 ${sources[0].value} − ${raw} = ${common} 颗雷。再从${r.clue(sources[1].cell)}扣除公共区和 ${known[1].length} 颗盘面已知雷，剩余未定格有 ${sources[1].value} − ${common} − ${known[1].length} = ${other-known[1].length} 颗雷。`+r.concludeCells({items});
      },
      exclusiveCountProjection({sources,regions,known,count}) {
        const raw=count+known[0].length,common=sources[0].value-raw,other=sources[1].value-common;
        return `若${r.group(regions[0])}有 ${raw} 颗雷，则${r.clue(sources[0].cell)}的公共区有 ${sources[0].value} − ${raw} = ${common} 颗雷；由${r.clue(sources[1].cell)}，${r.group(regions[1])}有 ${sources[1].value} − ${common} = ${other} 颗雷，扣去 ${known[1].length} 颗盘面已知雷，未定格恰有 ${other-known[1].length} 颗雷。`;
      },
      countSaturation({cells,value}) {
        if(value!==cells.length||!cells.length)throw new Error('雷数没有占满格组');
        return `${r.group(cells)}共 ${cells.length} 格、恰有 ${value} 颗雷，因此全为雷。`;
      },
      exactCountConflict({fact,mines,empty,unknown}) {
        if(fact.side!=='exact'||mines.length<=fact.value&&mines.length+unknown.length>=fact.value)throw new Error('精确雷数没有矛盾');
        return `${r.count(fact)}，但${empty.length?r.group(empty)+'已为空，':''}${mines.length?'已有 '+mines.length+' 颗雷，':''}剩余只有 ${unknown.length} 格未定，合计${mines.length>fact.value?'已有 '+mines.length+' 颗雷':'至多有 '+(mines.length+unknown.length)+' 颗雷'}，矛盾。`;
      },
      layoutConclusion({target,remaining}) {
        return `剩余 ${remaining} 种组合中，${r.cell(target.cell)}均${target.value?'有雷':'为空'}，因此目标必${target.value?'为雷':'为空'}。`;
      },
      layoutSummary({source,cells,need,total,remaining}) {
        if(remaining<1||remaining>total)throw new Error('局部雷位枚举数量无效');
        return `${source}的${r.group(cells)}共 ${cells.length} 格，恰有 ${need} 颗雷。共枚举 ${total} 种组合，排除 ${total-remaining} 种，只剩 ${remaining} 种可能。`;
      },
      addBounds({parts,result,formula=false}) {return formula?`${r.sum(result.cells)} ${relation(result)} ${parts.map(p=>p.value).join(' + ')} = ${total(parts)}。`:`各区互不重叠，相加得到${r.count(result)}。`;},
      integerUpper({cells,budget,multiplicity,value}) {
        if(!Number.isInteger(budget)||!Number.isInteger(multiplicity)||multiplicity<=0||Math.floor(budget/multiplicity)!==value)throw new Error('整数取整界限无效');
        return `雷数为整数，因此 ${r.sum(cells)} ≤ ⌊${budget}/${multiplicity}⌋ = ${value}。`;
      },
      combineUniform({parts,result}) {
        const weights=new Map();parts.forEach(p=>p.cells.forEach(c=>weights.set(c,(weights.get(c)||0)+1)));const k=Math.max(...weights.values());
        if(!weights.size||weights.size!==result.cells.length||result.cells.some(c=>weights.get(c)!==k))throw new Error('合并计数的每格次数不相同');
        return `(${parts.map(p=>r.sum(p.cells)).join(') + (')}) = ${k} × (${r.sum(result.cells)}) ${parts.every(p=>p.side==='exact')?'=':'≤'} ${parts.map(p=>p.value).join(' + ')} = ${total(parts)}。`;
      },
      saturationPartition({parts,area,need}) {
        const cells=parts.flatMap(p=>p.cells);
        if(parts.some(p=>p.side!=='max')||total(parts)!==need||cells.length!==new Set(cells).size||cells.length!==area.length||area.some(c=>!cells.includes(c)))throw new Error('饱和分区没有完整覆盖区域');
        return `若${r.group(area)}恰有 ${need} 颗雷，各部分均达到上界：${parts.map(p=>r.count({...p,side:'exact'})).join('；')}。`;
      },
      deficitAlternatives({source,whole,area,outside}) {
        const cells=[...area,...outside];
        if(whole.side!=='exact'||cells.length!==new Set(cells).size||cells.length!==whole.cells.length||whole.cells.some(c=>!cells.includes(c)))throw new Error('缺额区域未覆盖整体');
        return [`由${source}，${r.count(whole)}；${r.group(area)}至多有 ${whole.value} 颗雷，所以它距 ${whole.value} 的缺额恰好等于${r.group(outside)}的雷数。`,
          `因此，${r.group(area)}恰有 ${whole.value} 颗雷或${r.group(outside)}至少一格有雷，至少一个成立。`];
      },
      sharedUpper({caps,floor,result}) {
        const budget=total(caps),k=caps.length;
        return `各组相加后，共有区每颗雷计入 ${k} 次。共有区以外，${r.count(floor)}；扣除这 ${floor.value} 颗雷后，共有区至多有 ⌊(${budget} − ${floor.value}) / ${k}⌋ = ${result.value} 颗雷，即${r.count(result)}。`;
      },
      sharedDeficit({groups,cap,result,formula=false}) {
        const need=total(groups),gap=need-cap.value,k=groups.length,wrap=p=>`(${r.sum(p.cells)})`;
        const exact=groups.every(p=>p.side==='exact');
        if(!formula)return [`各区域合计${exact?'恰有':'至少需要'} ${need} 份雷计数，独有区域${cap.side==='exact'?'恰好':'至多'}提供 ${cap.value} 份；共有区每颗雷计入 ${k} 次，因此${r.count(result)}。`];
        return [`${groups.map(wrap).join(' + ')} = ${wrap(cap)} + ${k} × ${wrap(result)} ${exact?'=':'≥'} ${groups.map(p=>p.value).join(' + ')} = ${need}。`,`${wrap(cap)} ${relation(cap)} ${cap.value}，所以 ${k} × ${wrap(result)} ${exact&&cap.side==='exact'?'=':'≥'} ${need} − ${cap.value} = ${gap}。`,result.cells.length===1?`${r.sum(result.cells)} 只能为 0 或 1，因此 ${r.sum(result.cells)} = 1。`:`共有区雷数取整数，得到${r.count(result)}。`];
      },
    };
  }

  function countNotation(facts, { cellName, groupName, fullyColored=()=>false, threshold=6 }) {
    const formula=new Set(facts.flatMap(p=>p.cells)).size>=threshold;
    const sum=cells=>cells.length?cells.map(cellName).join(' + '):'0';
    const relation=side=>side==='exact'?'=':side==='max'?'≤':'≥';
    return {formula,sum,relation,
      statement:p=>fixedCountWords(p)?groupName(p.cells)+fixedCountWords(p):formula&&!fullyColored(p.cells)?`${sum(p.cells)} ${relation(p.side)} ${p.value}`:
        groupName(p.cells)+countWords(p),
    };
  }

  // Resolve references only after the complete card has registered all sets.
  function createProofWriter({ N, clues, target }) {
    // Reserve A for the goal even when earlier cards only name other cells.
    // Each figure still labels only the cells actually mentioned in that card.
    const labels=labeler([target.cell]),clueIds=new Map(clues.map((c,i)=>[c.cell,caseBadge(i)]));
    function card({number,before,conclusions=[],reserved=[],describe,css='pcount-card',weightBadges=false,weightLegend=false,label='结论'}) {
      const refs=[],groups=[],singles=new Set(),usedClues=new Set(),lines=[],boardLines=[],blockedEdges=[];
      const token=(type,value)=>{const id=refs.length;refs.push({type,value});return `\u0001${id}\u0002`;};
      const cells=value=>{
        if(!Array.isArray(value)||!value.length||new Set(value).size!==value.length||value.some(c=>!Number.isInteger(c)||c<0||c>=N*N))throw new Error('图卡引用的格组无效');
        return value.slice().sort((a,b)=>a-b);
      };
      const api={
        wiki(id,label){
          if(!/^[a-z][a-z0-9-]*$/.test(id))throw new Error('无效的证明 Wiki 条目：'+id);
          return `<a class="proof-wiki-link" href="proof-wiki.html#${id}" target="_blank" rel="noopener noreferrer">${escHtml(label)}</a>`;
        },
        group(value){return Array.isArray(value)&&!value.length?'空区域':token('group',cells(value));},
        cell(value){cells([value]);return token('cell',value);},
        letter(value){cells([value]);return token('letter',value);},
        clue(value){if(!clueIds.has(value))throw new Error('图卡引用了证据之外的线索');return token('clue',value);},
        line(value){const group=cells(value);if(group.length!==3)throw new Error('无三连图卡必须引用三格');return token('line',group);},
        boardLine(value){
          if(!value||Object.getPrototypeOf(value)!==Object.prototype||
            Reflect.ownKeys(value).length!==2||!Object.hasOwn(value,'kind')||!Object.hasOwn(value,'index')||
            !['row','col'].includes(value.kind)||!Number.isInteger(value.index)||value.index<0||value.index>=N)
            throw new Error('图卡整行整列引用无效');
          return token('board-line',{kind:value.kind,index:value.index});
        },
        blockedEdge(a,b){const pair=cells([a,b]);
          if(Math.abs(Math.floor(a/N)-Math.floor(b/N))+Math.abs(a%N-b%N)!==1)throw new Error('雷路边必须是共边的两格');
          return token('blocked-edge',pair);},
        count(fact){cells(fact.cells);if(!['min','max','exact'].includes(fact.side)||!Number.isInteger(fact.value))throw new Error('图卡雷数界限无效');return token('count',fact);},
        sum(value){return Array.isArray(value)&&!value.length?'0':token('sum',cells(value));},
        plus(value){return Array.isArray(value)&&!value.length?'0':token('plus',cells(value));},
        scale(weight,value){
          if(!Number.isInteger(weight)||weight<1)throw new Error('图卡倍数无效');
          return Array.isArray(value)&&!value.length?'0':token('scale',{weight,cells:cells(value)});
        },
        equations(){
          let count=0;const rows=[];
          const add=(note,formula)=>{
            const id=++count;
            rows.push(`<div class="peq-item" data-peq-id="${id}"><div class="peq-src">${note}</div><div class="peq"><span class="peq-body">${formula}</span><span class="peq-no"> (${id})</span></div></div>`);
            return id;
          };
          const ref=id=>`<button type="button" class="peq-ref" data-peq-ref="${id}" aria-label="查看式 (${id})">(${id})</button>`;
          return {
            add,
            ref,
            refs:ids=>ids.map(ref).join('、'),
            render:result=>`<div class="peq-list">${rows.join('\n')}${result?`\n<div class="peq-result">${result}</div>`:''}</div>`,
          };
        },
        tripleEmpty({line,mines,empty,known=[],nameKnown=false}) {
          const block=cells(line),causes=cells(mines);
          if(block.length!==3||causes.length!==2||!block.includes(empty)||causes.includes(empty)||causes.some(c=>!block.includes(c))||known.some(c=>!causes.includes(c)))throw new Error('三连排空的来源格必须在该连线上');
          const named=causes.filter(c=>!known.includes(c)).map(c=>api.cell(c));
          if(known.length)named.push(nameKnown?'已知雷'+known.map(c=>api.cell(c)).join('、'):`${known.length} 颗已知雷`);
          return `由${api.line(block)}，线上${named.join('与')}有雷，因此${api.cell(empty)}为空。`;
        },
      };
      Object.assign(api,logicWriting(api));
      const content=describe(api);
      const rawText=Array.isArray(content.text)?content.text.join('<br>'):content.text;
      const rawCaption=content.figureCaption||'';
      const active=new Set([...String(content.title).concat(rawText,rawCaption).matchAll(/\u0001(\d+)\u0002/g)].map(m=>Number(m[1])));
      for(const id of active){const ref=refs[id];
        if(ref.type==='group'||ref.type==='sum'||ref.type==='plus')groups.push(ref.value);
        else if(ref.type==='scale')groups.push(ref.value.cells);
        else if(ref.type==='count')groups.push(ref.value.cells);
        else if(ref.type==='cell'||ref.type==='letter'){
          singles.add(ref.value);
          // A forward implication names its premise first; keep the highlighted
          // target's letter stable when that target is named in the same card.
          if(ref.type==='letter'&&ref.value===target.cell)labels.of(ref.value);
        }
        else if(ref.type==='clue')usedClues.add(ref.value);
        else if(ref.type==='board-line'){
          if(!boardLines.some(l=>l.kind===ref.value.kind&&l.index===ref.value.index))
            boardLines.push(ref.value);
        }
        else if(ref.type==='blocked-edge'){
          if(!blockedEdges.some(e=>e[0]===ref.value[0]&&e[1]===ref.value[1]))blockedEdges.push(ref.value);
          ref.value.forEach(c=>singles.add(c));
        }
        else if(!lines.some(l=>l.every((c,k)=>c===ref.value[k])))lines.push(ref.value);
      }
      const letter=c=>{singles.add(c);return `<b>${escHtml(labels.of(c))}</b>`;};
      const single=c=>(c===target.cell?'绿框 ':'')+letter(c);
      const fixed=reserved.filter(g=>g.cells.length>1&&groups.some(cells=>cells.length===g.cells.length&&g.cells.every(c=>cells.includes(c))));
      const occupied=new Set();for(const g of fixed)for(const c of cells(g.cells)){if(occupied.has(c))throw new Error('固定色区不能重叠');occupied.add(c);}
      const region=coloredCellGroups(groups,{reserved:fixed,cellName:single});
      const countFacts=[...active].map(id=>refs[id]).filter(r=>r.type==='count').map(r=>r.value);
      const notation=countNotation(countFacts,{cellName:c=>{singles.add(c);return `<b>${escHtml(labels.of(c))}</b>`;},groupName:region.name,fullyColored:region.fullyColored});
      const palette=[['蓝','#3b82f6'],['橙','#f97316'],['紫','#8b5cf6'],['青','#14b8a6'],['粉','#ec4899'],['绿','#84cc16']];
      const boardPalette=[['绿','#63d890'],['紫','#b69afa']];
      const boardLineRefs=boardLines.map((line,i)=>{
        const [name,color]=boardPalette[i%boardPalette.length];
        return {...line,color,label:`${name}框${line.kind==='row'?'横行':'竖列'}`};
      });
      const resolve=value=>String(value).replace(/\u0001(\d+)\u0002/g,(_,id)=>{
        const ref=refs[Number(id)];
        if(ref.type==='group')return region.name(ref.value);
        if(ref.type==='cell')return single(ref.value);
        if(ref.type==='letter')return letter(ref.value);
        if(ref.type==='count')return notation.statement(ref.value);
        if(ref.type==='sum')return ref.value.map(c=>{singles.add(c);return `<b>${escHtml(labels.of(c))}</b>`;}).join(' + ');
        if(ref.type==='plus')return region.name(ref.value).replace(/、/g,' + ');
        if(ref.type==='scale'){
          const name=region.name(ref.value.cells),summed=name.replace(/、/g,' + ');
          return ref.value.weight===1?summed:`${ref.value.weight} × ${name.includes('、')?`(${summed})`:summed}`;
        }
        if(ref.type==='clue')return `线索 ${clueIds.get(ref.value)}`;
        if(ref.type==='board-line'){
          const line=boardLineRefs.find(l=>l.kind===ref.value.kind&&l.index===ref.value.index);
          return `<span style="color:${line.color}">${line.label}</span>`;
        }
        if(ref.type==='blocked-edge')return ref.value.map(single).join('–');
        const index=lines.findIndex(l=>l.every((c,k)=>c===ref.value[k])),[name,color]=palette[index%palette.length];
        return `<span style="color:${color}">${name}色无三连</span>`;
      });
      const title=resolve(content.title),text=resolve(rawText),figureCaption=resolve(rawCaption);
      const after=before.slice(),newCells=new Set();
      for(const {cell,val} of conclusions){cells([cell]);if(![0,1].includes(val)||after[cell]!==-1&&after[cell]!==val)throw new Error('图卡结论与当前事实冲突');if(after[cell]!==val)newCells.add(cell);after[cell]=val;}
      const headingLabel=String(label||'结论').trim()||'结论';
      const card={number,title,text,after,css,figureCaption,
        ...(headingLabel!=='结论'?{label:headingLabel}:{}),
        opts:{targetCell:target.cell,regionColors:region.regionColors,
        letters:new Map([...singles].map(c=>[c,labels.of(c)])),clueBadges:new Map([...usedClues].map(c=>[c,clueIds.get(c)])),
        useCells:usedClues,lineSets:lines,lineColors:lines.map((_,i)=>palette[i%palette.length][1]),boardLines:boardLineRefs,blockedEdges,newCells,
        ...(weightBadges?{weightBadges:true}:{}),...(weightLegend?{weightLegend:true}:{})},
        references:{groups:groups.map(g=>g.slice()),singles:[...singles],clues:[...usedClues],boardLines:boardLines.map(l=>({...l}))}};
      return card;
    }
    return {card,
      html(proof,cards,assumedCells=[]){return cards.map(c=>conclusionCard(renderFigure({...proof,displayFacts:new Map()},c.after,{...c.opts,assumedCells:[...assumedCells,...(c.opts.assumedCells||[])]})+(c.figureCaption?`<div class="pfig-caption">${c.figureCaption}</div>`:''),c.number,c.title,c.text,c.css,'',c.textStyle||'',c.label||'结论')).join('');},
      text(cards){return cards.map(c=>`${c.label&&c.label!=='结论'?`${c.label} ${c.number}`:`第 ${c.number} 步`}：${c.title}。${c.text}${c.figureCaption?` 图下：${c.figureCaption}`:''}`.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')).join('\n');},
    };
  }

  // Register all referenced sets before writing text. Overlapping sets are
  // expressed as unions of disjoint colored regions, so a cell has one color.
  function coloredCellGroups(groups, { reserved = [], cellName } = {}) {
    const sets=groups.filter(g=>Array.isArray(g)&&g.length>1).map(g=>new Set(g));
    const fixed=new Map(reserved.flatMap(g=>g.cells.map(c=>[c,g.color]))), atoms=new Map();
    for(const c of new Set(sets.flatMap(s=>[...s]))) {
      if(fixed.has(c))continue;
      const key=sets.map(s=>s.has(c)?1:0).join('');
      if(!atoms.has(key))atoms.set(key,[]);atoms.get(key).push(c);
    }
    const colors=['blue','orange','violet','mint','rose','gold','indigo','lime'].filter(c=>!reserved.some(g=>g.color===c));
    const regions=[...reserved.map(g=>({...g,cells:[...g.cells]}))];
    for(const cells of atoms.values())if(cells.length>1)regions.push({cells,color:colors[regions.length-reserved.length]||'blue'});
    const regionColors=new Map(regions.flatMap(g=>g.cells.map(c=>[c,g.color])));
    function name(cells) {
      if(cells.length===1)return cellName(cells[0]);
      const remaining=new Set(cells),parts=[];
      for(const region of regions)if(region.cells.every(c=>remaining.has(c))) {
        parts.push(regions.filter(g=>g.color===region.color).length>1?regionToken(region.color)+`（${region.cells.map(cellName).join('、')}）`:regionToken(region.color));region.cells.forEach(c=>remaining.delete(c));
      }
      for(const c of remaining)parts.push(regionColors.has(c)?regionToken(regionColors.get(c))+`中的 ${cellName(c)}`:cellName(c));
      return parts.join('、');
    }
    function fullyColored(cells){
      const wanted=new Set(cells);
      return cells.length>1&&cells.every(c=>regionColors.has(c))&&regions.every(r=>
        !r.cells.some(c=>wanted.has(c))||r.cells.every(c=>wanted.has(c)));
    }
    return {name,regionColors,fullyColored};
  }

  return { countNotation, createProofWriter, coloredCellGroups, caseBadge, caseRegion, caseCard, escHtml, labeler, renderFigure, conclusionCard, localCardHtml, assignmentTitle, lettersList, countWords, sumOf,
    scaledSum, linearNotation, WEIGHTED_GROUP_COLORS, regionToken, FORMULA_COLORS, unitTerms, formulaRegions,
    formulaDetails, PROOF_REGION_NAMES, cardHtml, groupedProofCard };
});
