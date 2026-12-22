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

  // Render one miniature board figure of `state`.
  function renderFigure(proof, state, opts) {
    opts = opts || {};
    if (proof.displayFacts?.size) {
      state = state.slice();
      for (const [cell,val] of proof.displayFacts) if (state[cell] === -1) state[cell] = val;
    }
    const N = proof.N;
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
    let html = `<div class="pfig" style="grid-template-columns:repeat(${N},1fr)${opts.lineSets ? ';position:relative' : ''}">`;
    for (let i = 0; i < N * N; i++) {
      const r = Math.floor(i / N), c = i % N;
      const ch = baseChar(proof, i);
      const st = state[i];
      let cls = 'pc', txt = '';
      const clue = E.clueValue(ch, proof.wall);
      if (clue >= 0) {
        txt = proof.wall ? E.wallLabel(clue, true) : String(clue); cls += evSet.has(i) ? ' hl' : ' known';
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
      if (clueBadges.has(i)) badges += `<span class="pbadge c${opts.insetClueBadges || proof.wall ? ' pinset' : ''}">${escHtml(clueBadges.get(i))}</span>`;
      let letter = letters.get(i);
      if (letter == null && groupBadge.has(i)) letter = groupBadge.get(i);
      if (letter != null) badges += `<span class="pbadge">${escHtml(letter)}</span>`;
      const regionMark = opts.regionMarks?.get(i);
      if (regionMark) badges += `<span class="pregmark${opts.caseMarks ? ' pcase-mark' : ''}">${escHtml(regionMark)}</span>`;
      if (E.mineWeight(r, c, proof.multi) === 2) cls += ' weight-two';
      const colors = routeColors.get(i);
      // Only add this fallback if no cell marker or group outline already identifies the cell.
      if (opts.outlineUnmarkedLetters && letters.has(i) && cls === 'pc blank' && !colors &&
          !regionRects.some(({ r0, r1, c0, c1 }) => r0 <= r && r <= r1 && c0 <= c && c <= c1)) {
        cls += ' pcountref';
      }
      const route = colors ? `<span class="proute" aria-hidden="true" style="box-shadow:${colors.map((color, j) => `inset 0 0 0 ${j + 1}px ${color}`).join(',')}"></span>` : '';
      const regionLabel = opts.regionLabels?.get(i);
      const title = regionLabel ? ` title="${escHtml(regionLabel)} ${cellName(N, i)}"` : '';
      const layers = (opts.countRegions || []).filter(g => g.cells.includes(i));
      const tint = layers.length ? layers[0].color + '33' : '';
      const regionTitle = layers.length ? ` title="${escHtml(layers[0].label)} ${cellName(N,i)}"` : title;
      html += `<div class="${cls}" style="grid-row:${r + 1};grid-column:${c + 1}${tint ? ';background:' + tint : ''}"${regionTitle}>${badges}${escHtml(txt)}${route}</div>`;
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
    for(const [a,b] of opts.blockedEdges||[]){
      const x=16.5+12.5*(a%N+b%N),y=16.5+12.5*(Math.floor(a/N)+Math.floor(b/N));
      html+=`<span class="pedge-cut" data-from="${a}" data-to="${b}" aria-hidden="true" style="left:${x}px;top:${y}px">×</span>`;
    }
    return html + '</div>';
  }

  function cardHtml(fig, text, cls, footer = '') {
    return `<div class="pstep${cls ? ' ' + cls : ''}"><div class="pstep-fig">${fig}</div><div class="pstep-text">${text}</div>${footer}</div>`;
  }

  function conclusionHeading(number, outcome) {
    if (typeof outcome !== 'string' || !outcome.trim()) throw new Error(`结论 ${number} 缺少推导结果`);
    return `<b class="pstep-title">结论 ${number}：${outcome}</b>`;
  }

  function conclusionCard(figure, number, outcome, lines, className, details = '') {
    const text = Array.isArray(lines) ? lines.join('<br>') : lines;
    return cardHtml(figure, conclusionHeading(number, outcome) + '<br>' + text, className, details);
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

  function countWords(fact) {
    if (fact.side === 'exact') return `恰有 ${fact.value} 颗雷`;
    if (fact.side === 'max' && fact.value === 0) return '没有雷';
    if (fact.side === 'min' && fact.value === fact.cells.length) return fact.cells.length === 1 ? '必为雷' : '全为雷';
    return `${fact.side === 'min' ? '至少' : '至多'}有 ${fact.value} 颗雷`;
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
      citeCount({source,fact}) {return `由${source}，${r.count(fact)}。`;},
      outsideCut({kind,region,boundary,anchor,other,fact,conflict=false}) {
        if(conflict&&kind==='safe')return `${r.group(region)}内的${r.cell(anchor)}已知为空。要从这里沿四方向走到区外的空格${r.cell(other)}，必须先经过${r.group(boundary)}中的一格。但这 ${boundary.length} 格全是雷，区域没有出口，与 [O] 要求的空格四连通矛盾。`;
        const start=kind==='safe'?`由 [O]，${r.cell(anchor)}必须经四方向空格路径连到${r.cell(other)}。`:
          `由 [O]，${r.cell(anchor)}的雷区必须经四方向雷格路径连到题板外部。`;
        const exit=`路径离开${r.group(region)}时必经过其四邻边界${r.group(boundary)}。`;
        return start+exit+(conflict?`但边界已全部${kind==='safe'?'为雷':'为空'}，路径被阻断，产生矛盾。`:
          `因此边界至少有一个${kind==='safe'?'空格':'雷格'}；扣除已知格，${r.count(fact)}。`);
      },
      projectCount({source,whole,result}) {
        const rest=whole.cells.filter(c=>!result.cells.includes(c));
        if(result.side==='min'&&result.value>0&&rest.length&&whole.side!=='max')
          return `由${source}，${r.group(whole.cells)}中${whole.side==='exact'?'有':'至少有'} ${whole.value} 颗雷。`+
            `除${r.group(result.cells)}外，只剩${r.group(rest)}这 ${rest.length} 格，放不下全部的雷，所以${r.count(result)}。`;
        return `由${source}，${r.count(whole)}；取其中的${r.group(result.cells)}，得到${r.count(result)}。`;
      },
      combineCounts({sources,signs,form,max,items}) {
        const parts=positive=>sources.flatMap((p,i)=>(signs[i]>0)===positive?
          [`${Math.abs(signs[i])===1?'':Math.abs(signs[i])+' × '}${p.source}（剩余雷数 ${p.fact.value}）`]:[]);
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
          `共享格按出现次数抵消，得到 ${expression} ≥ ${values(true)} − (${values(false)}) = ${form.min}。`,
          form.min===max?(form.terms.every(([,k])=>k<0)?`各区雷数非负，因此${result}。`:
            `左边至多为 ${max}；要达到这个界限，正项必须占满、负项必须为零，因此${result}。`):
            `左边至多为 ${max}；所列格子若取相反状态，左边会低于 ${form.min}，因此${result}。`];
      },
      implicationText({when,then}) {return `${r.cell(when.cell)}${when.val?'有雷':'为空'}时，${r.cell(then.cell)}${then.val?'有雷':'为空'}`;},
      countImplication({source,fact,implication}) {return `由${source}，${r.count(fact)}；因此${r.implicationText(implication)}。`;},
      chainImplications({sources,first,second}) {return `由${sources.join('、')}，${r.implicationText(first)}，再推出${r.cell(second.then.cell)}${second.then.val?'有雷':'为空'}。`;},
      applyImplication({source,implication}) {return `由${source}，${r.implicationText(implication)}；前提已成立，因此${r.cell(implication.then.cell)}${implication.then.val?'有雷':'为空'}。`;},
      coverImplications({source,fact,implications,result}) {
        const covered=new Set(implications.filter(f=>f.when.val===1&&f.then.cell===result.cell&&f.then.val===result.val).map(f=>f.when.cell));
        if(fact.side==='max'||fact.value<1||fact.cells.filter(c=>!covered.has(c)).length>=fact.value)throw new Error('条件覆盖不足以满足区域下界');
        return [`由${source}，${r.count(fact)}；上述条件覆盖的格子中必有一格有雷，均推出同一结论。`,
          r.concludeCells({items:[result]})];
      },
      clueDebit({clue,value,known=[],derived=[],assumed=[],unknown,items}) {
        const all=[...known,...derived,...assumed];
        if(new Set(all).size!==all.length||unknown.some(c=>all.includes(c)))throw new Error('线索扣数来源重复或与未定格重叠');
        const parts=[];
        if(known.length)parts.push(`盘面已知雷${known.map(r.cell).join('、')}`);
        if(derived.length)parts.push(`此前推出的雷${derived.map(r.cell).join('、')}`);
        if(assumed.length)parts.push(`本分支条件${assumed.map(c=>r.cell(c)+'有雷').join('、')}`);
        const need=value-all.length;
        const fact={cells:unknown,side:'exact',value:need};
        return `由${r.clue(clue)}（数值 ${value}），${parts.length?parts.join('，')+`合计占 ${all.length} 颗雷，扣除后`:'没有需要扣除的雷，'}${r.count(fact)}。`+
          (items?r.countForces({source:r.clue(clue),fact,items}):'');
      },
      deductCount({source,whole,parts,result,formula=false,compact=false,reasons=[],capSource,partSource}) {
        if(partSource&&parts.length===1&&result.side==='exact'&&result.value===1)
          return `${partSource}看到的 ${parts[0].value} 颗雷都在${r.group(parts[0].cells)}，${source}也能看到它们。`+
            `${source}需要 ${whole.value} 颗雷，多出的那一颗就在只有它能看到的${r.group(result.cells)}中。`;
        if(capSource&&parts.length===1)return `由${capSource}，与${source}共享的未定邻格至多有 ${parts[0].value} 颗雷；`+
          `${source}的未定邻格还需 ${whole.value} 颗雷，因此不共享的${r.count(result)}。`;
        if(compact)return `由${source}，未定邻格还需至少 ${whole.value} 颗雷；其余邻格`+
          `${reasons.length?'按'+reasons.join('、')+'，':''}至多有 ${parts.map(p=>p.value).join(' + ')||'0'}${parts.length>1?' = '+total(parts):''} 颗雷，`+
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
        if(compact&&need===0){
          const mines=conditions.filter(x=>x.val===1);
          return `由${source}，${mines.length?'剩余雷数已被'+r.group(mines.map(x=>x.cell))+'占满':'剩余雷数为 0'}，因此${assignment(items)}。`;
        }
        return `由${source}，${r.count(fact)}；因此，${conditions.length?assignment(conditions)+'时，':''}${assignment(items)}。`;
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
        return `${r.count(fact)}，分成${groups.map(r.group).join('、')}；每组各少一颗雷时合计至多 ${capacity} 颗，因此至少一组全为雷。`;
      },
      fullGroupCover({fact,groups,target}) {
        const covered=new Set(groups.flatMap(g=>g.group)),capacity=fact.cells.filter(c=>!covered.has(c)).length+groups.reduce((n,g)=>n+g.group.length-1,0);
        if(fact.value<=capacity)throw new Error('雷数不足以保证至少一组全雷');
        return [`${r.group(fact.cells)}至少有 ${fact.value} 颗雷，分成${groups.map(g=>r.group(g.group)).join('、')}，因此至少一组全为雷。`,
          ...groups.map(g=>`${r.group(g.group)}全为雷时，由${r.line(g.cells)}，${r.cell(target)}为空。`),`至少一组全雷，且每组全雷都排空目标，因此目标必为空。`];
      },
      clueDifferenceCapacity({sources,exclusive,delta,cap,line,items}) {
        const debits=sources.map(s=>s.known?`${s.clue.value} − ${s.known}`:String(s.clue.value));
        return [`由${r.clue(sources[1].clue.cell)}减去${r.clue(sources[0].clue.cell)}，消去公共邻格并扣除盘面已知雷：${r.group(exclusive[1])}的雷数 = ${delta} + ${r.group(exclusive[0])}的雷数（差额为 (${debits[1]}) − (${debits[0]}) = ${delta}）。`,
          `由${r.line(line)}，${r.count({cells:exclusive[1],side:'max',value:cap.value})}；两式比较，${r.count({cells:exclusive[0],side:'max',value:0})}。`,r.concludeCells({items})];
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
      addBounds({parts,result,formula=false}) {return formula?`${r.sum(result.cells)} ${relation(result)} ${parts.map(p=>p.value).join(' + ')} = ${total(parts)}。`:`各区互不重叠，将上界相加，得到${r.count(result)}。`;},
      integerUpper({cells,budget,multiplicity,value}) {
        if(!Number.isInteger(budget)||!Number.isInteger(multiplicity)||multiplicity<=0||Math.floor(budget/multiplicity)!==value)throw new Error('整数取整界限无效');
        return `雷数为整数，因此 ${r.sum(cells)} ≤ ⌊${budget}/${multiplicity}⌋ = ${value}。`;
      },
      combineUniform({parts,result}) {
        const weights=new Map();parts.forEach(p=>p.cells.forEach(c=>weights.set(c,(weights.get(c)||0)+1)));const k=Math.max(...weights.values());
        if(!weights.size||weights.size!==result.cells.length||result.cells.some(c=>weights.get(c)!==k))throw new Error('合并计数的每格次数不相同');
        return `(${parts.map(p=>r.sum(p.cells)).join(') + (')}) = ${k} × (${r.sum(result.cells)}) ≤ ${parts.map(p=>p.value).join(' + ')} = ${total(parts)}。`;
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
        return `两组上界相加后，共有区每颗雷计入 ${k} 次；扣除共有区外至少 ${floor.value} 颗雷，得到共有区至多 ⌊(${budget} − ${floor.value}) / ${k}⌋ = ${result.value} 颗雷，即${r.count(result)}。`;
      },
      sharedDeficit({groups,cap,result,formula=false}) {
        const need=total(groups),gap=need-cap.value,k=groups.length,wrap=p=>`(${r.sum(p.cells)})`;
        if(!formula)return [`各区域合计至少需要 ${need} 份雷计数，独有区域至多提供 ${cap.value} 份；共有区每颗雷计入 ${k} 次，因此${r.count(result)}。`];
        return [`${groups.map(wrap).join(' + ')} = ${wrap(cap)} + ${k} × ${wrap(result)} ≥ ${groups.map(p=>p.value).join(' + ')} = ${need}。`,`${wrap(cap)} ≤ ${cap.value}，所以 ${k} × ${wrap(result)} ≥ ${need} − ${cap.value} = ${gap}。`,result.cells.length===1?`${r.sum(result.cells)} 只能为 0 或 1，因此 ${r.sum(result.cells)} = 1。`:`共有区雷数取整数，得到${r.count(result)}。`];
      },
    };
  }

  function countNotation(facts, { cellName, groupName, threshold=6 }) {
    const formula=new Set(facts.flatMap(p=>p.cells)).size>=threshold;
    const sum=cells=>cells.length?cells.map(cellName).join(' + '):'0';
    const relation=side=>side==='exact'?'=':side==='max'?'≤':'≥';
    return {formula,sum,relation,
      statement:p=>formula?`${sum(p.cells)} ${relation(p.side)} ${p.value}`:
        `${groupName(p.cells)}${p.side==='exact'?'恰有':p.side==='max'?'至多有':'至少有'} ${p.value} 颗雷`,
    };
  }

  // Resolve references only after the complete card has registered all sets.
  function createProofWriter({ N, clues, target }) {
    const labels=labeler([]),clueIds=new Map(clues.map((c,i)=>[c.cell,caseBadge(i)]));
    function card({number,before,conclusions=[],reserved=[],describe,css='pcount-card'}) {
      const refs=[],groups=[],singles=new Set(),usedClues=new Set(),lines=[],blockedEdges=[];
      const token=(type,value)=>{const id=refs.length;refs.push({type,value});return `\u0001${id}\u0002`;};
      const cells=value=>{
        if(!Array.isArray(value)||!value.length||new Set(value).size!==value.length||value.some(c=>!Number.isInteger(c)||c<0||c>=N*N))throw new Error('图卡引用的格组无效');
        return value.slice().sort((a,b)=>a-b);
      };
      const api={
        group(value){return Array.isArray(value)&&!value.length?'空区域':token('group',cells(value));},
        cell(value){cells([value]);return token('cell',value);},
        clue(value){if(!clueIds.has(value))throw new Error('图卡引用了证据之外的线索');return token('clue',value);},
        line(value){const group=cells(value);if(group.length!==3)throw new Error('无三连图卡必须引用三格');return token('line',group);},
        blockedEdge(a,b){const pair=cells([a,b]);
          if(Math.abs(Math.floor(a/N)-Math.floor(b/N))+Math.abs(a%N-b%N)!==1)throw new Error('雷路边必须是共边的两格');
          return token('blocked-edge',pair);},
        count(fact){cells(fact.cells);if(!['min','max','exact'].includes(fact.side)||!Number.isInteger(fact.value))throw new Error('图卡雷数界限无效');return token('count',fact);},
        sum(value){return Array.isArray(value)&&!value.length?'0':token('sum',cells(value));},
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
      const active=new Set([...String(content.title).concat(rawText).matchAll(/\u0001(\d+)\u0002/g)].map(m=>Number(m[1])));
      for(const id of active){const ref=refs[id];
        if(ref.type==='group'||ref.type==='sum')groups.push(ref.value);
        else if(ref.type==='count')groups.push(ref.value.cells);
        else if(ref.type==='cell')singles.add(ref.value);
        else if(ref.type==='clue')usedClues.add(ref.value);
        else if(ref.type==='blocked-edge'){
          if(!blockedEdges.some(e=>e[0]===ref.value[0]&&e[1]===ref.value[1]))blockedEdges.push(ref.value);
          ref.value.forEach(c=>singles.add(c));
        }
        else if(!lines.some(l=>l.every((c,k)=>c===ref.value[k])))lines.push(ref.value);
      }
      const single=c=>{singles.add(c);return `${c===target.cell?'绿框 ':''}<b>${escHtml(labels.of(c))}</b>`;};
      const fixed=reserved.filter(g=>g.cells.length>1&&groups.some(cells=>cells.length===g.cells.length&&g.cells.every(c=>cells.includes(c))));
      const occupied=new Set();for(const g of fixed)for(const c of cells(g.cells)){if(occupied.has(c))throw new Error('固定色区不能重叠');occupied.add(c);}
      const region=coloredCellGroups(groups,{reserved:fixed,cellName:single});
      const countFacts=[...active].map(id=>refs[id]).filter(r=>r.type==='count').map(r=>r.value);
      const notation=countNotation(countFacts,{cellName:c=>{singles.add(c);return `<b>${escHtml(labels.of(c))}</b>`;},groupName:region.name});
      const palette=[['蓝','#3b82f6'],['橙','#f97316'],['紫','#8b5cf6'],['青','#14b8a6'],['粉','#ec4899'],['绿','#84cc16']];
      const resolve=value=>String(value).replace(/\u0001(\d+)\u0002/g,(_,id)=>{
        const ref=refs[Number(id)];
        if(ref.type==='group')return region.name(ref.value);
        if(ref.type==='cell')return single(ref.value);
        if(ref.type==='count')return notation.statement(ref.value);
        if(ref.type==='sum')return ref.value.map(c=>{singles.add(c);return `<b>${escHtml(labels.of(c))}</b>`;}).join(' + ');
        if(ref.type==='clue')return `线索 ${clueIds.get(ref.value)}`;
        if(ref.type==='blocked-edge')return ref.value.map(single).join('–');
        const index=lines.findIndex(l=>l.every((c,k)=>c===ref.value[k])),[name,color]=palette[index%palette.length];
        return `<span style="color:${color}">${name}色无三连</span>`;
      });
      const title=resolve(content.title),text=resolve(rawText);
      const after=before.slice(),newCells=new Set();
      for(const {cell,val} of conclusions){cells([cell]);if(![0,1].includes(val)||after[cell]!==-1&&after[cell]!==val)throw new Error('图卡结论与当前事实冲突');if(after[cell]!==val)newCells.add(cell);after[cell]=val;}
      return {number,title,text,after,css,opts:{targetCell:target.cell,regionColors:region.regionColors,
        letters:new Map([...singles].map(c=>[c,labels.of(c)])),clueBadges:new Map([...usedClues].map(c=>[c,clueIds.get(c)])),
        useCells:usedClues,lineSets:lines,lineColors:lines.map((_,i)=>palette[i%palette.length][1]),blockedEdges,newCells},
        references:{groups:groups.map(g=>g.slice()),singles:[...singles],clues:[...usedClues]}};
    }
    return {card,
      html(proof,cards,assumedCells=[]){return cards.map(c=>conclusionCard(renderFigure({...proof,displayFacts:new Map()},c.after,{...c.opts,assumedCells:[...assumedCells,...(c.opts.assumedCells||[])]}),c.number,c.title,c.text,c.css)).join('');},
      text(cards){return cards.map(c=>`第 ${c.number} 步：${c.title}。${c.text}`.replace(/<br>/g,' ').replace(/<[^>]*>/g,'')).join('\n');},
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
    return {name,regionColors};
  }

  return { countNotation, createProofWriter, coloredCellGroups, caseBadge, caseRegion, caseCard, escHtml, labeler, renderFigure, conclusionCard, assignmentTitle, lettersList, countWords, sumOf,
    scaledSum, linearNotation, WEIGHTED_GROUP_COLORS, regionToken, FORMULA_COLORS, unitTerms, formulaRegions,
    formulaDetails, PROOF_REGION_NAMES, cardHtml, groupedProofCard };
});
