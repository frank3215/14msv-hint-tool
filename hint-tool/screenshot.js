(() => {
const E = window.HintEngine;
  const TPL_KEYS_CELL = ['0','1','2','3','4','5','6','7','8','9','?'];

  // ---------- templates ----------
  const TPL = {}; // char -> Uint8Array(576)
  (function initTpl() {
    const src = { ...window.HINT_TEMPLATES, ...window.REPLAY_TEMPLATES, ...window.CELL_DIGIT_TEMPLATES };
    for (const k of Object.keys(src)) {
      const a = new Uint8Array(576);
      for (let i = 0; i < 24; i++) for (let j = 0; j < 24; j++) a[i * 24 + j] = src[k][i][j] === '1' ? 1 : 0;
      TPL[k] = a;
    }
  })();

  function iou(a, b) {
    let inter = 0, uni = 0;
    for (let i = 0; i < 576; i++) {
      const x = a[i], y = b[i];
      if (x & y) inter++;
      if (x | y) uni++;
    }
    return uni ? inter / uni : 0;
  }

  function matchGlyph(mask, w, h, bx0, by0, bx1, by1, keys, useCellDigitTemplates = false) {
    const gw = bx1 - bx0 + 1, gh = by1 - by0 + 1;
    const nm = new Uint8Array(576);
    for (let i = 0; i < 24; i++) for (let j = 0; j < 24; j++) {
      let cov = 0;
      for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) {
        const yy = by0 + Math.min(gh - 1, Math.floor((i + (a + 0.5) / 4) * gh / 24));
        const xx = bx0 + Math.min(gw - 1, Math.floor((j + (b + 0.5) / 4) * gw / 24));
        cov += mask[yy * w + xx] ? 1 : 0;
      }
      nm[i * 24 + j] = cov >= 8 ? 1 : 0;
    }
    let bestKey = null, bestScore = -1, nextScore = -1;
    for (const k of keys) {
      const variant = useCellDigitTemplates && TPL['cell:' + k];
      const sc = variant ? Math.max(iou(nm, TPL[k]), iou(nm, variant)) : iou(nm, TPL[k]);
      if (sc > bestScore) { nextScore = bestScore; bestScore = sc; bestKey = k; }
      else nextScore = Math.max(nextScore, sc);
    }
    return { key: bestKey, score: bestScore, nextScore, mask: nm };
  }

  function matchCellGlyph(mask, w, h, x0, y0, x1, y1) {
    const digits = [];
    const height = y1 - y0 + 1;
    if (x1 - x0 + 1 > height * 0.72) {
      let start = -1, top = h, bottom = -1;
      for (let x = x0; x <= x1 + 1; x++) {
        let t = h, b = -1;
        if (x <= x1) for (let y = y0; y <= y1; y++) if (mask[y * w + x]) { t = Math.min(t, y); b = y; }
        if (b >= t) {
          if (start < 0) start = x;
          top = Math.min(top, t); bottom = Math.max(bottom, b);
        } else if (start >= 0) {
          digits.push([start, top, x - 1, bottom]);
          start = -1; top = h; bottom = -1;
        }
      }
      if (digits.length === 2 && digits.every(d => d[3] - d[1] + 1 >= height * 0.75)) {
        const [a, b] = digits.map(d => matchGlyph(mask, w, h, ...d, TPL_KEYS_CELL, true));
        if (a.key === '1' && /^[0123]$/.test(b.key) && Math.min(a.score, b.score) >= 0.6)
          return { key: a.key + b.key, score: Math.min(a.score, b.score) };
      }
    }
    return matchGlyph(mask, w, h, x0, y0, x1, y1, TPL_KEYS_CELL);
  }

  function matchWallGlyph(mask, w, h, x0, y0, x1, y1) {
    function bands(start, end, hasInk) {
      const out = [];
      for (let i = start; i <= end; i++) {
        if (!hasInk(i)) continue;
        if (out.at(-1)?.[1] === i - 1) out.at(-1)[1] = i;
        else out.push([i, i]);
      }
      return out;
    }
    const lines = bands(y0, y1, y => {
      for (let x = x0; x <= x1; x++) if (mask[y * w + x]) return true;
      return false;
    });
    if (lines.length > 2) return null;
    const digits = [];
    const lineLengths = [];
    for (const [top, bottom] of lines) {
      const spans = bands(x0, x1, x => {
        for (let y = top; y <= bottom; y++) if (mask[y * w + x]) return true;
        return false;
      });
      lineLengths.push(spans.length);
      for (const [left, right] of spans) {
        let t = top, b = bottom;
        const rowHasInk = y => {
          for (let x = left; x <= right; x++) if (mask[y * w + x]) return true;
          return false;
        };
        while (t < b && !rowHasInk(t)) t++;
        while (b > t && !rowHasInk(b)) b--;
        if (b - t + 1 < (bottom - top + 1) * 0.75) return null;
        digits.push(matchGlyph(mask, w, h, left, t, right, b, TPL_KEYS_CELL, true));
      }
    }
    const key = digits.map(d => d.key).join('');
    // The original game prints three or four segments on two lines, two on top.
    if (!E.WALL_VALUES.includes(Number(key)) || key !== String(Number(key)) ||
        (lines.length === 2 && !(lineLengths[0] === 2 && digits.length >= 3 && digits.length <= 4))) return null;
    return { key, score: Math.min(...digits.map(d => d.score)) };
  }

  // Parse the screenshot Image into board & rules.
  function parseImage(img) {
    const W0 = img.naturalWidth || img.width, H0 = img.naturalHeight || img.height;
    const scale = Math.min(1, 2400 / Math.max(W0, H0));
    const W = Math.max(1, Math.round(W0 * scale)), H = Math.max(1, Math.round(H0 * scale));
    const cv = document.createElement('canvas'); cv.width = W; cv.height = H;
    const ctx = cv.getContext('2d', { willReadFrequently: true });
    ctx.drawImage(img, 0, 0, W, H);
    const data = ctx.getImageData(0, 0, W, H).data;
    const px = (x, y) => { const i = (y * W + x) * 4; return [data[i], data[i + 1], data[i + 2]]; };
    const isWhiteAt = (x, y, thr) => { const i = (y * W + x) * 4; return data[i] >= thr && data[i + 1] >= thr && data[i + 2] >= thr; };
    // --- grid lines: rows/cols with a long thin white run ---
    // (try several whiteness thresholds so downscaled / antialiased screenshots still work)
    // Bridge small gaps (<= gap px) so light-yellow doodle strokes crossing a grid
    // line do not break the white run used to detect that grid line.
    // Grid-line detection must survive the user's yellow brush: the brush is translucent, so
    // a white line under yellow becomes e.g. (255,255,128); an opaque pure-yellow stroke stays
    // (255,255,0). Count both as "line pixels" so the run is not broken by doodles.
    const isLineAt = (x, y, thr) => {
      const i = (y * W + x) * 4;
      const r_ = data[i], g_ = data[i + 1], b_ = data[i + 2];
      if (r_ >= thr && g_ >= thr && b_ >= thr) return true;
      return r_ >= 185 && g_ >= 185 && Math.abs(r_ - g_) <= 40 && b_ < Math.min(r_, g_) - 8;
    };
    function longestRunRow(y, thr, gap) { let b = 0, c = 0, g = 0; for (let x = 0; x < W; x++) { if (isLineAt(x, y, thr)) { c += 1 + g; g = 0; if (c > b) b = c; } else { g++; if (g > gap) { c = 0; g = 0; } } } return b; }
    function longestRunCol(x, thr, gap) { let b = 0, c = 0, g = 0; for (let y = 0; y < H; y++) { if (isLineAt(x, y, thr)) { c += 1 + g; g = 0; if (c > b) b = c; } else { g++; if (g > gap) { c = 0; g = 0; } } } return b; }

    function lineCenters(vals, thr, maxThick) {
      const out = [];
      let s = -1;
      for (let i = 0; i <= vals.length; i++) {
        const ok = i < vals.length && vals[i] >= thr;
        if (ok) { if (s < 0) s = i; }
        else if (s >= 0) {
          const e = i - 1;
          if (e - s + 1 <= maxThick) out.push((s + e) / 2);
          s = -1;
        }
      }
      return out;
    }
    function findChain(centers) {
      const cs = centers.slice().sort((a, b) => a - b);
      if (cs.length < 3) return null;
      let best = null, bestStep = Infinity;
      for (let i = 0; i < cs.length; i++) for (let j = i + 1; j < cs.length; j++) {
        const step = cs[j] - cs[i];
        if (step < 16) continue;
        const tol = Math.max(2, step * 0.12);
        const chain = [cs[i], cs[j]];
        let last = cs[j];
        for (;;) {
          let found = null, bd = Infinity;
          for (const c of cs) { const d = Math.abs(c - (last + step)); if (d <= tol && d < bd && !chain.includes(c)) { bd = d; found = c; } }
          if (found == null) break;
          chain.push(found); last = found;
        }
        last = cs[i];
        for (;;) {
          let found = null, bd = Infinity;
          for (const c of cs) { const d = Math.abs(c - (last - step)); if (d <= tol && d < bd && !chain.includes(c)) { bd = d; found = c; } }
          if (found == null) break;
          chain.unshift(found); last = found;
        }
        chain.sort((a, b) => a - b);
        let ok = true;
        for (let k = 2; k < chain.length; k++) { if (Math.abs((chain[k] - chain[k - 1]) - step) > tol) { ok = false; break; } }
        if (!ok) continue;
        if (!best || chain.length > best.length || (chain.length === best.length && step < bestStep)) { best = chain; bestStep = step; }
      }
      return best;
    }
    // A footer or toolbar can fall one cell-width beyond the board and
    // extend an even chain. Check that a real line spans the other axis.
    function spansBoard(center, opposite, thr, horizontal) {
      const first = Math.ceil(opposite[0]), last = Math.floor(opposite.at(-1));
      const cross = Math.round(center);
      let hits = 0;
      for (let p = first; p <= last; p++) {
        const x = horizontal ? p : cross, y = horizontal ? cross : p;
        if (isLineAt(x, y, thr)) hits++;
      }
      return hits * 4 >= (last - first + 1) * 3;
    }
    const square = (r, c) => r && c && r.length === c.length && r.length >= 3 && r.length <= 17;
    const maxThick = Math.max(8, Math.round(Math.min(W, H) * 0.012));
    let rows = null, cols = null, lastInfo = '';
    const gridGap = Math.max(6, Math.round(W * 0.014));
    for (const thr of [220, 195, 170, 140, 110]) {
      const rowLR = new Int32Array(H), colLR = new Int32Array(W);
      for (let y = 0; y < H; y++) rowLR[y] = longestRunRow(y, thr, gridGap);
      for (let x = 0; x < W; x++) colLR[x] = longestRunCol(x, thr, gridGap);
      const ys = lineCenters(rowLR, 0.2 * W, maxThick);
      const xs = lineCenters(colLR, 0.2 * H, maxThick);
      const rr = findChain(ys), cc = findChain(xs);
      lastInfo = (rr ? rr.length - 1 : '?') + ' 行 × ' + (cc ? cc.length - 1 : '?') + ' 列';
      if (square(rr, cc)) { rows = rr; cols = cc; break; }
      if (rr && cc) {
        const r = findChain(ys.filter(y => spansBoard(y, cc, thr, true)));
        const c = findChain(xs.filter(x => spansBoard(x, rr, thr, false)));
        if (square(r, c)) {
          const height = r.at(-1) - r[0], width = c.at(-1) - c[0];
          if (Math.abs(height - width) <= 0.12 * Math.max(height, width)) { rows = r; cols = c; break; }
        }
      }
    }
    if (!rows || !cols) {
      // During replay the game can briefly draw neither the dialog nor the board.

      throw new Error('没有检测到一致的棋盘网格线（尝试结果：' + lastInfo + '；需要游戏窗口内完整可见的棋盘）');
    }
    const N = rows.length - 1;

    // --- cells ---
    const grid = new Array(N * N);
    const failed = [], uncertain = [];
    const clueImages = new Map();
    for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
      const x0 = Math.round(cols[c]), x1 = Math.round(cols[c + 1]);
      const y0 = Math.round(rows[r]), y1 = Math.round(rows[r + 1]);
      const cw = x1 - x0, ch = y1 - y0;
      const m = Math.max(2, Math.round(Math.min(cw, ch) * 0.08));
      const ix0 = x0 + m, ix1 = x1 - m, iy0 = y0 + m, iy1 = y1 - m;
      const iw = ix1 - ix0, ih = iy1 - iy0;
      const area = iw * ih;
      // Game highlight background is exactly (102,102,0); user doodles are a slightly
      // lighter olive (128,128,0) with lighter edges. Classify olive by area fraction,
      // not a corner sample, so a doodle stroke crossing the corner cannot fake it.
      let oliveCnt = 0, redCnt = 0, brushCnt = 0;
      for (let y = 0; y < ih; y++) for (let x = 0; x < iw; x++) {
        const i = ((iy0 + y) * W + (ix0 + x)) * 4;
        const r_ = data[i], g_ = data[i + 1], b_ = data[i + 2];
        if (Math.abs(r_ - 102) <= 20 && Math.abs(g_ - 102) <= 20 && b_ <= 45 && Math.abs(r_ - g_) <= 12) oliveCnt++;
        if (r_ >= 65 && g_ < 45 && b_ < 45 && r_ > Math.max(g_, b_) + 45) redCnt++;
        if (Math.abs(r_ - 128) <= 14 && Math.abs(g_ - 128) <= 14 && Math.abs(r_ - g_) <= 18 && b_ <= 18) brushCnt++;
      }
      if (redCnt > area * 0.42) {
        failed.push(r * N + c);
        grid[r * N + c] = { type: 'unknown', value: null };
        continue;
      }
      const olive = oliveCnt > area * 0.35;
      // bg: average 3x3 at top-left inner corner (for green target frame detection)
      let br = 0, bgc = 0, bb = 0, cnt = 0;
      for (let dy = 1; dy <= 3; dy++) for (let dx = 1; dx <= 3; dx++) { const [r_, g_, b_] = px(ix0 + dx, iy0 + dy); br += r_; bgc += g_; bb += b_; cnt++; }
      br /= cnt; bgc /= cnt; bb /= cnt;
      const green = br < 55 && Math.abs(bgc - 102) < 45 && bb < 55;
      const gray = bb >= 40 && bb <= 115 && Math.max(Math.abs(br - bb), Math.abs(bgc - bb)) <= 9;
      const inkThreshold = gray ? Math.max(80, bb + 16) : 80;
      const mask = new Uint8Array(iw * ih);
      const ymask = new Uint8Array(iw * ih); // bright yellow pixels (flag glyph or pure-yellow doodle)
      let glyphCount = 0, yellow = 0, paleYellow = 0;
      let bx0 = iw, by0 = ih, bx1 = -1, by1 = -1;
      let yx0 = iw, yy0 = ih, yx1 = -1, yy1 = -1;
      for (let y = 0; y < ih; y++) {
        const yy = iy0 + y;
        for (let x = 0; x < iw; x++) {
          const xx = ix0 + x;
          const i = (yy * W + xx) * 4;
          const r_ = data[i], g_ = data[i + 1], b_ = data[i + 2];
          const isFlagYellow = r_ > 180 && g_ > 180 && b_ < 70;
          const lo = Math.min(r_, g_);
          if (lo > 155 && b_ >= 55 && Math.abs(r_ - g_) < lo * 0.22 && lo - b_ > lo * 0.35) paleYellow++;
          if (isFlagYellow) {
            yellow++;
            ymask[y * iw + x] = 1;
            if (x < yx0) yx0 = x; if (x > yx1) yx1 = x;
            if (y < yy0) yy0 = y; if (y > yy1) yy1 = y;
          }
          // The yellow brush is translucent: over black it becomes e.g. (128,128,0), over a
          // white glyph (255,255,128), over a gray "?" a blend of the two. Undo the alpha blend
          // to recover the underlying grayscale luminance L (brush colour is (255,255,0)):
          //   r = L(1-a) + 255a,  b = L(1-a)  =>  a = (r-b)/255,  L = 255*b / (255 - r + b)
          // A painted grey digit can also pass the yellow flag threshold. Keep the masks
          // independent: opaque yellow has b=0 and contributes nothing to the digit mask.
          let on;
          if (olive) on = (r_ > 110 && g_ > 110 && b_ > 30);
          else if (Math.abs(r_ - g_) <= 30 && Math.min(r_, g_) > b_ + 6) {
            const den = 255 - r_ + b_;
            const L = den > 0 ? (255 * b_) / den : 0;
            on = L > inkThreshold;
          } else on = Math.max(r_, g_, b_) > inkThreshold;
          if (on) {
            mask[y * iw + x] = 1; glyphCount++;
            if (x < bx0) bx0 = x; if (x > bx1) bx1 = x;
            if (y < by0) by0 = y; if (y > by1) by1 = y;
          }
        }
      }
      // Pure-yellow (#ffff00) brush strokes share the exact colour of flags, so trust the
      // flag glyph shape (pole + pennant) rather than colour alone. A doodle X / scribble on
      // an empty cell scores far below the threshold and is ignored as empty.
      let isFlag = false;
      if (!olive && yellow > area * 0.02 && yx1 >= yx0) {
        const fm = matchGlyph(ymask, iw, ih, yx0, yy0, yx1, yy1, ['F']);
        if (fm.score >= 0.55) isFlag = true;
      }
      // Recompressed phone images retain yellow chroma, but flags can have
      // substantial blue. Include dim pole/pennant pixels beneath overlays;
      // require bright coloured ink and a flag shape, not just yellow paint.
      if (!olive && !isFlag && paleYellow > area * 0.008) {
        ymask.fill(0); yx0 = iw; yy0 = ih; yx1 = yy1 = -1;
        for (let y = 0; y < ih; y++) for (let x = 0; x < iw; x++) {
          const i = ((iy0+y)*W+ix0+x)*4, r = data[i], g = data[i+1], b = data[i+2], lo = Math.min(r,g);
          if (lo <= 50 || Math.abs(r-g) >= lo*0.26 || lo-b <= Math.max(24,lo*0.25)) continue;
          ymask[y*iw+x] = 1; yx0=Math.min(yx0,x); yx1=Math.max(yx1,x); yy0=Math.min(yy0,y); yy1=Math.max(yy1,y);
        }
        if (yx1 >= yx0) isFlag = matchGlyph(ymask,iw,ih,yx0,yy0,yx1,yy1,['F']).score >= 0.60;
      }
      let cell;
      if (green) {
        cell = { type: 'target', value: null };
        uncertain.push(r * N + c);
      }
      else if (isFlag) cell = { type: 'flag', value: null };
      else if (glyphCount < area * 0.006 || bx1 < bx0) cell = { type: 'unknown', value: null };
      else {
        // Shared video may already have clipped the blue channel. If the cell has the
        // translucent yellow brush's core on black, its red/green channels still carry
        // the glyph underneath: with 50% opacity, L ≈ 2 * min(r,g) - 255. Repair only
        // inside the existing glyph bounds, and exclude the bright yellow used by flags.
        if (!olive && brushCnt >= area * 0.01) {
          for (let y = by0; y <= by1; y++) for (let x = bx0; x <= bx1; x++) {
            const i = ((iy0 + y) * W + ix0 + x) * 4;
            const r_ = data[i], g_ = data[i + 1], b_ = data[i + 2];
            if (Math.min(r_, g_) >= 172 && Math.max(r_, g_) < 225 && Math.abs(r_ - g_) <= 18 && b_ <= 35)
              mask[y * iw + x] = 1;
          }
        }
        const g = matchCellGlyph(mask, iw, ih, bx0, by0, bx1, by1);
        clueImages.set(r * N + c, [mask, iw, ih, bx0, by0, bx1, by1]);
        if (g.score < 0.48) uncertain.push(r * N + c);
        if (g.key === '?') cell = { type: 'question', value: null };
        else cell = { type: olive ? 'hl' : 'clue', value: parseInt(g.key, 10) };
      }
      grid[r * N + c] = cell;
    }
    function readWallCells() {
      for (const [i, image] of clueImages) {
        const glyph = matchWallGlyph(...image);
        const old = uncertain.indexOf(i);
        if (glyph && glyph.score >= (glyph.key.length === 1 ? 0.48 : 0.6)) {
          const type = grid[i].type === 'hl' ? 'hl' : 'clue';
          grid[i] = { type, value: Number(glyph.key) };
          if (old >= 0) uncertain.splice(old, 1);
        } else if (grid[i].type !== 'question') {
          grid[i].value = null;
          if (old < 0) uncertain.push(i);
        }
      }
    }
    // --- highlighted rule bars above the board ---
    const rules = [];
    const topY = Math.max(0, Math.round(rows[0]));
    const isOlivePx = (i) => {
      const r_ = data[i], g_ = data[i + 1], b_ = data[i + 2];
      return Math.abs(r_ - 102) <= 30 && Math.abs(g_ - 102) <= 30 && b_ <= 35 && Math.abs(r_ - g_) <= 20;
    };
    const oliveRowCount = new Int32Array(topY);
    for (let y = 0; y < topY; y++) { let cc = 0; for (let x = 0; x < W; x++) if (isOlivePx((y * W + x) * 4)) cc++; oliveRowCount[y] = cc; }
    const bars = [];
    {
      let s = -1;
      for (let y = 0; y <= topY; y++) {
        const ok = y < topY && oliveRowCount[y] > 0.05 * W;
        if (ok) { if (s < 0) s = y; }
        else if (s >= 0) {
          const e = y - 1, hh = e - s + 1;
          if (hh >= 8 && hh <= topY * 0.4) {
            // x extent
            let xa = W, xb = -1;
            for (let yy = s; yy <= e; yy++) for (let x = 0; x < W; x++) if (isOlivePx((yy * W + x) * 4)) { if (x < xa) xa = x; if (x > xb) xb = x; }
            if (xb - xa > 0.15 * W) bars.push({ x1: xa, x2: xb, y1: s, y2: e });
          }
          s = -1;
        }
      }
    }
    const ruleKind = { C: 'conn', O: 'outside', Q: 'quad', T: 'triple', M: 'multi', L: 'liar', W: 'wall', R: 'total' };
    const ruleLetters = Object.keys(ruleKind);
    const exactRuleLetters = ruleLetters.filter(c => c !== 'L' && c !== 'W');
    const isBracket = (g, expected) => g.key === expected && g.score >= 0.6 && g.score - g.nextScore >= 0.18;
    for (const b of bars) {
      // tag OCR: white components in left part of the bar
      const tagW = Math.min(W - 1 - b.x1, Math.round((b.y2 - b.y1 + 1) * 5.5));
      const tw = tagW, th = b.y2 - b.y1 + 1;
      const tm = new Uint8Array(tw * th);
      for (let y = 0; y < th; y++) for (let x = 0; x < tw; x++) {
        const i = ((b.y1 + y) * W + (b.x1 + x)) * 4;
        tm[y * tw + x] = (data[i] >= 150 && data[i + 1] >= 150 && data[i + 2] >= 150) ? 1 : 0;
      }
      const seen = new Uint8Array(tw * th), comps = [];
      for (let y = 0; y < th; y++) for (let x = 0; x < tw; x++) {
        const id0 = y * tw + x;
        if (tm[id0] && !seen[id0]) {
          const st = [id0]; seen[id0] = 1; let cnt = 0, ax0 = x, ax1 = x, ay0 = y, ay1 = y;
          while (st.length) {
            const q = st.pop(); const qy = Math.floor(q / tw), qx = q % tw; cnt++;
            if (qx < ax0) ax0 = qx; if (qx > ax1) ax1 = qx; if (qy < ay0) ay0 = qy; if (qy > ay1) ay1 = qy;
            for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
              const ny = qy + dy, nx = qx + dx;
              if (ny >= 0 && ny < th && nx >= 0 && nx < tw) { const ni = ny * tw + nx; if (tm[ni] && !seen[ni]) { seen[ni] = 1; st.push(ni); } }
            }
          }
          if (cnt >= 20) comps.push({ x0: ax0, x1: ax1, y0: ay0, y1: ay1, cnt });
        }
      }
      comps.sort((a, b2) => a.x0 - b2.x0);
      let bestK = null, bestS = 0;
      const matchComp = (cp, keys) => {
        const bw = cp.x1 - cp.x0 + 1, bh = cp.y1 - cp.y0 + 1;
        const sub = new Uint8Array(bw * bh);
        for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++) sub[y * bw + x] = tm[(cp.y0 + y) * tw + (cp.x0 + x)];
        return matchGlyph(sub, bw, bh, 0, 0, bw - 1, bh - 1, keys);
      };
      for (let j = 0; j < Math.min(5, comps.length); j++) {
        const cp = comps[j], bw = cp.x1 - cp.x0 + 1, bh = cp.y1 - cp.y0 + 1;
        if (bh < th * 0.45 || bw > bh * 1.6) continue;
        const bracketed = j === 1 && comps[2] &&
          isBracket(matchComp(comps[0], ['[', ']']), '[') && isBracket(matchComp(comps[2], ['[', ']']), ']');
        const g = matchComp(cp, bracketed ? ruleLetters : exactRuleLetters);
        if (bracketed && ['L', 'W'].includes(g.key) && g.score >= 0.78) { bestS = g.score; bestK = g.key; break; }
        if (g.score > bestS) { bestS = g.score; bestK = g.key; }
      }
      const kind = bestS >= 0.7 ? ruleKind[bestK] : 'none';
      // crop thumbnail from original image
      let imgUrl = null;
      try {
        const sc = W0 / W;
        const pad = 2;
        const sx = Math.max(0, Math.floor((b.x1 - pad) * sc)), sy = Math.max(0, Math.floor((b.y1 - pad) * sc));
        const sw = Math.min(W0 - sx, Math.ceil((b.x2 - b.x1 + 1 + 2 * pad) * sc)), sh = Math.min(H0 - sy, Math.ceil((b.y2 - b.y1 + 1 + 2 * pad) * sc));
        const oc = document.createElement('canvas'); oc.width = 480; oc.height = Math.max(16, Math.round(480 * sh / sw));
        oc.getContext('2d').drawImage(img, sx, sy, sw, sh, 0, 0, oc.width, oc.height);
        imgUrl = oc.toDataURL('image/png');
      } catch (e) { imgUrl = null; }
      rules.push({ kind, value: null, img: imgUrl });
    }

    // Clue modes set the meaning of every clue, including on unhighlighted lines.
    // Typical lines: "[R] 總雷數: 26 (剩餘雷數/格數: 22/47)" / "[C] 八連通: ..."
    {
      const clueModesOnly = true;
      const yStart = Math.floor(H * 0.08), yEnd = Math.max(yStart + 10, Math.floor(rows[0]) - 3);
      const xEnd = Math.floor(W * 0.62);
      if (yEnd > yStart + 10 && xEnd > 60) {
        const rw = xEnd, rh = yEnd - yStart;
        const m = new Uint8Array(rw * rh);
        for (let y = 0; y < rh; y++) for (let x = 0; x < rw; x++) {
          const i = ((yStart + y) * W + x) * 4;
          if (data[i] >= 145 && data[i + 1] >= 145 && data[i + 2] >= 145) m[y * rw + x] = 1;
        }
        const seen = new Uint8Array(rw * rh), comps = [];
        for (let y = 0; y < rh; y++) for (let x = 0; x < rw; x++) {
          const id0 = y * rw + x;
          if (m[id0] && !seen[id0]) {
            const st = [id0]; seen[id0] = 1;
            let cnt = 0, ax0 = x, ax1 = x, ay0 = y, ay1 = y;
            while (st.length) {
              const q = st.pop(), qy = Math.floor(q / rw), qx = q % rw; cnt++;
              if (qx < ax0) ax0 = qx; if (qx > ax1) ax1 = qx; if (qy < ay0) ay0 = qy; if (qy > ay1) ay1 = qy;
              for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
                const ny = qy + dy, nx = qx + dx;
                if (ny >= 0 && ny < rh && nx >= 0 && nx < rw) {
                  const ni = ny * rw + nx;
                  if (m[ni] && !seen[ni]) { seen[ni] = 1; st.push(ni); }
                }
              }
            }
            const bw = ax1 - ax0 + 1, bh = ay1 - ay0 + 1;
            if (cnt >= 18 && bh >= rh * 0.045 && bh <= rh * 0.42 && bw <= bh * 1.9) {
              const sub = new Uint8Array(bw * bh);
              for (let yy = 0; yy < bh; yy++) for (let xx = 0; xx < bw; xx++) sub[yy * bw + xx] = m[(ay0 + yy) * rw + (ax0 + xx)];
              comps.push({ x: ax0, y: ay0, w: bw, h: bh, mask: sub });
            }
          }
        }
        // group into text lines by vertical overlap
        comps.sort((a, b) => (a.y + a.h / 2) - (b.y + b.h / 2));
        const lines = [];
        for (const cp of comps) {
          const cy = cp.y + cp.h / 2;
          let ln = lines.find(L => Math.abs(cy - L.cy) <= Math.max(cp.h, L.h) * 0.55);
          if (!ln) { ln = { cy, h: cp.h, items: [] }; lines.push(ln); }
          ln.items.push(cp);
          ln.cy = ln.items.reduce((a, it) => a + it.y + it.h / 2, 0) / ln.items.length;
          ln.h = Math.max(ln.h, cp.h);
        }
        const DIG = ['0','1','2','3','4','5','6','7','8','9'];
        function matchItem(cp, keys) {
          const g = matchGlyph(cp.mask, cp.w, cp.h, 0, 0, cp.w - 1, cp.h - 1, keys);
          return g;
        }
        let foundTotal = false;
        for (const ln of lines) {
          ln.items.sort((a, b) => a.x - b.x);
          // classify every glyph in this line
          for (const cp of ln.items) {
            const g = matchItem(cp, exactRuleLetters.concat(DIG));
            cp.key = g.score >= 0.78 ? g.key : null;
            cp.score = g.score;
          }
          // Rule letters must be among the leading glyphs of the line.
          let letterIdx = -1, letter = null;
          const [open, tag, close] = ln.items;
          if (close && open.w <= open.h * 0.5 && close.w <= close.h * 0.5 &&
              tag.x - (open.x + open.w) <= ln.h * 0.5 && close.x - (tag.x + tag.w) <= ln.h * 0.5) {
            const [a, b] = [open, close].map(it => matchItem(it, ['[', ']']));
            const glyph = matchItem(tag, ruleLetters.concat(DIG));
            if (isBracket(a, '[') && isBracket(b, ']') && ['L', 'W'].includes(glyph.key) && glyph.score >= 0.78) {
              letterIdx = 1; letter = glyph.key;
            }
          }
          for (let k = 0; letter === null && k < Math.min(4, ln.items.length); k++) {
            const it = ln.items[k];
            if (ruleLetters.includes(it.key)) { letterIdx = k; letter = it.key; break; }
          }
          if (rules.some(r=>r.kind==='total') && letter === 'R' && !foundTotal) {
            // digits right of the letter; first contiguous digit run = total count
            const digs = ln.items.filter((it, idx) => idx > letterIdx && it.key && it.key.length === 1 && it.key >= '0' && it.key <= '9');
            // group into runs by horizontal gap
            const runs = [];
            for (const d of digs) {
              const last = runs[runs.length - 1];
              if (last && d.x - (last[last.length - 1].x + last[last.length - 1].w) <= ln.h * 1.1) last.push(d);
              else runs.push([d]);
            }
            if (runs.length) {
              const numStr = runs[0].map(d => d.key).join('');
              if (/^\d{1,3}$/.test(numStr)) {
                const val = parseInt(numStr, 10);
                rules.find(r=>r.kind==='total').value = val;
                foundTotal = true;
              }
            }
          }
          if ((['M', 'L', 'W'].includes(letter) || (!clueModesOnly && ['C', 'O', 'Q', 'T'].includes(letter))) &&
              !rules.some(r => r.kind === ruleKind[letter])) {
            rules.push({ kind: ruleKind[letter], value: null, img: null });
          }
        }
        rules.sort((a, b) => Number(a.kind === 'total') - Number(b.kind === 'total'));
      }
    }

    if (rules.some(r => r.kind === 'wall')) readWallCells();
    return { N, grid, rules, geo: { W, H, rows, cols } };
  }

window.parseHintScreenshot = parseImage;
})();
