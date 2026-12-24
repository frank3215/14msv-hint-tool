(function () {
  'use strict';

  const ARROW = [
    '..................', '.....########.....', '...###########....', '..#####....####...',
    '..###........###..', '.###..........###.', '.###..........###.', '.##...........###.',
    '.##............##.', '.##............##.', '.##...........###.', '.###..........###.',
    '.###........####..', '..###......#####..', '...##......####...',
    '...........#####..', '...........#......', '..................',
  ];

  // The selected hint has a yellow outline. Count it in the toolbar layout,
  // but still match the retry icon itself with the white-pixel reader.
  function retryPoint(read, W, H, boardTop, readOutline = read) {
    const minSide = H * 0.035, maxSide = H * 0.16;
    for (let y = Math.ceil(H * 0.025); y < boardTop - minSide; y++) {
      const runs = [];
      let start = -1;
      for (let x = Math.floor(W * 0.40); x <= W; x++) {
        if (x < W && readOutline(x, y, 165)) { if (start < 0) start = x; }
        else if (start >= 0) {
          const side = x - start;
          if (side >= minSide && side <= maxSide && y + side < boardTop) runs.push({ x: start, side });
          start = -1;
        }
      }
      for (let n = 0; n + 4 < runs.length; n++) {
        const group = runs.slice(n, n + 5);
        const side = group[3].side;
        const spacing = (group[4].x - group[0].x) / 4;
        if (spacing < side * 1.15 || spacing > side * 1.75 || W - group[4].x - group[4].side > side * 1.2) continue;
        if (!group.every((b, i) => Math.abs(b.side / side - 1) < 0.06 &&
            Math.abs((b.x - group[0].x) - i * spacing) < side * 0.07 &&
            [0.25, 0.5, 0.75].every(f => readOutline(b.x, y + Math.round(b.side * f), 110) ||
                                          readOutline(b.x + 1, y + Math.round(b.side * f), 110)) &&
            [-3, -2, -1, 0, 1, 2].some(d => [0.2, 0.5, 0.8].every(f =>
              readOutline(b.x + Math.round(b.side * f), y + b.side + d, 145))))) continue;
        const x = group[3].x;
        let intersection = 0, union = 0;
        for (let r = 0; r < 18; r++) for (let c = 0; c < 18; c++) {
          const expected = ARROW[r][c] === '#';
          const actual = read(Math.floor(x + (c + 3.5) * side / 24), Math.floor(y + (r + 3.5) * side / 24), 135);
          if (expected && actual) intersection++;
          if (expected || actual) union++;
        }
        if (union && intersection / union >= 0.65) {
          const scale = spacing / 65;
          return {
            click: { button: 'L', x: (x + side / 2) / W, y: (y + side / 2) / H },
            // The game draws its 1024×576 viewport below the native title bar.
            viewport: { x: x - 890 * scale, y: y - 20 * scale, scale, W, H },
          };
        }
      }
    }
    return null;
  }

  function dialogSampler(read, W, H, viewport) {
    if (viewport.W !== W || viewport.H !== H) return null;
    const { x, y, scale } = viewport;
    const sample = (u, v) => read(Math.round(x + scale * u), Math.round(y + scale * v));
    const gray = (u, v, lo, hi) => {
      const p = sample(u, v);
      return p.every(c => c >= lo && c <= hi) && Math.max(...p) - Math.min(...p) < 12;
    };
    // The game's dialogs dim the board and draw a five-pixel grey frame and inner panel.
    const sides = [112, 181, 248, 776, 841, 907];
    if (!sides.every(u => gray(u, 82, 103, 167) && gray(u, 493, 103, 167)) ||
        ![160, 260, 366].every(v => gray(82, v, 103, 167) && gray(941, v, 103, 167)) ||
        ![104, 114, 906].every(u => gray(u, 270, 25, 75))) return null;
    return { sample, gray };
  }

  function confirmationPoint(source, W, H, viewport) {
    const dialog = typeof source === 'function' ? dialogSampler(source, W, H, viewport) : source;
    if (!dialog) return null;
    const { sample, gray } = dialog;
    const { x, y, scale } = viewport;
    const buttons = [641, 791];
    if (!buttons.every(u => [10, 120].every(dx => [7, 28].every(dy => gray(u + dx, 435 + dy, 71, 125))))) return null;
    function hasText(a, b, c, d, min) {
      let count = 0;
      for (let v = b; v < d; v += 2) for (let u = a; u < c; u += 2) {
        if (sample(u, v).every(ch => ch >= 175) && ++count >= min) return true;
      }
      return false;
    }
    if (!hasText(130, 119, 885, 210, 30) ||
        !buttons.every(u => hasText(u + 12, 438, u + 118, 466, 6))) return null;
    return { button: 'L', x: (x + scale * 706) / W, y: (y + scale * 453) / H };
  }

  // The left footer holds the fixed level ID. Ignore the star and the right-hand page counter.
  function levelSignature(read, W, H, boardBottom) {
    const bits = [];
    let count = 0, mask = 0, on = 0;
    const step = Math.max(1, Math.round(H / 604));
    for (let y = Math.ceil(Math.max(boardBottom + 2, H * 0.925)); y < H * 0.992; y += step) {
      for (let x = Math.ceil(H * 0.087); x < Math.min(W * 0.65, H); x += step) {
        const bit = read(x, y, 150) ? 1 : 0;
        on += bit;
        mask = (mask << 1) | bit;
        if (++count === 16) { bits.push(String.fromCharCode(mask)); mask = count = 0; }
      }
    }
    return on >= 70 ? bits.join('') + String.fromCharCode(mask) : null;
  }

  function readGlyphRow(read, viewport, u, v, width, height, match) {
    const { x, y, scale, W, H } = viewport;
    const left = Math.round(x + u * scale), top = Math.round(y + v * scale);
    const w = Math.round(width * scale), h = Math.round(height * scale);
    if (left < 0 || top < 0 || left + w > W || top + h > H) return null;
    const mask = new Uint8Array(w * h);
    const glyphs = [];
    let start = -1, low = h, high = -1;
    for (let c = 0; c <= w; c++) {
      let first = h, last = -1;
      for (let r = 0; c < w && r < h; r++) if (read(left + c, top + r, 155)) {
        mask[r * w + c] = 1;
        first = Math.min(first, r);
        last = r;
      }
      if (last >= 0) {
        if (start < 0) start = c;
        low = Math.min(low, first);
        high = Math.max(high, last);
      } else if (start >= 0) {
        glyphs.push({ bounds: [start, low, c - 1, high], width: (c - start) / scale, height: (high - low + 1) / scale });
        start = -1; low = h; high = -1;
      }
    }
    function decode(i, keys, min = 0.76, margin = 0.09) {
      const g = glyphs[i];
      if (!g || g.height < 8 || g.height > 21) return null;
      const { key, score, nextScore } = match(mask, w, h, ...g.bounds, keys);
      return score >= min && score - nextScore >= margin ? key : null;
    }
    return { glyphs, decode, mask, w };
  }

  const digit = [...'0123456789'];

  // Read a single rule label. A known [@c] annotation may follow [M].
  function levelRules(read, viewport, N, match) {
    const row = readGlyphRow(read, viewport, 55, 540, 260, 24, match);
    if (!row) return null;
    const { glyphs, decode } = row;
    const dash = i => glyphs[i]?.width >= 3 && glyphs[i].width <= 7 && glyphs[i].height >= 1 && glyphs[i].height <= 5;
    if (!glyphs[0] || glyphs[0].bounds[0] > 9 * viewport.scale ||
        decode(0, ['[', ']'], 0.76) !== '[' || decode(2, ['[', ']'], 0.76) !== ']') return null;
    // D/N/X/P/E/S/B are wired for matchers that provide real glyphs. Bundled
    // templates.js deliberately has no invented glyphs, so screenshot OCR
    // cannot decode them until real samples are available.
    const variant = decode(1, ['V', 'C', 'O', 'Q', 'T', 'M', 'L', 'W', 'R', '0', 'D', 'N', 'X', 'P', 'E', 'S', 'B'], 0.82, 0.13);
    if (!['C', 'O', 'Q', 'T', 'V', 'M', 'L', 'W', 'D', 'N', 'X', 'P', 'E', 'S', 'B'].includes(variant)) return null;
    let pos = 3;
    let prefix = `[${variant}]`;
    if (variant === 'M' && decode(pos, ['[', ']']) === '[') {
      if (decode(pos + 1, ['@'], 0.78) !== '@' ||
          decode(pos + 2, ['c'], 0.78) !== 'c' || glyphs[pos + 2].height > 13 ||
          decode(pos + 3, ['[', ']']) !== ']') return null;
      prefix += '[@c]';
      pos += 4;
    }
    for (const ch of String(N)) if (decode(pos++, digit) !== ch) return null;
    if (decode(pos++, ['x'], 0.72) !== 'x') return null;
    for (const ch of String(N)) if (decode(pos++, digit) !== ch) return null;
    if (!dash(pos++)) return null;
    let total = '';
    while (!dash(pos)) {
      const value = decode(pos++, digit);
      if (!value || total.length >= 3) return null;
      total += value;
    }
    if (!total || Number(total) >= N * N || !decode(pos + 1, digit)) return null;
    // The sequence number ends at the space before the optional mode label.
    let id = '';
    for (let i = pos + 1; i < glyphs.length; i++) {
      if (i > pos + 1 && glyphs[i].bounds[0] - glyphs[i - 1].bounds[2] - 1 >= 6 * viewport.scale) break;
      const ch = decode(i, digit);
      if (!ch) { id = ''; break; }
      id += ch;
    }
    const levelId = id ? `${prefix}${N}x${N}-${total}-${id}` : null;
    return { conn: variant === 'C', outside: variant === 'O', quad: variant === 'Q', multi: variant === 'M', liar: variant === 'L',
      triple: variant === 'T', wall: variant === 'W', domino: variant === 'D', cancellation: variant === 'N',
      cross: variant === 'X', p: variant === 'P', e: variant === 'E',
      snake: variant === 'S', balance: variant === 'B', total: Number(total), levelId };
  }

  // The footer contains the level's total even while [R] displays `*`.
  function shownMineTotal(read, viewport, total, match) {
    const row = readGlyphRow(read, viewport, 15, 24, 410, 18, match);
    if (!row) return -1;
    const { glyphs, decode, mask, w } = row;
    const { scale } = viewport;
    if (decode(0, ['[', ']']) !== '[' || decode(1, ['R', 'C', 'Q', 'V'], 0.82) !== 'R' ||
        decode(2, ['[', ']']) !== ']') return -1;
    const gap = (a, b) => (glyphs[b].bounds[0] - glyphs[a].bounds[2] - 1) / scale;
    // Find the colon after the localized rule name by its two vertically separated dots.
    const colon = glyphs.findIndex(({ bounds: [left, top, right, bottom], width, height }, i) => {
      if (i < 3 || width > 6 || height < 6 || height > 13) return false;
      const runs = [];
      let length = 0;
      for (let r = top; r <= bottom + 1; r++) {
        let on = false;
        for (let c = left; r <= bottom && c <= right; c++) if (mask[r * w + c]) { on = true; break; }
        if (on) length++;
        else if (length) { runs.push(length / scale); length = 0; }
      }
      return runs.length === 2 && runs.every(n => n <= 5);
    });
    const expected = String(total);
    let pos = colon + 1;
    if (colon < 0 || !glyphs[pos] || gap(colon, pos) > 20) return -1;
    for (const ch of expected) {
      if (decode(pos, digit) !== ch || (pos > colon + 1 && gap(pos - 1, pos) >= 6)) return -1;
      pos++;
    }
    if (glyphs[pos] && gap(pos - 1, pos) < 6) return -1;
    return total;
  }

  const cellValue = (c, rules = {}) => c.type === 'flag' ? 'F' : c.type === 'question' ? '?' :
    c.type === 'clue' || c.type === 'hl' ? HintEngine.clueCode(c.value, rules.wall) : '.';
  const safe = v => v === '?' || HintEngine.clueValue(v) >= 0 || HintEngine.clueValue(v, true) >= 0;
  const matches = (expected, actual) => expected === actual || (expected === '?' && safe(actual));
  const pause = ms => new Promise(resolve => setTimeout(resolve, ms));
  const fail = msg => { throw new Error(msg); };
  const ruleOptions = rules => Object.fromEntries(window.HintEngine.ruleFlags
    .filter(key => rules[key] === true || ['conn', 'quad', 'multi', 'liar'].includes(key))
    .map(key => [key, rules[key] === true]));
  const coord = (i, N) => '(' + (Math.floor(i / N) + 1) + ',' + (i % N + 1) + ')';
  const sameLine = (a, b) => a.length === b.length && a.every((v, i) => Math.abs(v - b[i]) <= 2);
  const sameBoard = (a, b) => b.grid && b.window === a.window && b.level === a.level && b.N === a.N &&
    b.gameRules && window.HintEngine.ruleFlags.every(key => Boolean(b.gameRules[key]) === Boolean(a.gameRules[key])) &&
    b.geo.W === a.geo.W && b.geo.H === a.geo.H &&
    sameLine(b.geo.rows, a.geo.rows) && sameLine(b.geo.cols, a.geo.cols);

  function cellAction(frame, i, mine) {
    const { rows, cols, W, H } = frame.geo;
    const r = Math.floor(i / frame.N), c = i % frame.N;
    return { button: mine ? 'R' : 'L', x: (cols[c] + cols[c + 1]) / (2 * W), y: (rows[r] + rows[r + 1]) / (2 * H) };
  }

  async function inferMoves(frame, values, moves, { include = () => true, autoplay } = {}) {
    const { N, gameRules } = frame;
    if (!gameRules) fail('无法确认当前关卡规则，已停止。');
    const grid = Array.from({ length: N }, (_, r) => values.slice(r * N, (r + 1) * N).join(''));
    const forced = await moves({ grid, ...ruleOptions(gameRules), total: gameRules.total, autoplay });
    if (!Array.isArray(forced) || forced.length !== values.length || forced.some((v, i) =>
      (v !== -1 && v !== 0 && v !== 1) || (v !== -1 && values[i] !== '.'))) fail('后端返回的走法无效，已停止。');
    // Both actions are already proven. Flag mines before opening safe cells.
    const mines = [], safes = [];
    forced.forEach((v, i) => {
      if (v !== -1 && include(i, v)) (v ? mines : safes).push({ i, mine: v === 1 });
    });
    return { batch: mines.concat(safes), grid };
  }

  function isOneStep({ N, gameRules }, grid, values, { i, mine }) {
    const evidence = [];
    if (gameRules.conn) evidence.push({ kind: 'conn' });
    if (gameRules.outside) evidence.push({ kind: 'outside' });
    if (gameRules.quad) evidence.push({ kind: 'quad' });
    if (gameRules.triple) evidence.push({ kind: 'triple' });
    if (gameRules.domino) evidence.push({ kind: 'domino' });
    if (gameRules.cancellation) evidence.push({ kind: 'cancellation', coloring: 'checker' });
    if (gameRules.cross) evidence.push({ kind: 'cross', shape: 'plus-line', reach: 2 });
    if (gameRules.p) evidence.push({ kind: 'p' });
    if (gameRules.e) evidence.push({ kind: 'e' });
    if (gameRules.snake) evidence.push({ kind: 'snake' });
    if (gameRules.balance) evidence.push({ kind: 'balance' });
    if (gameRules.total >= 0) evidence.push({ kind: 'total', value: gameRules.total });
    evidence.push(...values.flatMap((v, cell) => {
      const value = HintEngine.clueValue(v, gameRules.wall);
      return value >= 0 ? [{ kind: 'clue', cell, value }] : [];
    }));
    return HintProver.hasOneStepProof({ N, rows: grid, evidence, target: { cell: i, value: Number(mine) } });
  }

  async function autoPlay({ frame, moves, recordHardRound, click, progress, stopped, observed }) {
    progress('正在读取当前游戏盘面…');
    const first = await frame(true);
    if (stopped()) return '已手动停止。';
    if (first.dialog) fail('请先关闭游戏弹窗，再启动自动游玩。');
    if (!first.level || !first.retry || !first.gameRules || first.gameRules.multi || first.gameRules.liar || first.gameRules.wall)
      fail('无法确认关卡规则。自动游玩目前支持普通 [V]、单规则 [C] 或 [Q]。');
    const { N } = first;
    const runId = crypto.randomUUID();
    let current = first, rounds = 0, played = 0;
    function read(f) {
      if (f.failed.length) fail('发现红色误点 ' + coord(f.failed[0], N) + '，已停止。');
      if (f.uncertain.length) fail('无法确认格子 ' + coord(f.uncertain[0], N) + '，已停止。');
      return f.grid.map(c => cellValue(c, f.gameRules));
    }
    let values = read(first);
    const report = reason => '已点击 ' + played + ' 格。' + reason;
    while (!stopped()) {
      if (!values.includes('.')) return report('盘面已完成。');
      progress('正在推理第 ' + (rounds + 1) + ' 轮，已点击 ' + played + ' 格…');
      const autoplay = { runId, round: rounds + 1, level: current.gameRules?.levelId ?? null };
      const { batch, grid } = await inferMoves(current, values, moves, { autoplay });
      if (stopped()) break;
      if (!batch.length) return report('没有可以确定的走法，已停止。');
      if (batch.length === 1 && !isOneStep(current, grid, values, batch[0])) {
        observed(current.img, true);
        await recordHardRound(autoplay);
        return report('第 ' + (rounds + 1) + ' 轮只有 1 个确定格，已记录难题并停止。请手动解题。');
      }
      progress('第 ' + (++rounds) + ' 轮：正在点击 ' + batch.length + ' 格…');
      await click(current.token, batch.map(({ i, mine }) => cellAction(current, i, mine)), rounds > 1);
      played += batch.length;
      if (stopped()) break;
      await pause(180);
      if (stopped()) break;
      const next = await frame(false, first.retry.viewport);
      if (stopped()) break;
      if (next.window === first.window && (next.dialog || !next.grid))
        return report('游戏画面已变化，请查看游戏窗口。');
      if (!sameBoard(first, next)) fail('无法确认仍在原关卡，已停止。');
      const actual = read(next);
      const missed = batch.find(({ i, mine }) => mine ? actual[i] !== 'F' : !safe(actual[i]));
      const mismatch = missed?.i ?? actual.findIndex((v, i) => values[i] !== '.' && !matches(values[i], v));
      if (mismatch >= 0) fail('点击后格子 ' + coord(mismatch, N) + ' 与预期不一致，已停止。');
      current = next;
      values = actual;
      observed(next.img);
    }
    return report('已手动停止。');
  }

  async function restore({ frame, moves, checkRules, checkMulti, checkLiar, click, play, progress }) {
    progress('正在读取当前游戏盘面…');
    const original = await frame(true);
    if (original.dialog) fail('游戏已有弹窗。请先关闭弹窗，再点「问心无愧」，这样才能保存重置前的盘面。');
    if (original.uncertain.length) fail('无法确认格子 ' + coord(original.uncertain[0], original.N) + '，未执行重试。请关闭游戏提示或清除遮挡后再试。');
    if (!original.level) fail('无法识别左下角关卡信息，未执行重试。');
    if (!original.retry) fail('无法确认右上角重试图标，未执行重试。');
    if (!original.gameRules) fail('无法确认关卡规则，未执行重试。');
    if (checkRules) await checkRules(ruleOptions(original.gameRules));
    else {
      if (original.gameRules.multi) await checkMulti();
      if (original.gameRules.liar) await checkLiar();
    }
    const target = original.grid.map(c => cellValue(c, original.gameRules));
    function check(frame) {
      if (!sameBoard(original, frame)) {
        fail('无法确认仍在原关卡，已停止。');
      }
      if (frame.failed.length) fail('重放出现红色误点 ' + coord(frame.failed[0], frame.N) + '，已停止。');
      if (frame.uncertain.length) fail('无法确认格子 ' + coord(frame.uncertain[0], frame.N) + '，已停止。');
      const actual = frame.grid.map(c => cellValue(c, frame.gameRules));
      const conflict = actual.findIndex((v, i) => v !== '.' && !matches(target[i], v));
      if (conflict >= 0) fail('格子 ' + coord(conflict, frame.N) + ' 与原局面不一致，已停止。');
      return actual;
    }

    progress('正在重试原关卡…');
    const { click: retry, viewport } = original.retry;
    await click(original.token, [retry]);
    let current, actual, attempts = 0, confirmedAt = 0;
    // Without a red mistake, wait for a revealed cell or flag to disappear
    // before replaying. An unchanged frame may still be the pre-retry board.
    for (let i = 0; i < 12; i++) {
      await pause(i === 0 ? 280 : 240);
      current = await frame(false, viewport);
      if (current.window !== original.window) fail('游戏窗口已变化，已停止重试。');
      if (current.dialog) {
        // Posting a click does not guarantee the game handled it. Only retry a
        // confirmation still visible in a fresh frame, and give it time to close.
        if (current.confirmation && attempts < 3 && Date.now() - confirmedAt >= 600) {
          progress(attempts === 0 ? '正在确认重试…' : '重置弹窗还未关闭，正在再次确认…');
          await click(current.token, [current.confirmation]);
          attempts++;
          confirmedAt = Date.now();
        }
        continue;
      }
      if (!current.grid || current.failed.length) continue;
      const values = check(current);
      if (original.failed.length || values.some((v, j) => v === '.' && target[j] !== '.')) {
        actual = values;
        break;
      }
    }
    if (!actual) {
      if (current.dialog) fail(attempts ? '已点击「是」，但重置弹窗仍未关闭；未回放格子。' : '未能确认重置弹窗上的「是」按钮；未回放格子。');
      if (!original.failed.length && current.grid && !current.failed.length) {
        return { img: current.img, replayed: 0, skipped: 0, resetObserved: false };
      }
      fail('未确认游戏已重试，已停止回放。');
    }
    const missing = () => target.reduce((n, v, i) => n + Number(v !== '.' && actual[i] === '.'), 0);
    const total = missing();
    let remaining = total, rounds = 0;
    while (remaining) {
      progress('正在推理第 ' + (rounds + 1) + ' 轮，已恢复 ' + (total - remaining) + '/' + total + ' 格…');
      // The saved board limits what we click; only the current frame supplies facts to the solver.
      const { batch } = await inferMoves(current, actual, moves, { include: (i, v) => v ? target[i] === 'F' : safe(target[i]) });
      if (!batch.length) break;
      progress('第 ' + (++rounds) + ' 轮：正在恢复 ' + batch.length + ' 格，请暂勿操作游戏…');
      await play(current.token, batch.map(({ i, mine }) => cellAction(current, i, mine)), rounds > 1);
      await pause(180);
      current = await frame(false, viewport);
      const values = check(current);
      const missed = batch.find(({ i }) => !matches(target[i], values[i]));
      const changed = values.findIndex((v, i) => actual[i] !== '.' && !matches(actual[i], v));
      if (missed) fail('游戏没有恢复格子 ' + coord(missed.i, current.N) + '，已停止。');
      if (changed >= 0) fail('格子 ' + coord(changed, current.N) + ' 在回放时发生变化，已停止。');
      actual = values;
      remaining = missing();
    }
    return { img: current.img, replayed: total - remaining, remaining, skipped: original.failed.length, resetObserved: true };
  }

  window.GameReplay = { retryPoint, dialogSampler, confirmationPoint, levelSignature, levelRules, shownMineTotal, autoPlay, restore };
})();
