'use strict';
// Real failure image + simulated game state. No click request reaches the native game.
// node test_replay_ui.js
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { chromium } = require('playwright');

const target = [
  'F?F?F...', '3F3F3.FF', 'F?213.42', 'F4323F?0',
  '2FFF?.?1', '346F..F2', 'FF5F.4F?', '........',
].join('');
const failCell = 58;
assert(process.argv[2],'请传入失败盘面截图；多雷截图通过 MSV_MULTI_FIXTURE 指定');
const source = fs.readFileSync(process.argv[2]);
const confirmation = process.argv[3] ? fs.readFileSync(process.argv[3]).toString('base64') : null;
const known = [...target].flatMap((value, i) => value === '.' ? [] : [i]);
const initial = new Set([1, 11, 26, 37].filter(i => target[i] !== '.'));
const pending = known.filter(i => !initial.has(i));
const restoreBatches = [pending.slice(-12), pending.slice(0, 8), pending.slice(8, -12)];
const minesFirst = all => all.filter(i => target[i] === 'F').concat(all.filter(i => target[i] !== 'F'));

async function testMulti(browser) {
  const page = await browser.newPage();
  assert(process.env.MSV_MULTI_FIXTURE,'缺少本地多雷截图 MSV_MULTI_FIXTURE');
  const image = fs.readFileSync(process.env.MSV_MULTI_FIXTURE);
  const reset = Buffer.from(await page.evaluate(async src => {
    const img = new Image();
    img.src = 'data:image/png;base64,' + src;
    await img.decode();
    const cv = Object.assign(document.createElement('canvas'), { width: img.width, height: img.height });
    const ctx = cv.getContext('2d', { willReadFrequently: true });
    ctx.drawImage(img, 0, 0);
    for (const i of [8, 29]) {
      const x = 624 + (i % 8) * 100, y = 312 + Math.floor(i / 8) * 100;
      const [r, g, b] = ctx.getImageData(x + 8, y + 8, 1, 1).data;
      ctx.fillStyle = `rgb(${r},${g},${b})`;
      ctx.fillRect(x + 4, y + 4, 92, 92);
    }
    return cv.toDataURL().split(',')[1];
  }, image.toString('base64')), 'base64');
  const cors = {
    'access-control-allow-origin': 'http://127.0.0.1:8769',
    'access-control-allow-methods': 'GET, POST, OPTIONS',
    'access-control-allow-headers': 'Content-Type',
    'access-control-expose-headers': 'X-Replay-Token, X-Replay-Window',
  };
  const calls = [], errors = [];
  let oldBackend = true, stage = 'original', token = 0;
  page.on('pageerror', e => errors.push(e.message));
  await page.route('http://127.0.0.1:8765/**', async route => {
    const req = route.request(), path = new URL(req.url()).pathname;
    const reply = (extra = {}) => route.fulfill({ headers: cors, ...extra });
    if (req.method() === 'OPTIONS') return reply({ status: 204 });
    if (path === '/replay/health' || path === '/hint/multi' || path === '/alts/multi')
      return reply({ body: 'OK 0 0 0\nDONE 0\n' });
    calls.push(path);
    if (path === '/replay/health/multi') return reply({ status: oldBackend ? 404 : 200 });
    if (path === '/replay/frame') return reply({
      contentType: 'image/png', body: stage === 'reset' ? reset : image,
      headers: { ...cors, 'x-replay-token': String(++token), 'x-replay-window': '22:1' },
    });
    if (path === '/replay/moves/multi') {
      assert.equal(stage, 'reset');
      assert.deepEqual(req.postDataJSON(), { grid: [
        '........', '..2.3...', '.2.2...?', '4.4.?.FF',
        '.F44F753', '..3.FF?0', '.6.7.F51', '.....F4F',
      ], conn: false, quad: false, total: 26 });
      const moves = Array(64).fill(-1);
      moves[8] = 0; moves[29] = 1;
      return reply({ json: moves });
    }
    if (path === '/replay/click') {
      const { token: actual, clicks, auto } = req.postDataJSON();
      assert.equal(actual, String(token));
      if (stage === 'original') {
        assert.deepEqual(clicks.map(a => a.button), ['L']);
        assert.ok(clicks[0].x > 0.88 && clicks[0].y < 0.13);
        stage = 'reset';
      } else {
        assert.equal(stage, 'reset');
        assert.equal(auto, true);
        const cell = a => Math.floor((a.y * 1208 - 312) / 100) * 8 + Math.floor((a.x * 2048 - 624) / 100);
        assert.deepEqual(clicks.map(a => [cell(a), a.button]), [[29, 'R'], [8, 'L']]);
        stage = 'restored';
      }
      return reply();
    }
    throw new Error('Unexpected backend request: ' + path);
  });

  await page.goto('http://127.0.0.1:8769/');
  const status = text => page.locator('#replayInfo', { hasText: text }).waitFor({ timeout: 8000 });
  await page.locator('#btnReplay').click();
  await status('后端支持 [M] 多雷恢复，未执行重试');
  assert.deepEqual(calls.splice(0), ['/replay/frame', '/replay/health/multi']);
  oldBackend = false;
  await page.locator('#btnAutoPlay').click();
  await status('自动游玩目前支持普通 [V]、单规则 [C] 或 [Q]');
  assert.deepEqual(calls.splice(0), ['/replay/frame']);
  await page.locator('#btnReplay').click();
  await status('已恢复盘面：回放 2 格');
  assert.deepEqual(calls, ['/replay/frame', '/replay/health/multi', '/replay/click',
    '/replay/frame', '/replay/moves/multi', '/replay/click', '/replay/frame']);
  assert.deepEqual(errors, []);
  await page.close();
}

async function main() {
  const browser = await chromium.launch({
    executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true,
  });
  try {
    const page = await browser.newPage();
    const draw = await browser.newPage();
    await draw.evaluate(async ({ src, confirmation }) => {
      const img = new Image();
      img.src = 'data:image/png;base64,' + src;
      await img.decode();
      let realDialog;
      if (confirmation) {
        realDialog = new Image();
        realDialog.src = 'data:image/png;base64,' + confirmation;
        await realDialog.decode();
      }
      window.draw = (visible, showFail, otherLevel, modal, real, hideTotal) => {
        const cv = document.createElement('canvas');
        cv.width = img.width;
        cv.height = img.height;
        const ctx = cv.getContext('2d');
        const s = img.width / 1024;
        ctx.scale(s, s);
        ctx.drawImage(img, 0, 0, 1024, 604);
        ctx.fillStyle = '#000';
        for (let i = 0; i < 64; i++) if (!visible.includes(i) && (i !== 58 || !showFail)) {
          ctx.fillRect(314 + i % 8 * 50, 158 + Math.floor(i / 8) * 50, 46, 46);
        }
        if (hideTotal) {
          ctx.fillRect(125, 52, 32, 18);
          ctx.fillStyle = '#fff';
          ctx.font = '20px sans-serif';
          ctx.fillText('*', 126, 68);
          ctx.fillStyle = '#000';
        }
        if (otherLevel) ctx.fillRect(193, 566, 8, 23);
        if (modal && real && realDialog) {
          ctx.drawImage(realDialog, 0, 0, 1024, 604);
        } else if (modal) {
          // Geometry and colors from the game's 1024×576 confirmation scene.
          ctx.fillStyle = 'rgba(0,0,0,0.302)';
          // Keep the toolbar legible in the synthetic fixture, including the selected hint outline.
          ctx.fillRect(0, 96, 1024, 508);
          ctx.fillStyle = 'rgba(255,255,255,0.494)';
          ctx.fillRect(80, 108, 864, 416);
          ctx.fillStyle = 'rgba(0,0,0,0.639)';
          ctx.fillRect(85, 113, 854, 406);
          ctx.fillStyle = '#585858';
          ctx.fillRect(641, 463, 130, 36);
          ctx.fillRect(791, 463, 130, 36);
          ctx.fillStyle = '#fff';
          ctx.font = '22px sans-serif';
          ctx.fillText('确实要重置吗？', 130, 172);
          ctx.fillText('是', 695, 488);
          ctx.fillText('否', 845, 488);
        }
        return cv.toDataURL().split(',')[1];
      };
    }, { src: source.toString('base64'), confirmation });
    const errors = [];
    const clicks = [];
    let stage = 'ready', test = 'correct', serial = 0, currentToken, framesSinceRetry = 0;
    let visible = new Set(initial);
    const autoCalls = [], restoreCalls = [];
    const autoBatches = [pending.slice(0, 12), pending.slice(12, 17), []];
    const hardCell = autoBatches[1][2];
    const easyCell = autoBatches[1][0];
    const autoBatch = round => {
      if (test === 'auto handoff first' && round === 0) return autoBatches[0].slice(0, 1);
      if (test === 'auto handoff' && round === 1) return [hardCell];
      if (test === 'auto one step' && round === 1) return [easyCell];
      return autoBatches[round];
    };
    let autoRunId;
    let releaseMoves;
    page.on('pageerror', e => errors.push(e.message));
    await page.route('http://127.0.0.1:8765/**', async route => {
      const cors = {
        'access-control-allow-origin': 'http://127.0.0.1:8769',
        'access-control-allow-methods': 'GET, POST, OPTIONS',
        'access-control-allow-headers': 'Content-Type',
        'access-control-expose-headers': 'X-Replay-Token, X-Replay-Window',
      };
      const request = route.request();
      if (request.method() === 'OPTIONS') return route.fulfill({ status: 204, headers: cors });
      const path = new URL(request.url()).pathname;
      if (path === '/hint') return route.fulfill({ headers: cors, body: 'OK 0 0 0\nDONE 0\n' });
      if (path === '/alts') return route.fulfill({ headers: cors, body: 'OK 0 0 0\nDONE 0\n' });
      if (path === '/replay/health') return route.fulfill({ status: test === 'offline' ? 503 : 200, headers: cors });
      const auto = test.startsWith('auto ');
      if (path === '/replay/moves') {
        const calls = auto ? autoCalls : restoreCalls;
        const round = calls.filter(c => c === 'moves').length;
        assert.equal(calls.at(-1), 'frame');
        calls.push('moves');
        if (!auto) assert.equal(stage, 'restoring');
        const body = request.postDataJSON();
        assert.equal(body.conn, true);
        assert.equal(body.total, !auto && round === 0 ? -1 : 26);
        assert.equal(body.grid.join(''), [...target].map((v, i) => visible.has(i) ? v : '.').join(''));
        if (auto) {
          assert.equal(body.autoplay.round, round + 1);
          assert.match(body.autoplay.level, /^\[C\]8x8-26-\d{5}$/);
          if (!round) autoRunId = body.autoplay.runId;
          assert.match(autoRunId, /^[a-f0-9-]{36}$/);
          assert.equal(body.autoplay.runId, autoRunId);
        } else assert.ok(!Object.hasOwn(body, 'autoplay'));
        if (test === 'auto stop') await new Promise(resolve => { releaseMoves = resolve; });
        const forced = Array(64).fill(-1);
        const batch = auto ? autoBatch(round) : test === 'stalled' && round > 0 ? [] : restoreBatches[round];
        for (const i of batch) forced[i] = target[i] === 'F' ? 1 : 0;
        if (!auto) {
          forced[failCell] = 0;
          forced[5] = 1;
        }
        return route.fulfill({ headers: cors, json: forced });
      }
      if (path === '/replay/hard-round') {
        assert.ok(test === 'auto handoff' || test === 'auto handoff first');
        const body = request.postDataJSON();
        assert.equal(autoCalls.at(-1), 'moves');
        assert.equal(body.runId, autoRunId);
        assert.equal(body.round, autoCalls.filter(c => c === 'moves').length);
        assert.match(body.level, /^\[C\]8x8-26-\d{5}$/);
        autoCalls.push('hard-round');
        return route.fulfill({ headers: cors, body: 'OK' });
      }
      if (path === '/replay/frame') {
        currentToken = String(++serial);
        if (auto) {
          autoCalls.push('frame');
          const image = Buffer.from(await draw.evaluate(({ cells, other, fails, modal }) => window.draw(cells, fails, other, modal), {
            cells: [...visible], other: test === 'auto changed' && autoCalls.length > 1, fails: test === 'auto failed',
            modal: test === 'auto dialog' && autoCalls.length > 1,
          }), 'base64');
          return route.fulfill({ headers: { ...cors, 'x-replay-token': currentToken, 'x-replay-window': '18:1' }, contentType: 'image/png', body: image });
        }
        const normal = test === 'no mistake' || test === 'unchanged' || test === 'stalled';
        // First capture can lag behind either click. Do not mistake it for a reset.
        const stale = stage !== 'ready' && framesSinceRetry++ === 0;
        const modal = test === 'already open' || (stage === 'confirming' && !stale) || (stage === 'restoring' && stale);
        const showOriginal = stage !== 'restoring' || modal || test === 'unchanged';
        if (!showOriginal) restoreCalls.push('frame');
        const image = showOriginal && !normal && !modal ? source : Buffer.from(
          await draw.evaluate(({ cells, fails, other, modal, real, hideTotal }) => window.draw(cells, fails, other, modal, real, hideTotal),
            {
              cells: [...(showOriginal ? known : visible)], fails: showOriginal && !normal, modal,
              other: test === 'other level' && stage === 'restoring' && !modal,
              real: test === 'dropped confirm' || test === 'already open',
              hideTotal: !showOriginal && !restoreCalls.includes('click'),
            }), 'base64');
        return route.fulfill({
          headers: { ...cors, 'x-replay-token': currentToken, 'x-replay-window': '18:1' },
          contentType: 'image/png', body: image,
        });
      }
      if (path === '/replay/click') {
        const body = request.postDataJSON();
        assert.equal(body.token, currentToken);
        currentToken = null;
        if (auto) {
          const round = autoCalls.filter(c => c === 'click').length;
          autoCalls.push('click');
          assert.equal(body.auto, true);
          assert.equal(body.focused, round > 0);
          const ordered = minesFirst(autoBatch(round));
          assert.equal(body.clicks.length, ordered.length);
          for (const [order, a] of body.clicks.entries()) {
            const i = ordered[order], r = Math.floor(i / 8), c = i % 8;
            assert.equal(a.button, target[i] === 'F' ? 'R' : 'L');
            assert.ok(Math.abs(a.x * 1024 - (337 + c * 50)) < 2, JSON.stringify(a));
            assert.ok(Math.abs(a.y * 604 - (181 + r * 50)) < 2, JSON.stringify(a));
            visible.add(i);
          }
          return route.fulfill({ headers: cors, body: 'OK' });
        }
        if (stage === 'ready') {
          assert.equal(body.clicks.length, 1);
          const [a] = body.clicks;
          assert.equal(a.button, 'L');
          assert.ok(Math.abs(a.x * 1024 - 913) < 4 && Math.abs(a.y * 604 - 71) < 4, JSON.stringify(a));
          clicks.push('retry');
          stage = 'confirming';
          framesSinceRetry = 0;
        } else if (stage === 'confirming') {
          assert.equal(body.clicks.length, 1);
          const [a] = body.clicks;
          assert.equal(a.button, 'L');
          assert.ok(Math.abs(a.x * 1024 - 706) < 4 && Math.abs(a.y * 604 - 481) < 4, JSON.stringify(a));
          clicks.push('confirm');
          if (test === 'dialog stuck' || (test === 'dropped confirm' && clicks.length === 2))
            return route.fulfill({ headers: cors, body: 'OK' });
          stage = 'restoring';
          framesSinceRetry = 0;
        } else {
          const round = restoreCalls.filter(c => c === 'click').length;
          assert.equal(restoreCalls.at(-1), 'moves');
          restoreCalls.push('click');
          assert.equal(body.auto, true);
          assert.equal(body.focused, round > 0);
          const expected = minesFirst(restoreBatches[round]);
          assert.equal(body.clicks.length, expected.length);
          for (const [order, a] of body.clicks.entries()) {
            const r = Math.floor((a.y * 604 - 156) / 50), c = Math.floor((a.x * 1024 - 312) / 50);
            assert.ok(r >= 0 && r < 8 && c >= 0 && c < 8);
            const i = r * 8 + c;
            assert.equal(i, expected[order]);
            assert.notEqual(i, failCell);
            assert.notEqual(target[i], '.');
            assert.ok(!visible.has(i));
            assert.equal(a.button, target[i] === 'F' ? 'R' : 'L', 'button for ' + i);
            clicks.push(i);
            visible.add(i);
          }
        }
        return route.fulfill({ headers: cors, body: 'OK' });
      }
      throw new Error('Unexpected backend request: ' + path);
    });

    const button = page.locator('#btnReplay');
    const info = page.locator('#replayInfo');
    async function run(mode, expected) {
      test = mode; stage = 'ready'; visible = new Set(initial); clicks.length = 0;
      framesSinceRetry = 0; restoreCalls.length = 0;
      if (mode === 'offline') {
        await Promise.all([
          page.waitForResponse(r => r.url().endsWith('/replay/health') && r.status() === 503),
          page.goto('http://127.0.0.1:8769/'),
        ]);
        assert.ok(await button.isHidden());
        return;
      }
      await page.goto('http://127.0.0.1:8769/');
      await button.click();
      await page.waitForFunction(text => {
        const status = document.querySelector('#replayInfo');
        return status.classList.contains('err') || status.textContent.includes(text);
      }, expected, { timeout: 14000 });
      const message = await info.textContent();
      assert.ok(message.includes(expected), message);
    }
    for (const mode of ['correct', 'no mistake']) {
      await run(mode, '已恢复盘面');
      assert.equal((await info.textContent()).includes('红色误点'), mode === 'correct');
      assert.deepEqual(clicks.slice(0, 2), ['retry', 'confirm']);
      assert.equal(clicks.length, 2 + known.length - initial.size);
      assert.deepEqual(restoreCalls, ['frame', 'moves', 'click', 'frame', 'moves', 'click', 'frame', 'moves', 'click', 'frame']);
      assert.deepEqual([...visible].sort((a, b) => a - b), known);
      const rendered = await page.locator('#egrid .ecell').evaluateAll(cells =>
        cells.map(c => c.classList.contains('t-flag') ? 'F' : c.textContent.trim() || '.').join(''));
      assert.equal(rendered, target);
    }
    await run('stalled', '原盘面还有 ' + (pending.length - restoreBatches[0].length) + ' 格无法确定');
    assert.deepEqual(clicks, ['retry', 'confirm', ...minesFirst(restoreBatches[0])]);
    assert.deepEqual(restoreCalls, ['frame', 'moves', 'click', 'frame', 'moves']);
    await run('unchanged', '未观察到盘面变化，未回放格子');
    assert.deepEqual(clicks, ['retry', 'confirm']);
    await run('other level', '无法确认仍在原关卡');
    assert.deepEqual(clicks, ['retry', 'confirm']);
    await run('dropped confirm', '已恢复盘面');
    assert.deepEqual(clicks.slice(0, 3), ['retry', 'confirm', 'confirm']);
    assert.deepEqual([...visible].sort((a, b) => a - b), known);
    await run('dialog stuck', '重置弹窗仍未关闭');
    assert.deepEqual(clicks, ['retry', 'confirm', 'confirm', 'confirm']);
    await run('already open', '游戏已有弹窗');
    assert.deepEqual(clicks, []);
    const auto = page.locator('#btnAutoPlay');
    async function startAuto(mode) {
      test = 'auto ' + mode; visible = new Set(initial); autoCalls.length = 0;
      await page.goto('http://127.0.0.1:8769/');
      await auto.click();
    }
    async function waitStatus(expected) {
      await page.locator('#replayInfo', { hasText: expected }).waitFor({ timeout: 8000 });
      assert.equal(await auto.textContent(), '自动游玩');
    }
    await startAuto('ok');
    await waitStatus('已点击 17 格。没有可以确定的走法');
    assert.deepEqual(autoCalls, ['frame', 'moves', 'click', 'frame', 'moves', 'click', 'frame', 'moves']);
    await startAuto('handoff');
    await waitStatus('第 2 轮只有 1 个确定格，已记录难题并停止');
    assert.deepEqual(autoCalls, ['frame', 'moves', 'click', 'frame', 'moves', 'hard-round']);
    assert.ok(!visible.has(hardCell));
    await startAuto('handoff first');
    await waitStatus('第 1 轮只有 1 个确定格，已记录难题并停止');
    assert.deepEqual(autoCalls, ['frame', 'moves', 'hard-round']);
    assert.ok(!visible.has(autoBatches[0][0]));
    await startAuto('one step');
    await waitStatus('已点击 13 格。没有可以确定的走法');
    assert.deepEqual(autoCalls, ['frame', 'moves', 'click', 'frame', 'moves', 'click', 'frame', 'moves']);
    assert.ok(visible.has(easyCell));
    await startAuto('changed');
    await waitStatus('无法确认仍在原关卡');
    assert.deepEqual(autoCalls, ['frame', 'moves', 'click', 'frame']);
    await startAuto('dialog');
    await waitStatus('游戏画面已变化');
    assert.deepEqual(autoCalls, ['frame', 'moves', 'click', 'frame']);
    await startAuto('failed');
    await waitStatus('发现红色误点');
    assert.deepEqual(autoCalls, ['frame']);
    releaseMoves = null;
    await startAuto('stop');
    for (let i = 0; !releaseMoves && i < 100; i++) await new Promise(resolve => setTimeout(resolve, 10));
    assert.ok(releaseMoves);
    assert.equal(await auto.textContent(), '停止自动游玩');
    assert.ok(await button.isDisabled());
    await auto.click();
    releaseMoves();
    await waitStatus('已手动停止');
    assert.deepEqual(autoCalls, ['frame', 'moves']);
    await run('offline');
    assert.ok(await auto.isHidden());
    assert.deepEqual(errors, []);
    await testMulti(browser);
    console.log('PASS: 普通回放和自动游玩；[M][@c] 加权回放、旧后端拦截、自动游玩规则限制。未操作真实游戏。');
  } finally { await browser.close(); }
}
main().catch(e => { console.error(e); process.exitCode = 1; });
