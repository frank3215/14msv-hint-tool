'use strict';
// Real Chrome + a separate native server; never post to the user's review archive.
const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), net = require('node:net');
const { spawn } = require('node:child_process');
const { once } = require('node:events');
const { chromium } = require('playwright');
const origin = 'http://127.0.0.1:8769';
const dir = fs.mkdtempSync('/tmp/hint-lifetime-');
const archive = path.join(dir, 'reviews.jsonl');
const deferred = () => Promise.withResolvers();
// 与 review_store.js 的 localStorage 键保持一致。
const STORE_KEY = '14msv-review-problems-v1';
const MIGRATE_KEY = '14msv-review-archive-migrated-v1';

async function test(page, port) {
  let fixture = {}, loadSeq = 0, hold = null, offline = false;
  const calls = [], posts = [], errors = [];
  page.on('pageerror', e => errors.push(e.message));
  const loc = s => page.locator(s), click = s => loc(s).click();
  // 每次导航都从空的浏览器归档开始：GET mock 返回当前 fixture，经一次性迁移导入本地存储，
  // 与旧测试“每次 load 后复习列表只反映当前 fixture”的前提一致。
  await page.addInitScript(([storeKey, migrateKey]) => {
    try { localStorage.removeItem(storeKey); localStorage.removeItem(migrateKey); } catch (_) {}
  }, [STORE_KEY, MIGRATE_KEY]);
  const stored = () => page.evaluate(k => JSON.parse(localStorage.getItem(k) || '[]'), STORE_KEY);
  const proofs = async () => (await stored()).filter(r => r && r.source === 'proof');
  await page.route(origin + '/**', route => {
    const file = new URL(route.request().url()).pathname.slice(1);
    return route.fulfill({ path: path.join(__dirname, file || 'index.html') });
  });
  await page.route('http://127.0.0.1:8765/**', async route => {
    const req = route.request(), name = new URL(req.url()).pathname, body = req.postData();
    const headers = { 'Access-Control-Allow-Origin': origin };
    if (name === '/replay/review-problems' && req.method() === 'GET') return route.fulfill({ headers, json: [fixture] });
    if (!['/hint','/alts','/replay/review-problems','/replay/long-proof'].includes(name)) return route.fulfill({ headers, status: 404 });
    const job = { name, body };
    if (name.startsWith('/replay/')) posts.push(JSON.parse(body)); else calls.push(job);
    const gate = hold?.name === name ? hold : null;
    if (gate) hold = null;
    const reply = await fetch('http://127.0.0.1:' + port + name, {
      method: 'POST', body, headers: { Origin: origin, 'Content-Type': req.headers()['content-type'] },
    });
    job.text = await reply.text();
    if (gate) { gate.received.resolve(job); await gate.release.promise; }
    if (reply.status !== 200) errors.push([name, reply.status, job.text]);
    if ((offline && name === '/hint') || gate?.fail) await route.fulfill({ headers, status: 503 });
    else await route.fulfill({ headers, status: reply.status, body: job.text });
  });
  const load = async (r0 = '.????', target = 0) => {
    fixture = { level: '回归盘', source: 'manual', variant: 'V', grid: [r0, ...Array(4).fill('?????')],
      target, total: 1, useTotal: true, clues: [] };
    await page.goto(origin + '/?fixture=' + ++loadSeq + '#review');
    await loc('.rv-row').waitFor();
    await click('#reviewOpen');
    await loc('#board .cell[data-i="24"]').waitFor();
    await page.evaluate(() => {
      if (window.fallbackCalls) return;
      window.fallbackCalls = [];
      const compute = HintIhs.computeHintsJs;
      HintIhs.computeHintsJs = (n, rows, opts) => {
        window.fallbackCalls.push({ n, rows, opts });
        return compute(n, rows, opts);
      };
      // JS 回退内核实际运行在 hint_worker.js 中，主线程包装拦不到；拦截 Worker 消息记录 options。
      window.__workerCalls = [];
      const NativeWorker = window.Worker;
      class SpyWorker extends NativeWorker {
        constructor(url, workerOpts) {
          super(url, workerOpts);
          const post = this.postMessage.bind(this);
          this.postMessage = (msg, transfer) => {
            try { if (msg && msg.options) window.__workerCalls.push({ options: msg.options }); } catch (_) {}
            return post(msg, transfer);
          };
        }
      }
      window.Worker = SpyWorker;
    });
  };
  const total = async (value, index = 0) => {
    const el = loc('.rule-total').nth(index);
    await el.fill(String(value)); await el.press('Tab');
  };
  const holdNext = (name, fail = false) => (hold = { name, fail, received: deferred(), release: deferred() });
  const deliver = async gate => {
    const done = page.waitForEvent('requestfinished', req => new URL(req.url()).pathname === gate.name);
    gate.release.resolve(); await done;
    await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))));
  };
  const hint = async val => {
    await click('#btnAutoHint');
    await loc('.hint-item[data-hi]').filter({ hasText: val ? '必为雷' : '必为安全' }).first().waitFor();
  };
  const noHints = async () => {
    assert.equal(await loc('.hint-row,.alt-box,.auto-hint-line').count(), 0);
    assert.equal(await loc('#proofPanel').isVisible(), false);
    assert.equal(await loc('#proofBox').innerText(), '');
    assert.doesNotMatch(await loc('#parseMsg').innerText(), /必为雷|必为安全|正在请求/);
  };
  await load();
  const typing = holdNext('/hint');
  await click('#btnAutoHint'); await typing.received.promise;
  await loc('.rule-total').fill('0'); // No blur/change yet.
  await deliver(typing); await noHints();
  assert.ok(await loc('.rule-total').evaluate(el => el === document.activeElement));
  await total(1);
  for (const fail of [false, true]) {
    const old = holdNext('/hint', fail);
    await click('#btnAutoHint');
    assert.match((await old.received.promise).text, /H 1 0 1 total:1/);
    await total(0); await noHints();
    await hint(0); await loc('.alt-item').first().waitFor();
    await deliver(old);
    assert.equal(await loc('.hint-item[data-hi]').count(), 1);
    assert.match(await loc('.hint-item[data-hi]').innerText(), /必为安全/);
    assert.equal(await loc('.hint-apply').count(), 1);
    assert.match(await loc('.hint-apply').getAttribute('title'), /安全/);
    assert.equal(await page.evaluate(() => fallbackCalls.length), 0);
    await total(1);
  }

  const alts = holdNext('/alts');
  await hint(1);
  assert.match((await alts.received.promise).text, /A 1 0 1 total:1/);
  const oldApply = await loc('.hint-apply').elementHandle();
  await total(0); await noHints();
  await oldApply.evaluate(button => button.click());
  assert.equal(await loc('.mark-mine').count(), 0);
  // Deliver the old alts after the new alts for the SAME cell, opposite value.
  await hint(0); await loc('.alt-item').filter({ hasText: '总雷数=0' }).waitFor();
  await deliver(alts);
  assert.equal(await loc('.alt-item').count(), 1);
  assert.match(await loc('.alt-item').innerText(), /总雷数=0/);

  await total(1); await hint(1);
  // Two UI events in one browser task: the edit precedes the proof timer.
  await loc('.hint-proof').evaluate(button => {
    button.click();
    const edit = document.querySelector('.rule-total');
    edit.value = '0'; edit.dispatchEvent(new Event('change', { bubbles: true }));
  });
  // Barrier after the page's already-scheduled 30 ms proof callback.
  await page.evaluate(() => new Promise(resolve => setTimeout(resolve, 60)));
  await noHints();
  // 作废的延迟证明既不向后端 POST，也不写浏览器本地归档。
  assert.deepEqual(posts, []); assert.ok(!fs.existsSync(archive));
  assert.equal((await proofs()).length, 0);
  // The manual target remains, but direction and evidence must now come from R=0.
  await click('#btnProof');
  await loc('#proofPanel').getByText('已记录难题', { exact: false }).first().waitFor();
  assert.match(await loc('#proofBox').innerText(), /必为空/);
  const saved = (await proofs()).at(-1);
  assert.ok(saved, '证明通过后应写入本地复习归档');
  assert.deepEqual([saved.source, saved.target, saved.total, saved.useTotal, saved.grid], ['proof', 0, 0, true, fixture.grid]);
  await click('#clist input[data-id=total]');
  assert.equal(await loc('#proofPanel').isVisible(), false);
  await click('#btnProof');
  assert.match(await loc('#proofBox').innerText(), /没有启用/);
  assert.equal((await proofs()).length, 1);
  assert.equal(posts.length, 0); // 复习归档已全部本地化，不再 POST /replay/review-problems
  await hint(0); // IHS still sees the unchecked R=0.
  await loc('.alt-item').waitFor();
  await click('#btnCounter');
  await noHints(); assert.equal(await loc('.mark-mine[data-i="0"]').count(), 1);
  assert.match(await loc('#btnCounter').innerText(), /撤销|恢复/);
  await click('#btnCounter'); assert.equal(await loc('.mark-mine').count(), 0);
  await total(1); await hint(1); await click('.hint-apply');
  await loc('#parseMsg').filter({ hasText: '没有找到' }).waitFor();
  assert.equal(await loc('.mark-mine[data-i="0"]').count(), 1);
  assert.match(calls.filter(c => c.name === '/hint').at(-1).body, /GRID\nF\?{4}/);
  await click('#btnRecordProblem');
  await loc('#recordProblemInfo').filter({ hasText: '已记录' }).waitFor();
  const manual = (await stored()).at(-1);
  assert.equal(manual.source, 'manual');
  assert.deepEqual([manual.target, manual.grid[0]], [null, 'F????']);

  // Both real, equally cheap alternatives; changing colors must not discard the list.
  await load('.1???', null); await hint(1);
  const alt = loc('.alt-item');
  await alt.filter({ hasText: '总雷数=1' }).click();
  assert.equal(await loc('.ecell.t-clue[data-i="1"]').count(), 1);
  await alt.filter({ hasText: '(1,2)=1' }).click();
  assert.equal(await loc('.ecell.t-hl[data-i="1"]').count(), 1);
  assert.equal(await loc('.ecell.t-target[data-i="0"]').count(), 1);
  await click('#optBase'); assert.equal(await alt.count(), 2);
  await click('#resultBox .subset'); assert.equal(await alt.count(), 2);
  await click('#btnReturn');
  // Changing manual evidence during the delayed proof leaves the IHS board identical.
  const posted = posts.length, proofCount = (await proofs()).length;
  await loc('.hint-proof').evaluate(button => {
    button.click();
    document.querySelector('#clist input[data-id=c1]').click();
  });
  await page.evaluate(() => new Promise(resolve => setTimeout(resolve, 60)));
  assert.equal(posts.length, posted); assert.equal(await loc('#proofPanel').isVisible(), false);
  assert.equal((await proofs()).length, proofCount); // 作废的延迟证明不写本地归档
  assert.equal(await loc('.hint-item[data-hi]').count(), 1);
  await click('#btnProof');
  await loc('#proofBox').filter({ hasText: '已记录难题' }).waitFor();
  const laterProof = (await proofs()).at(-1);
  assert.deepEqual([laterProof.useTotal, laterProof.clues], [true, []]);
  await click('#egrid [data-i="1"]'); await loc('#editDigit').selectOption('0');
  await noHints();

  await load();
  // Use the type dropdown (not the add-total button) to introduce duplicates.
  await hint(1); await click('#btnAddTotal'); assert.equal(await loc('.rule-total').count(), 1);
  await click('#btnAddQuad'); await loc('.rule-kind').nth(1).selectOption('total');
  await total(0, 1);
  const conflict = async () => {
    const n = calls.length, a = posts.length, records = (await stored()).length;
    assert.match(await loc('#resultBox').innerText(), /总雷数冲突/);
    await click('#btnAutoHint'); assert.match(await loc('#parseMsg').innerText(), /总雷数冲突/);
    assert.equal(await loc('.hint-row').count(), 0);
    await click('#btnProof'); assert.match(await loc('#proofBox').innerText(), /总雷数冲突/);
    await click('#btnRecordProblem'); assert.match(await loc('#recordProblemInfo').innerText(), /总雷数冲突/);
    assert.equal(calls.length, n); assert.equal(posts.length, a);
    assert.equal((await stored()).length, records); // 冲突盘面不得写入本地归档
  };
  await conflict(); await total(0); await total(1, 1); await conflict(); await total(0, 1);
  for (const v of [-1, 0.5, 26]) {
    await total(v); assert.match(await loc('#resultBox').innerText(), /总雷数须为/);
  }
  await total(0);
  await click('#resultBox .subset'); assert.match(await loc('.witness-info').innerText(), /共 0 颗雷/); await click('#btnReturn');
  await hint(0); await loc('.alt-item').waitFor();
  assert.deepEqual(calls.filter(c => c.name === '/hint').at(-1).body.match(/^TOTAL .*$/gm), ['TOTAL 0']);
  offline = true;
  await hint(0);
  assert.match(await loc('#parseMsg').innerText(), /JS 求解内核|内置 JS/);
  await total(''); await total('', 1); await click('#btnAutoHint');
  await loc('#parseMsg').filter({ hasText: '没有找到' }).waitFor();
  const opts = await page.evaluate(() => {
    const workerOpts = (window.__workerCalls || []).map(c => c.options);
    return workerOpts.length ? workerOpts : window.fallbackCalls.map(c => c.opts);
  });
  assert.ok(opts.length >= 2, 'JS 回退应至少产生两次内核调用，实际 ' + opts.length);
  assert.equal(opts.at(-2).total, 0); assert.equal(opts.at(-1).conn, false); assert.ok(!('total' in opts.at(-1)));
  assert.deepEqual(calls.filter(c => c.name === '/hint').at(-1).body.match(/^TOTAL .*$/gm), ['TOTAL -1']);
  assert.deepEqual(errors, []);
  console.log('PASS: Chrome 实际主/替代延迟、过期失败、应用与撤销、出证与隔离归档、重复总数和 JS 回退', dir);
}

(async () => {
  const dll = process.env.HINT_SERVER_DLL || path.join(__dirname, 'backend/bin/Release/net8.0/HintServer.dll');
  assert.ok(fs.existsSync(dll), '请先构建 .NET 后端或设置 HINT_SERVER_DLL');
  const socket = net.createServer().listen(0, '127.0.0.1');
  await once(socket, 'listening'); const { port } = socket.address(); await new Promise(r => socket.close(r));
  const server = spawn('dotnet', [dll, String(port)], { env: { ...process.env, MSV_HARD_ROUNDS_PATH: archive,
    MSV_LONG_PROOFS_PATH: path.join(dir, 'long.jsonl') }, stdio: ['ignore','pipe','inherit'] });
  let browser;
  try {
    await Promise.race([once(server.stdout, 'data'), once(server, 'exit').then(() => { throw Error('后端启动失败'); })]);
    browser = await chromium.launch({ executablePath: '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless: true });
    const page = await browser.newPage();
    page.setDefaultTimeout(6000);
    await Promise.race([test(page, port), once(AbortSignal.timeout(60000), 'abort').then(() => {
      throw Error('等待网页或原生响应超时');
    })]);
  } finally {
    await browser?.close();
    if (server.exitCode === null) { const stopped = once(server, 'exit'); server.kill(); await stopped; }
  }
})().catch(e => { console.error(e); process.exitCode = 1; });
