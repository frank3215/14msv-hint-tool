'use strict';

// Focused parity check for the webpage hint pipeline and scan_worker.js.
// One fixed 5x5 board is reused throughout. Its rows are the existing
// test_v_clue_combinations.js "5+6−2−3" fixture; an R=10 rule is attached
// below only to cover total-evidence parity. This is an ordering/update probe,
// not a claim that it is the currently assigned game scan target.

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

const IHS = require('./ihs.js');
const Prover = require('./prover.js');
const ScanRunner = require('./scan_simple_direct.js');
const ScanWorker = require('./scan_worker.js');

const ORIGIN = 'http://127.0.0.1:8769';
const BACKEND = 'http://127.0.0.1:8765';

const FIXTURE = Object.freeze({
  N: 5,
  rows: [
    '.....',
    '.2.5.',
    '.....',
    '.6.3.',
    '.....',
  ],
  total: 10,
});

function ihsOptions(overrides = {}) {
  return {
    conn: false,
    outside: false,
    quad: false,
    triple: false,
    domino: false,
    cancellation: false,
    coloring: 'checker',
    cross: false,
    reach: 2,
    propagator: true,
    ...overrides,
  };
}

function evidenceId(evidence) {
  if (evidence.kind === 'clue') return `clue:${evidence.cell}:${evidence.value}`;
  if (evidence.kind === 'total') return `total:${evidence.value}`;
  return evidence.kind;
}

function plainEvidence(evidence) {
  return evidence.map(evidenceId);
}

function proofEvidence(evidence) {
  return evidence.map(item => {
    if (item.kind === 'clue') {
      return {
        kind: 'clue',
        cell: item.cell,
        value: item.value,
        ...(item.cancellation ? { cancellation: true, coloring: item.coloring || 'checker' } : {}),
        ...(item.cross ? { cross: true, reach: item.reach || 2 } : {}),
      };
    }
    if (item.kind === 'total') return { kind: 'total', value: item.value };
    return { kind: item.kind };
  });
}

function nextRows(rows, target) {
  const N = rows.length;
  const copy = rows.slice();
  const row = Math.floor(target.cell / N);
  const col = target.cell % N;
  const chars = [...copy[row]];
  assert.equal(chars[col], '.', '提示目标必须是未知格');
  chars[col] = target.value ? 'F' : '?';
  copy[row] = chars.join('');
  return copy;
}

async function openPage(browser, controls) {
  const context = await browser.newContext();
  const page = await context.newPage();
  const pageErrors = [];
  page.on('pageerror', error => pageErrors.push(error.message));

  const sourcePath = path.join(__dirname, 'index.html');
  let source = fs.readFileSync(sourcePath, 'utf8');
  const serviceWorkerCheck = source.lastIndexOf("  if ('serviceWorker' in navigator");
  const closing = '})();\n</script>';
  const at = source.indexOf(closing, serviceWorkerCheck);
  assert.ok(serviceWorkerCheck >= 0 && at >= 0, '无法定位 index.html 主闭包');
  const bridge = `
  window.__scanParityBridge = {
    snapshot() {
      const board = syncHintBoard();
      return {
        N: S.N,
        rows: buildProofRows(null),
        rules: S.rules.map(rule => ({ kind: rule.kind, value: rule.value })),
        total: editorTotal().total,
        applied: S.hintApplied,
        boardError: board.error || null,
        entries: S.hintEnum ? S.hintEnum.entries.map(entry => ({
          cost: entry.cost,
          fallback: entry.fallback === true,
          evidence: entry.evidence.map(item => ({ ...item })),
          targets: entry.targets.map(item => ({ ...item })),
        })) : [],
        unfound: S.hintEnum ? S.hintEnum.unfound.map(item => ({ ...item })) : [],
      };
    },
    install(input) {
      S.N = input.N;
      S.rules = input.rules.map(rule => ({
        kind: rule.kind,
        value: Object.prototype.hasOwnProperty.call(rule, 'value') ? rule.value : null,
        img: null,
      }));
      const wall = hasWall();
      S.parsed = [];
      for (const row of input.rows) {
        for (const ch of row) {
          if (ch === 'F') S.parsed.push({ type: 'flag', value: null });
          else if (ch === '?') S.parsed.push({ type: 'question', value: null });
          else if (ch === '.') S.parsed.push({ type: 'unknown', value: null });
          else {
            const value = E.clueValue(ch, wall);
            if (value < 0) throw new Error('无法识别的盘面字符：' + ch);
            S.parsed.push({ type: 'clue', value });
          }
        }
      }
      S.marks = new Array(S.N * S.N).fill(0);
      S.enabled = {};
      S.useBaseFacts = true;
      S.highlightMode = false;
      S.highlightCell = null;
      S.counterTest = null;
      S.selectedMask = null;
      S.view = 'annot';
      S.result = null;
      S.altState = null;
      S.autoHintInfo = null;
      S.appliedEvidence = null;
      S.hintExpanded = false;
      S.hideCostlyHints = false;
      S.hintComputing = false;
      S.parseBase = '';
      S.parseMsg = '';
      S.parseErr = false;
      hintBusy = null;
      hintQueued = false;
      syncHintBoard(true);
      return this.snapshot();
    },
    async run() {
      await runAutoHint();
      return this.snapshot();
    },
    async applyFirst() {
      const before = syncHintBoard();
      const entry = S.hintEnum && S.hintEnum.entries[0];
      if (!entry) throw new Error('没有可应用的提示');
      const target = { ...entry.targets[0] };
      applyMineHint(entry);
      const deadline = Date.now() + 60000;
      while (Date.now() < deadline) {
        await new Promise(resolve => setTimeout(resolve, 25));
        const now = syncHintBoard();
        if (now.key !== before.key && hintBusy === null && !S.hintComputing && S.hintEnum) {
          return { target, snapshot: this.snapshot() };
        }
      }
      throw new Error('应用提示后等待重新计算超时');
    },
  };
`;
  source = source.slice(0, at) + bridge + source.slice(at);

  await page.route(ORIGIN + '/**', route => {
    const pathname = new URL(route.request().url()).pathname;
    const name = pathname.slice(1) || 'index.html';
    if (name === 'index.html') {
      return route.fulfill({ status: 200, contentType: 'text/html; charset=utf-8', body: source });
    }
    if (!/^[\w.-]+\.(html|js|css)$/.test(name)) return route.fulfill({ status: 404, body: '' });
    const file = path.join(__dirname, name);
    return fs.existsSync(file)
      ? route.fulfill({ path: file })
      : route.fulfill({ status: 404, body: '' });
  });

  await page.route(BACKEND + '/**', async route => {
    const req = route.request();
    const url = new URL(req.url());
    const headers = {
      'Access-Control-Allow-Origin': ORIGIN,
      'Access-Control-Allow-Headers': 'content-type',
      'Access-Control-Allow-Methods': 'GET,POST,OPTIONS',
    };
    if (req.method() === 'OPTIONS') return route.fulfill({ status: 204, headers, body: '' });
    if (url.pathname.startsWith('/alts')) {
      return route.fulfill({ status: 200, headers, contentType: 'text/plain; charset=utf-8', body: 'OK 0 2 2 0\nDONE 0\n' });
    }
    if (!url.pathname.startsWith('/hint')) {
      return route.fulfill({ status: 404, headers, body: 'not found\n' });
    }

    const lines = String(req.postData() || '').replace(/\r/g, '').split('\n');
    const parsed = {
      N: 8,
      rows: [],
      conn: false,
      outside: false,
      quad: false,
      triple: false,
      domino: false,
      cancellation: false,
      cross: false,
      total: null,
    };
    let inGrid = false;
    for (const raw of lines) {
      const line = raw.trim();
      if (!line) continue;
      if (inGrid) {
        parsed.rows.push(line);
        continue;
      }
      if (line === 'GRID') {
        inGrid = true;
        continue;
      }
      const parts = line.split(/\s+/);
      if (parts[0] === 'N') parsed.N = Number(parts[1]);
      else if (parts[0] === 'CONN') parsed.conn = parts[1] === '1';
      else if (parts[0] === 'OUTSIDE') parsed.outside = parts[1] === '1';
      else if (parts[0] === 'QUAD') parsed.quad = parts[1] === '1';
      else if (parts[0] === 'TRIPLE') parsed.triple = parts[1] === '1';
      else if (parts[0] === 'DOMINO') parsed.domino = parts[1] === '1';
      else if (parts[0] === 'CANCELLATION' || parts[0] === 'NEG') parsed.cancellation = parts[1] === '1';
      else if (parts[0] === 'CROSS') parsed.cross = parts[1] === '1';
      else if (parts[0] === 'TOTAL') parsed.total = Number(parts[1]);
    }

    const suffix = url.pathname.slice('/hint'.length);
    const options = ihsOptions({
      conn: parsed.conn,
      outside: parsed.outside,
      quad: parsed.quad,
      triple: parsed.triple,
      domino: parsed.domino,
      cancellation: parsed.cancellation,
      cross: parsed.cross,
      multi: suffix === '/multi' || suffix === '/multi-liar',
      liar: suffix === '/liar' || suffix === '/multi-liar',
      wall: suffix === '/wall',
      ...(parsed.total >= 0 ? { total: parsed.total } : {}),
      ...(Number.isInteger(controls.maxIters) ? { maxIters: controls.maxIters } : {}),
    });
    const computed = IHS.computeHintsJs(parsed.N, parsed.rows, options);
    if (computed.err) {
      return route.fulfill({ status: 200, headers, contentType: 'text/plain; charset=utf-8', body: 'ERR ' + computed.err + '\n' });
    }
    controls.hintRequests++;
    return route.fulfill({
      status: 200,
      headers,
      contentType: 'text/plain; charset=utf-8',
      body: computed.lines.join('\n') + '\n',
    });
  });

  await page.goto(ORIGIN + '/', { waitUntil: 'domcontentloaded' });
  await page.waitForFunction(() => !!window.__scanParityBridge, null, { timeout: 20000 });
  return { context, page, pageErrors };
}

async function main() {
  let chromium;
  try {
    ({ chromium } = require('playwright'));
  } catch (error) {
    if (error.code !== 'MODULE_NOT_FOUND') throw error;
    throw new Error('缺少 Playwright；请先安装 playwright 后运行本检查');
  }

  // Public IHS identity and cost checks. The first targets need two clues and
  // the separate total candidate.
  const options = ihsOptions({ total: FIXTURE.total });
  const ctx = IHS.buildCtx(FIXTURE.N, FIXTURE.rows, options);
  assert.deepEqual(ctx.cands.map(candidate => evidenceId(ScanWorker.candidateToEvidence(candidate))), [
    'clue:6:2',
    'clue:8:5',
    'clue:16:6',
    'clue:18:3',
    'total:10',
  ]);
  const computed = IHS.computeHintsJs(FIXTURE.N, FIXTURE.rows, options);
  assert.ifError(computed.err);
  assert.deepEqual(
    computed.hints.slice(0, 5).map(hint => ({
      cell: hint.cell,
      value: hint.value,
      cost: hint.cost,
      evidence: hint.evidence.map(index => evidenceId(ScanWorker.candidateToEvidence(ctx.cands[index]))),
    })),
    [
      { cell: 0, value: 0, cost: 3, evidence: ['clue:8:5', 'clue:16:6', 'total:10'] },
      { cell: 1, value: 0, cost: 3, evidence: ['clue:8:5', 'clue:16:6', 'total:10'] },
      { cell: 5, value: 0, cost: 3, evidence: ['clue:8:5', 'clue:16:6', 'total:10'] },
      { cell: 12, value: 1, cost: 3, evidence: ['clue:8:5', 'clue:16:6', 'total:10'] },
      { cell: 19, value: 0, cost: 3, evidence: ['clue:8:5', 'clue:16:6', 'total:10'] },
    ],
  );

  // M/L/W are clue-reading modes attached to clue candidates, while R is a
  // separate candidate with its own evidence id and cost contribution.
  for (const mode of ['multi', 'liar', 'wall']) {
    const modeCtx = IHS.buildCtx(FIXTURE.N, FIXTURE.rows, ihsOptions({ total: FIXTURE.total, [mode]: true }));
    assert.equal(modeCtx.M, 5);
    assert.ok(modeCtx.cands.filter(candidate => candidate.kind === 'clue').every(candidate => candidate[mode] === true));
    assert.ok(!modeCtx.cands.some(candidate => candidate.kind === mode));
  }

  // The game scanner defaults to reveal. Applying one SAFE target replaces
  // only that target with its clueRows character; other clueRows differences
  // are not copied in bulk. The webpage parity mode is an explicit blank mark.
  const defaultArgs = ScanRunner.parseArgs(['--manifest', '/tmp/manifest.json', '--out', '/tmp/scan-out']);
  assert.equal(defaultArgs.safeApply, 'reveal');
  const blankArgs = ScanRunner.parseArgs([
    '--manifest', '/tmp/manifest.json',
    '--out', '/tmp/scan-out',
    '--safe-apply', 'blank',
  ]);
  assert.equal(blankArgs.safeApply, 'blank');
  const truth = new Array(FIXTURE.N * FIXTURE.N).fill(0);
  truth[12] = 1;
  const clueRows = [
    '4?1..',
    '12.5.',
    '.....',
    '.6.3.',
    '.....',
  ];
  const transitionLevel = { truth, clueRows, options: ihsOptions() };
  const revealed = ScanRunner.applyTargetToRows(
    FIXTURE.rows,
    transitionLevel,
    { cell: 0, value: 0 },
    'reveal',
  );
  assert.equal(revealed.char, '4');
  assert.deepEqual(revealed.rows, ['4....', '.2.5.', '.....', '.6.3.', '.....']);
  const blanked = ScanRunner.applyTargetToRows(
    FIXTURE.rows,
    transitionLevel,
    { cell: 0, value: 0 },
    'blank',
  );
  assert.equal(blanked.char, '?');
  assert.deepEqual(blanked.rows, ['?....', '.2.5.', '.....', '.6.3.', '.....']);
  const markedMine = ScanRunner.applyTargetToRows(
    FIXTURE.rows,
    transitionLevel,
    { cell: 12, value: 1 },
    'reveal',
  );
  assert.equal(markedMine.char, 'F');
  assert.deepEqual(markedMine.rows, ['.....', '.2.5.', '..F..', '.6.3.', '.....']);

  let browser;
  try {
    try {
      browser = await chromium.launch({ channel: 'chrome', headless: true });
    } catch (_) {
      browser = await chromium.launch({ headless: true });
    }
    const controls = { hintRequests: 0, maxIters: null };
    const { context, page, pageErrors } = await openPage(browser, controls);
    try {
      let state = await page.evaluate(input => window.__scanParityBridge.install(input), {
        N: FIXTURE.N,
        rows: FIXTURE.rows,
        rules: [],
      });
      state = await page.evaluate(() => window.__scanParityBridge.run());

      // With no [R], the visible evidence contains only clues. Replaying the
      // prover must not recover a hidden total from anywhere else.
      const noTotalSelected = state.entries[0];
      assert.ok(noTotalSelected && !noTotalSelected.fallback);
      assert.ok(!noTotalSelected.evidence.some(item => item.kind === 'total'));
      const noTotalProved = Prover.proveHint({
        N: FIXTURE.N,
        rows: state.rows,
        evidence: proofEvidence(noTotalSelected.evidence),
        target: {
          cell: noTotalSelected.targets[0].cell,
          value: noTotalSelected.targets[0].value,
        },
      }, { alternatives: true });
      assert.equal(noTotalProved.ok, true, noTotalProved.error);
      assert.equal(noTotalProved.proof.total, null);

      // Add the R rule and perform four marked rounds:
      //  * SAFE hints stored as '?' (never a revealed number),
      //  * a mine target stored as 'F', and
      //  * re-solving #1 after every single target.
      // R is a separate cost-1 candidate in each selected evidence list.
      await page.evaluate(input => window.__scanParityBridge.install(input), {
        N: FIXTURE.N,
        rows: FIXTURE.rows,
        rules: [{ kind: 'total', value: FIXTURE.total }],
      });
      state = await page.evaluate(() => window.__scanParityBridge.run());
      const visibleWithoutTotal = state.entries.find(entry =>
        !entry.fallback && !entry.evidence.some(item => item.kind === 'total'));
      assert.ok(visibleWithoutTotal, '盘面有 R 时仍存在不引用 R 的最小证据');
      const proofWithoutVisibleTotal = Prover.proveHint({
        N: FIXTURE.N,
        rows: state.rows,
        evidence: proofEvidence(visibleWithoutTotal.evidence),
        target: {
          cell: visibleWithoutTotal.targets[0].cell,
          value: visibleWithoutTotal.targets[0].value,
        },
      }, { alternatives: true });
      assert.equal(proofWithoutVisibleTotal.ok, true, proofWithoutVisibleTotal.error);
      assert.equal(proofWithoutVisibleTotal.proof.total, null);
      const applied = [];
      for (let round = 0; round < 4; round++) {
        const selected = state.entries[0];
        assert.ok(selected, '第 ' + (round + 1) + ' 轮缺少 #1 提示');
        assert.ok(state.entries.every(entry => entry.targets.length === 1), '当前网页 H 协议每行只有一个 target');

        const worker = ScanWorker.runRound({
          N: FIXTURE.N,
          rows: state.rows,
          total: state.total,
          options: ihsOptions(),
        });
        assert.equal(worker.kind, 'hint');
        assert.deepEqual(
          { cell: worker.target.cell, value: worker.target.value },
          { cell: selected.targets[0].cell, value: selected.targets[0].value },
        );
        assert.equal(worker.cost, selected.cost);
        assert.equal(worker.fallback, selected.fallback);
        assert.deepEqual(plainEvidence(worker.evidence), plainEvidence(selected.evidence));

        const hasTotal = selected.evidence.some(item => item.kind === 'total');
        assert.equal(Object.prototype.hasOwnProperty.call(worker.proofInput, 'total'), hasTotal);
        if (hasTotal) assert.equal(worker.proofInput.total, FIXTURE.total);

        // Replay the prover with exactly the page-visible evidence. In
        // particular, do not copy the board's total into proofInput when the
        // selected minimal hint omitted it.
        const visibleProofInput = {
          N: FIXTURE.N,
          rows: state.rows,
          evidence: proofEvidence(selected.evidence),
          target: { cell: selected.targets[0].cell, value: selected.targets[0].value },
        };
        const proved = Prover.proveHint(visibleProofInput, { alternatives: true });
        assert.equal(proved.ok, true, proved.error);
        assert.equal(proved.proof.total == null, !hasTotal);
        if (hasTotal) assert.equal(proved.proof.total, FIXTURE.total);
        if (hasTotal) {
          const withoutTotal = Prover.proveHint({
            ...visibleProofInput,
            evidence: visibleProofInput.evidence.filter(item => item.kind !== 'total'),
          }, { alternatives: true });
          assert.equal(withoutTotal.ok, false, '删除被引用的 [R] 后，目标不应仍可证明');
        }

        const result = await page.evaluate(() => window.__scanParityBridge.applyFirst());
        const expectedTarget = result.target;
        const expectedRows = nextRows(state.rows, expectedTarget);
        assert.deepEqual(result.snapshot.rows, expectedRows);
        assert.deepEqual(result.snapshot.rules, [{ kind: 'total', value: FIXTURE.total }]);
        assert.equal(result.snapshot.total, FIXTURE.total);
        applied.push({
          round: round + 1,
          target: expectedTarget,
          evidence: plainEvidence(selected.evidence),
          marker: expectedTarget.value ? 'F' : '?',
        });
        state = result.snapshot;
      }
      assert.deepEqual(applied.map(step => step.marker), ['?', '?', '?', 'F']);
      assert.deepEqual(applied.map(step => step.target.cell), [0, 1, 5, 12]);
      assert.ok(applied.every(step => step.evidence.includes('total:10')));
      assert.ok(controls.hintRequests >= 6, '每次应用后都必须重新请求/计算下一轮提示');

      // Unfound entries retain the IHS U order and are appended after all H
      // entries. Their flag/cost describe the full original evidence list.
      await page.evaluate(input => window.__scanParityBridge.install(input), {
        N: FIXTURE.N,
        rows: FIXTURE.rows,
        rules: [{ kind: 'total', value: FIXTURE.total }],
      });
      controls.maxIters = 1;
      state = await page.evaluate(() => window.__scanParityBridge.run());
      controls.maxIters = null;
      const capped = IHS.computeHintsJs(
        FIXTURE.N,
        FIXTURE.rows,
        ihsOptions({ total: FIXTURE.total, maxIters: 1 }),
      );
      assert.equal(state.entries.filter(entry => !entry.fallback).length, capped.hints.length);
      assert.equal(state.entries.filter(entry => entry.fallback).length, capped.unfound.length);
      assert.equal(capped.hints.length, 0);
      const fallbacks = state.entries.filter(entry => entry.fallback);
      assert.deepEqual(fallbacks.map(entry => entry.targets[0].cell), capped.unfound.map(item => item.cell));
      assert.ok(fallbacks.every(entry => entry.cost === 5));
      assert.ok(fallbacks.every(entry => plainEvidence(entry.evidence).join(',') ===
        'clue:6:2,clue:8:5,clue:16:6,clue:18:3,total:10'));
      assert.ok(state.entries.slice(0, capped.hints.length).every(entry => !entry.fallback));
      const fallbackApply = await page.evaluate(() => window.__scanParityBridge.applyFirst());
      assert.equal(fallbackApply.target.value, 0);
      assert.equal(fallbackApply.snapshot.rows[0][0], '?');

      assert.deepEqual(pageErrors, [], '网页运行期间出现未捕获异常');
      console.log('扫描提示语义与网页一致：逐格应用（?/?/?/F），R 证据按候选计价，fallback 保持追加顺序。');
    } finally {
      await context.close();
    }
  } finally {
    if (browser) await browser.close();
  }
}

main().catch(error => {
  console.error(error && error.stack ? error.stack : error);
  process.exitCode = 1;
});
