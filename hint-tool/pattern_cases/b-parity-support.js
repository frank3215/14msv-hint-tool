'use strict';
// Acceptance only: no custom registry, runtime, closure or proof-step recipe.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('../proof_core');
const State = require('../proof_state');
const Certificate = require('../proof_certificate');
const P = require('../prover');
const Source = require('../proof_balance_count_source');
const Parity = require('../proof_group_parity');
const Difference = require('../proof_count_difference');
const View = require('../proof_balance_parity_view');
const Existing = require('./b-balance-support');
const OPS = Object.freeze(['count.source', Source.OP, Parity.OP_COMBINE, Parity.OP_TIGHT,
  Difference.OP_COMPARE, 'n.difference-upper-bound', 'count.remainder', 'count.fill']);
const DATA = process.env.HINT_B_DATA_DIR ||
  path.resolve(__dirname, '..', '..', '..', '14msv-proof-scan-data');
const HTML = path.join(DATA, 'b-parity-r1-readable.html');
const results = [];
let wikiChecked = false;
const refOf = step => ({ kind: 'prop', scope: 'root', id: step.claims[0].id });
function context(board) {
  return { ...board, version: 2, N: board.rows.length, n: board.rows.length ** 2,
    total: null, facts: Array.from(Core.parseRows(board.rows.length, board.rows)),
    adj: Core.buildAdj(board.rows.length) };
}
function rootOf(steps) {
  return { scope: 'root', imports: [], assumptions: [], direct: true, steps,
    finish: { type: 'goal' } };
}
function publish(ctx, state, step) {
  const effect = Certificate.inspectOperator(ctx, state, step);
  assert(effect, '公共 inspect 拒绝 ' + step.op);
  const next = State.commitChecked(state, effect);
  assert(next);
  return next;
}
function discoverContinuation(ctx, state) {
  const started = performance.now();
  for (const candidate of Source.generate(ctx, State.snapshot(state), { target: ctx.target })) {
    if (candidate.variant !== 'b-group-parity') continue;
    let current = state;
    for (const step of candidate.steps) current = publish(ctx, current, step);
    assert.equal(State.snapshot(current).st[ctx.target.cell], ctx.target.value);
    const root = rootOf(candidate.steps);
    const replay = Certificate.replayNode(ctx, root, state,
      { type: 'segment', target: ctx.target }, []);
    assert.equal(replay.status, 'proved', replay.error);
    return { root, replay, ms: Math.round(performance.now() - started) };
  }
  assert.fail('生产 Source.generate 没有找到公开可重放的 parity 续接候选');
}
function checkRejects(ctx, initial, steps) {
  let state = initial;
  for (const step of steps) {
    if (step.op === Parity.OP_COMBINE) {
      const reduced = structuredClone(step);
      const index = reduced.premises.findIndex(r =>
        State.readFact(state, r)?.content?.theory === 'color-difference');
      assert(index >= 0);
      reduced.premises.splice(index, 1);
      assert.equal(Certificate.inspectOperator(ctx, state, reduced), null,
        '撤差分来源后，原前序有效但两端奇数结论必须拒绝');
    }
    if (step.op === Parity.OP_TIGHT) {
      assert.equal(step.premises.length, 1, '自然范围收紧不能暗添上界来源');
      const reduced = { ...structuredClone(step), premises: [] };
      assert.equal(Certificate.inspectOperator(ctx, state, reduced), null,
        '撤奇偶前提后，原前序有效但 exact 1 必须拒绝');
    }
    state = publish(ctx, state, step);
  }
}
function checkContinuation(ctx, steps) {
  const prefix = steps.slice(0, 2);
  let state = State.createState(ctx, ctx.facts);
  for (const step of prefix) state = publish(ctx, state, step);
  const result = discoverContinuation(ctx, state);
  assert.deepEqual(result.root.steps.map(s => s.op), OPS.slice(2));
  assert(result.root.steps[0].premises.every(r => State.readFact(state, r)),
    '续接必须引用已公开发表的 count / difference');
  assert(P.verifyProof({ ...ctx, version: 2, mode: 'direct',
    root: rootOf([...prefix, ...result.root.steps]) }).ok);
}
function checkViewBoundary(proof, trace) {
  // Every rejection starts with the same real, publicly verified certificate.
  // Only the stated boundary field changes; no negative search is performed.
  const base = { ...proof };
  delete base.stats;
  assert(P.verifyProof(base).ok);
  assert(View.analyze(base, trace));
  let rejected = 0;
  function reject(name, change) {
    const p = structuredClone(base), t = structuredClone(trace);
    const pair = change(p, t) || [p, t];
    assert.equal(View.analyze(...pair), null, 'strict B view 必须拒绝：' + name);
    assert.equal(View.render(...pair), null, 'strict B render 必须拒绝：' + name);
    rejected++;
  }
  const changeBoth = (p, t, change) => {
    change(p.root.steps[0]);
    t.steps[0].step = structuredClone(p.root.steps[0]);
  };
  const corrupt = cells => { cells[0] = cells[0] === 1 ? 0 : 1; };
  const cases = [
    ['裸 array', (p, t) => [p, t.steps]],
    ['包裹片段', (p, t) => [p, { trace: t }]],
    ['无 trace', p => [p, null]],
    ['搜索 cost trace', (p, t) => { t.status = 'open'; t.before = []; t.after = []; }],
    ['缺 mode', p => { delete p.mode; }],
    ['refutation mode', p => { p.mode = 'refutation'; }],
    ['direct=false', p => { p.root.direct = false; }],
    ['缺 direct', p => { delete p.root.direct; }],
    ['root assumption', p => { p.root.assumptions = [{ kind: 'cell', cell: p.target.cell, val: 0 }]; }],
    ['root import', p => { p.root.imports = [{ kind: 'prop', scope: 'root', id: 1 }]; }],
    ['trace assumption', (p, t) => { t.assumptions = [{ kind: 'cell', cell: p.target.cell, val: 0 }]; }],
    ['trace import', (p, t) => { t.imports = [{ kind: 'prop', scope: 'root', id: 1 }]; }],
    ['缺 root imports', p => { delete p.root.imports; }],
    ['缺 trace imports', (p, t) => { delete t.imports; }],
    ['root child', p => { p.root.children = [structuredClone(p.root)]; }],
    ['trace child', (p, t) => { t.children = [{ status: 'proved', trace: structuredClone(t) }]; }],
    ['原子 child', (p, t) => { changeBoth(p, t, s => { s.children = [structuredClone(p.root)]; }); }],
    ['trace entry child', (p, t) => { t.steps[0].children = [{ status: 'proved', trace: structuredClone(t) }]; }],
    ['缺原子 children', (p, t) => { changeBoth(p, t, s => { delete s.children; }); }],
    ['缺 entry children', (p, t) => { delete t.steps[0].children; }],
    ['非 goal root', p => { p.root.finish = { type: 'conflict' }; }],
    ['finish 隐藏分支', (p, t) => { p.root.finish.cases = []; t.finish.cases = []; }],
    ['非 goal trace', (p, t) => { t.finish = { type: 'conflict' }; }],
    ['未完成 trace', (p, t) => { t.status = 'open'; }],
    ['trace scope', (p, t) => { t.scope = 'root/child'; }],
    ['trace version', (p, t) => { t.version = 1; }],
    ['trace target', (p, t) => { t.target.value = 0; }],
    ['初始状态', (p, t) => { corrupt(t.before); }],
    ['assumed 状态', (p, t) => { corrupt(t.assumed); }],
    ['最终状态', (p, t) => { t.after[p.target.cell] = 0; }],
    ['缺少 trace 步骤', (p, t) => { t.steps.pop(); }],
    ['缺少 root 步骤', p => { p.root.steps.pop(); }],
    ['空完整链', (p, t) => { p.root.steps = []; t.steps = []; }],
    ['root/trace 内容不一致', p => { p.root.steps[0].args.extra = true; }],
    ['entry scope', (p, t) => { t.steps[0].scope = 'root/child'; }],
    ['entry index', (p, t) => { t.steps[0].index = 1; }],
    ['entry version', (p, t) => { t.steps[0].version = 1; }],
    ['entry before', (p, t) => { corrupt(t.steps[1].before); }],
    ['entry after', (p, t) => { t.steps[0].after[p.target.cell] = 1; }],
    ['未经解释的原子 rule', (p, t) => { changeBoth(p, t, s => { s.rule = { type: 'p' }; }); }],
    ['未经解释的算子', (p, t) => { changeBoth(p, t, s => { s.op = 'count.sum'; }); }],
    ['未经解释的额外结论', (p, t) => {
      changeBoth(p, t, s => { s.claims.push({ id: 999, prop: { theory: 'p', body: {} } }); });
      t.steps[0].facts.push({ kind: 'prop', scope: 'root', id: 999,
        content: { theory: 'p', body: {} } });
    }],
    ['缺少发表记录', (p, t) => { t.steps[0].facts = []; }],
    ['额外发表记录', (p, t) => { t.steps[0].facts.push(structuredClone(t.steps[0].facts[0])); }],
    ['解析引用不一致', (p, t) => { t.steps[0].premises[0].ref.cell++; }],
    ['无 B', p => { p.balance = false; }],
    ['额外 total', p => { p.total = 10; }],
    ['未知 rule 容器', p => { p.rules = [{ kind: 'balance' }, { kind: 'p' }]; }],
    ['未知 proof rule', p => { p.rule = { type: 'p' }; }],
    ['图示事实不一致', p => { corrupt(p.facts); }],
  ];
  for (const [name, change] of cases) reject(name, change);
  for (const flag of ['p', 'e', 'snake', 'domino', 'multi', 'liar', 'wall',
    'cancellation', 'cross', 'quad', 'triple', 'conn', 'outside'])
    reject('未解释 ' + flag, p => { p[flag] = true; });
  // Unused visible digits retain their safe-cell meaning, without becoming
  // extra evidence or changing the complete certificate boundary.
  const other = proof.rows.flatMap((row, r) => [...row].flatMap((ch, c) =>
    /^[0-8]$/.test(ch) && !proof.clues.some(q => q.cell === r * proof.N + c) ?
      [r * proof.N + c] : []))[0];
  if (other !== undefined) {
    const changed = structuredClone(base), r = Math.floor(other / proof.N), c = other % proof.N;
    const row = [...changed.rows[r]];
    row[c] = row[c] === '7' ? '8' : '7'; changed.rows[r] = row.join('');
    assert(P.verifyProof(changed).ok);
    assert.equal(View.render(changed, trace).cards.length, 3);
  }
  return rejected;
}
function checkWikiFragment() {
  const file = path.join(__dirname, '..', '..', 'docs', 'b-parity-wiki-fragment.html');
  const html = fs.readFileSync(file, 'utf8');
  assert(html.includes('id="b-paired-lines-parity"'));
  assert(html.includes('href="#b-paired-lines-parity"'));
  assert(html.includes('<h2 id="b-paired-lines-parity-title">两条同雷数的线，剩下两格恰有一颗雷</h2>'));
  assert(!/问号|>\s*\?\s*<\/td>/.test(html), '未翻开格应留白，不能使用问号');
  assert(!/<script|<iframe|<svg|<img|\b(?:src|href)="https?:/i.test(html),
    'Wiki 小盘须是原生 HTML，不依赖脚本或远程图片');
  assert(!/名额|容量|份雷|联立|操作指南/.test(html));
  const tables = [...html.matchAll(
    /<table[^>]*data-b-parity-example="(original|flags2)"[^>]*>([\s\S]*?)<\/table>/g)];
  assert.equal(tables.length, 2);
  for (const [_, kind, table] of tables) {
    const fixture = require('./' + (kind === 'original' ? 'b5-7172-r1' : 'b5-7172-r1-promoted'));
    const cells = [...table.matchAll(/<td([^>]*)>([\s\S]*?)<\/td>/g)];
    assert.equal(cells.length, 25, 'Wiki 必须画出完整 5×5 小盘');
    assert.equal([...table.matchAll(/<tr\b/g)].length, 5);
    const states = cells.map(([__, attrs]) => /bp-flag/.test(attrs) ? 1 :
      /bp-safe|bp-clue/.test(attrs) ? 0 : -1);
    assert.deepEqual(states, Array.from(Core.parseRows(5, fixture.board.rows)));
    assert.deepEqual(cells.flatMap(([__, attrs], i) => /bp-blue/.test(attrs) ? [i] : []), [6, 7, 8]);
    assert.deepEqual(cells.flatMap(([__, attrs], i) => /bp-orange/.test(attrs) ? [i] : []), [5, 9]);
    assert.equal(cells[2][2], String(fixture.board.clues[0].value));
    assert(/bp-clue/.test(cells[2][1]));
    assert(/bp-target/.test(cells[1][1]));
    for (const [__, attrs, text] of cells) {
      if (/bp-unknown/.test(attrs) && !/bp-target/.test(attrs)) assert.equal(text.trim(), '');
      if (/bp-safe/.test(attrs)) assert.equal(text.trim(), '空');
    }
  }
}
function find(ctx, initial, target, fixture) {
  Existing.assertInputEvidence(fixture.board);
  assert.deepEqual(ctx.clues, fixture.board.clues);
  assert.deepEqual(ctx.evidence, fixture.board.evidence);
  assert.equal(ctx.balance, true);
  assert(ctx.total == null);
  ctx.total = null;
  const state = State.createState(ctx, initial);
  const input = Existing.inputOf(fixture.board);
  assert.deepEqual(input.evidence, fixture.board.evidence);
  const started = performance.now();
  const found = P.proveHint(input);
  const ms = Math.round(performance.now() - started);
  assert(found.ok, `默认无 options P.proveHint 未找到证明：${found.error}; ` +
    JSON.stringify({ termination: found.stats?.termination, algorithm: found.stats?.algorithm }));
  const proof = found.proof;
  assert.equal(proof.balance, true);
  assert(proof.total == null);
  assert.deepEqual(proof.clues, fixture.board.clues);
  assert.deepEqual(proof.rows, fixture.board.rows);
  const result = { root: proof.root, found, ms };
  assert.deepEqual(result.root.steps.map(s => s.op), fixture.expectedOps);
  const checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  const used = Certificate.directGoalSteps(checked.trace, target);
  assert.equal(used.length, OPS.length, '每个原子步骤都必须参与目标');
  const math = Existing.enumerateBalanceModels(ctx.N, initial, ctx.clues, { collect: true });
  assert(math.models.length);
  assert(math.models.every(m => m.cells[target.cell] === target.value));
  for (const entry of checked.trace.steps) for (const claim of entry.step.claims) {
    const b = claim.prop.body;
    for (const model of math.models) {
      const sum = cells => cells.reduce((n, c) => n + model.cells[c], 0);
      if (claim.prop.theory === 'count') {
        const value = sum(b.cells);
        assert(b.side === 'exact' ? value === b.value :
          b.side === 'min' ? value >= b.value : value <= b.value);
      } else if (claim.prop.theory === Parity.THEORY) assert.equal(sum(b.cells) & 1, b.value);
      else if (claim.prop.theory === 'color-difference')
        assert.equal(sum(b.positive) - sum(b.negative), b.value);
      else if (claim.prop.theory === 'bool') assert.equal(model.cells[b.cell], b.val);
    }
  }
  for (const q of proof.clues)
    assert(!P.verifyProof({ ...proof, clues: proof.clues.filter(c => c.cell !== q.cell) }).ok);
  assert(!P.verifyProof({ ...proof, balance: false }).ok);
  checkRejects(ctx, state, result.root.steps);
  if (fixture.source) Existing.readDownloadedTruth(fixture);
  const rendered = View.render(proof, checked.trace);
  assert(rendered);
  assert.equal(rendered.cards.length, 3);
  assert(!/名额|容量|份雷|联立|反证|分类|undefined|NaN|\u0001|\u0002/.test(rendered.text));
  assert(rendered.cards.every(card => !/[？?]$/.test(card.title)));
  assert(rendered.cards.every(card =>
    !card.opts.letters.has(target.cell) || card.opts.letters.get(target.cell) === 'A'));
  for (const card of rendered.cards) for (const group of card.references.groups)
    if (group.length > 1) assert(group.every(c => card.opts.regionColors.has(c)));
  assert.deepEqual(rendered.cards.map(c => c.proof.atoms).flat(), OPS,
    '三卡须说明全部八个公开步骤');
  assert(rendered.cards[0].text.includes('proof-wiki.html#b-paired-lines-parity'));
  assert(rendered.cards[0].text.includes('两条同雷数的线，剩下两格恰有一颗雷'));
  const firstCard = rendered.cards[0], a = rendered.analysis;
  assert(firstCard.text.includes('互不重叠'));
  assert(firstCard.text.includes('末尾还单独一颗'));
  assert(!/已经数到|合起来有[35]颗|[12]\s*[+＋]\s*[23]/.test(firstCard.text));
  assert.deepEqual(firstCard.references.boardLines, [a.targetLine, a.otherLine]);
  assert.deepEqual([a.targetLine, a.otherLine].sort((x, y) => x.index - y.index),
    [a.line.entry.step.args.a, a.line.entry.step.args.b].sort((x, y) => x.index - y.index));
  assert(firstCard.text.includes('绿框横行') && firstCard.text.includes('紫框横行'));
  assert(firstCard.text.includes('已知空格不计雷'));
  assert.equal(firstCard.after[target.cell], -1, '数量图不能提前定 A');
  assert.equal((rendered.html.match(/class="pboard-line"/g) || []).length, 2);
  assert.equal(a.countedMines.filter(m => m.source === 'flag').length, a.f);
  assert.equal(a.countedMines.filter(m => m.source === 'clue').length, a.source.prop.body.value);
  assert.equal((firstCard.figureCaption.match(/class="b-counted-mine"/g) || []).length,
    a.countedMines.length);
  assert.equal((firstCard.figureCaption.match(/b-counted-lone/g) || []).length, 1);
  assert.equal((firstCard.figureCaption.match(/class="b-counted-pair/g) || []).length,
    Math.ceil(a.countedMines.length / 2));
  assert(firstCard.figureCaption.includes('只表示数量，不标雷的位置'));
  assert(rendered.text.includes('已数出的雷') &&
    rendered.text.includes(a.countedMines.map(m => m.symbol).slice(-1)[0]));
  assert.equal(firstCard.opts.regionColors.size, a.G.length + a.H.length);
  const viewRejects = checkViewBoundary(proof, checked.trace);
  if (!wikiChecked) { checkWikiFragment(); wikiChecked = true; }
  results.push({ fixture, ctx, proof, checked, rendered, models: math.models.length, ...result });
  exportHtml();
  console.log(`B-parity ${fixture.id}: 8 steps / 3 cards / ${result.ms} ms / ` +
    `${math.models.length} B models / default no-options P.proveHint / ` +
    `public inspect+replay+verify / key-premise rejects / ${viewRejects} strict-view rejects`);
  return result.root;
}
function exportHtml() {
  const app = fs.readFileSync(path.join(__dirname, '..', 'index.html'), 'utf8');
  const css = [...app.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style>/g)].map(m => m[1]).join('\n');
  const escape = text => String(text).replace(/[&<>"]/g, ch =>
    ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[ch]);
  fs.mkdirSync(DATA, { recursive: true });
  fs.writeFileSync(HTML, `<!doctype html><html lang="zh-CN" data-theme="dark">
<meta charset="utf-8"><title>B r1 奇偶证明</title><style>${css}</style>
<body><main class="wrap" style="max-width:860px"><h1>B r1 奇偶证明</h1>
<p>两例由无 options 默认 P.proveHint 发现；公共原子校验与完整重放通过。共享 render dispatch 仍由父代理接入。</p>
${results.map(r => `<section style="margin:2rem 0"><h2>${escape(r.fixture.id)}</h2>
<p>精确 evidence：<code>${escape(JSON.stringify(r.fixture.board.evidence))}</code></p>
${r.rendered.html}</section>`).join('\n')}</main></body></html>`);
}
module.exports = { OPS, HTML, context, rootOf, publish, checkContinuation,
  refOf, find, results, exportHtml };
