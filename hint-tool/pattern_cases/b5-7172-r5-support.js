'use strict';
// Acceptance only. find always calls the real no-options default entry.
const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path');
const P = require('../prover'), Core = require('../proof_core'), State = require('../proof_state');
const Certificate = require('../proof_certificate'), Source = require('../proof_balance_count_source');
const Recipes = require('../proof_balance_difference_fill_recipes');
const View = require('../proof_balance_difference_fill_view');
const Audit = require('../scan_proof_audit');
const Existing = require('./b-balance-support');
const HTML = path.resolve(__dirname, '../../../14msv-proof-scan-data/b-r5-readable.html');
const results = [];
const rootOf = steps => ({ scope: 'root', imports: [], assumptions: [],
  direct: true, steps, finish: { type: 'goal' } });
const proofOf = (ctx, root) => ({ version: 2, mode: 'direct', N: ctx.N,
  rows: ctx.rows, facts: ctx.facts, clues: ctx.clues, balance: true,
  target: ctx.target, total: null, root });
const ref = step => ({ kind: 'prop', scope: 'root', id: step.claims[0].id });
function publish(ctx, state, step) {
  const effect = Certificate.inspectOperator(ctx, state, step);
  assert(effect, '公开前序不能成立：' + step.op);
  const next = State.commitChecked(state, effect);
  assert(next); return next;
}
// A generic pre-registration supply of single B atoms; no closure or runtime.
// Source.generate will supply its existing lineCandidates when the parent wires it.
function* lines(ctx, snapshot) {
  const all = Array.from({ length: ctx.N * 2 }, (_, i) =>
    ({ kind: i < ctx.N ? 'row' : 'column', index: i % ctx.N }));
  const id = 1 + Math.max(0, ...snapshot.facts.filter(f =>
    f.kind === 'prop' && f.scope === snapshot.scope).map(f => f.id));
  for (let i = 0; i < all.length; i++) for (let j = i + 1; j < all.length; j++) {
    const args = { a: all[i], b: all[j] }, info = Source.analyze(ctx, snapshot, args);
    if (!info) continue;
    const prop = { theory: 'color-difference', body: { positive: info.positive,
      negative: info.negative, side: 'exact', value: info.value } };
    yield { steps: [{ kind: 'operator', op: Source.OP, args, premises: [],
      claims: [{ id, prop }], children: [] }] };
  }
}
function independent(ctx, initial) {
  const state = State.createState(ctx, initial), stats = {};
  const start = performance.now();
  const candidates = [...Recipes.generate(ctx, State.snapshot(state), { target: ctx.target },
    { lineCandidates: lines, stats })];
  assert(candidates.length, '独立生产候选模块未生成证书');
  for (const candidate of candidates) {
    let current = state;
    for (const step of candidate.steps) current = publish(ctx, current, step);
    assert.equal(State.snapshot(current).st[ctx.target.cell], 1);
  }
  const proof = proofOf(ctx, rootOf(candidates[0].steps));
  const checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  assert.deepEqual(proof.root.steps.map(s => s.op), View.OPS);
  assert.equal(Certificate.directGoalSteps(checked.trace, ctx.target).length, View.OPS.length);
  return { proof, checked, stats, ms: Math.round(performance.now() - start) };
}
function assertClaims(proof, models) {
  for (const step of proof.root.steps) for (const { prop } of step.claims) for (const m of models) {
    const b = prop.body, count = cells => cells.reduce((sum, c) => sum + m.cells[c], 0);
    if (prop.theory === 'bool') assert.equal(m.cells[b.cell], b.val);
    else {
      const n = prop.theory === 'count' || prop.theory === 'group-parity' ? count(b.cells) :
        count(b.positive) - count(b.negative);
      if (prop.theory === 'group-parity') assert.equal(n % 2, b.value);
      else if (b.side === 'exact') assert.equal(n, b.value);
      else if (b.side === 'max') assert(n <= b.value);
      else assert(n >= b.value);
    }
  }
}
function continuation(ctx, independentResult) {
  let state = State.createState(ctx, ctx.facts);
  for (const step of independentResult.proof.root.steps.slice(0, 2))
    state = publish(ctx, state, step);
  const candidate = [...Recipes.generate(ctx, State.snapshot(state), { target: ctx.target })][0];
  assert(candidate, '真实已发表 count/B 差分须能续接，无需再读数字或生成 B 线');
  assert.deepEqual(candidate.steps.map(s => s.op), View.OPS.slice(2));
  for (const step of candidate.steps) state = publish(ctx, state, step);
  const proof = proofOf(ctx, rootOf([...independentResult.proof.root.steps.slice(0, 2),
    ...candidate.steps]));
  assert(P.verifyProof(proof).ok);
  for (const op of ['n.difference-upper-bound', 'count.project', 'count.remainder']) {
    const steps = structuredClone(proof.root.steps), index = steps.findIndex(s => s.op === op);
    let prefix = State.createState(ctx, ctx.facts);
    for (const step of steps.slice(0, index)) prefix = publish(ctx, prefix, step);
    steps[index].premises.pop();
    assert.equal(Certificate.inspectOperator(ctx, prefix, steps[index]), null,
      '缺少真实来源时必须拒绝：' + op);
  }
}
function checkViewBoundary(proof, trace) {
  assert(P.verifyProof(proof).ok);
  const rendered = View.render(proof, trace);
  assert(rendered && typeof rendered.writer?.html === 'function' &&
    typeof rendered.writer?.text === 'function', 'View 必须返回同一公共 writer');
  assert.equal(rendered.writer.html(proof, rendered.cards), rendered.html);
  assert.equal(rendered.writer.text(rendered.cards), rendered.text);
  let rejects = 0;
  const reject = (name, change) => {
    const p = structuredClone(proof), t = structuredClone(trace);
    const pair = change(p, t) || [p, t];
    assert.equal(View.analyze(...pair), null, '完整 B r5 View 必须拒绝：' + name);
    assert.equal(View.render(...pair), null, '完整 B r5 render 必须拒绝：' + name);
    rejects++;
  };
  reject('裸 array', (p, t) => [p, t.steps]);
  reject('包装片段', (p, t) => [p, { steps: t.steps }]);
  for (const name of ['before', 'assumed', 'after'])
    reject('root ' + name, (p, t) => { t[name][0] = 1 - t[name][0]; });
  reject('trace target', (p, t) => { t.target.value = 0; });
  reject('trace status', (p, t) => { t.status = 'open'; });
  reject('trace scope', (p, t) => { t.scope = 'other'; });
  reject('trace version', (p, t) => { t.version = 1; });
  reject('trace finish', (p, t) => { t.finish = { type: 'conflict' }; });
  reject('trace extra field', (p, t) => { t.unexplained = true; });
  reject('trace assumptions', (p, t) => { t.assumptions.push({ kind: 'cell', cell: 15, val: 0 }); });
  reject('trace imports', (p, t) => { t.imports.push({ kind: 'prop', scope: 'other', id: 1 }); });
  reject('root direct', p => { p.root.direct = false; });
  reject('root finish', p => { p.root.finish = { type: 'conflict' }; });
  reject('root extra children', p => { p.root.children = []; });
  reject('root assumptions', p => { p.root.assumptions.push({ kind: 'cell', cell: 15, val: 0 }); });
  reject('root imports', p => { p.root.imports.push({ kind: 'prop', scope: 'other', id: 1 }); });
  reject('proof target', p => { p.target.value = 0; });
  reject('proof mode', p => { p.mode = 'refute'; });
  reject('proof total', p => { p.total = 10; });
  for (let i = 0; i < trace.steps.length; i++) {
    for (const name of ['before', 'after'])
      reject('step ' + i + ' ' + name, (p, t) => { t.steps[i][name][0] = 0; });
    reject('step ' + i + ' children', (p, t) => { t.steps[i].children.push({ status: 'proved' }); });
    reject('step ' + i + ' extra publication', (p, t) => { t.steps[i].facts.push(t.steps[i].facts[0]); });
  }
  const reorder = value => value && typeof value === 'object' ?
    Array.isArray(value) ? value.map(reorder) :
      Object.fromEntries(Object.entries(value).reverse().map(([k, v]) => [k, reorder(v)])) : value;
  assert(View.render(reorder(proof), reorder(trace)), '对象键顺序不能影响完整 trace 核对');
  return rejects;
}
function checkVariableOtherGroup() {
  // Presentation coverage, not an extra default search: the same production
  // candidate and public checker now supply a two-cell opposite group.
  const rows = ['FF22??', '??...F', '2.....', '......', '......', '......'];
  const ctx = { version: 2, N: 6, n: 36, rows, balance: true, total: null,
    clues: [{ cell: 12, value: 2 }], target: { cell: 18, value: 1 },
    adj: Core.buildAdj(6), facts: Array.from(Core.parseRows(6, rows)) };
  const short = independent(ctx, ctx.facts), rendered = View.render(short.proof, short.checked.trace);
  assert(rendered && rendered.writer);
  assert.deepEqual(rendered.analysis.G, [13, 19]);
  assert.deepEqual(rendered.analysis.other, [25, 31]);
  assert([25, 31].every(c => rendered.cards[0].opts.regionColors.get(c) === 'orange'));
  assert.equal(rendered.cards.length, 2);
}
function checkPublicRendering(input, found, trace) {
  const shown = View.render(found.proof, trace);
  assert(shown && shown.cards.length === 2, '实际默认证书须由六步 View 解释为两卡');
  // Exercise the public Algebra adapter, including its card role/scope contract.
  // Rendering only View.html misses failures in the unified public writer.
  const html = P.renderProofHtml(found.proof);
  const text = P.renderProofText(found.proof);
  assert.equal(typeof html, 'string');
  assert.equal(typeof text, 'string');
  assert.deepEqual([...html.matchAll(/data-proof-number="(\d+)"/g)].map(m => Number(m[1])),
    [1, 2], '公共 HTML 必须实际呈现两张卡');
  assert.deepEqual([...text.matchAll(/^第\s*(\d+)\s*步：/gm)].map(m => Number(m[1])),
    [1, 2], '公共文本必须实际呈现相同两张卡');
  for (const card of shown.cards) {
    assert(html.includes(card.title), '公共 HTML 漏掉事实标题：' + card.title);
    const plainTitle = card.title.replace(/<[^>]*>/g, '');
    assert(text.includes(plainTitle), '公共文本漏掉事实标题：' + plainTitle);
  }
  assert(!/undefined|NaN/.test(html + text), '公共写出器不能出现未定义的卡片字段');
  const audit = Audit.auditProof(input, found);
  assert.equal(audit.verified, true, audit.reason);
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert.equal(audit.renderedCardCount, 2, audit.reason);
  assert.deepEqual(audit.unmet, [], audit.reason);
  assert.equal(audit.proofText, text, 'Audit 必须审核真实公共文本');
  return { html, text, audit };
}
function find(fixture, ctx, initial, target) {
  Existing.assertInputEvidence(fixture.board);
  assert.deepEqual(ctx.clues, fixture.board.clues);
  assert.deepEqual(ctx.evidence, fixture.board.evidence);
  assert(ctx.total == null && ctx.balance);
  const input = Existing.inputOf(fixture.board);
  const start = performance.now(), found = P.proveHint(input);
  const defaultMs = Math.round(performance.now() - start);
  assert(found.ok, '真正默认入口失败：' + found.error);
  assert.deepEqual(found.proof.clues, fixture.board.clues);
  assert.deepEqual(found.proof.rows, fixture.board.rows);
  assert(found.proof.total == null);
  const defaultChecked = P.verifyProof(found.proof);
  assert(defaultChecked.ok, defaultChecked.errors.join('；'));
  assert.equal(defaultChecked.trace.assumptions.length, 0);
  const publicRendered = checkPublicRendering(input, found, defaultChecked.trace);
  const models = Existing.enumerateBalanceModels(ctx.N, initial, ctx.clues, { collect: true }).models;
  assert(models.length && models.every(m => m.cells[target.cell] === 1));
  assert(models.every(m => fixture.expect.other.every(c => m.cells[c] === 0)));
  assertClaims(found.proof, models);
  const short = independent(ctx, initial), rendered = View.render(short.proof, short.checked.trace);
  assert(rendered, '独立六步证书须能由公共 Writer 解释');
  assert.equal(rendered.cards.length, 2);
  assert.deepEqual(rendered.analysis.G, fixture.expect.shared);
  assert.deepEqual(rendered.analysis.other, fixture.expect.other);
  assert.equal(rendered.cards[0].after[target.cell], -1);
  assert(!/名额|容量|份雷|联立|反证|分类|undefined|NaN/.test(rendered.text));
  assert.equal((rendered.html.match(/class="pboard-line"/g) || []).length, 2);
  assert.equal(View.render(short.proof, short.checked.trace.steps), null);
  const viewRejects = checkViewBoundary(short.proof, short.checked.trace);
  assertClaims(short.proof, models);
  continuation(ctx, short);
  const noClue = Existing.enumerateBalanceModels(ctx.N, initial, [], { collect: true }).models;
  assert(noClue.some(m => m.cells[target.cell] === 0), '删授权线索后应允许 A 空');
  const clue1 = Existing.enumerateBalanceModels(ctx.N, initial, [{ cell: 10, value: 1 }],
    { collect: true }).models;
  assert(clue1.some(m => m.cells[target.cell] === 0), '授权读数减少后不能沿用结论');
  const noB = Uint8Array.from(initial, v => v === 1 ? 1 : 0);
  ctx.adj[ctx.clues[0].cell].filter(c => initial[c] === -1 && c !== target.cell)
    .slice(0, ctx.clues[0].value).forEach(c => { noB[c] = 1; });
  assert.equal(noB[target.cell], 0);
  assert.equal(ctx.adj[ctx.clues[0].cell].reduce((sum, c) => sum + noB[c], 0),
    ctx.clues[0].value, '删 B 后应有满足授权线索的 A 空局面');
  const changedDigits = structuredClone(short.proof);
  changedDigits.rows[0] = 'FF87?';
  assert(P.verifyProof(changedDigits).ok, '未授权的两处数字读数不能参与证明');
  if (fixture.source) {
    Existing.readDownloadedTruth(fixture);
    checkVariableOtherGroup();
  }
  results.push({ fixture, defaultMs, found, short, rendered, publicRendered, models: models.length });
  exportHtml();
  console.log(`B r5 ${fixture.id}: default no-options ${found.proof.root.steps.length} steps / ` +
    `${defaultMs} ms / public replay / public HTML+text 2 cards / Audit unmet=[]; ` +
    `independent production ${short.proof.root.steps.length} steps / ` +
    `2 Writer cards / ${short.ms} ms / ${models.length} models / published continuation / ` +
    `missing-premise rejects / clue+B countermodels / ${viewRejects} complete-view rejects`);
  return found.proof.root;
}
function exportHtml() {
  const app = fs.readFileSync(path.join(__dirname, '../index.html'), 'utf8');
  const css = [...app.matchAll(/<style[^>]*>([\s\S]*?)<\/style>/g)].map(m => m[1]).join('\n');
  const esc = text => String(text).replace(/[&<"]/g, c =>
    ({ '&': '&amp;', '<': '&lt;', '"': '&quot;' })[c]);
  fs.mkdirSync(path.dirname(HTML), { recursive: true });
  fs.writeFileSync(HTML, `<!doctype html><html lang="zh-CN"><meta charset="utf-8">
<title>B r5 两张事实卡</title><style>${css}</style><main class="wrap" style="max-width:860px">
<h1>B r5 两张事实卡</h1><p>本页展示真正无 options 默认入口返回证书的公共 HTML。
两例公共重放、公共 HTML/文本与 Audit 均通过，实际两卡，unmet=[]。</p>
${results.map(r => `<section><h2>${esc(r.fixture.id)}</h2>
<p>精确 evidence：${esc(JSON.stringify(r.fixture.board.evidence))}</p>
<p>默认：${esc(r.found.proof.root.steps.map(s => s.op).join(' → '))}；${r.defaultMs} ms。</p>
${r.publicRendered.html}
<details><summary>公共文本</summary><pre>${esc(r.publicRendered.text)}</pre></details>
</section>`).join('\n')}</main></html>`);
}
module.exports = { find, HTML, results };
