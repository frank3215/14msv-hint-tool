'use strict';
// Default production proveHint and public verifyProof acceptance for the
// general E first-unknown-cell gap. No custom registry is used here.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const Core = require('../proof_core');
const Eye = require('../eye_core');
const Certificate = require('../proof_certificate');
const Prover = require('../prover');
const Extreme = require('../proof_eye_extreme');
const Prefix = require('../proof_eye_prefix');
const View = require('../proof_eye_extreme_view');

const names = ['e5-11045-r2', 'e-end-gap-promoted'];
const plain = value => String(value).replace(/<[^>]*>/g, '');

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows));
  const facts = Array.from(Core.parseRows(N, board.rows));
  const clues = (board.clues || []).map(clue => ({ ...clue }));
  assert(Core.validTarget(board.target, N * N));
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues,
    false, false, false, false, false, { e: true }), null);
  assert.equal(facts[board.target.cell], -1);
  return {
    N, n: N * N, rows: board.rows.slice(), e: board.e === true,
    clues, facts, adj: Core.buildAdj(N), target: { ...board.target }, version: 2,
  };
}

function inputFor(board) {
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    e: true,
    evidence: (board.clues || []).map(clue => ({
      kind: 'clue', cell: clue.cell, value: clue.value, e: true,
    })),
    target: { ...board.target },
  };
}

// Used by check_pattern.js as well. The default production entry discovers
// the certificate; no fixture-selected operator, ray or claim is injected.
function find(ctx, initial, target) {
  const input = {
    N: ctx.N, rows: ctx.rows.slice(), e: true,
    evidence: (ctx.clues || []).map(clue => ({
      kind: 'clue', cell: clue.cell, value: clue.value, e: true,
    })),
    target: { ...target },
  };
  const result = Prover.proveHint(input, {});
  return result.ok && result.proof.root?.direct ? result.proof.root : null;
}

// Independent complete-board oracle for the single authorized clue. Only ray
// cells affect an [E] reading, and non-ray unknowns may be chosen safe.
function models(ctx) {
  const clue = ctx.clues[0], cells = Eye.rays(ctx.N, clue.cell).flat();
  const unknown = cells.filter(c => ctx.facts[c] === -1), out = [];
  for (let mask = 0; mask < 2 ** unknown.length; mask++) {
    const board = Uint8Array.from(ctx.facts, v => Number(v === 1));
    unknown.forEach((cell, i) => { board[cell] = (mask >> i) & 1; });
    if (Eye.clue(board, ctx.N, clue.cell) === clue.value) out.push(board);
  }
  return out;
}

function proveDefault(board) {
  const input = inputFor(board);
  const result = Prover.proveHint(input, {});
  assert.equal(result.ok, true, '默认 proveHint 未找到证书：' + result.error);
  assert.equal(result.proof.mode, 'direct');
  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, '公共 verifyProof 拒绝证书：' +
    (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert.equal(trace.assumptions.length, 0);
  assert(trace.steps.every(entry => !entry.children.length));
  return { input, result, checked, trace };
}

function checkCard(name, ctx, trace, entry, fixture) {
  const rendered = View.render({ ...ctx, root: entry.node }, trace);
  assert.equal(rendered.cards.length, 1);
  const built = rendered.items[0], card = built.card, info = built.analysis;
  assert.deepEqual(card.after, entry.after);
  assert.deepEqual(info.conclusions, fixture.expected.map(cell => ({ cell, val: 1 })));
  assert.equal(card.opts.letters.get(ctx.target.cell), 'A');
  assert.equal(card.opts.clueBadges.get(ctx.clues[0].cell), '①');
  for (const cell of fixture.expected) assert.equal(card.opts.regionColors.get(cell), 'blue');
  assert.deepEqual(card.references.clues, [ctx.clues[0].cell]);
  assert.equal(plain(card.title), 'A是雷');
  assert.doesNotMatch(rendered.text,
    /名额|容量|份雷计数|联立|枚举|假设|反证|分类|undefined|NaN|\u0001|\u0002/);
  assert.doesNotMatch(rendered.html,
    /名额|容量|份雷计数|联立|枚举|假设|反证|分类|undefined|NaN|\u0001|\u0002/);
  assert.match(rendered.text, /\[E\] 数字含线索格自己/);
  assert.match(rendered.text, /线索 ①的读数是/);
  assert.match(rendered.text, /视线只能在A停下，A是雷/);
  const noticeAt = rendered.text.indexOf('最多只能看');
  const passAt = rendered.text.indexOf('视线越过A');
  assert(noticeAt >= 0 && passAt > noticeAt,
    '图卡应先确定视线最多能到哪，再说明视线只能在未定格停下');
  for (const line of fixture.cardLines) assert(rendered.text.includes(line),
    `${name} 图卡应包含：${line}`);

  const forged = structuredClone(entry);
  forged.step = structuredClone(entry.step);
  forged.step.args.clue.value++;
  assert.throws(() => View.render({ ...ctx, root: entry.node }, [forged]),
    /E 极值图卡/);
}

function checkRemovals(ctx, board, proof, step, fixture) {
  for (const removal of fixture.removals) {
    const changed = structuredClone(board);
    removal.change(changed);
    const changedCtx = context(changed);
    const snap = { st: changedCtx.facts, facts: [], scope: 'root', version: 2 };
    assert.equal(Extreme.check(changedCtx, snap, {
      step, claims: step.claims, premises: [],
    }), false, removal.message + '：新 checker 必须拒绝旧声明');
    const changedProof = {
      ...proof,
      rows: changed.rows.slice(),
      facts: Array.from(Core.parseRows(ctx.N, changed.rows)),
    };
    const rejected = Prover.verifyProof(changedProof);
    assert.equal(rejected.ok, false,
      removal.message + '：公共 verifyProof 必须拒绝旧证书');
    const rerun = Prover.proveHint({ ...inputFor(changed) }, {});
    assert.equal(rerun.ok, false,
      removal.message + '：默认 proveHint 不应仍推出原结论');
    const opposite = models(changedCtx)
      .some(model => model[ctx.target.cell] === 1 - ctx.target.value);
    assert(opposite, removal.message + '：应存在目标相反的完整读数布局');
  }
}

function checkSample(name, fixture) {
  const board = fixture.board, ctx = context(board);
  assert.equal(ctx.clues.length, 1, '样例只授权一条线索');
  assert.deepEqual(ctx.clues[0], fixture.clue);
  const { input, result, trace } = proveDefault(board);
  assert.equal(input.evidence.length, 1);
  assert.deepEqual(result.proof.clues, [fixture.clue],
    '证明上下文只能带授权线索，其他盘面数字只作已知安全格');

  const used = Certificate.directGoalSteps(trace, ctx.target);
  assert.equal(used.length, 1);
  const entry = used[0], step = entry.step;
  assert.equal(step.op, fixture.op);
  assert.equal(step.op, Extreme.OP_END_MINE);
  assert.equal(step.premises.length, 0);
  assert.deepEqual(step.args, { clue: fixture.clue });
  assert.deepEqual(step.claims.map(claim => claim.prop.body),
    fixture.expected.map(cell => ({ cell, val: 1 })));

  const snap = { st: ctx.facts, facts: [], scope: 'root', version: 2 };
  const info = Extreme.analyze(ctx, snap, ctx.clues[0]);
  assert(info, '独立分析应接受授权线索');
  assert.equal(info.minimum, fixture.minimum);
  assert.equal(info.maximum, fixture.maximum);
  assert.equal(info.delta, fixture.delta);
  assert.deepEqual(info.mineCells, fixture.expected);
  assert.deepEqual(info.directions.map(d => d.knownSafe.length), fixture.prefixes);
  assert.deepEqual(info.directions.map(d => d.gapSafe.length), fixture.gaps);
  assert.deepEqual(info.directions.map(d => d.gapMine), fixture.gapMine);
  assert.deepEqual(info.directions.map(d => d.limit), fixture.limits);
  assert(Extreme.check(ctx, snap, { step, claims: step.claims, premises: [] }),
    '原始前提应通过公开 checker');

  const boards = models(ctx);
  assert(boards.length > 0, '原盘至少存在一种完整雷布局');
  for (const model of boards) {
    assert.equal(model[ctx.target.cell], ctx.target.value,
      '完整布局核对：原盘所有模型都应满足目标结论');
    for (const claim of step.claims)
      assert.equal(model[claim.prop.body.cell], claim.prop.body.val);
  }
  for (const read of fixture.reads) {
    assert(entry.reads.some(item => item.cell === read.cell && item.val === read.val),
      `${name} 应读取格 ${read.cell} 的已知值 ${read.val}`);
  }
  assert(entry.reads.every(item => item.val === -1 || item.val === 0 || item.val === 1),
    '读取记录不能带上其他数字的读数');
  checkCard(name, ctx, trace, entry, fixture);

  if (fixture.otherDigits) {
    const changed = structuredClone(board);
    fixture.otherDigits(changed);
    const other = proveDefault(changed);
    const otherUsed = Certificate.directGoalSteps(other.trace, ctx.target);
    assert.equal(otherUsed.length, 1);
    assert.deepEqual(otherUsed[0].step.claims.map(claim => claim.prop.body),
      fixture.expected.map(cell => ({ cell, val: 1 })),
      '其他数字改值后仍只按已知安全格处理，结论与声明不变');
    assert.deepEqual(other.result.proof.clues, [fixture.clue]);
  }

  checkRemovals(ctx, board, result.proof, step, fixture);
  console.log(`PASS ${name} · 默认 proveHint / 公共 verifyProof · ` +
    `${step.op} · ${boards.length} 种完整布局核对 · 移除关键已知空拒绝旧证书 · 图卡通过`);
  return { name, board, ctx, result, checked: { trace }, trace };
}

function checkOldDefaults() {
  // The old minimum original and promoted cases still use OP_END_MINE.
  for (const name of ['e-extreme-min-original', 'e-extreme-min-promoted']) {
    const pattern = require('./' + name);
    const ctx = context(pattern.board);
    const { result, trace } = proveDefault(pattern.board);
    assert.equal(result.ok, true);
    const used = Certificate.directGoalSteps(trace, ctx.target);
    assert.equal(used.length, 1);
    assert.equal(used[0].step.op, Extreme.OP_END_MINE);
    assert.deepEqual(used[0].step.claims.map(claim => claim.prop.body.cell), pattern.expected);
  }
  // In the default registry the old maximum cases are settled by the prefix
  // atom, and must keep the exact same forced-safe cells.
  for (const name of ['e-extreme-max-original', 'e-extreme-max-promoted']) {
    const pattern = require('./' + name);
    const { result, trace } = proveDefault(pattern.board);
    assert.equal(result.ok, true);
    const used = Certificate.directGoalSteps(trace, pattern.board.target);
    assert.equal(used.length, 1);
    assert.equal(used[0].step.op, Prefix.OP_PREFIX_SAFE);
    assert.deepEqual(used[0].step.claims.map(claim => claim.prop.body),
      pattern.expected.map(cell => ({ cell, val: 0 })));
  }
  console.log('PASS 旧 min/max 原例与推广 · 默认 proveHint / verifyProof 保持原结论');
}

function exportHtml(results, outputPath) {
  const cards = results.map(item => {
    const proof = { ...item.ctx, mode: 'direct', root: item.result.proof.root };
    return View.render(proof, item.trace).html;
  }).join('\n');
  const app = fs.readFileSync(path.join(__dirname, '..', 'index.html'), 'utf8');
  const css = [...app.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style>/g)]
    .map(match => match[1]).join('\n');
  assert(css.length, '未找到现有网页样式');
  const html = `<!DOCTYPE html>
<html lang="zh-CN" data-theme="dark">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>E 视线末格缺口证明</title>
<style>${css}</style>
<body><main class="wrap" style="max-width:760px">
<h1>E 视线末格缺口证明</h1>
<p>两个样例均由默认 proveHint 自动找到证书，经公共 verifyProof 重放，并使用当前 E 图卡模块渲染。</p>
${cards}
</main></body></html>
`;
  fs.mkdirSync(path.dirname(outputPath), { recursive: true });
  fs.writeFileSync(outputPath, html, 'utf8');
  console.log(`HTML ${outputPath}`);
  return outputPath;
}

function generalChecks(results) {
  const [original, promoted] = results;
  assert.equal(original.ctx.facts[12], 0, '原例格 12 是已知空');
  assert.equal(original.ctx.target.cell, 11);
  assert.equal(original.ctx.facts[11], -1);
  assert.equal(promoted.ctx.facts[1], 0);
  assert.equal(promoted.ctx.facts[3], 0);
  assert.equal(promoted.ctx.facts[4], 0);
  assert.equal(promoted.ctx.target.cell, 2);
  const origInfo = Extreme.analyze(original.ctx,
    { st: original.ctx.facts }, original.ctx.clues[0]);
  assert.equal(origInfo.directions[3].end, 11);
  assert.deepEqual(origInfo.directions[3].gapSafe, [12]);
  assert.equal(origInfo.directions[3].limit, 1);
  const promInfo = Extreme.analyze(promoted.ctx,
    { st: promoted.ctx.facts }, promoted.ctx.clues[0]);
  assert.equal(promInfo.directions[3].end, 2);
  assert.deepEqual(promInfo.directions[3].gapSafe, [3, 4]);
  assert.equal(promInfo.directions[3].limit, 3);
  assert.equal(promInfo.clue.value, 4);
  assert(promInfo.clue.value > promInfo.minimum,
    '推广例必须超出旧极小饱和区间');

  // The UMD browser globals remain the same modules.
  const sandbox = { HintEyeCore: Eye, HintProofView: require('../proof_view') };
  sandbox.self = sandbox;
  for (const file of ['proof_eye_extreme.js', 'proof_eye_extreme_view.js'])
    vm.runInNewContext(fs.readFileSync(path.join(__dirname, '..', file), 'utf8'), sandbox);
  assert.equal(sandbox.HintProofEyeExtreme.OP_END_MINE, Extreme.OP_END_MINE);
  assert.equal(sandbox.HintProofEyeExtremeView.handles(Extreme.OP_END_MINE), true);
}

function run(options = {}) {
  // Preserve and re-run the old minimum/maximum original and promoted
  // guarantees, including the old OP_FILL_SAFE custom-registry coverage.
  require('./e-extreme-support').run();
  checkOldDefaults();
  const results = names.map(name => checkSample(name, require('./' + name)));
  generalChecks(results);
  console.log('PASS E 末格缺口 · 默认 proveHint / 公共 verifyProof / 图卡 / 旧例边界');
  if (options.html) exportHtml(results, path.resolve(options.html));
  return results;
}

module.exports = { context, inputFor, find, models, proveDefault, run, exportHtml };

if (require.main === module) {
  const args = process.argv.slice(2);
  assert(args.length === 0 || args.length === 2 && args[0] === '--html',
    '用法 node hint-tool/pattern_cases/e-end-gap-support.js [--html 外部HTML路径]');
  run({ html: args[1] });
}
