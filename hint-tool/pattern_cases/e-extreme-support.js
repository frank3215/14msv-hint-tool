'use strict';
// Custom registry research acceptance. The default E proof entry is not used.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Cases = require('../proof_cases');
const Eye = require('../eye_core');
const Extreme = require('../proof_eye_extreme');
const View = require('../proof_eye_extreme_view');
// Parent integration may already register these atoms in the default registry.
// Keep the custom search lane, adding only operators that are still missing.
const missing = Object.fromEntries(Object.entries(Extreme.operators)
  .filter(([name]) => !Composition.registry.operators[name]));
const registry = Object.keys(missing).length
  ? Composition.createRegistry({ operators: missing }) : Composition.registry;
const runtime = Certificate.createRuntime(registry);
const SEARCH_WORK = 2000, SEARCH_CHECKS = 256, SEARCH_STATES = 16;
function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows));
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, board.clues, false, false), null);
  assert(Core.validTarget(board.target, N * N));
  assert.equal(facts[board.target.cell], -1);
  return { ...structuredClone(board), N, n: N * N, version: 2, facts,
    adj: Core.buildAdj(N) };
}
// Same production generator for all boards. No fixture-selected clue, segment
// or claims is supplied. Adapt its proposals to the public search handle.
function generateOperators(ctx, state, objective, session) {
  const iterator = Extreme.generate(ctx, State.snapshot(state));
  const record = session.register({ type: 'e-visible-extremes', clueWork: Extreme.CLUE_WORK });
  let closed = false;
  return {
    close(reason = 'consumer-close') {
      if (closed) return;
      closed = true; iterator.return?.(); record.stopReason = reason;
    },
    advance(slice) {
      if (closed) return { status: 'done' };
      if (!session.take(1, 0, slice)) return { status: 'paused' };
      const next = iterator.next();
      if (next.done) {
        record.exhausted = true; this.close('done'); return { status: 'done' };
      }
      return { status: 'candidate', candidate: {
        steps: [next.value], provider: 'composition', variant: next.value.op,
      } };
    },
  };
}
// Shared ordinary-number conflict readers have not been connected to E.
// This custom direct research lane has no conflict theorem or branching.
function createConflictHandle(ctx, state, session) {
  const record = session.register({ type: 'e-extreme-no-conflicts' });
  record.exhausted = true;
  return { advance: () => ({ status: 'done' }), close() {} };
}
function find(board) {
  const ctx = context(board);
  const found = Cases.generateProof(ctx, ctx.facts, ctx.target, {
    avoidRefutation: true, maxDepth: 0, propagationWork: 0,
    work: SEARCH_WORK, checks: SEARCH_CHECKS, maxStates: SEARCH_STATES, ms: 1500,
  }, { ...runtime, generateOperators, createConflictHandle });
  assert.equal(found.status, 'proved', 'custom Cases 搜索没有找到 E 极值证书');
  const initial = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const replay = runtime.replayNode(ctx, found.node, initial,
    { type: 'goal', target: ctx.target }, []);
  assert.equal(replay.status, 'proved', replay.error);
  assert.equal(replay.trace.assumptions.length, 0);
  assert(replay.trace.steps.every(e => !e.children.length));
  const proof = { ...ctx, mode: 'direct', root: found.node };
  return { ctx, found, replay, proof };
}
// Independent complete-board oracle used only in tests. Only ray cells can
// affect the count, so non-ray unknowns may be set safe in these witnesses.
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
function rejection(ctx, step) {
  return !runtime.inspectOperator(ctx, State.createState(ctx, ctx.facts), step);
}
function test(name, fixture) {
  const result = find(fixture.board);
  const { ctx, found, replay, proof } = result;
  const used = runtime.directGoalSteps(replay.trace, ctx.target);
  assert.equal(used.length, 1);
  const entry = used[0], step = entry.step;
  assert.equal(step.op, fixture.op);
  assert.deepEqual(step.claims.map(c => c.prop.body.cell), fixture.expected);
  assert.equal(step.premises.length, 0);
  assert(found.node.steps.every(s => Extreme.handles(s.op)));
  const boards = models(ctx);
  assert(boards.length > 0);
  for (const board of boards)
    for (const c of step.claims) assert.equal(board[c.prop.body.cell], c.prop.body.val);

  const changed = structuredClone(fixture.board);
  fixture.reject(changed);
  const other = context(changed);
  assert(rejection(other, step), '去掉关键前提后仍接受旧声明');
  if (fixture.witness) {
    assert(models(other).some(board => board[ctx.target.cell] !== ctx.target.value),
      '改变前提后没有目标相反的实际雷布局');
  }
  assert(rejection({ ...ctx, e: false }, step));
  assert(rejection({ ...ctx, clues: [] }, step));
  const mismatched = structuredClone(step);
  mismatched.args.clue.value++;
  assert(rejection(ctx, mismatched));
  const extra = structuredClone(step);
  extra.args.otherClue = { cell: ctx.target.cell, value: 0 };
  assert(rejection(ctx, extra));
  const opposite = structuredClone(step);
  opposite.claims[0].prop.body.val = 1 - opposite.claims[0].prop.body.val;
  assert(rejection(ctx, opposite));
  const illegal = structuredClone(step);
  illegal.claims[0].prop.body.cell = step.args.clue.cell;
  assert(rejection(ctx, illegal));
  const outside = structuredClone(step);
  outside.claims[0].prop.body.cell = ctx.n - 1;
  assert(rejection(ctx, outside), '不能把射线外或雷之后的格声明为结论');
  const forgedGeometry = structuredClone(step);
  forgedGeometry.args.rays = [];
  assert(rejection(ctx, forgedGeometry));
  const count = structuredClone(step);
  count.claims[0].prop = { theory: 'count', body: { cells: fixture.expected, side: 'exact', value: 0 } };
  assert(rejection(ctx, count));
  const duplicate = structuredClone(step);
  duplicate.claims[1].prop.body = { ...duplicate.claims[0].prop.body };
  assert(rejection(ctx, duplicate));
  const subset = structuredClone(step);
  subset.claims = [subset.claims.find(c => c.prop.body.cell === ctx.target.cell)];
  subset.claims[0].id = 1;
  assert(runtime.inspectOperator(ctx, State.createState(ctx, ctx.facts), subset),
    '合法的目标子集应当被接受');
  const fakeAdj = { ...ctx, adj: Array.from({ length: ctx.n }, () => []) };
  const effect = runtime.inspectOperator(fakeAdj, State.createState(fakeAdj, fakeAdj.facts), step);
  assert(effect, '不能依赖 ctx.adj 代替四射线');
  const totalCtx = { ...ctx, total: 0 };
  assert(runtime.inspectOperator(totalCtx, State.createState(totalCtx, totalCtx.facts), step),
    '不读取全盘总雷数');

  const rendered = View.render(proof, replay.trace);
  assert.equal(rendered.cards.length, 1);
  const card = rendered.cards[0];
  assert.deepEqual(card.after, entry.after);
  assert(card.opts.letters.has(ctx.target.cell));
  assert(card.opts.clueBadges.has(step.args.clue.cell));
  assert(card.references.clues.every(c => c === step.args.clue.cell));
  for (const cell of fixture.expected) assert(card.opts.regionColors.has(cell));
  assert.match(card.title, fixture.op === Extreme.OP_END_MINE ? /全是雷/ : /全为空/);
  assert.doesNotMatch(rendered.text, /名额|容量|份雷计数|联立|枚举|假设|反证/);
  assert.doesNotMatch(rendered.html, /名额|容量|份雷计数|联立|枚举|假设|反证/);
  assert.doesNotMatch(rendered.text, /(?:蓝|橙|紫)区中的\s*(?:绿框\s*)?[A-Z]/);
  const info = rendered.items[0].analysis;
  const namedFlags = info.directions.map(d =>
    step.op === Extreme.OP_END_MINE ? d.end : d.flag)
    .filter(cell => cell !== null && entry.before[cell] === 1);
  assert.deepEqual([...card.opts.letters.keys()].sort((a, b) => a - b),
    [...new Set([ctx.target.cell, ...namedFlags])].sort((a, b) => a - b),
    '只给目标和需要说明的已知雷标字母');
  assert(card.references.groups.every(group =>
    group.length === fixture.expected.length && fixture.expected.every(cell => group.includes(cell))),
    '方向与已知空格用格数定位，不展开组内字母');
  for (const cell of fixture.expected) assert.equal(card.opts.regionColors.get(cell), 'blue');
  if (name === 'e-extreme-min-promoted') {
    assert.match(rendered.text, /上方紧接数字的 1 格已知为空，下一格未定/);
    assert.match(rendered.text, /下方紧接数字的 1 格已知为空，下一格未定/);
  }
  if (name === 'e-extreme-max-promoted') {
    assert.match(rendered.text, /下方到盘边共 3 格/);
    assert.match(rendered.text, /右方到已知雷B之前共 1 格/);
    assert.equal(card.opts.letters.get(ctx.target.cell), 'A');
    assert.equal(card.opts.letters.get(2), 'B');
  }
  assert.match(rendered.text, /线索 ①/);
  const forged = structuredClone(entry);
  forged.step = mismatched;
  assert.throws(() => View.render(proof, forged), /E 极值图卡/);
  const badAfter = structuredClone(entry);
  badAfter.after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => View.render(proof, badAfter), /E 极值图卡/);
  console.log(`PASS ${name} · ${step.op} · ${boards.length} 种实际雷布局核对 · 关键前提移除后拒绝 · 图卡通过`);
  return result;
}
function generalChecks(results) {
  const min = results[1], max = results[3];
  const a = min.replay.trace.steps[0], b = max.replay.trace.steps[0];
  assert(a.reads.some(r => r.cell === 7 && r.val === 0));
  assert(a.reads.some(r => r.cell === 17 && r.val === 0));
  assert.equal(Math.abs(min.ctx.target.cell % 5 - 12 % 5) +
    Math.abs(Math.floor(min.ctx.target.cell / 5) - 2), 2);
  const minInfo = Extreme.analyze(min.ctx, { st: min.ctx.facts }, min.ctx.clues[0]);
  assert.equal(minInfo.minimum, 3);
  assert(b.reads.some(r => r.cell === 2 && r.val === 1));
  assert(!b.reads.some(r => r.cell === 3), '第一已知雷之后不应被读取');
  const maxInfo = Extreme.analyze(max.ctx, { st: max.ctx.facts }, max.ctx.clues[0]);
  assert.equal(maxInfo.maximum, 5);
  const minChanged = structuredClone(min.ctx);
  minChanged.rows[0] = '..F..';
  // Targets are no longer all unknown when the first one is already flagged.
  minChanged.facts[2] = 1;
  const rerun = [...Extreme.generate(minChanged, { st: minChanged.facts, facts: [], scope: 'root' })];
  assert.deepEqual(rerun[0].claims.map(c => c.prop.body.cell), [11, 13, 22]);
  assert(rejection(minChanged, a.step), '不能重复声明已经确定的格');
  // Two extra visible numbers have the same known-safe state. Their readings
  // are not authorized and cannot affect the theorem or its reads.
  const otherNumbers = structuredClone(min.ctx);
  otherNumbers.rows[1] = '..8..'; otherNumbers.rows[3] = '..2..';
  assert(runtime.inspectOperator(otherNumbers, State.createState(otherNumbers, otherNumbers.facts), a.step));
  // Already fully known, and the N=1 case, produce no new claims.
  for (const board of [
    { rows: ['1'], e: true, clues: [{ cell: 0, value: 1 }] },
    { rows: ['FFF', 'F1F', 'FFF'], e: true, clues: [{ cell: 4, value: 1 }] },
    { rows: ['5??', '???', '???'], e: true, clues: [{ cell: 0, value: 5 }] },
  ]) {
    const N = board.rows.length, facts = Array.from(Core.parseRows(N, board.rows));
    assert.deepEqual([...Extreme.generate({ ...board, N }, { st: facts, facts: [], scope: 'root' })], []);
  }
  // The theorem itself covers values above 8. Only shared proof context
  // validation remains limited; pure module acceptance has no such ceiling.
  const N = 7, st = new Int8Array(N * N).fill(-1); st[0] = 0;
  const large = { N, e: true, clues: [{ cell: 0, value: 13 }] };
  const snap = { st, facts: [], scope: 'root', version: 2 };
  const largeSteps = [...Extreme.generate(large, snap)];
  assert.equal(largeSteps.length, 1);
  assert.equal(largeSteps[0].claims.length, 12);
  assert(Extreme.check(large, snap, { step: largeSteps[0], claims: largeSteps[0].claims, premises: [] }));
  for (const invalid of [
    { ...large, N: 0 }, { ...large, clues: [{ cell: 0, value: 14 }] },
    { ...large, clues: [{ cell: 0, value: 13 }, { cell: 0, value: 13 }] },
  ]) assert.deepEqual([...Extreme.generate(invalid, snap)], []);
  // UMD modules are usable without loading or changing the shared registry.
  const sandbox = { HintEyeCore: Eye, HintProofView: require('../proof_view') };
  sandbox.self = sandbox;
  for (const file of ['proof_eye_extreme.js', 'proof_eye_extreme_view.js'])
    vm.runInNewContext(fs.readFileSync(path.join(__dirname, '..', file), 'utf8'), sandbox);
  assert.equal(sandbox.HintProofEyeExtreme.OP_END_MINE, Extreme.OP_END_MINE);
  assert.equal(sandbox.HintProofEyeExtremeView.handles(Extreme.OP_FILL_SAFE), true);
}
function exportPromoted(result, outputPath) {
  const rendered = View.render(result.proof, result.replay.trace);
  const app = fs.readFileSync(path.join(__dirname, '..', 'index.html'), 'utf8');
  const css = [...app.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style>/g)]
    .map(match => match[1]).join('\n');
  assert(css.length, '未找到现有网页样式');
  const html = `<!DOCTYPE html>
<html lang="zh-CN" data-theme="dark">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>E 最大值推广证明</title>
<style>${css}</style>
<body><main class="wrap" style="max-width:760px">
<h1>E 最大值推广证明</h1>
<p>由 custom Cases 搜索得到证书并经公共 replayNode 重放，使用当前 E 图卡模块生成。</p>
${rendered.html}
</main></body></html>
`;
  fs.mkdirSync(path.dirname(outputPath), { recursive: true });
  fs.writeFileSync(outputPath, html, 'utf8');
  console.log(`HTML ${outputPath}`);
  return outputPath;
}
function run(options = {}) {
  const names = ['e-extreme-min-original', 'e-extreme-min-promoted',
    'e-extreme-max-original', 'e-extreme-max-promoted'];
  const results = names.map(name => test(name, require('./' + name)));
  generalChecks(results);
  console.log('PASS E custom registry / Cases.generateProof / public replayNode · 本命令只验 custom 入口');
  if (options.html) exportPromoted(results[3], path.resolve(options.html));
  return results;
}
module.exports = { registry, runtime, context, generateOperators, find, run, exportPromoted };
if (require.main === module) {
  const args = process.argv.slice(2);
  assert(args.length === 0 || args.length === 2 && args[0] === '--html',
    '用法 node hint-tool/pattern_cases/e-extreme-support.js [--html 外部HTML路径]');
  run({ html: args[1] });
}
