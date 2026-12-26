'use strict';
// Shared production-search and strict-reader checks for the two real C5
// ordinary-source failures in the frozen 5fd42c8 cohort.
const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Certificate = require('../proof_certificate');
const Prover = require('../prover');
const Reach = require('../proof_conn_reach_group');
const View = require('../proof_conn_reach_group_view');

const opener = /名额|容量|份雷|联立|反证|分类|假设| = |≥|≤|undefined|NaN|\u0001|\u0002/;
const plain = value => String(value).replace(/<[^>]*>/g, '');
const nameOf = step => step.op || step.rule?.type;

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows));
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert(Core.validTarget(board.target, N * N));
  assert.equal(facts[board.target.cell], Core.UNK);
  const evidence = structuredClone(board.evidence || []);
  const clues = evidence.filter(item => item.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  assert.deepEqual(clues, board.clues);
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues,
    false, false, false), null);
  const totals = evidence.filter(item => item.kind === 'total');
  assert(totals.length <= 1);
  const total = totals.length ? totals[0].value : null;
  assert.equal(board.total ?? null, total);
  const conn = evidence.filter(item => item.kind === 'conn').length === 1;
  assert.equal(board.conn === true, conn);
  for (const item of evidence)
    assert(['clue', 'conn', 'total'].includes(item.kind));
  return {
    N, n: N * N, rows: board.rows.slice(), facts, clues, evidence,
    conn, total, target: { ...board.target }, version: 2,
  };
}

function checkFixture(board) {
  const ctx = context(board);
  assert.equal(ctx.total, null, 'C5 普通 source 样例没有总雷数证据');
  assert(Array.isArray(board.fullMines) && board.fullMines.length > 0);
  const mines = new Set(board.fullMines);
  assert.equal(mines.size, board.fullMines.length);
  assert(!mines.has(ctx.target.cell));
  const adj = Core.buildAdj(ctx.N);
  for (let cell = 0; cell < ctx.n; cell++) {
    const ch = ctx.rows[Math.floor(cell / ctx.N)][cell % ctx.N];
    if (ch === 'F') assert(mines.has(cell), '完整布局遗漏已知旗 ' + cell);
    if (/^[0-8?]$/.test(ch))
      assert(!mines.has(cell), '完整布局把已知安全格设成雷 ' + cell);
    if (/^[0-8]$/.test(ch))
      assert.equal(adj[cell].filter(other => mines.has(other)).length, Number(ch),
        '完整布局与盘面数字不符：' + cell);
  }
  const first = board.fullMines[0];
  const seen = new Set([first]), queue = [first];
  for (let at = 0; at < queue.length; at++)
    for (const next of adj[queue[at]])
      if (mines.has(next) && !seen.has(next)) {
        seen.add(next);
        queue.push(next);
      }
  assert.equal(seen.size, mines.size, '完整布局的雷必须在 [C] 下连成一片');
  return ctx;
}

function search(ctx) {
  const input = {
    N: ctx.N, rows: ctx.rows.slice(), target: { ...ctx.target },
    evidence: structuredClone(ctx.evidence),
  };
  assert(!Object.hasOwn(input, 'total'));
  const found = Prover.proveHint(input);
  assert(found.ok, found.error || '默认 Prover.proveHint 未完成目标');
  return found.proof;
}

function assertGroupVisual(card, cells, label) {
  if (!cells.length) return;
  if (cells.length === 1) {
    assert(card.opts.letters.has(cells[0]), label + '单格缺少字母');
    return;
  }
  assert(cells.every(cell => card.opts.regionColors.has(cell)),
    label + '多格区域没有完整着色');
}

function verifyFound(ctx, proof, fixture) {
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.conn, true);
  assert.equal(proof.total, null, '实际证明不得偷带总雷数');
  assert.deepEqual(proof.clues, ctx.clues);
  assert.deepEqual(proof.target, ctx.target);
  assert.deepEqual(proof.rows, ctx.rows);
  assert.deepEqual(proof.root.steps.map(nameOf),
    ['source', Reach.OPERATOR]);

  const checked = Certificate.verifyProof(structuredClone(proof));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.steps.length, 2);
  assert.equal(checked.trace.assumptions.length, 0);
  assert.deepEqual(Certificate.directGoalSteps(checked.trace, ctx.target)
    .map(entry => entry.index), [0, 1]);

  const publicText = Prover.renderProofText(structuredClone(proof));
  const publicHtml = Prover.renderProofHtml(structuredClone(proof));
  const rendered = View.renderTrace(proof, checked.trace);
  assert.equal(rendered.items.length, 2);
  assert.deepEqual(rendered.items.map(item => item.kind), ['count', 'connector']);
  const count = rendered.items[0], link = rendered.items[1];
  for (const item of rendered.items) {
    assert.equal(item.card.scope, 'root');
    assert.equal(item.card.role, 'step');
    assert.deepEqual(item.card.before, item.entry.before);
  }
  assert.deepEqual(count.card.after, count.entry.before);
  assert.deepEqual(link.card.after, checked.trace.after);

  const countTitle = plain(count.card.title);
  assert.equal(countTitle, fixture.board.expectedCountTitle);
  assert.match(countTitle, /恰有一|恰有两/);
  const targetLetter = link.card.opts.letters.get(ctx.target.cell);
  assert(targetLetter);
  assert.equal(plain(link.card.title), targetLetter + '为空');
  assert(publicText.includes('第 1 步：' + countTitle));
  assert(publicText.includes('第 2 步：' + targetLetter + '为空'));
  assert(rendered.text.includes(countTitle));
  assert(rendered.text.includes(targetLetter + '为空'));

  const clueCell = ctx.clues[0].cell;
  assert(count.card.opts.clueBadges.has(clueCell), '来源卡缺少线索序号');
  assert(count.card.references.clues.includes(clueCell));
  assert(publicHtml.includes('①'), '公共 HTML 缺少线索序号');
  assert(count.analysis.outer.cells.length > 1);
  assert(count.analysis.outer.cells.every(cell =>
    count.card.opts.regionColors.has(cell)));
  for (const block of link.analysis.blocks)
    assertGroupVisual(link.card, block, '已知雷放宽块');
  if (link.analysis.otherAllowance >= 1)
    for (const group of [link.analysis.near, link.analysis.common])
      assertGroupVisual(link.card, group, '连接交集格组');

  const expected = fixture.board.expectedConnectorAnalysis;
  assert.deepEqual(link.analysis.near, expected.near);
  assert.deepEqual(link.analysis.common, expected.common);
  assert.deepEqual(link.analysis.connectors, []);

  assert(publicHtml.includes('class="pfig"'));
  assert(publicHtml.includes('data-proof-number="1"'));
  assert(publicHtml.includes('data-proof-number="2"'));
  assert(publicHtml.includes(`data-proof-title="${countTitle}"`));
  assert(publicHtml.includes(`data-proof-title="${targetLetter}为空"`));
  if (link.analysis.otherAllowance >= 1)
    assert(publicHtml.includes('proof-wiki.html#c-single-connector'));

  const visible = [rendered.text, rendered.html, publicText, publicHtml]
    .map(plain).join('\n');
  assert(!opener.test(visible), '图卡正文含抽象术语或未替换标记');
  assert(!/盘面共有|总雷数/.test(visible), '无总雷数样例不得写出总数');
  assert(!/另一颗是|逐一|每一种|枚举/.test(visible));
  assert(rendered.text.includes('[C] 要求所有雷连成一片'));
  if (link.analysis.otherAllowance === 0) {
    assert(rendered.text.includes('各片中的已知雷都必须接入同一片雷区'),
      '通用 otherAllowance0 正文应明确 [C] 的连接事实');
    assert(rendered.text.includes(`${targetLetter}在该格组外没有可通行邻格`),
      '正文应说明目标在格组外没有可通行邻格');
    assert(rendered.text.includes(
      `放不下第二颗同组雷把${targetLetter}接进雷区`),
      '正文应给出组内至多一颗雷的直接连接条件');
    assert(rendered.text.includes(
      `${targetLetter}不挨任何已有雷，所以${targetLetter}必为空`),
      '正文应直接推出目标为空');
    assert(!rendered.text.includes(
      `除${targetLetter}外没有同组雷格能把${targetLetter}接到全部已知雷`),
      '正文不得恢复旧冗余句');
  } else {
    assert(/暂时允许.*都能经过/.test(rendered.text));
    assert(/没有共同格/.test(rendered.text));
  }
  return { checked, rendered, publicText, publicHtml };
}

function strictRejections(ctx, proof, checked) {
  const trace = checked.trace;
  assert.throws(() => View.renderTrace(proof, [trace.steps.at(-1)]),
    /传入步骤不是公共完整重放/);

  const forgedTrace = structuredClone(trace);
  forgedTrace.steps[0].step.bound.value += 1;
  assert.throws(() => View.renderTrace(proof, forgedTrace),
    /传入轨迹不是公共完整重放/);

  const badProof = structuredClone(proof);
  badProof.root.steps[0].bound.value += 1;
  assert.throws(() => View.renderTrace(badProof, trace), /公共完整重放失败/,
    'View 必须自己重放证明，不能只相信传入的 trace');

  const spare = ctx.facts.findIndex((value, cell) =>
    value === Core.UNK && cell !== ctx.target.cell);
  const unsupported = structuredClone(proof);
  unsupported.root.steps.splice(1, 0, {
    kind: 'operator', op: 'count.source', args: {},
    premises: [{ kind: 'capacity', cells: [spare] }],
    claims: [{
      id: 1,
      prop: { theory: 'count', body: { cells: [spare], side: 'max', value: 1 } },
    }],
    children: [],
  });
  unsupported.root.steps[2].claims[0].id = 2;
  const checkedUnsupported = Certificate.verifyProof(structuredClone(unsupported));
  assert(checkedUnsupported.ok, checkedUnsupported.errors.join('；'));
  assert(!Certificate.directGoalSteps(checkedUnsupported.trace, ctx.target)
    .some(entry => entry.index === 1));
  assert.throws(() => View.renderTrace(unsupported, checkedUnsupported.trace),
    /来源只能是普通线索或总雷数/,
    '公共重放接受的额外、未用且不受支持的来源不得被忽略');

  const tail = structuredClone(proof);
  const bound = proof.root.steps[0].bound;
  tail.root.steps.push({
    kind: 'operator', op: 'count.source', args: {},
    premises: [{ kind: 'clue', cell: ctx.clues[0].cell }],
    claims: [{
      id: 2,
      prop: { theory: 'count', body: {
        cells: bound.cells.filter(cell => cell !== ctx.target.cell),
        side: 'exact', value: bound.value,
      } },
    }],
    children: [],
  });
  const checkedTail = Certificate.verifyProof(structuredClone(tail));
  assert(checkedTail.ok, checkedTail.errors.join('；'));
  assert.throws(() => View.renderTrace(tail, checkedTail.trace),
    /连接步骤必须唯一且位于完整轨迹末尾/,
    '目标之后多出的步骤必须被拒绝');

  const injected = structuredClone(trace);
  const later = ctx.facts.findIndex((value, cell) =>
    value === Core.UNK && cell !== ctx.target.cell);
  injected.steps.at(-1).before[later] = Core.MINE;
  injected.steps.at(-1).after[later] = Core.MINE;
  assert.throws(() => View.renderTrace(proof, injected),
    /传入轨迹不是公共完整重放/);
  const injectedSafe = structuredClone(trace);
  injectedSafe.steps.at(-1).before[later] = Core.SAFE;
  injectedSafe.steps.at(-1).after[later] = Core.SAFE;
  assert.throws(() => View.renderTrace(proof, injectedSafe),
    /传入轨迹不是公共完整重放/,
    '末步增加未经整条证书推出的空格也必须拒绝');
}

function find(ctx, initial, target) {
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(ctx.N, ctx.rows)));
  assert.deepEqual(target, ctx.target);
  const checkedCtx = checkFixture(ctx);
  const proof = search(checkedCtx);
  verifyFound(checkedCtx, proof, { board: ctx });
  return proof.root;
}

function runCase(name) {
  const fixture = require('./' + name + '.js');
  const ctx = checkFixture(fixture.board);
  const proof = search(ctx);
  const verified = verifyFound(ctx, proof, fixture);
  strictRejections(ctx, proof, verified.checked);
  return { ctx, proof, ...verified };
}

function main(names) {
  const selected = names.length ? names
    : ['c5-render-source-original', 'c5-render-source-promoted'];
  for (const name of selected) {
    const result = runCase(name);
    console.log('PASS ' + name + ' · 默认 Prover.proveHint · source → ' +
      Reach.OPERATOR + ' · 无总雷数 · 公共 HTML/text · ' +
      result.rendered.cards.length + ' 张图卡 · 严格完整 trace 拒绝项通过');
  }
}

module.exports = { find, search, context, runCase, run: main };
if (require.main === module) main(process.argv.slice(2));
