'use strict';

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');

const Core = require('../proof_core.js');
const State = require('../proof_state.js');
const Saturation = require('../proof_p_arc_saturation.js');
const Cards = require('../proof_p_arc_saturation_view.js');
const Prover = require('../prover.js');
const Audit = require('../scan_proof_audit.js');

const SOURCE_JSONL =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/supplemental-5439f06/P-5/hints.jsonl';
const EVIDENCE_SHA =
  '1a4e0549282281eb194c21672720e3e2e32d2dc56f6ce353c105ee33edb80691';

const plain = value => String(value).replace(/<[^>]*>/g, '');
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows), '盘面 rows 无效');
  assert(Core.validTarget(board.target, N * N), '目标格无效');
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert.equal(facts[board.target.cell], -1, '目标必须仍未翻开');
  return {
    N,
    n: N * N,
    rows: board.rows.slice(),
    p: board.p === true,
    clues: structuredClone(board.clues),
    facts,
    adj: Core.buildAdj(N),
    target: { ...board.target },
    version: 2,
  };
}

function publicInput(ctx, target) {
  assert.equal(ctx.p, true, '公开验收输入必须启用 [P]');
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: ctx.clues.map(clue => ({
      kind: 'clue',
      cell: clue.cell,
      value: clue.value,
      p: true,
    })),
    p: true,
  };
}

function publicProof(ctx, target) {
  const input = publicInput(ctx, target);
  const result = Prover.proveHint(input);
  assert.equal(result.ok, true, result.error || '默认 Prover.proveHint 未找到证明');
  assert.equal(result.proof?.mode, 'direct', '默认入口应返回直接证明');
  const checked = Prover.verifyProof(result.proof);
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  assert.equal(checked.trace.steps.length, 1, 'P 饱和证明应为一步');
  assert.equal(checked.trace.assumptions.length, 0);
  return { input, result, checked };
}

function find(ctx, initial, target) {
  assert(same(Array.from(initial), ctx.facts), '样例 finder 必须从盘面初始事实出发');
  return publicProof(ctx, target).result.proof.root;
}

function checkView(ctx, checked, fixture, label) {
  const atom = checked.trace.steps[0];
  const rendered = Cards.render(ctx, checked.trace);
  assert.equal(rendered.cards.length, 2, `${label} 应实际生成两张卡`);
  const card1 = rendered.cards[0];
  const card2 = rendered.cards[1];
  const title1 = plain(card1.title);
  const title2 = plain(card2.title);
  const text1 = plain(card1.text);
  const text2 = plain(card2.text);
  const info = rendered.items[0].analysis;

  const unknownNeeded = info.arcs.reduce((sum, arc) => sum + arc.maxGroups, 0);
  assert.equal(title1,
    `已知雷段已占 ${info.fixedRuns.length} 组，未知段必须形成 ${unknownNeeded} 组`);
  const mineLetters = info.conclusions.filter(item => item.val === 1)
    .map(item => card2.opts.letters.get(item.cell));
  const safeLetters = info.conclusions.filter(item => item.val === 0)
    .map(item => card2.opts.letters.get(item.cell));
  const expectedTitle2 = [
    mineLetters.length ? `${mineLetters.join('、')}是雷` : '',
    safeLetters.length ? `${safeLetters.join('、')}为空` : '',
  ].filter(Boolean).join('，');
  assert.equal(title2, expectedTitle2);
  assert.match(text1, /已知雷/);
  assert.match(text1, /固定形成 1 组雷/);
  assert.match(text1, /最多形成 \d+ 组雷/);
  assert(!/是雷|为空|雷、空、雷|这一关系的通用说明/.test(title1 + text1),
    `${label} 第一卡不能提前写出最终雷空或奇数弧交替`);
  assert(text2.startsWith('前一步已说明每个已知雷段固定形成一组，各未知段都必须达到自己的最多雷组数。'));
  assert.match(text2, /奇数长度段达到最多组数时/);
  assert.match(text2, /雷、空、雷/);
  assert.match(card2.text, /href="proof-wiki\.html#p-fixed-runs"/);
  const targetLetter = card2.opts.letters.get(ctx.target.cell);
  assert(text2.includes(`所以${targetLetter}${ctx.target.value ? '是雷' : '为空'}。`));
  if (info.arcs.some(arc => arc.length % 2 === 0))
    assert.match(text2, /偶数长度段/);

  assert.equal(info.fixedRuns.length, fixture.fixedRuns.length);
  assert.deepEqual(info.fixedRuns.map(run => run.cells), fixture.fixedRuns);
  assert.deepEqual(info.arcs.map(arc => arc.cells), fixture.arcs);
  assert.equal(info.totalMax, fixture.totalMax);
  assert.deepEqual(info.claims, fixture.expected);

  for (const card of [card1, card2]) {
    assert(card.opts.clueBadges.has(ctx.clues[0].cell));
    for (const arc of info.arcs) {
      assert(arc.cells.every(cell => card.opts.letters.has(cell)));
      if (arc.length > 1)
        assert(arc.cells.every(cell => card.opts.regionColors.has(cell)));
    }
    assert(plain(card.figureCaption).includes('已知雷'));
  }
  for (const run of info.fixedRuns) {
    if (run.cells.length === 1) {
      assert(card1.opts.letters.has(run.cells[0]), '单格已知雷应标出字母');
      continue;
    }
    const runColors = [card1, card2].map(card => {
      assert(!run.cells.some(cell => card.opts.letters.has(cell)),
        '多格已知雷段不应逐格标出字母');
      assert(run.cells.every(cell => card.opts.regionColors.has(cell)),
        '多格已知雷段应完整染色');
      const colors = new Set(run.cells.map(cell => card.opts.regionColors.get(cell)));
      assert.equal(colors.size, 1, '同一已知雷段应染成同色');
      const color = [...colors][0];
      for (const arc of info.arcs) {
        if (arc.cells.length > 1) assert(arc.cells.every(cell =>
          card.opts.regionColors.get(cell) !== color), '固定雷段与未知段不能同色');
      }
      for (const cell of run.cells) {
        assert.equal(card.after[cell], 1);
        assert.equal(card.opts.newCells.has(cell), false);
      }
      assert(card.references.groups.some(cells =>
        cells.length === run.cells.length &&
        run.cells.every(cell => cells.includes(cell))), '固定雷段应整段引用');
      return color;
    });
    assert.equal(runColors[0], runColors[1], '固定雷段颜色应跨卡稳定');
  }
  assert.equal(card1.opts.newCells.size, 0);
  assert.deepEqual(card1.after, atom.before);
  assert.equal(card2.after[ctx.target.cell], ctx.target.value);
  assert.equal((rendered.html.match(/p-arc-max-saturation-card/g) || []).length, 2);
  assert(!/undefined|NaN|名额|容量|枚举|反证/.test(rendered.text));
  return { rendered, info, text1, text2 };
}

function checkStrictTrace(ctx, checked, label) {
  const atom = checked.trace.steps[0];
  assert.throws(() => Cards.render(ctx, atom), /完整 trace/,
    `${label} 公共视图不能接收单个步骤代替完整 trace`);

  const corruptAfter = structuredClone(checked.trace);
  corruptAfter.steps[0].after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => Cards.render(ctx, corruptAfter), /步骤后的盘面与声明不符/);

  const missingRead = structuredClone(checked.trace);
  missingRead.steps[0].reads.pop();
  assert.throws(() => Cards.render(ctx, missingRead), /读取记录/);

  const badBefore = structuredClone(checked.trace);
  badBefore.steps[0].before[14] = -1;
  assert.throws(() => Cards.render(ctx, badBefore), /盘面不连续|已知事实/);

  const hidden = structuredClone(checked.trace);
  const unexplained = structuredClone(atom);
  unexplained.index = hidden.steps.length;
  unexplained.step = { ...unexplained.step, op: 'count.fill' };
  hidden.steps.push(unexplained);
  hidden.after = unexplained.after;
  assert.throws(() => Cards.render(ctx, hidden), /没有对应的逐格解释：count\.fill/,
    `${label} 完整 trace 不能跳过未解释步骤`);

  const badEnd = structuredClone(checked.trace);
  badEnd.after[ctx.target.cell] = 1 - ctx.target.value;
  assert.throws(() => Cards.render(ctx, badEnd), /trace 终点/);
}

function checkFixture(fixture, label) {
  const ctx = context(fixture.board);
  const { input, result, checked } = publicProof(ctx, ctx.target);
  const atom = checked.trace.steps[0];
  assert.equal(atom.step.op, fixture.op);
  assert.equal(atom.step.premises.length, 0);
  assert.equal(atom.step.children.length, 0);
  assert.deepEqual(atom.step.claims.map(claim => claim.prop.body), fixture.expected);

  const snapshot = State.snapshot(State.createState(ctx, ctx.facts));
  const info = Saturation.analyze(ctx, snapshot, atom.step.args.clue);
  assert(info?.saturated);
  const noTotal = new Proxy(ctx, {
    get(object, key) {
      assert.notEqual(key, 'total', 'P 饱和算子不得读取总雷数');
      assert.notEqual(key, 'adj', 'P 饱和算子必须重算八邻环');
      return object[key];
    },
  });
  assert(Saturation.check(noTotal, snapshot, {
    step: atom.step,
    claims: atom.step.claims,
    premises: [],
  }));
  assert([...Saturation.generate(noTotal, snapshot)].some(step => step.op === fixture.op));

  const view = checkView(ctx, checked, fixture, label);
  checkStrictTrace(ctx, checked, label);

  const publicText = Prover.renderProofText(result.proof);
  const publicHtml = Prover.renderProofHtml(result.proof);
  assert(publicText.includes(
    plain(view.rendered.cards[0].text.replace(/<br>/g, ' '))));
  assert(publicText.includes(
    plain(view.rendered.cards[1].text.replace(/<br>/g, ' '))));
  assert(publicHtml.includes(view.rendered.cards[0].text));
  assert(publicHtml.includes(view.rendered.cards[1].text));

  const audit = Audit.auditProof(JSON.parse(JSON.stringify(input)), result);
  assert.equal(audit.verified, true, audit.reason);
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert(audit.flags.includes('checked-readable-relation:' + Saturation.OP));
  assert.equal(audit.renderedCardCount, 2);
  assert.deepEqual(audit.cardMetric.cards.map(card => plain(card.title)),
    [plain(view.rendered.cards[0].title), plain(view.rendered.cards[1].title)]);
  return { info, audit, checked, result };
}

function checkRejections() {
  const original = require('./p5-8092-r2-next');
  const originalCtx = context(original.board);
  const originalProof = publicProof(originalCtx, originalCtx.target);
  const originalStep = originalProof.checked.trace.steps[0].step;
  const originalSnapshot = State.snapshot(
    State.createState(originalCtx, originalCtx.facts));

  // 1. Removing the old cut at cell 13 now forms one legal five-cell mixed
  // segment. The production search must prove it and derive cell 13 is safe.
  const expandedBoard = structuredClone(original.board);
  expandedBoard.rows[2] = '.2..F';
  const expandedCtx = context(expandedBoard);
  const expandedSnapshot = State.snapshot(
    State.createState(expandedCtx, expandedCtx.facts));
  const expandedInfo = Saturation.analyze(
    expandedCtx, expandedSnapshot, expandedCtx.clues[0]);
  assert(expandedInfo?.saturated, '移除切口 13 后应形成合法五格混合段');
  assert.equal(expandedInfo.fixedRuns.length, 0);
  assert.equal(expandedInfo.arcs.length, 1);
  assert.equal(expandedInfo.arcs[0].length, 5);
  assert.equal(expandedInfo.arcs[0].mixed, true);
  assert.deepEqual(expandedInfo.arcs[0].cells, [24, 23, 18, 13, 14]);
  assert.deepEqual(expandedInfo.arcs[0].flagPositions, [5]);
  assert.equal(expandedInfo.totalMax, 3);
  assert.deepEqual(expandedInfo.claims, [
    { cell: 13, val: 0 },
    { cell: 18, val: 1 },
    { cell: 23, val: 0 },
    { cell: 24, val: 1 },
  ]);
  const expandedProof = publicProof(expandedCtx, expandedCtx.target);
  assert.equal(expandedProof.checked.trace.steps[0].step.op, Saturation.OP);
  assert.deepEqual(
    expandedProof.checked.trace.steps[0].step.claims.map(claim => claim.prop.body),
    expandedInfo.claims);
  const expandedRendered = Cards.render(expandedCtx, expandedProof.checked.trace);
  assert.equal(expandedRendered.cards.length, 2);
  const expandedCard1 = expandedRendered.cards[0];
  const expandedCard2 = expandedRendered.cards[1];
  assert.equal(plain(expandedCard1.title), '蓝区必须形成 3 组雷');
  assert.match(plain(expandedCard1.text), /最多形成 3 组雷/);
  assert.equal(expandedCard2.after[13], 0);
  const expandedMines = expandedInfo.claims.filter(claim => claim.val === 1)
    .map(claim => expandedCard2.opts.letters.get(claim.cell));
  const expandedSafes = expandedInfo.claims.filter(claim => claim.val === 0)
    .map(claim => expandedCard2.opts.letters.get(claim.cell));
  assert(expandedMines.every(Boolean) && expandedSafes.every(Boolean),
    '扩大后的每个声明格都应有单格字母');
  assert.equal(plain(expandedCard2.title), [
    `${expandedMines.join('、')}是雷`,
    `${expandedSafes.join('、')}为空`,
  ].join('，'));
  const expandedAudit = Audit.auditProof(
    JSON.parse(JSON.stringify(expandedProof.input)), expandedProof.result);
  assert.equal(expandedAudit.verified, true, expandedAudit.reason);
  assert.equal(expandedAudit.classification, 'verified-simple-candidate');
  assert.equal(expandedAudit.renderedCardCount, 2);

  // 2. The fixture's new negative puts a flag at position 2 of the three-cell
  // segment. The reading still equals the nominal maximum, but the flags make
  // that maximum unreachable, so the operator must reject it.
  const incompatibleBoard = structuredClone(original.board);
  original.reject.change(incompatibleBoard);
  const incompatibleCtx = context(incompatibleBoard);
  const incompatibleSnapshot = State.snapshot(
    State.createState(incompatibleCtx, incompatibleCtx.facts));
  const incompatibleInfo = Saturation.analyze(
    incompatibleCtx, incompatibleSnapshot, incompatibleCtx.clues[0]);
  assert(incompatibleInfo, '不兼容旗位仍应保留可诊断的分析结果');
  assert.equal(incompatibleInfo.readingAtMax, true);
  assert.equal(incompatibleInfo.attainable, false);
  assert.equal(incompatibleInfo.saturated, false);
  assert.deepEqual(incompatibleInfo.claims, []);
  assert.equal(incompatibleInfo.arcs.length, 1);
  assert.deepEqual(incompatibleInfo.arcs[0].cells, [24, 23, 18]);
  assert.deepEqual(incompatibleInfo.arcs[0].flagPositions, [2]);
  assert.equal(Saturation.check(incompatibleCtx, incompatibleSnapshot, {
    step: originalStep,
    claims: originalStep.claims,
    premises: [],
  }), false);

  // 3. Known groups plus unknown maxima exceed a weakened reading.
  const weakRows = originalCtx.rows.slice();
  weakRows[3] = '....2';
  const weakCtx = context({
    ...original.board,
    rows: weakRows,
    clues: [{ cell: 19, value: 2 }],
  });
  const weakSnapshot = State.snapshot(State.createState(weakCtx, weakCtx.facts));
  const weakInfo = Saturation.analyze(weakCtx, weakSnapshot, weakCtx.clues[0]);
  assert.equal(weakInfo.saturated, false);
  assert.equal(weakInfo.readingAtMax, false);
  assert.equal(weakInfo.attainable, true);
  assert.equal(weakInfo.totalMax, 3);
  assert.deepEqual(weakInfo.claims, []);
  assert.equal(Saturation.check(weakCtx, weakSnapshot, {
    step: originalStep,
    claims: originalStep.claims,
    premises: [],
  }), false);

  // 4. Even-length arcs consume their maximum but never yield a cell claim.
  const parity = require('./p5-8092-r2-next-promoted-parity');
  const parityCtx = context(parity.board);
  const paritySnapshot = State.snapshot(State.createState(parityCtx, parityCtx.facts));
  const parityInfo = Saturation.analyze(parityCtx, paritySnapshot, parityCtx.clues[0]);
  const evenArc = parityInfo.arcs.find(arc => arc.length % 2 === 0);
  assert.deepEqual(evenArc.cells, [8, 7]);
  for (const val of [0, 1]) {
    const step = {
      kind: 'operator',
      op: Saturation.OP,
      args: { clue: parityCtx.clues[0] },
      premises: [],
      children: [],
      claims: [{ id: 1, prop: { theory: 'bool', body: { cell: 8, val } } }],
    };
    assert.equal(Saturation.check(parityCtx, paritySnapshot, {
      step,
      claims: step.claims,
      premises: [],
    }), false);
  }

  // 5. A full known-mine ring has no two-ended closed segment. It is rejected
  // rather than recorded as a fixed run.
  const fullRows = ['FFF', 'F1F', 'FFF'];
  const fullState = Array.from(Core.parseRows(3, fullRows));
  const fullCtx = {
    N: 3,
    n: 9,
    rows: fullRows,
    p: true,
    clues: [{ cell: 4, value: 1 }],
  };
  const fullSnapshot = { version: 2, st: fullState, scope: 'root', facts: [] };
  const fullInfo = Saturation.analyze(fullCtx, fullSnapshot, fullCtx.clues[0]);
  assert.equal(fullInfo, null);
  assert.equal([...Saturation.generate(fullCtx, fullSnapshot)].length, 0);

  // 5b. Known mines at slots 7 and 0 share the ring boundary and form one
  // fixed run, not two.
  const boundaryRows = ['F?.', 'F3.', '??.'];
  const boundaryState = Array.from(Core.parseRows(3, boundaryRows));
  const boundaryCtx = {
    N: 3,
    n: 9,
    rows: boundaryRows,
    p: true,
    clues: [{ cell: 4, value: 3 }],
  };
  const boundarySnapshot = {
    version: 2,
    st: boundaryState,
    scope: 'root',
    facts: [],
  };
  const boundaryInfo = Saturation.analyze(
    boundaryCtx, boundarySnapshot, boundaryCtx.clues[0]);
  assert.equal(boundaryInfo.saturated, true);
  assert.equal(boundaryInfo.fixedRuns.length, 1);
  assert.deepEqual(boundaryInfo.fixedRuns[0].cells, [3, 0]);
  assert.equal(boundaryInfo.totalMax, 3);
  assert.deepEqual(boundaryInfo.claims, [
    { cell: 2, val: 1 },
    { cell: 5, val: 0 },
    { cell: 8, val: 1 },
  ]);

  // 6. Old no-flag single open arc still stays on wall2-odd-arc-fill.
  const single = {
    rows: ['...', '?2?', '???'],
    p: true,
    clues: [{ cell: 4, value: 2 }],
    target: { cell: 1, value: 0 },
  };
  const singleCtx = context(single);
  const singleSnapshot = State.snapshot(
    State.createState(singleCtx, singleCtx.facts));
  const singleInfo = Saturation.analyze(
    singleCtx, singleSnapshot, singleCtx.clues[0]);
  assert.equal(singleInfo.fixedRuns.length, 0);
  assert.equal([...Saturation.generate(singleCtx, singleSnapshot)].length, 0);
  const singleProof = publicProof(singleCtx, singleCtx.target).checked;
  assert.equal(singleProof.trace.steps[0].step.op, 'bool.wall2-odd-arc-fill');

  // 7. Old r1 behavior stays on the same no-fixed-run branch.
  const legacy = [
    {
      rows: ['...11', '1.2..', '.2.2.', '....3', '1....'],
      clues: [{ cell: 19, value: 3 }],
      target: { cell: 14, value: 1 },
    },
    {
      rows: ['.?.', '?4.', '.?.'],
      clues: [{ cell: 4, value: 4 }],
      target: { cell: 5, value: 0 },
    },
  ];
  for (const board of legacy) {
    const legacyCtx = context({ ...board, p: true });
    const legacyChecked = publicProof(legacyCtx, legacyCtx.target).checked;
    assert.equal(legacyChecked.trace.steps[0].step.op, Saturation.OP);
    const legacyRendered = Cards.render(legacyCtx, legacyChecked.trace);
    assert.match(plain(legacyRendered.cards[0].text), /环上没有已知雷/);
    assert.match(legacyRendered.cards[1].text,
      /href="proof-wiki\.html#p-arc-max-saturation"/);
  }
}

function verifyFrozen() {
  if (!fs.existsSync(SOURCE_JSONL)) return false;
  const line = fs.readFileSync(SOURCE_JSONL, 'utf8').split(/\r?\n/)[2];
  const record = JSON.parse(line);
  assert.equal(record.id, 'normal:P:5x5/[P]5x5-10-8092@r2');
  assert.equal(crypto.createHash('sha256')
    .update(JSON.stringify(record.evidence)).digest('hex'), EVIDENCE_SHA);
  assert.deepEqual(record.proverInput, {
    N: 5,
    rows: ['...11', '1.2..', '.2.2F', '....3', '1....'],
    target: { cell: 18, value: 1 },
    evidence: [{ kind: 'clue', cell: 19, value: 3, p: true }],
    p: true,
  });
  return true;
}

function main() {
  const frozen = verifyFrozen();
  const fixtures = [
    ['r2 原盘', require('./p5-8092-r2-next')],
    ['已知雷段长度 2 与奇偶弧', require('./p5-8092-r2-next-promoted-parity')],
    ['两组固定雷与空目标', require('./p5-8092-r2-next-promoted-groups')],
    ['跨环首尾固定雷合一组', require('./p5-8092-r2-next-promoted-boundary')],
  ];
  for (const [label, fixture] of fixtures) {
    const checked = checkFixture(fixture, label);
    console.log(`PASS ${label} · fixed ${checked.info.fixedRuns.length} / ` +
      `arcs ${checked.info.arcs.length} / 上限 ${checked.info.totalMax} · 2 卡`);
  }
  checkRejections();
  console.log('PASS 旧切口移除已合法扩大并公共重放；不兼容旗位与弱读数仍拒绝，' +
    '偶数弧逐格断言、旧无旗与单弧分支保持' +
    (frozen ? '；冻结第 3 行已精确核对' : '；未找到冻结文件，跳过外部核对'));
}

module.exports = {
  context,
  publicInput,
  publicProof,
  find,
  checkFixture,
  checkRejections,
};

if (require.main === module) main();
