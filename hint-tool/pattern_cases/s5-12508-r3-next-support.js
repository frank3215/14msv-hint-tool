'use strict';

/*
 * Acceptance support for the exclusive S check:
 *   - original [S]5x5-10-12508@r3 (raw total)
 *   - genuine promotion (two published subgroup bounds + count.sum)
 *   - flags lower-bound precision, component-flag rejection, rule modes,
 *     visible ancestor facts, raw-clue rejection and strict complete View.
 *
 * All fixture searches use public Prover.proveHint with no options. The
 * complete enumeration below is evidence only and is never used as a proof.
 */

const assert = require('node:assert/strict');
const Core = require('../proof_core.js');
const Engine = require('../engine.js');
const P = require('../prover.js');
const Audit = require('../scan_proof_audit.js');
const State = require('../proof_state.js');
const Operators = require('../proof_operators.js');
const Snake = require('../snake_proof.js');
const Region = require('../proof_connected_small_region.js');
const View = require('../proof_connected_small_region_view.js');

const OP = Region.OPERATOR;
const ORIGINAL = require('./s5-12508-r3-next.js');
const PROMOTED = require('./s5-12508-r3-next-promoted.js');

const sorted = values => Array.from(values).sort((a, b) => a - b);
const stripHtml = value => String(value || '').replace(/<[^>]*>/g, '');
const countProp = (cells, side, value) => ({
  theory: 'count',
  body: { cells: sorted(cells), side, value },
});
const countFact = (kind, id, cells, side, value, scope = 'root') => ({
  kind, id, scope, content: { cells: sorted(cells), side, value },
});
const plainFacts = board => Array.from(Core.parseRows(board.rows.length, board.rows, false));

function assertInputEvidence(board) {
  assert(Array.isArray(board.rows) && board.rows.length >= 1, '盘面 rows 无效');
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows, false), '盘面编码无效');
  assert(Core.validTarget(board.target, N * N), '目标格无效');
  const facts = plainFacts(board);
  assert.equal(facts[board.target.cell], -1, '目标格必须未定');
  const clues = board.clues || [];
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, clues,
    board.multi === true, board.liar === true, board.wall === true,
    false, board.cross === true), null, '授权线索与盘面不符');
  assert(Array.isArray(board.evidence), '缺少精确 evidence');
  const allowed = new Set(['clue', 'total', 'snake', 'conn']);
  assert(board.evidence.every(item => item && allowed.has(item.kind)),
    'evidence 只能含本轮授权规则/线索/总雷数');
  const evidenceClues = board.evidence.filter(item => item.kind === 'clue')
    .map(({ cell, value }) => ({ cell, value }));
  assert.deepEqual(evidenceClues, clues, 'board.clues 与 evidence 必须完全一致');
  if (board.total !== undefined && board.total !== null) {
    const totalEvidence = board.evidence.filter(item => item.kind === 'total');
    assert.equal(totalEvidence.length, 1, '总雷数必须恰授权一次');
    assert.equal(totalEvidence[0].value, board.total, 'board.total 与证据不符');
  } else {
    assert(!board.evidence.some(item => item.kind === 'total'),
      '没有授权总雷数时不得加入 total');
  }
}

function inputOf(board) {
  assertInputEvidence(board);
  const input = {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence: structuredClone(board.evidence),
  };
  if (board.snake === true) input.snake = true;
  if (board.conn === true) input.conn = true;
  if (Number.isInteger(board.total)) input.total = board.total;
  return input;
}

function contextOf(board) {
  const N = board.rows.length;
  const facts = plainFacts(board);
  return {
    N, n: N * N,
    rows: board.rows.slice(),
    clues: structuredClone(board.clues || []),
    facts,
    target: { ...board.target },
    snake: board.snake === true,
    conn: board.conn === true,
    total: Number.isInteger(board.total) ? board.total : undefined,
    adj: Core.buildAdj(N),
    version: 2,
  };
}

function inspectAtom(ctx, snap, cells, premise, claimCells = cells) {
  const prop = countProp(claimCells, 'max', 0);
  const step = {
    kind: 'operator', op: OP, args: {},
    premises: [premise.ref],
    claims: [{ id: 1, prop }],
    children: [],
  };
  const checkResult = Region.check(ctx, snap, {
    step,
    claims: [{ id: 1, prop }],
    premises: [{
      ref: premise.ref,
      fact: premise.fact,
      ...(premise.prop ? { prop: premise.prop } : {}),
    }],
  });
  const inspected = Region.inspect(ctx, snap,
    { ref: premise.ref, ...(premise.fact ? { fact: premise.fact } : {}) },
    prop);
  return { step, checked: !!checkResult, reads: checkResult ? checkResult.reads : null, inspected };
}

function possible(board, evidence, targetMine = false) {
  const N = board.rows.length;
  const encoded = Engine.encodeConstraints(N, evidence);
  const solver = new Engine.SatSolver();
  for (let variable = 0; variable < encoded.varCount; variable++) solver.newVar();
  for (const clause of encoded.enc.flat()) solver.addClause(clause);
  for (let cell = 0; cell < N * N; cell++) {
    const ch = board.rows[Math.floor(cell / N)][cell % N];
    if (ch === 'F') solver.addClause([cell + 1]);
    else if (ch === '?' || /^[0-8]$/.test(ch)) solver.addClause([-cell - 1]);
  }
  if (targetMine) solver.addClause([board.target.cell + 1]);
  return solver.ok && solver.solve();
}

function completeTenMineSnakes() {
  const N = 5, safe = new Set([2, 7, 10, 11]), open = [];
  for (let cell = 0; cell < N * N; cell++)
    if (!safe.has(cell)) open.push(cell);
  let total = 0, withTarget = 0;
  const chosen = [];
  function visit(start, need) {
    if (need === 0) {
      const st = Array(N * N).fill(0);
      for (const cell of chosen) st[cell] = 1;
      if (Snake.inspectSnake(st, N, { total: 10 }).ok) {
        total++;
        if (chosen.includes(0)) withTarget++;
      }
      return;
    }
    if (open.length - start < need) return;
    for (let i = start; i <= open.length - need; i++) {
      chosen.push(open[i]);
      visit(i + 1, need - 1);
      chosen.pop();
    }
  }
  visit(0, 10);
  return { total, withTarget };
}

function checkSample(name, fixture, expectedOps) {
  assertInputEvidence(fixture.board);
  const input = inputOf(fixture.board);
  const found = P.proveHint(structuredClone(input));
  assert.equal(found.ok, true, `${name}: 无选项 public Prover.proveHint 失败：${found.error}`);
  const proof = found.proof;
  assert.equal(proof.mode, 'direct', `${name}: 必须是直接证明`);
  assert.equal(proof.root.direct, true, `${name}: 根节点必须是直接证明`);
  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, `${name}: 公共 verify 失败：${checked.errors.join('；')}`);
  const trace = checked.trace;
  assert.equal(trace.version, 2);
  assert.equal(trace.status, 'proved');
  assert.equal(trace.scope, 'root');
  assert(!trace.assumptions.length && trace.steps.every(entry => !entry.children?.length));
  assert.equal(proof.root.steps.length, trace.steps.length);
  const ops = trace.steps.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, expectedOps, `${name}: 默认入口必须走约定计数链`);
  assert(trace.steps.some(entry => entry.step.op === OP),
    `${name}: 默认推导必须使用新原子`);
  for (const entry of trace.steps) {
    for (const ref of entry.step.premises || []) {
      if (ref.kind === 'clue') {
        assert((fixture.board.clues || []).some(clue =>
          clue.cell === ref.cell && (ref.value === undefined || clue.value === ref.value)),
        `${name}: 引用未授权线索`);
      }
    }
  }
  assert.equal(proof.total ?? null,
    Number.isInteger(fixture.board.total) ? fixture.board.total : null,
    `${name}: 证明不得自行加入或遗漏总雷数`);
  assert.deepEqual(proof.clues, fixture.board.clues || []);

  // The single reader card consumes the complete public trace.
  const rendered = View.render(proof, trace);
  assert(rendered, `${name}: View 未识别完整公共 trace`);
  assert.equal(rendered.cards.length, 1, `${name}: 两步必须合成一张卡`);
  const card = rendered.cards[0];
  const analysis = rendered.analysis;
  assert.equal(analysis.componentSize, 4);
  assert.equal(card.after[fixture.board.target.cell], 0);
  assert.equal(card.after[fixture.board.target.cell],
    trace.steps.at(-1).after[fixture.board.target.cell]);
  assert(!/(容量|名额|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|如果|若|有雷时|undefined|NaN)/.test(
    stripHtml(card.title) + stripHtml(card.text) + stripHtml(card.figureCaption)));
  assert.equal(stripHtml(card.title).trim(), '蓝区全为空');
  for (const cell of analysis.unknown)
    assert.equal(card.opts.regionColors.get(cell), 'blue', '多未知格必须整组染蓝');
  assert.deepEqual(sorted(card.references.clues), sorted(analysis.clueCells));
  for (const cell of analysis.clueCells)
    assert(card.opts.clueBadges.has(cell), '授权线索必须显示序号');

  // Public rendering/audit are reported honestly. Shared View/Audit wiring
  // belongs to the parent agent; before that wiring the generic renderer
  // cannot yet explain the new operator.
  let publicRender = null;
  try {
    const html = P.renderProofHtml(structuredClone(proof));
    const text = P.renderProofText(structuredClone(proof));
    const metric = Audit.measureRenderedCards(proof, { html, text });
    publicRender = { ok: true, renderedCards: metric.renderedCardCount, titles: metric.cards.map(c => c.title) };
  } catch (error) {
    publicRender = { ok: false, error: error.message };
  }
  let audit = null;
  try {
    const result = Audit.auditProof(structuredClone(input), found);
    audit = {
      classification: result.classification,
      reason: result.reason,
      renderedCardCount: result.renderedCardCount ?? null,
      unmet: result.unmet || [],
    };
  } catch (error) {
    audit = { error: error.message };
  }
  return { input, found, proof, checked, trace, analysis, rendered, publicRender, audit };
}

function checkOriginal() {
  const accepted = checkSample('original', ORIGINAL,
    ['source', OP, 'count-fill']);
  assert.equal(accepted.analysis.lowerBound, 10);
  assert.equal(accepted.analysis.sawTotal, true);
  assert.equal(accepted.analysis.beforeFlags, 0);
  assert.equal(accepted.analysis.premise.residual, 10);
  assert(!accepted.rendered.text.includes('线索 '), '原盘没有授权线索，正文不得引用线索');

  const enumeration = completeTenMineSnakes();
  assert.deepEqual(enumeration, { total: 68, withTarget: 0 });

  // Critical rejection: lower the raw total to the component size 4. The
  // prior source step still checks and publishes exact 4, while the atom must
  // refuse the non-strict equality.
  const loweredBoard = structuredClone(ORIGINAL.board);
  loweredBoard.total = 4;
  loweredBoard.evidence = [
    { kind: 'snake' },
    { kind: 'total', value: 4 },
  ];
  const ctx = contextOf(loweredBoard);
  const initial = ctx.facts.slice();
  const unknown = initial.flatMap((value, cell) => value === -1 ? [cell] : []);
  let state = State.createState(ctx, initial, { scope: 'root', version: 2 });
  const source = {
    kind: 'bound', id: 1,
    bound: { cells: unknown, side: 'exact', value: 4 },
    rule: { type: 'source', from: [{ kind: 'total' }] },
  };
  const sourceEffect = Operators.inspectOperator(ctx, state, source);
  assert(sourceEffect, '原盘负例的前 source 步骤必须仍有效');
  state = State.commitChecked(state, sourceEffect);
  assert(state, '原盘负例的 source 应能提交');
  const atom = inspectAtom(ctx, State.snapshot(state), [0, 1, 5, 6], {
    ref: { kind: 'bound', scope: 'root', id: 1 },
    fact: { cells: unknown, side: 'exact', value: 4 },
  });
  assert.equal(atom.checked, false, 'total 降到组件格数时新原子必须拒绝');
  assert.equal(atom.inspected, null, 'total 降到组件格数时 inspect 必须拒绝');
  assert.equal(Region.candidates(ctx, State.snapshot(state)).some(item =>
    item.component.unknown.includes(0)), false, 'total 降到组件格数时 generator 不得提出目标片');
  return {
    accepted,
    enumeration,
    loweredRejection: {
      sourceValid: true,
      lowerBound: 4,
      componentSize: 4,
      atomAccepted: false,
    },
  };
}

function checkPromoted() {
  const accepted = checkSample('promoted', PROMOTED,
    ['source', 'source', 'sum', OP, 'count-fill']);
  assert.equal(accepted.proof.total, null, '推广例不得夹带总雷数');
  assert.equal(accepted.analysis.sawTotal, false);
  assert.equal(accepted.analysis.beforeFlags, 0);
  assert.equal(accepted.analysis.premise.residual, 5);
  assert.equal(accepted.analysis.lowerBound, 5);
  assert.deepEqual(accepted.analysis.clueCells, [8, 35]);
  assert.deepEqual(sorted(accepted.rendered.cards[0].references.clues), [8, 35]);
  assert(accepted.rendered.text.includes('线索 ①') && accepted.rendered.text.includes('线索 ②'),
    '推广图卡必须引用两条线索序号');
  assert(accepted.rendered.text.includes('互不重叠'),
    '推广图卡必须明确说明两条线索的未知格组不重叠');
  assert(accepted.rendered.text.includes('5 个未知格至少有 3 颗雷') &&
    accepted.rendered.text.includes('3 个未知格至少有 2 颗雷') &&
    accepted.rendered.text.includes('合起来至少有 5 颗雷'),
  '推广图卡必须逐条写出两条线索各自至少几颗雷，再说明不重叠合计为 5');
  assert(accepted.rendered.text.includes('雷所在的这一片至少有 5 格') &&
    accepted.rendered.text.includes('放不下这么多雷'),
  '推广图卡必须用直接结构叙述连通片放不下全部雷');
  const traceFacts = accepted.trace.steps
    .filter(entry => entry.step.kind === 'bound')
    .map(entry => entry.step.bound);
  assert.deepEqual(traceFacts, [
    { cells: [1, 3, 7, 9, 15], side: 'exact', value: 3 },
    { cells: [28, 29, 34], side: 'exact', value: 2 },
    { cells: [1, 3, 7, 9, 15, 28, 29, 34], side: 'min', value: 5 },
  ]);

  // Model checks over the authorized evidence only.
  const evidence = inputOf(PROMOTED.board).evidence;
  assert.equal(possible(PROMOTED.board, evidence, false), true,
    '推广例的授权前提必须存在完整蛇形布局');
  assert.equal(possible(PROMOTED.board, evidence, true), false,
    '推广例必须排除目标为雷');
  assert.equal(possible(PROMOTED.board, evidence.filter(item => item.kind !== 'snake'), true), true,
    '去掉 [S] 后目标必须可以成为雷');

  // Neither individual source reaches the component size 4; only their
  // published sum reaches 5.
  const ctx = contextOf(structuredClone(PROMOTED.board));
  const snap = { st: ctx.facts.slice(), facts: [], scope: 'root', version: 2 };
  const ruleCtx = { N: ctx.N, snake: true, conn: false };
  const fact1 = { cells: [1, 3, 7, 9, 15], side: 'exact', value: 3 };
  const fact2 = { cells: [28, 29, 34], side: 'exact', value: 2 };
  assert.equal(ctx.facts.filter(value => value === 1).length, 0, '推广例应保持无旗');
  const candidatesOnly1 = Region.candidates(ruleCtx, {
    ...snap, facts: [countFact('bound', 1, fact1.cells, fact1.side, fact1.value)],
  });
  const candidatesOnly2 = Region.candidates(ruleCtx, {
    ...snap, facts: [countFact('bound', 1, fact2.cells, fact2.side, fact2.value)],
  });
  const candidatesSum = Region.candidates(ruleCtx, {
    ...snap,
    facts: [
      countFact('bound', 1, fact1.cells, fact1.side, fact1.value),
      countFact('bound', 2, fact2.cells, fact2.side, fact2.value),
      countFact('bound', 3, [...fact1.cells, ...fact2.cells], 'min', 5),
    ],
  });
  assert.equal(candidatesOnly1.length, 0, '第一条线索的下界 3 不应单独触发');
  assert.equal(candidatesOnly2.length, 0, '第二条线索的下界 2 不应单独触发');
  assert.equal(candidatesSum.length, 1, '两条线索合计下界 5 必须触发唯一目标片');
  assert.deepEqual(candidatesSum[0].component.unknown, [0, 1, 6, 7]);

  // Critical rejection: lower the second clue from 2 to 1. Both sources and
  // their disjoint sum remain valid (3 + 1 = 4), but b equals the component
  // size, so the new atom must reject.
  const lowered = structuredClone(PROMOTED.board);
  lowered.rows[5] = '.....1';
  lowered.clues[1].value = 1;
  lowered.evidence[1].value = 1;
  const lowerCtx = contextOf(lowered);
  let state = State.createState(lowerCtx, lowerCtx.facts.slice(), { scope: 'root', version: 2 });
  const source1 = {
    kind: 'bound', id: 1,
    bound: { cells: fact1.cells, side: 'exact', value: 3 },
    rule: { type: 'source', from: [{ kind: 'clue', cell: 8, value: 3 }] },
  };
  const source2 = {
    kind: 'bound', id: 2,
    bound: { cells: fact2.cells, side: 'exact', value: 1 },
    rule: { type: 'source', from: [{ kind: 'clue', cell: 35, value: 1 }] },
  };
  let effect = Operators.inspectOperator(lowerCtx, state, source1);
  assert(effect, '推广负例的第一条 source 必须有效');
  state = State.commitChecked(state, effect);
  effect = Operators.inspectOperator(lowerCtx, state, source2);
  assert(effect, '推广负例的第二条 source 必须有效');
  state = State.commitChecked(state, effect);
  const sumCells = [...fact1.cells, ...fact2.cells];
  const sum = {
    kind: 'bound', id: 3,
    bound: { cells: sumCells, side: 'min', value: 4 },
    rule: { type: 'sum', from: [
      { kind: 'bound', scope: 'root', id: 1 },
      { kind: 'bound', scope: 'root', id: 2 },
    ] },
  };
  effect = Operators.inspectOperator(lowerCtx, state, sum);
  assert(effect, '推广负例的 sum 必须仍有效');
  state = State.commitChecked(state, effect);
  const loweredAtom = inspectAtom(lowerCtx, State.snapshot(state), [0, 1, 6, 7], {
    ref: { kind: 'bound', scope: 'root', id: 3 },
    fact: { cells: sumCells, side: 'min', value: 4 },
  });
  assert.equal(loweredAtom.checked, false, '合计下界降到组件格数时新原子必须拒绝');
  assert.equal(loweredAtom.inspected, null);
  return {
    accepted,
    individualSources: {
      firstLowerBound: 3,
      secondLowerBound: 2,
      componentSize: 4,
      accepted: [false, false],
    },
    loweredRejection: {
      firstSourceValid: true,
      secondSourceValid: true,
      sumValid: true,
      lowerBound: 4,
      componentSize: 4,
      atomAccepted: false,
    },
  };
}

function checkFlagsAndRejections() {
  // 1. Published exact 3 on a five-cell group containing one flag, with two
  // more flags outside the group. F_all=3, F_in_G=1, so the whole-board lower
  // bound is 3 + (3 - 1) = 5, strictly greater than the 4-cell component.
  const flaggedBoard = {
    rows: ['..1F.', '..1..', '11...', '.....', 'F...F'],
    snake: true,
    clues: [],
    evidence: [{ kind: 'snake' }],
    target: { cell: 0, value: 0 },
  };
  const ctx1 = contextOf(flaggedBoard);
  assert.deepEqual(
    Region.allComponents('snake', 5, ctx1.facts).find(part => part.unknown.includes(0)).unknown,
    [0, 1, 5, 6]
  );
  assert.equal(ctx1.facts.filter(value => value === 1).length, 3);
  const exactBody = { cells: [3, 4, 9, 14, 19], side: 'exact', value: 3 };
  const snap1 = {
    st: ctx1.facts.slice(),
    facts: [countFact('bound', 1, exactBody.cells, exactBody.side, exactBody.value)],
    scope: 'root', version: 2,
  };
  const exactResult = inspectAtom({ N: 5, snake: true, conn: false }, snap1, [0, 1, 5, 6], {
    ref: { kind: 'bound', scope: 'root', id: 1 }, fact: exactBody,
  });
  assert.equal(exactResult.checked, true, '组内含旗、组外另有旗的 exact 必须接受');
  assert.equal(exactResult.inspected.premise.lowerBound, 5, '下界必须为 F_all + (v - F_in_G) = 5');
  assert.equal(exactResult.inspected.premise.residual, 2);
  assert.equal(exactResult.inspected.premise.flagsIn, 1);

  // An exact value below its own group's flag count is inconsistent and must
  // not be used to empty another component.
  const exactZero = inspectAtom({ N: 5, snake: true, conn: false }, {
    ...snap1,
    facts: [countFact('bound', 1, exactBody.cells, 'exact', 0)],
  }, [0, 1, 5, 6], {
    ref: { kind: 'bound', scope: 'root', id: 1 },
    fact: { cells: exactBody.cells, side: 'exact', value: 0 },
  });
  assert.equal(exactZero.checked, false, 'exact 余量为负时必须拒绝');
  assert.equal(exactZero.inspected, null);

  // 2. min with more flags inside the group than its value: residual clamps
  // to 0, while all current flags still contribute to the whole-board bound.
  const clampBoard = {
    rows: ['.?..', '?...', '..FF', '....'],
    snake: true,
    clues: [],
    evidence: [{ kind: 'snake' }],
    target: { cell: 0, value: 0 },
  };
  const ctxClamp = contextOf(clampBoard);
  assert.deepEqual(
    Region.componentAt('snake', 4, ctxClamp.facts, 0),
    { all: [0], unknown: [0], flags: [] }
  );
  const minBody = { cells: [10, 11], side: 'min', value: 1 };
  const clampResult = inspectAtom({ N: 4, snake: true, conn: false }, {
    st: ctxClamp.facts.slice(),
    facts: [countFact('bound', 1, minBody.cells, minBody.side, minBody.value)],
    scope: 'root', version: 2,
  }, [0], {
    ref: { kind: 'bound', scope: 'root', id: 1 }, fact: minBody,
  });
  assert.equal(clampResult.checked, true);
  assert.equal(clampResult.inspected.premise.residual, 0, 'min 余量应保守钳到 0');
  assert.equal(clampResult.inspected.premise.lowerBound, 2, '全盘下界仍等于当前所有旗');

  // 3. Raw total includes flags; do not subtract them from the lower bound.
  const totalBoard = {
    rows: ['.?.', '?...', '..F'],
    snake: true,
    total: 3,
    clues: [],
    evidence: [{ kind: 'snake' }, { kind: 'total', value: 3 }],
    target: { cell: 0, value: 0 },
  };
  const ctxTotal = contextOf(totalBoard);
  const totalSnap = { st: ctxTotal.facts.slice(), facts: [], scope: 'root', version: 2 };
  const rawTotal = inspectAtom({ N: 3, snake: true, conn: false, total: 3 },
    totalSnap, [0], { ref: { kind: 'total' } });
  assert.equal(rawTotal.checked, true);
  assert.equal(rawTotal.inspected.lowerBound, 3, '规范 raw total 必须直接作为全盘下界');
  assert.equal(rawTotal.inspected.premise.flags, 1);
  const publishedTotalBody = {
    cells: ctxTotal.facts.flatMap((value, cell) => value === -1 ? [cell] : []),
    side: 'exact', value: 2,
  };
  const publishedTotal = inspectAtom({ N: 3, snake: true, conn: false }, {
    ...totalSnap,
    facts: [countFact('bound', 1, publishedTotalBody.cells, 'exact', 2)],
  }, [0], {
    ref: { kind: 'bound', scope: 'root', id: 1 }, fact: publishedTotalBody,
  });
  assert.equal(publishedTotal.checked, true);
  assert.equal(publishedTotal.inspected.lowerBound, 3,
    '规范化后的全盘余量 2 加回盘面 1 旗仍为 3');

  // 4. A component that itself contains a flag must be rejected even when the
  // global lower bound exceeds its size.
  const flagInComponent = {
    rows: ['.F?', '??.', '...'],
    snake: true,
    total: 3,
    clues: [],
    evidence: [{ kind: 'snake' }, { kind: 'total', value: 3 }],
    target: { cell: 0, value: 0 },
  };
  const ctxFlag = contextOf(flagInComponent);
  const flagUnknown = ctxFlag.facts.flatMap((value, cell) => value === -1 ? [cell] : []);
  const flagFact = { cells: flagUnknown, side: 'min', value: 3 };
  const flagSnap = {
    st: ctxFlag.facts.slice(),
    facts: [countFact('bound', 1, flagFact.cells, flagFact.side, flagFact.value)],
    scope: 'root', version: 2,
  };
  const flaggedAtom = inspectAtom({ N: 3, snake: true, conn: false },
    flagSnap, [0], { ref: { kind: 'bound', scope: 'root', id: 1 }, fact: flagFact });
  assert.equal(flaggedAtom.checked, false, '组件自身含旗时必须拒绝 checker');
  assert.equal(flaggedAtom.inspected, null, '组件自身含旗时必须拒绝 inspect');
  assert.equal(Region.candidates({ N: 3, snake: true, conn: false },
    flagSnap).length, 0, '组件自身含旗时 generator 必须跳过');
  const isolatedBoard = {
    ...flagInComponent,
    rows: ['.??', '??.', '...'],
  };
  const isoCtx = contextOf(isolatedBoard);
  const isoSnap = {
    st: isoCtx.facts.slice(),
    facts: [countFact('bound', 1, flagFact.cells, flagFact.side, flagFact.value)],
    scope: 'root', version: 2,
  };
  const isoCandidates = Region.candidates({ N: 3, snake: true, conn: false }, isoSnap);
  assert(isoCandidates.some(item => item.component.unknown.includes(0)),
    '去掉组件内的旗后同一目标片应可生成候选');

  // 5. Rule precedence: snake true uses four neighbours even when conn is
  // also true; conn alone uses eight neighbours.
  const diagonalBoard = {
    rows: ['.??', '?.?', '??.'],
    snake: true,
    conn: true,
    clues: [],
    evidence: [{ kind: 'snake' }, { kind: 'conn' }],
    target: { cell: 0, value: 0 },
  };
  const diagCtx = contextOf(diagonalBoard);
  const diagSnap = {
    st: diagCtx.facts.slice(),
    facts: [countFact('bound', 1, [0, 4, 8], 'min', 2)],
    scope: 'root', version: 2,
  };
  assert.equal(Region.ruleMode({ snake: true, conn: true }), 'snake');
  assert.equal(Region.ruleMode({ snake: false, conn: true }), 'conn');
  assert.deepEqual(Region.componentAt('snake', 3, diagCtx.facts, 0).unknown, [0]);
  assert.deepEqual(Region.componentAt('conn', 3, diagCtx.facts, 0).unknown, [0, 4, 8]);
  const bothCtx = { N: 3, snake: true, conn: true };
  const connCtx = { N: 3, snake: false, conn: true };
  assert.equal(inspectAtom(bothCtx, diagSnap, [0], {
    ref: { kind: 'bound', scope: 'root', id: 1 },
    fact: { cells: [0, 4, 8], side: 'min', value: 2 },
  }).checked, true, 'snake 与 conn 同开时必须采用四邻小分量');
  assert.equal(inspectAtom(connCtx, diagSnap, [0], {
    ref: { kind: 'bound', scope: 'root', id: 1 },
    fact: { cells: [0, 4, 8], side: 'min', value: 2 },
  }).checked, false, '仅 conn 时斜向三格属于同一八邻分量');
  assert.equal(Region.candidates(connCtx, diagSnap).length, 0,
    '仅 conn 时八邻三分量装得下 2 雷，不应触发');
  const bothCandidates = Region.candidates(bothCtx, diagSnap);
  assert.equal(bothCandidates.length, 3, 'snake 优先时三个孤立格各自可推出为空');
  assert.deepEqual(bothCandidates.find(item => item.component.unknown.includes(0)).component.unknown, [0]);

  // 6. Raw numeric clues are never interpreted by this atom or generator.
  const clueOnlyCtx = contextOf(structuredClone(PROMOTED.board));
  clueOnlyCtx.snake = true;
  clueOnlyCtx.conn = false;
  const clueOnlySnap = {
    st: clueOnlyCtx.facts.slice(), facts: [], scope: 'root', version: 2,
  };
  const rawClue = inspectAtom({ N: 6, snake: true, conn: false }, clueOnlySnap, [0, 1, 6, 7], {
    ref: { kind: 'clue', cell: 8 },
    fact: { cells: [1, 3, 7, 9, 15], side: 'exact', value: 3 },
  });
  assert.equal(rawClue.checked, false, 'raw clue 前提必须拒绝');
  assert.equal(rawClue.inspected, null);
  assert.equal(Region.candidates({ N: 6, snake: true, conn: false }, clueOnlySnap).length, 0,
    '只有原始线索、尚无已发表 count fact 时 generator 必须为空');

  // 7. Visible imported ancestor facts work; unimported facts do not.
  const originalCtx = contextOf(structuredClone(ORIGINAL.board));
  originalCtx.total = undefined;
  const initial = originalCtx.facts.slice();
  const unknown = initial.flatMap((value, cell) => value === -1 ? [cell] : []);
  const rootBase = State.createState(originalCtx, initial, { scope: 'root', version: 2 });
  const parent = State.forkState(rootBase,
    [{ kind: 'bound', cells: unknown, side: 'min', value: 5 }],
    { scope: 'root' });
  assert(parent, '应能建立带已发表下界的父状态');
  const visibleChild = State.forkState(parent, [], {
    scope: 'root/child',
    imports: [{ kind: 'bound', scope: 'root', id: 1 }],
  });
  const invisibleChild = State.forkState(parent, [], { scope: 'root/invisible' });
  assert(visibleChild && invisibleChild);
  const visibleSnap = State.snapshot(visibleChild);
  const invisibleSnap = State.snapshot(invisibleChild);
  const importedPremise = {
    ref: { kind: 'bound', scope: 'root', id: 1 },
    fact: { cells: unknown, side: 'min', value: 5 },
  };
  assert.equal(inspectAtom({ N: 5, snake: true, conn: false },
    { ...visibleSnap, scope: visibleSnap.scope }, [0, 1, 5, 6], importedPremise).checked,
  true, '显式导入的可见祖先事实必须接受，不能限定 scope 相等');
  const visibleCandidates = Region.candidates({ N: 5, snake: true, conn: false }, visibleSnap);
  assert(visibleCandidates.some(item => item.premise.ref.scope === 'root' &&
    item.premise.ref.id === 1), 'generator 必须读取显式导入的祖先事实');
  assert.equal(inspectAtom({ N: 5, snake: true, conn: false },
    invisibleSnap, [0, 1, 5, 6], importedPremise).checked,
  false, '未导入的祖先事实必须拒绝');
  assert.equal(Region.candidates({ N: 5, snake: true, conn: false }, invisibleSnap).length, 0);
  assert.equal(inspectAtom({ N: 5, snake: true, conn: false },
    visibleSnap, [0, 1, 5, 6], {
      ...importedPremise,
      ref: { kind: 'bound', scope: 'root/child', id: 1 },
    }).checked, false, '不能改写已发表事实的作用域');

  // 8. The atom never rewrites ctx.adj.
  const sentinelCtx = {
    N: 5, snake: true, conn: false,
    adj: { sentinel: ['unchanged'] },
  };
  const adjBefore = JSON.stringify(sentinelCtx.adj);
  const snapForAdj = {
    st: initial,
    facts: [countFact('bound', 1, unknown, 'min', 5)],
    scope: 'root', version: 2,
  };
  Region.check(sentinelCtx, snapForAdj, {
    step: {
      kind: 'operator', op: OP, args: {},
      premises: [{ kind: 'bound', scope: 'root', id: 1 }],
      claims: [{ id: 1, prop: countProp([0, 1, 5, 6], 'max', 0) }],
      children: [],
    },
    claims: [{ id: 1, prop: countProp([0, 1, 5, 6], 'max', 0) }],
    premises: [{
      ref: { kind: 'bound', scope: 'root', id: 1 },
      fact: { cells: unknown, side: 'min', value: 5 },
    }],
  });
  Region.inspect(sentinelCtx, snapForAdj,
    { ref: { kind: 'bound', scope: 'root', id: 1 } },
    countProp([0, 1, 5, 6], 'max', 0));
  Region.candidates(sentinelCtx, snapForAdj);
  for (const _ of Region.generate(sentinelCtx, snapForAdj, { target: { cell: 0 } })) break;
  assert.equal(JSON.stringify(sentinelCtx.adj), adjBefore, '不得修改 ctx.adj');

  return {
    flagsPrecision: {
      exactWithFlags: { lowerBound: 5, residual: 2, flagsInGroup: 1, flagsAll: 3 },
      minClamp: { lowerBound: 2, residual: 0, flagsAll: 2 },
      rawTotalWithFlag: { lowerBound: 3, flagsAll: 1 },
      componentWithFlagRejected: true,
    },
    modes: {
      bothUses: Region.ruleMode({ snake: true, conn: true }),
      connNeighbours: Region.componentAt('conn', 3, diagCtx.facts, 0).unknown,
      snakeNeighbours: Region.componentAt('snake', 3, diagCtx.facts, 0).unknown,
    },
    rawClueRejected: true,
    visibleAncestorAccepted: true,
    invisibleAncestorRejected: true,
    adjUnchanged: true,
  };
}

function checkViewCompleteness() {
  const sample = checkSample('view-source', ORIGINAL, ['source', OP, 'count-fill']);
  const { proof, trace } = sample;
  assert.throws(() => View.render(proof, { ...structuredClone(trace), steps: trace.steps.slice(0, 2) }),
    /根步骤与 trace 长度不符|完整 trace|零上界步骤后必须紧接/,
    '缺少收尾步骤的 trace 必须被 View 拒绝');
  const tampered = structuredClone(trace);
  tampered.steps[2].after[0] = -1;
  assert.throws(() => View.render(proof, tampered), /收尾步骤重放后的盘面不符/,
    '错误重放状态必须被 View 拒绝');

  // View only explains ordinary clue readings. [P] and [N] change the
  // reading semantics just like the other unsupported readers.
  for (const field of ['liar', 'wall', 'multi', 'cross', 'e', 'p', 'cancellation']) {
    const unsupported = structuredClone(proof);
    unsupported[field] = true;
    assert.throws(() => View.render(unsupported, trace), /普通计数来源/,
      `View 必须拒绝非普通读法 ${field}`);
  }

  // Append a valid but unused public count step after the fill. View must not
  // silently ignore an extra trace entry.
  const extraProof = structuredClone(proof);
  const remaining = trace.steps.at(-1).after
    .flatMap((value, cell) => value === -1 ? [cell] : []);
  extraProof.root.steps.push({
    kind: 'bound', id: 2,
    bound: { cells: remaining, side: 'exact', value: 10 },
    rule: { type: 'source', from: [{ kind: 'total' }] },
  });
  const extraChecked = P.verifyProof(structuredClone(extraProof));
  assert.equal(extraChecked.ok, true, '追加的无关步骤本身应能公共重放');
  assert.throws(() => View.render(extraProof, extraChecked.trace),
    /完整 trace|紧接最后一步/, '带多余步骤的 trace 不得合入一张卡');

  // A single-cell component uses the reserved target letter A, no group
  // colouring, and keeps the same direct wording.
  const singleBoard = {
    rows: ['.???', '?...', '....', '....'],
    snake: true,
    total: 2,
    clues: [],
    evidence: [{ kind: 'snake' }, { kind: 'total', value: 2 }],
    target: { cell: 0, value: 0 },
  };
  const singleFound = P.proveHint(inputOf(singleBoard));
  assert.equal(singleFound.ok, true, '单格目标公共入口失败：' + singleFound.error);
  const singleChecked = P.verifyProof(structuredClone(singleFound.proof));
  assert.equal(singleChecked.ok, true, singleChecked.errors.join('；'));
  const singleRendered = View.render(singleFound.proof, singleChecked.trace);
  assert.equal(singleRendered.cards.length, 1);
  const singleCard = singleRendered.cards[0];
  assert.equal(stripHtml(singleCard.title).trim(), 'A 为空');
  assert.equal(singleCard.opts.letters.get(0), 'A');
  assert.equal(singleCard.opts.regionColors.size, 0, '单格结论不应染成多格色区');
  assert(singleCard.references.singles.includes(0), '单格结论必须引用目标字母 A');
  assert(singleRendered.text.includes('放不下这么多雷') &&
    !singleRendered.text.includes('有雷时'), '单格正文也必须是直接结构叙述');
  return {
    missingStepRejected: true,
    tamperedAfterRejected: true,
    extraStepRejected: true,
    singleCard: {
      cards: 1,
      title: stripHtml(singleCard.title).trim(),
      letter: singleCard.opts.letters.get(0),
      regionColors: singleCard.opts.regionColors.size,
    },
  };
}

function find(ctx, initial, target, fixture) {
  assert(fixture && fixture.board, '必须传入含 board 的独占样例');
  if (ctx) {
    assert.deepEqual(ctx.rows, fixture.board.rows, 'ctx.rows 与样例不符');
    assert.deepEqual(ctx.target, fixture.board.target, 'ctx.target 与样例不符');
    if (fixture.board.clues) assert.deepEqual(ctx.clues, fixture.board.clues, 'ctx.clues 与样例不符');
  }
  if (initial && target) {
    assert.equal(initial[target.cell], -1, '目标格在传入状态中必须未定');
  }
  const fixtureName = fixture === ORIGINAL ? 'original' : 'promoted';
  const expected = fixture === ORIGINAL
    ? ['source', OP, 'count-fill']
    : ['source', 'source', 'sum', OP, 'count-fill'];
  return checkSample(fixtureName, fixture, expected).proof.root;
}

function main() {
  const original = checkOriginal();
  const promoted = checkPromoted();
  const guards = checkFlagsAndRejections();
  const view = checkViewCompleteness();
  const report = {
    original: {
      ops: original.accepted.trace.steps.map(entry => entry.step.op || entry.step.rule?.type),
      verified: original.accepted.checked.ok,
      viewCards: original.accepted.rendered.cards.length,
      cardTitle: stripHtml(original.accepted.rendered.cards[0].title),
      publicRender: original.accepted.publicRender,
      audit: original.accepted.audit,
      completeTenMineSnakes: original.enumeration,
      loweredRejection: original.loweredRejection,
    },
    promoted: {
      ops: promoted.accepted.trace.steps.map(entry => entry.step.op || entry.step.rule?.type),
      verified: promoted.accepted.checked.ok,
      total: promoted.accepted.proof.total,
      clues: promoted.accepted.proof.clues,
      lowerBound: promoted.accepted.analysis.lowerBound,
      componentSize: promoted.accepted.analysis.componentSize,
      viewCards: promoted.accepted.rendered.cards.length,
      cardTitle: stripHtml(promoted.accepted.rendered.cards[0].title),
      publicRender: promoted.accepted.publicRender,
      audit: promoted.accepted.audit,
      individualSources: promoted.individualSources,
      loweredRejection: promoted.loweredRejection,
    },
    guards,
    view,
  };
  console.log(JSON.stringify(report, null, 2));
}

module.exports = {
  find,
  inputOf,
  contextOf,
  checkSample,
  checkOriginal,
  checkPromoted,
  checkFlagsAndRejections,
  checkViewCompleteness,
};

if (require.main === module) {
  try { main(); } catch (error) {
    console.error(error && error.stack || error);
    process.exitCode = 1;
  }
}
