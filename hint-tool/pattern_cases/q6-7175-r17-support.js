'use strict';
// Shared acceptance support for the Q-board instances. Discovery receives only
// the board, target, authorized evidence and search budgets. It never receives
// a group choice, a proof template or an expected conclusion shape.
const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Engine = require('../engine');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Cases = require('../proof_cases');
const Algebra = require('../proof_algebra_view');
const QuadGroupCover = require('../proof_quad_group_cover');
const Prover = require('../prover');

const registry = Composition.registry;
const runtime = Certificate.createRuntime(registry);
const existingGenerateOperators = runtime.generateOperators;
const SEARCH = Object.freeze({
  ms: 1500,
  work: 4000,
  checks: 512,
  maxStates: 16,
  maxDepth: 0,
  propagationWork: 0,
  avoidRefutation: true,
});

// Observation only: the sidecar keeps structured copies of candidates emitted
// by the new discovery pass so the acceptance test can check that it actually
// ran on a published whole. Search itself never reads this log.
const observedProposals = [];
const plain = value => String(value).replace(/<[^>]*>/g, '');
const sorted = cells => cells.slice().sort((a, b) => a - b);
const sameCells = (a, b) => a.length === b.length &&
  sorted(a).every((cell, index) => cell === sorted(b)[index]);

function context(board) {
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows));
  const facts = Array.from(Core.parseRows(N, board.rows));
  assert(Core.validTarget(board.target, N * N));
  assert.equal(facts[board.target.cell], -1, '目标格必须是未知格');
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, board.clues || [],
    false, false, false), null);
  return {
    N,
    n: N * N,
    rows: board.rows.slice(),
    clues: structuredClone(board.clues || []),
    facts,
    adj: Core.buildAdj(N),
    target: { ...board.target },
    version: 2,
    total: board.total,
    quad: board.quad === true,
  };
}

// Observe the registered production queue without adding or selecting candidates.
function generateOperators(ctx, state, objective, session) {
  const stream = existingGenerateOperators(ctx, state, objective, session);
  return {
    ...stream,
    advance(slice) {
      const next = stream.advance(slice);
      if (next.status === 'candidate')
        observedProposals.push(structuredClone(next.candidate));
      return next;
    },
  };
}

const services = Object.freeze({
  ...runtime,
  generateOperators,
});

function search(ctx, initial, target) {
  return Cases.generateProof(ctx, Array.from(initial), target, SEARCH, services);
}

function unknownMines(ctx) {
  return ctx.facts.flatMap((value, cell) => value === -1 ? [cell] : []);
}

function clueWholeCells(ctx, clue) {
  return sorted(ctx.adj[clue.cell].filter(cell => ctx.facts[cell] === -1));
}

function clueMatches(ctx, mines) {
  return ctx.clues.every(clue => {
    const seen = ctx.adj[clue.cell].filter(cell => mines.has(cell)).length;
    return seen === clue.value;
  });
}

// Fixture validation only. The proof search and public checker receive only
// board state and authorized evidence; fullMines stays outside both objects.
function checkFixture(ctx, fixture, derived) {
  const fullMines = fixture.fullMines;
  const flags = ctx.facts.flatMap((value, cell) => value === 1 ? [cell] : []);
  const unknown = unknownMines(ctx);
  assert(unknown.includes(ctx.target.cell), '目标格必须是未知格');
  assert(fullMines && fullMines.length, '需要完整布局作样例自检');
  const mines = new Set(fullMines);
  assert.equal(mines.size, fullMines.length, '完整布局不能重复列出格子');
  for (const cell of flags) assert(mines.has(cell), '完整布局遗漏已知旗 ' + cell);
  for (const cell of fullMines) {
    assert(ctx.facts[cell] === 1 || ctx.facts[cell] === -1,
      '完整布局把已知安全格 ' + cell + ' 设成了雷');
  }
  for (const block of Engine.quadBlocks(ctx.N)) {
    assert(block.some(cell => mines.has(cell)), '[Q] 方块没有雷：' + block);
  }
  assert(clueMatches(ctx, mines), '完整布局不符合授权线索读数');
  assert(!mines.has(ctx.target.cell), '目标格在完整布局中应为空');

  if (derived) {
    assert(!Number.isInteger(ctx.total), '发布格组样例不能依赖全盘总雷数');
    assert(ctx.clues.length > 0, '发布格组样例需要普通线索');
    assert(unknown.length <= 16, '小例自检只枚举少量未知格');
    const models = [];
    for (let mask = 0; mask < 1 << unknown.length; mask++) {
      const candidate = new Set(flags);
      for (let i = 0; i < unknown.length; i++) {
        if (mask & (1 << i)) candidate.add(unknown[i]);
      }
      if (!Engine.quadBlocks(ctx.N).every(block => block.some(cell => candidate.has(cell)))) continue;
      if (!clueMatches(ctx, candidate)) continue;
      models.push(candidate);
    }
    assert(models.length > 0, '盘面应至少有一个满足 [Q] 与授权线索的布局');
    assert(models.every(model => !model.has(ctx.target.cell)),
      '所有满足 [Q] 与授权线索的布局都必须让目标为空');
    return;
  }

  const remaining = ctx.total - flags.length;
  assert(remaining > 0 && remaining < unknown.length, '未知格中的剩余雷数必须合法');
  assert.equal(fullMines.length, ctx.total, '完整布局的总雷数必须与证据一致');
}

function groupCellsFor(ctx, ref) {
  assert.equal(ref.kind, 'quad', '下界组只能来自 [Q] 或已发表的 [Q] 事实');
  assert(Number.isInteger(ref.top));
  const block = Engine.quadBlock(ctx.N, ref.top);
  assert(block && block.length === 4, '无效的 2×2 方块：' + ref.top);
  assert(!block.some(cell => ctx.facts[cell] === 1), '证书引用了含已知雷的方块');
  const cells = block.filter(cell => ctx.facts[cell] === -1).sort((a, b) => a - b);
  assert(cells.length > 0, '证书引用了没有未知格的方块');
  return cells;
}

function checkCardBasics(ctx, proof, title) {
  const { cards } = Algebra.unifiedProofCards(proof);
  assert.equal(cards.length, 1, '应只生成一张结论卡');
  const card = cards[0];
  assert.equal(card.number, 1);
  assert.equal(plain(card.title), title);
  assert(!/[?？]\s*$/.test(plain(card.title)));
  assert.equal(card.opts.targetCell, ctx.target.cell);
  assert.equal(card.opts.letters.get(ctx.target.cell), 'A');
  const text = plain(card.text);
  for (const forbidden of ['名额', '容量', '份雷', '联立', '反证', '分类',
    '枚举', '假设', '=', '≥', '≤', ' + ']) {
    assert(!text.includes(forbidden), '图卡不应出现抽象术语或算式：' + forbidden);
  }
  const html = Algebra.renderUnifiedProofHtml(proof);
  const rendered = Algebra.renderUnifiedProofText(proof);
  assert(html.includes('class="pfig"'));
  assert(html.includes('data-proof-number="1"'));
  assert(!/\b(?:undefined|NaN)\b/.test(html));
  assert(rendered.includes('定理：目标必为空。'));
  assert(!/名额|容量|份雷|联立|反证|分类|枚举|假设| = |≥|≤/.test(rendered));
  return card;
}

function validateTotalProof(ctx, proof, found) {
  assert.equal(found.node.steps.length, 1, '该证据应直接收束为一步');
  const step = found.node.steps[0];
  assert.equal(step.kind, 'bound');
  assert.equal(step.rule?.type, 'remainder');
  assert.equal(step.bound?.side, 'max');
  assert.equal(step.bound?.value, 0);
  assert.deepEqual(step.bound.cells, [ctx.target.cell]);
  assert.deepEqual(step.conclusions, [{ cell: ctx.target.cell, val: 0 }]);
  assert.equal(step.rule.from[0].kind, 'total');
  const groupRefs = step.rule.from.slice(1);
  assert(groupRefs.length >= 1, '需要一个或多个单位下界组');
  assert(groupRefs.every(ref => ref.kind === 'quad'),
    '目标推导只能读取 total 与 quad，不能读取盘面数字或其它证据');

  const flags = ctx.facts.filter(value => value === 1).length;
  const remaining = ctx.total - flags;
  const unknown = unknownMines(ctx);
  assert.equal(remaining, groupRefs.length, '每个单位下界恰好用掉一颗未知雷');
  const groups = groupRefs.map(ref => groupCellsFor(ctx, ref));
  const used = groups.flat();
  assert.equal(new Set(used).size, used.length, '下界组必须两两不重叠');
  assert.deepEqual(sorted([...used, ...step.bound.cells]), sorted(unknown),
    '下界组与目标格应覆盖全部未知格');
  assert(!used.includes(ctx.target.cell), '目标格不能落在任何一个下界组内');

  const card = checkCardBasics(ctx, proof, '绿框 A为空');
  const text = plain(card.text);
  assert(text.includes(`全盘未知格只剩 ${remaining} 颗雷。`));
  assert(text.includes('各至少有一颗雷，且互不重叠。'));
  assert(text.includes(`这些雷全在这 ${groups.length} 组中`));
  assert(text.includes('所以绿框 A是空。'));
  assert.equal(card.opts.clueBadges.size, 0, '证据没有 clue，图卡不能标记线索序号');
  assert.equal(card.opts.useCells.size, 0);
  assert.deepEqual([...new Set(card.opts.newCells)], [ctx.target.cell]);

  const colors = groups.map(group => {
    const assigned = new Set(group.map(cell => card.opts.regionColors.get(cell)));
    assert.equal(assigned.size, 1, '同一个下界组应使用同一种染色');
    const color = assigned.values().next().value;
    assert(color, '下界组应有可见染色');
    return color;
  });
  assert.equal(new Set(colors).size, groups.length, '不同下界组应使用不同染色');
  assert(groups.every(group => group.every(cell => card.opts.regionColors.has(cell))),
    '每个下界组的所有未知格都应着色');
  return { step, groups, colors, card };
}

function quadTopOfSource(step) {
  if (!step || step.kind !== 'bound' || step.rule?.type !== 'source') return null;
  const ref = Array.isArray(step.rule.from) ? step.rule.from[0] : null;
  return ref?.kind === 'quad' && Number.isInteger(ref.top) ? ref.top : null;
}

function validatePublishedWholeChain(ctx, proof, checked, goalEntries, finalEntry, wholeEntry) {
  const wholeStep = wholeEntry.step;
  const wholeRef = { kind: 'bound', scope: 'root', id: wholeStep.id };
  const clueRef = wholeStep.rule?.from?.[0];
  assert.equal(clueRef?.kind, 'clue', '整体必须先由普通线索发布');
  const clue = ctx.clues.find(item => item.cell === clueRef.cell);
  assert(clue, '整体来源必须是已授权的普通线索');
  assert(wholeStep.bound.side === 'exact' || wholeStep.bound.side === 'max');
  assert.equal(wholeStep.bound.value, clue.value);
  assert(sameCells(wholeStep.bound.cells, clueWholeCells(ctx, clue)),
    '发布的整体格组必须正是该线索的未知邻格');

  const finalStep = finalEntry.step;
  assert.equal(finalStep.rule?.type, 'remainder');
  assert.deepEqual(finalStep.rule.from[0], wholeRef,
    '目标余数必须直接读取先发布的整体格组');
  const traceFinal = checked.trace.steps[finalEntry.index];
  assert.deepEqual(traceFinal.refs[0], wholeRef, '公共回放的实际读链应包含该整体引用');
  const readCells = new Set((traceFinal.reads || []).map(read => read.cell));
  assert(wholeStep.bound.cells.every(cell => readCells.has(cell)),
    '公共回放读取了整体格组内的每个未知格');

  const byId = new Map(goalEntries.filter(entry => entry.step.kind === 'bound')
    .map(entry => [entry.step.id, entry]));
  const groups = [];
  for (const ref of finalStep.rule.from.slice(1)) {
    if (ref.kind === 'quad') {
      groups.push({ cells: groupCellsFor(ctx, ref), top: ref.top });
      continue;
    }
    assert.equal(ref.kind, 'bound', '余数的下界输入应为已发表事实或原始 quad');
    const entry = byId.get(ref.id);
    assert(entry, '余数引用必须位于目标依赖链中');
    const top = quadTopOfSource(entry.step);
    if (top !== null) {
      groups.push({ cells: entry.step.bound.cells.slice(), top });
    } else {
      const inner = entry.step.rule || {};
      if (inner.type === 'source' && inner.from?.[0]?.kind === 'quad') {
        groups.push({ cells: entry.step.bound.cells.slice(), top: inner.from[0].top });
      } else {
        assert.equal(entry.step.bound.value, 1, '每个单位下界组只消耗一颗雷');
        groups.push({ cells: entry.step.bound.cells.slice(), top: null });
      }
    }
  }
  assert(groups.length >= 1, '必须使用至少一个已包含在整体中的下界组');
  const wholeCells = sorted(wholeStep.bound.cells);
  const used = groups.flatMap(group => group.cells);
  assert.equal(new Set(used).size, used.length, '下界组之间不能重叠');
  assert(used.every(cell => wholeCells.includes(cell)), '下界组必须全部包含在整体格组内');
  assert(!used.includes(ctx.target.cell), '目标格必须留在下界组并集之外');
  assert.equal(groups.length, wholeStep.bound.value,
    '整体中的雷数应恰好由这些单位下界组用尽');
  assert.deepEqual(sorted(finalStep.bound.cells), [ctx.target.cell]);

  const initial = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });
  const sourceEffect = runtime.inspectOperator(ctx, initial, wholeStep);
  assert(sourceEffect, '普通线索发布整体的步骤应被公共检查器接受');
  const afterSource = State.commitChecked(initial, sourceEffect);
  assert(afterSource, '普通线索的 count.source 应能提交为已发表事实');
  const proposals = [...QuadGroupCover.propose(ctx, State.snapshot(afterSource), ctx.target)];
  assert(proposals.length > 0, '发布整体后，propose 应自然产出目标余数');
  const helperStep = proposals[0].steps[0];
  assert.equal(helperStep.rule?.type, 'remainder');
  assert.deepEqual(helperStep.rule.from[0], wholeRef,
    'propose 的首个候选应读取刚发布的整体格组');

  const node = {
    scope: 'root',
    imports: [],
    assumptions: [],
    steps: [structuredClone(wholeStep), structuredClone(helperStep)],
    finish: { type: 'goal' },
    direct: true,
  };
  const replay = runtime.replayNode(ctx, node, initial, { type: 'goal', target: ctx.target }, []);
  assert.equal(replay.status, 'proved', '公共 replay 应接受 count.source → remainder 的完整直证');
  assert.equal(replay.trace.steps.length, 2);
  assert.deepEqual(replay.trace.steps[0].refs[0], clueRef);
  assert.deepEqual(replay.trace.steps[1].refs[0], wholeRef,
    '公共 replay 的 remainder 实际读取已发布的整体引用');
  const helperGoal = runtime.directGoalSteps(replay.trace, ctx.target);
  assert.deepEqual(helperGoal.map(entry => entry.step.rule?.type), ['source', 'remainder']);
  const helperProof = { ...proof, root: node };
  const helperChecked = runtime.verifyProof(helperProof);
  assert.equal(helperChecked.ok, true, helperChecked.errors.join('；'));
  assert.equal(helperChecked.trace.assumptions.length, 0);

  return { wholeStep, wholeRef, finalStep, groups };
}

function validateDerivedProof(ctx, proof, found, checked) {
  assert(found.node.steps.length <= 4, '小例应保持短直证');
  const goalEntries = Certificate.directGoalSteps(checked.trace, ctx.target);
  assert(goalEntries.length >= 2, '目标依赖链应包含发布整体与目标余数');
  const finalEntry = goalEntries.at(-1);
  const step = finalEntry.step;
  assert.equal(step.kind, 'bound');
  assert.equal(step.rule?.type, 'remainder');
  assert.equal(step.bound?.side, 'max');
  assert.equal(step.bound?.value, 0);
  assert.deepEqual(step.bound.cells, [ctx.target.cell]);
  assert.deepEqual(step.conclusions, [{ cell: ctx.target.cell, val: 0 }]);
  assert.equal(step.rule.from[0].kind, 'bound');
  assert(step.rule.from.slice(1).every(ref => ['bound', 'quad'].includes(ref.kind)));

  const wholeRef = step.rule.from[0];
  const wholeEntry = goalEntries.find(entry =>
    entry.step.kind === 'bound' && entry.step.id === wholeRef.id &&
    entry.step.rule?.type === 'source' &&
    entry.step.rule.from?.[0]?.kind === 'clue');
  assert(wholeEntry, '目标余数读取的整体必须由普通线索 count.source 发布');
  const chain = validatePublishedWholeChain(ctx, proof, checked, goalEntries, finalEntry, wholeEntry);

  const card = checkCardBasics(ctx, proof, '绿框 A为空');
  const text = plain(card.text);
  const clue = ctx.clues.find(item => item.cell === wholeEntry.step.rule.from[0].cell);
  const badge = card.opts.clueBadges.get(clue.cell);
  assert(badge, '图卡应给授权线索编号');
  assert(text.includes(`线索 ${badge}读数为 ${clue.value}`));
  assert(text.includes('[Q]'));
  assert(text.includes('得到绿框 A为空。'));
  assert(card.opts.useCells.has(clue.cell), '图卡应标出线索用途');
  assert([...card.opts.newCells].includes(ctx.target.cell), '图卡应标出推出的空目标');

  const colors = chain.groups.map(group => {
    const assigned = new Set(group.cells.map(cell => card.opts.regionColors.get(cell)));
    assert.equal(assigned.size, 1, '同一个下界组应使用同一种染色');
    const color = assigned.values().next().value;
    assert(color, '下界组应有可见染色');
    return color;
  });
  assert.equal(new Set(colors).size, chain.groups.length, '不同下界组应使用不同染色');
  const tops = chain.groups.map(group => group.top).filter(Number.isInteger);
  for (const top of tops) assert(card.opts.quadTops.includes(top), '图卡应保留 [Q] 方块标记 ' + top);
  return { step, groups: chain.groups.map(group => group.cells), colors, card };
}

function validateProof(ctx, proof, found, checked, derived) {
  assert.equal(found.status, 'proved');
  assert.equal(found.node.direct, true);
  assert.equal(checked.ok, true, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));
  return derived
    ? validateDerivedProof(ctx, proof, found, checked)
    : validateTotalProof(ctx, proof, found);
}

function validatePremises(ctx, initial, proofInfo) {
  const { step, groups } = proofInfo;
  const state = State.createState(ctx, initial, { scope: 'root', version: 2 });
  assert(runtime.inspectOperator(ctx, state, step), '完整前提应被公共检查器接受');

  const noTotalStep = structuredClone(step);
  noTotalStep.rule.from = noTotalStep.rule.from.slice(1);
  assert.equal(runtime.inspectOperator(ctx, state, noTotalStep), null,
    '删去 total 后同一个 remainder 必须被拒绝');
  const noQuadCtx = { ...ctx, quad: false };
  assert.equal(runtime.inspectOperator(noQuadCtx, state, step), null,
    '删去 quad 证据后同一个 remainder 必须被拒绝');
  for (let index = 1; index < step.rule.from.length; index++) {
    const reduced = structuredClone(step);
    reduced.rule.from.splice(index, 1);
    assert.equal(runtime.inspectOperator(ctx, state, reduced), null,
      '删去任一下界组后 remainder 必须被拒绝');
  }

  const withoutTotal = search({ ...ctx, total: null }, initial, ctx.target);
  assert.notEqual(withoutTotal.status, 'proved', '删去 total 后不应再得到目标为空直证');
  const withoutQuad = search({ ...ctx, quad: false }, initial, ctx.target);
  assert.notEqual(withoutQuad.status, 'proved', '删去 quad 后不应再得到目标为空直证');
}

function validatePromotion(ctx, initial, proofInfo, enabled) {
  if (!enabled) return;
  const { step, groups } = proofInfo;
  const selected = step.rule.from.slice(1).map(ref => ref.top);
  const byTop = new Map();
  for (const block of Engine.quadBlocks(ctx.N)) {
    if (block.some(cell => ctx.facts[cell] === 1)) continue;
    const cells = block.filter(cell => ctx.facts[cell] === -1);
    if (cells.length) byTop.set(block[0], cells);
  }
  const blocks = [...byTop.entries()];
  const k = selected.length;
  function packings(excluded = null) {
    const found = [];
    function visit(start, used, chosen) {
      if (chosen.length === k) {
        found.push(chosen.slice().sort((a, b) => a - b));
        return;
      }
      for (let i = start; i < blocks.length; i++) {
        const [top, cells] = blocks[i];
        if (top === excluded || cells.some(cell => used.has(cell))) continue;
        cells.forEach(cell => used.add(cell));
        chosen.push(top);
        visit(i + 1, used, chosen);
        chosen.pop();
        cells.forEach(cell => used.delete(cell));
      }
    }
    visit(0, new Set(), []);
    return found;
  }
  const complete = packings();
  const selectedSorted = selected.slice().sort((a, b) => a - b);
  assert.equal(complete.length, 1, '推广盘的五组不交覆盖应由全部 [Q] 方块唯一产生');
  assert.deepEqual(complete[0], selectedSorted, '生产搜索选中的应是唯一五组覆盖');
  for (const omitted of selected) {
    assert.equal(packings(omitted).length, 0,
      '删去任一所选组后，不应再由其它 [Q] 方块补成五组不交覆盖');
    const remaining = selected.filter(top => top !== omitted);
    const witness = [ctx.target.cell, ...remaining.map(top => byTop.get(top)[0])];
    assert.equal(new Set(witness).size, k);
    assert(witness.every(cell => ctx.facts[cell] === -1));
    const mineSet = new Set(witness);
    assert.equal(mineSet.size, ctx.total - ctx.facts.filter(value => value === 1).length);
    assert(mineSet.has(ctx.target.cell));
    assert(remaining.every(top => byTop.get(top).some(cell => mineSet.has(cell))),
      '其它四组仍各至少有一雷');
    assert(!byTop.get(omitted).some(cell => mineSet.has(cell)),
      '删去该组前提后，存在目标为雷且其余前提全都成立的计数反模型');
  }
  assert.equal(groups.length, 5);
}

// Check published exact/max whole collection directly through the same
// discovery entry. The k=1 case also exercises the natural single-group path.
function validatePublishedWholeCollection(ctx) {
  const st = Array.from({ length: 16 }, () => 0);
  for (const cell of [2, 8, 9]) st[cell] = -1;
  const syntheticCtx = { ...ctx, total: undefined, clues: [], quad: true };
  for (const side of ['exact', 'max']) {
    for (const kind of ['bound', 'prop']) {
      const fact = kind === 'bound'
        ? {
            kind: 'bound',
            scope: 'root',
            id: 7,
            content: { cells: [2, 8, 9], side, value: 1 },
          }
        : {
            kind: 'prop',
            scope: 'root',
            id: 7,
            content: {
              theory: 'count',
              body: { cells: [2, 8, 9], side, value: 1 },
            },
          };
      const snapshot = {
        version: 2,
        scope: 'root',
        st,
        facts: [fact],
      };
      const proposals = [...QuadGroupCover.propose(syntheticCtx, snapshot, syntheticCtx.target)];
      const step = proposals.flatMap(proposal => proposal.steps).find(candidate =>
        candidate.rule?.type === 'remainder' &&
        candidate.rule.from?.[0]?.kind === kind &&
        candidate.rule.from[0].id === 7);
      assert(step, `propose 应收集已发表的 ${side} ${kind} 整体格组`);
      assert.equal(step.bound.side, 'max');
      assert.equal(step.bound.value, 0);
      assert(step.bound.cells.includes(2));
      assert(step.rule.from.slice(1).some(ref => ref.kind === 'quad' || ref.kind === 'bound'),
        '整体内至少一个单位下界组应参与组合');
    }
  }
}

function find(ctx, initial, target, fixture = {}) {
  const derived = fixture.derivedWhole === true;
  if (derived) {
    assert(ctx.quad && !Number.isInteger(ctx.total), '发布格组样例只启用 quad 与普通线索');
    assert(ctx.clues.length > 0, '发布格组样例需要至少一条授权线索');
  } else {
    assert(ctx.quad && Number.isInteger(ctx.total), '样例必须只启用 quad 与 total 证据');
    assert.equal(ctx.clues.length, 0, '证明入口不得读取盘面数字');
  }
  // Search, replay and the public writer get only board state, target and
  // authorized evidence. Fixture-only arrays stay outside this object.
  const proofCtx = {
    N: ctx.N,
    n: ctx.n,
    rows: ctx.rows.slice(),
    clues: ctx.clues.slice(),
    facts: Array.from(ctx.facts),
    adj: ctx.adj,
    target: { ...target },
    version: 2,
    total: ctx.total,
    quad: ctx.quad,
  };
  checkFixture(proofCtx, fixture, derived);
  const evidence = [{ kind: 'quad' },
    ...(Number.isInteger(proofCtx.total) ? [{ kind: 'total', value: proofCtx.total }] : []),
    ...proofCtx.clues.map(clue => ({ kind: 'clue', ...clue }))];
  const result = Prover.proveHint({ N: proofCtx.N, rows: proofCtx.rows,
    quad: true, target: { ...target }, evidence });
  assert.equal(result.ok, true, '默认生产入口未找到证明：' + result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2, '默认入口应选择统一证书');
  assert.equal(proof.mode, 'direct', '默认入口应选择直接证明');
  const found = { status: 'proved', node: proof.root };
  const checked = Prover.verifyProof(proof);
  const info = validateProof(proofCtx, proof, found, checked, derived);
  if (derived) {
    validatePublishedWholeCollection(proofCtx);
  } else {
    validatePremises(proofCtx, initial, info);
    validatePromotion(proofCtx, initial, info, fixture.promotionCheck === true);
  }
  return found.node;
}

function main(names) {
  const selected = names.length
    ? names
    : ['q6-7175-r17-original', 'q6-7175-r17-promoted', 'q6-7175-r17-derived-whole'];
  for (const name of selected) {
    const pattern = require('./' + name);
    const ctx = context(pattern.board);
    find(ctx, ctx.facts, ctx.target, pattern.fixture || {});
    console.log('PASS ' + name + ' · 同一 Cases 生产搜索 · 公共重放与图卡通过');
  }
}

module.exports = {
  registry,
  runtime,
  services,
  SEARCH,
  context,
  generateOperators,
  search,
  find,
  run: main,
  observedProposals,
};

if (require.main === module) main(process.argv.slice(2));
