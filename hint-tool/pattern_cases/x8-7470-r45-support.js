'use strict';

/*
 * Research acceptance and diagnostics for the generic [X] source-union
 * tightness candidate.
 *
 * Production code lives in proof_x_overlap_tight_source.js and
 * proof_x_overlap_tight_view.js. This support file owns:
 *   - the research diagnostics (ATTEMPTS, properSolvedCount, analyzeAttempts);
 *   - the isolated promotion boards and acceptance checks;
 *   - the direct production-candidate entry used by check_pattern cases;
 *   - the public-default acceptance entry used by check_pattern.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('../proof_core');
const State = require('../proof_state');
const Composition = require('../proof_composition');
const Operators = require('../proof_operators');
const Certificate = require('../proof_certificate');
const CrossSource = require('../proof_cross_count_source');
const Cross = require('../cross_proof');
const P = require('../prover');
const Source = require('../proof_x_overlap_tight_source');
const View = require('../proof_x_overlap_tight_view');

const ORIGINAL_CASE =
  '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/22e56322e6e1d6c5.json';

const ORIGINAL = Object.freeze({
  N: 8,
  cross: true,
  reach: 2,
  total: 26,
  rows: [
    '1F?F.3..',
    '?F34FF..',
    '24F3F4?1',
    '23213F?.',
    'FFF44FF.',
    'FF4225FF',
    '?.FF343F',
    '1?23FF3?',
  ],
  clues: [
    { cell: 5, value: 3 },
    { cell: 23, value: 1 },
  ],
  target: { cell: 7, value: 0 },
});

/*
 * Genuinely three-source promotion. The three crosses meet only at the target,
 * each has two exclusive unknown cells for a reading of one, and two outside
 * unknown cells bring the total to five. Any two sources plus the total still
 * allow the target to be either mine or empty; all three are required.
 */
const PROMOTED = Object.freeze({
  N: 9,
  cross: true,
  reach: 2,
  total: 5,
  rows: [
    '????.????',
    '????.????',
    '????1????',
    '?????????',
    '..1?.?1..',
    '?????????',
    '?????????',
    '?????????',
    '???????..',
  ],
  clues: [
    { cell: 22, value: 1 },
    { cell: 38, value: 1 },
    { cell: 42, value: 1 },
  ],
  target: { cell: 40, value: 0 },
});

/*
 * Genuine outside=0 promotion. Every unknown cell belongs to the two source
 * crosses, so the union is the whole unknown set and the total source itself
 * gives the union exact count. A positive outside group is not required.
 */
const OUTSIDE_ZERO = Object.freeze({
  N: 5,
  cross: true,
  reach: 1,
  total: 2,
  rows: [
    '?????',
    '??.??',
    '?.1.?',
    '??.??',
    '?.1.?',
  ],
  clues: [
    { cell: 12, value: 1 },
    { cell: 22, value: 1 },
  ],
  target: { cell: 17, value: 0 },
});

/*
 * Anchor reading 2: the union still works, but the final step must fall back
 * to remainder + count.fill instead of bool.unique-intersection.
 */
const ANCHOR_TWO = Object.freeze({
  N: 5,
  cross: true,
  reach: 1,
  total: 4,
  rows: [
    '?????',
    '??.??',
    '?.2.?',
    '??.??',
    '?.2.?',
  ],
  clues: [
    { cell: 12, value: 2 },
    { cell: 22, value: 2 },
  ],
  target: { cell: 17, value: 0 },
});

/*
 * Genuine four-source pagination promotion. Four crosses each have reading
 * one, their union covers every unknown cell, and the total is four. This is
 * the smallest source count that must page two sources per source card.
 */
const FOUR_SOURCES = Object.freeze({
  N: 9,
  cross: true,
  reach: 2,
  total: 4,
  rows: [
    '?????????',
    '?????????',
    '??..?..??',
    '??..?..??',
    '..11.11..',
    '??..?..??',
    '??..?..??',
    '?????????',
    '?????????',
  ],
  clues: [
    { cell: 38, value: 1 },
    { cell: 39, value: 1 },
    { cell: 41, value: 1 },
    { cell: 42, value: 1 },
  ],
  target: { cell: 40, value: 0 },
});

/*
 * Six-source pagination promotion. All six crosses contain the target, the
 * union covers every unknown cell, and each source has an exclusive cell, so
 * source-cover reaches the full sum. Actual cards are computed from pages of
 * two sources, one page-bound summary, and three closing cards (7 cards total).
 */
const MANY_SIX = Object.freeze({
  N: 9,
  cross: true,
  reach: 2,
  total: 6,
  rows: [
    '????.????',
    '????.????',
    '??..1..??',
    '??.....??',
    '..11.11..',
    '??.....??',
    '??..1..??',
    '????.????',
    '????.????',
  ],
  clues: [
    { cell: 38, value: 1 },
    { cell: 39, value: 1 },
    { cell: 41, value: 1 },
    { cell: 42, value: 1 },
    { cell: 22, value: 1 },
    { cell: 58, value: 1 },
  ],
  target: { cell: 40, value: 0 },
});

const X_ZERO = Object.freeze({
  N: 5,
  cross: true,
  reach: 1,
  total: 1,
  rows: [
    '?????',
    '??.??',
    '?.0.?',
    '??.??',
    '?????',
  ],
  clues: [{ cell: 12, value: 0 }],
  target: { cell: 13, value: 0 },
});

const X_FULL = Object.freeze({
  N: 5,
  cross: true,
  reach: 1,
  total: 4,
  rows: [
    '.????',
    '??.??',
    '?.4.?',
    '??.??',
    '????.',
  ],
  clues: [{ cell: 12, value: 4 }],
  target: { cell: 13, value: 1 },
});

const ATTEMPT_IDS = Object.freeze([
  'union-sum-bound',
  'outside-full-fill',
  'single-source-complement',
  'proper-subset-tightness',
  'target-mine-overflow',
  'union-tightness',
  'exclusive-overlap-chain',
]);

// Research diagnostics moved out of the production source module.
const ATTEMPTS = Object.freeze([
  Object.freeze({
    id: 'union-sum-bound',
    relation: 'source-cover bounds the union of any selected exact sources by the sum of their readings',
    targetConclusion: false,
  }),
  Object.freeze({
    id: 'outside-full-fill',
    relation: 'all unknown cells outside a source union can contribute at most their own number of mines',
    targetConclusion: false,
  }),
  Object.freeze({
    id: 'single-source-complement',
    relation: 'one exact source plus every other unknown cell placed as mines compared with the total',
    targetConclusion: 'conditional',
  }),
  Object.freeze({
    id: 'proper-subset-tightness',
    relation: 'whether a strict subset of the selected sources already makes the same union and total tight',
    targetConclusion: false,
  }),
  Object.freeze({
    id: 'target-mine-overflow',
    relation: 'assuming the shared target is a mine and checking whether the outside cells can still meet the total',
    targetConclusion: true,
    directCard: false,
  }),
  Object.freeze({
    id: 'union-tightness',
    relation: 'the source-cover upper bound and the outside full-mine upper bound together consume the whole total',
    targetConclusion: false,
  }),
  Object.freeze({
    id: 'exclusive-overlap-chain',
    relation: 'union exact minus the other-source union cap gives an exclusive lower bound; S1 exact minus that lower bound leaves overlap at most zero',
    targetConclusion: true,
    directCard: true,
  }),
]);

const plain = value => String(value).replace(/<[^>]*>/g, '');
const stepName = step => step.op || step.rule?.type;
const cloneState = values => Array.from(values);
const knownMines = values => Array.from(values).reduce((sum, value) => sum + Number(value === 1), 0);
const UNK = Core.UNK;

function normalizeClues(board) {
  const reach = board.reach ?? 2;
  return (board.clues || []).map(clue => ({
    ...clue, cross: true, reach: clue.reach ?? reach,
  }));
}

function makeContext(board) {
  const N = board.N;
  const facts = Array.from(Core.parseRows(N, board.rows));
  return {
    N,
    n: N * N,
    rows: board.rows.slice(),
    facts,
    clues: normalizeClues(board),
    adj: Core.buildAdj(N),
    cross: true,
    reach: board.reach ?? 2,
    total: board.total,
    target: { ...board.target },
    version: 2,
    multi: false,
    liar: false,
    wall: false,
    cancellation: false,
  };
}

function publicInput(ctx) {
  const evidence = ctx.clues.map(clue => ({
    kind: 'clue', cell: clue.cell, value: clue.value,
    cross: true, reach: clue.reach ?? ctx.reach ?? 2,
  }));
  if (Number.isInteger(ctx.total)) evidence.push({ kind: 'total', value: ctx.total });
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...ctx.target },
    evidence,
    total: ctx.total,
    cross: true,
    reach: ctx.reach,
  };
}

function snapshotOf(ctx, initial) {
  return State.snapshot(State.createState(ctx, initial, { scope: 'root', version: 2 }));
}

function candidateFromProduction(ctx, initial, target) {
  const searchContext = { ...ctx, clues: normalizeClues({ ...ctx, clues: ctx.clues }) };
  const snapshot = snapshotOf(searchContext, initial);
  const iterator = Source.propose(searchContext, snapshot, { type: 'goal', target });
  const next = iterator.next();
  return next.done ? null : next.value;
}

function proofFromCandidate(ctx, candidate, initial) {
  return {
    version: 2,
    N: ctx.N,
    rows: ctx.rows.slice(),
    facts: cloneState(initial),
    clues: normalizeClues(ctx).map(clue => ({ ...clue })),
    cross: true,
    reach: ctx.reach,
    total: ctx.total,
    target: { ...ctx.target },
    mode: 'direct',
    root: {
      scope: 'root', imports: [], assumptions: [], direct: true,
      steps: candidate.steps, finish: { type: 'goal' },
    },
  };
}

/*
 * The pattern-case finder enters the public default prover with no options.
 * It does not supply a candidate, ordering, or a private Cases service.
 */
function find(ctx, initial, target) {
  assert.deepEqual(target, ctx.target, '样例目标必须与上下文一致');
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(ctx.N, ctx.rows)),
    '独立接入的搜索必须从原盘的已知事实出发');
  const result = P.proveHint(publicInput(ctx));
  assert(result.ok, '公共默认入口未找到目标证明：' + result.error);
  assert.equal(result.proof.mode, 'direct', '默认入口必须选到直接证书');
  const checked = P.verifyProof(result.proof);
  assert(checked.ok, checked.errors.join('；'));
  assert(View.render(result.proof, checked.trace), '默认入口必须选到这条可解释关系');
  return result.proof.root;
}

function runPublicDefault(ctx) {
  const result = P.proveHint(publicInput(ctx), {
    alternatives: true,
    preferences: {
      avoidRefutation: true,
      avoidArithmetic: true,
      avoidCases: true,
      avoidImplications: true,
      avoidAttention: true,
    },
  });
  if (!result.ok) return { result, checked: null, ops: [] };
  const checked = P.verifyProof(structuredClone(result.proof));
  return {
    result,
    checked,
    ops: (result.proof.root?.steps || []).map(stepName),
  };
}

function properSolvedCount(selected, evaluated) {
  const full = new Set(selected.indices);
  return evaluated.filter(info => info.indices.length < full.size &&
    info.indices.every(index => full.has(index)) && info.selections.length).length;
}

function analyzeAttempts(ctx, snapshot, target, options = {}) {
  const found = Source.searchSelections(ctx, snapshot, target, options);
  if (!found.sources.length) return [];
  const chosen = found.selections[0] || null;
  const chosenInfo = chosen && found.evaluated.find(info => info.indices.length === chosen.indices.length &&
    info.indices.every((index, at) => index === chosen.indices[at]));
  const basis = chosenInfo || found.evaluated.find(info => info.targetParts >= 2) ||
    found.evaluated[0];
  if (!basis) return [];
  const allUnknown = snapshot.st.flatMap((value, cell) => value === UNK ? [cell] : []);
  const remaining = ctx.total - knownMines(snapshot.st);
  const sourceList = basis.chosen;

  const complements = sourceList.map(source => {
    const outside = allUnknown.filter(cell => !source.cells.includes(cell));
    return {
      cells: source.cells.slice(), value: source.value,
      outside, combined: source.value + outside.length,
    };
  });
  const complementMatches = complements.filter(item => item.combined === remaining);

  let assumption = {
    status: 'undetermined', targetInAll: false, residualUnionCap: null,
    outsideNeeded: null, outsideCells: basis.outside.length,
  };
  if (chosen && basis.chosen.every(source => source.cells.includes(target.cell))) {
    const residual = basis.chosen.map(source => ({
      cells: source.cells.filter(cell => cell !== target.cell),
      value: source.value - 1,
    }));
    if (residual.some(part => part.value < 0)) {
      assumption = {
        status: 'rejected-representation', targetInAll: true,
        residualUnionCap: null, outsideNeeded: remaining, outsideCells: chosen.outside.length,
      };
    } else {
      const residualUnionCap = Source.sourceCoverMaximum(residual);
      const outsideNeeded = remaining - (1 + residualUnionCap);
      const overflow = outsideNeeded > chosen.outside.length;
      assumption = {
        status: overflow ? 'rejected-representation' : 'undetermined',
        targetInAll: true, residualUnionCap, outsideNeeded,
        outsideCells: chosen.outside.length,
      };
    }
  }

  const properSolved = chosen ? properSolvedCount(chosen, found.evaluated) : 0;
  const tightEvaluated = found.evaluated.filter(info => info.unionReachesSum && info.totalTight);
  const attempts = [
    {
      id: 'union-sum-bound',
      status: basis.unionReachesSum ? 'partial' : 'rejected',
      reason: 'source-cover 只给出并集上界，单用仍不能判定重叠目标。',
      detail: {
        sources: basis.chosen.map(source => ({ cells: source.cells, value: source.value })),
        union: basis.union, maximum: basis.unionCap, sumValues: basis.sumValues,
      },
    },
    {
      id: 'outside-full-fill',
      status: basis.outside.length
        ? (remaining >= basis.unionCap ? 'partial' : 'rejected')
        : 'not-needed',
      reason: basis.outside.length
        ? '线外未知格全放雷只给线外上界，单用仍看不出并集该放多少。'
        : '线外没有未知格，并集就是全盘未知组，总雷数直接给出并集的确切雷数。',
      detail: {
        outside: basis.outside, outsideCells: basis.outside.length,
        remaining, unionMaximum: basis.unionCap,
      },
    },
    {
      id: 'single-source-complement',
      status: complementMatches.length ? 'alternative' : 'rejected',
      reason: complementMatches.length
        ? '某一来源与其余全部未知格的满额组合恰好等于总剩余雷数。'
        : '没有任何一个来源单独与其余未知格占满总剩余雷数。',
      detail: { remaining, complements },
    },
    {
      id: 'proper-subset-tightness',
      status: chosen ? (properSolved ? 'shorter' : 'insufficient') : 'open',
      reason: chosen
        ? (properSolved
          ? '严格更小的来源子集已经能完成同一紧界链。'
          : '所选来源的任何严格子集都不能完成同一紧界链。')
        : '当前预算内没有找到紧界来源子集。',
      detail: {
        selectedSize: chosen ? chosen.indices.length : basis.indices.length,
        properSolved,
        evaluatedSizes: [...new Set(found.evaluated.map(info => info.indices.length))],
      },
    },
    { id: 'target-mine-overflow', ...assumption,
      reason: assumption.status === 'rejected-representation'
        ? '假设目标是雷后，线外未知格全放雷仍补不满总剩余雷数。'
        : '当前来源组合下，假设目标是雷没有形成可直接采用的溢出结论。' },
    {
      id: 'union-tightness',
      status: chosen ? 'solved' : tightEvaluated.length ? 'partial' : 'rejected',
      reason: chosen
        ? (basis.outside.length
          ? '并集上界与线外全放雷的上界合起来正好用完总剩余雷数，并集被迫恰为读数之和。'
          : '线外没有未知格，并集就是全盘未知组，总额直接给出并集恰为读数之和。')
        : '尚未同时满足并集达到读数之和与总雷数紧界。',
      detail: {
        unionCap: basis.unionCap, sumValues: basis.sumValues,
        outsideCells: basis.outside.length, remaining,
        unionReachesSum: basis.unionReachesSum, totalTight: basis.totalTight,
      },
    },
    {
      id: 'exclusive-overlap-chain',
      status: chosen ? 'solved' : 'rejected',
      reason: chosen
        ? '并集紧拆分后，其他来源并集上界留下选定来源的独有组下界；该下界占满选定来源后，重叠组至多为零。'
        : '没有同时满足目标重叠、其他来源上界和独有组余量的来源组合。',
      detail: chosen ? {
        selectedSize: chosen.indices.length,
        otherUnion: chosen.otherUnion, otherCap: chosen.otherCap,
        exclusive: chosen.exclusive, exclusiveLower: chosen.exclusiveLower,
        overlap: chosen.overlap, overlapUpper: chosen.overlapUpper,
      } : null,
    },
  ];
  return [{ chosen, attempts, stats: found.stats }];
}

function inspectAttempts(attempts) {
  assert(attempts.length >= 1, '没有任何一组来源产生抽象尝试记录');
  const ids = attempts[0].attempts.map(item => item.id);
  assert.deepEqual(ids, ATTEMPT_IDS, '通用抽象尝试清单必须完整且顺序稳定');
  return Object.fromEntries(attempts[0].attempts.map(item => [item.id, item]));
}

function coloredAtomCount(groups) {
  const unique = new Map();
  for (const group of groups || []) {
    if (!Array.isArray(group) || group.length <= 1) continue;
    const sortedGroup = [...new Set(group)].sort((a, b) => a - b);
    unique.set(sortedGroup.join(','), sortedGroup);
  }
  const sets = [...unique.values()];
  if (!sets.length) return 0;
  const atoms = new Map();
  for (const cell of new Set(sets.flat())) {
    const key = sets.map(set => set.includes(cell) ? '1' : '0').join('');
    atoms.set(key, (atoms.get(key) || 0) + 1);
  }
  return [...atoms.values()].filter(length => length > 1).length;
}

function readerBurden(rendered) {
  const sources = rendered.info.sources;
  const others = rendered.info.others;
  const nonUnit = sources.filter(source => source.value !== 1);
  if (!nonUnit.length) {
    return {
      pending: false,
      reasons: [],
      basis: '所有来源读数都是 1；来源页和汇总卡按来源个数直接陈述上限，收束卡沿用同一卡内的总额、并集和其他来源的单位上界，不要求合并不同来源读数或跨卡累计页上界。',
    };
  }
  const reasons = [];
  if (sources.length > 3) {
    reasons.push('分页来源的读数不全为 1；汇总卡需要把各页不同的上界合成总上界。');
  } else {
    reasons.push('来源读数不全为 1；即使未分页，来源卡与收束卡仍需合并或相减不同读数。');
  }
  if (others.length > 1 && others.some(source => source.value !== 1)) {
    reasons.push('第三张卡还要合并多个其他来源的不同读数。');
  }
  return { pending: true, reasons, basis: reasons.join('') };
}

function inspectBoard(name, board) {
  const ctx = makeContext(board);
  const initial = Core.parseRows(ctx.N, ctx.rows);
  const originalAdj = Core.buildAdj(ctx.N);
  assert.deepEqual(ctx.adj, originalAdj, '候选不得改写 ctx.adj');

  const snapshot = snapshotOf(ctx, initial);
  const found = Source.searchSelections(ctx, snapshot, ctx.target, { maxCandidates: 1 });
  assert.equal(found.selections.length, 1, name + '：通用来源子集搜索应找到唯一最短代表');
  const selected = found.selections[0];
  assert(selected.indices.length >= 2, name + '：来源选择必须至少使用两个来源');
  assert(selected.overlap.includes(ctx.target.cell), name + '：目标必须在选定来源的重叠组中');
  assert(selected.exclusiveLower === selected.anchor.value,
    name + '：独有组下界必须等于选定来源的读数');
  assert.equal(selected.overlapUpper, 0,
    name + '：S1 减去独有组下界后，重叠组上界必须为零');

  const attempts = analyzeAttempts(ctx, snapshot, ctx.target, { maxCandidates: 1 });
  const byId = inspectAttempts(attempts);
  assert.equal(byId['union-sum-bound'].status, 'partial');
  if (selected.outside.length) {
    assert.equal(byId['outside-full-fill'].status, 'partial');
  } else {
    assert.equal(byId['outside-full-fill'].status, 'not-needed');
  }
  assert(['rejected', 'alternative'].includes(byId['single-source-complement'].status),
    '不能把真实存在的单来源补集组合错误记作拒绝');
  assert.equal(byId['proper-subset-tightness'].status, 'insufficient');
  assert.equal(byId['proper-subset-tightness'].detail.properSolved, 0,
    name + '：选中的最短来源集合不能存在已完成同一紧界链的更小子集');
  assert.equal(byId['target-mine-overflow'].status, 'rejected-representation',
    name + '：条件反设虽能发现矛盾，但不能作为直接卡');
  assert.equal(byId['union-tightness'].status, 'solved');
  assert.equal(byId['exclusive-overlap-chain'].status, 'solved');

  const candidate = candidateFromProduction(ctx, initial, ctx.target);
  assert(candidate, name + '：生产候选入口必须找到证书');
  assert(ctx.adj.every((neighbors, cell) =>
    JSON.stringify(neighbors) === JSON.stringify(originalAdj[cell])),
  name + '：生产候选不得改写 ctx.adj');
  const proof = proofFromCandidate(ctx, candidate, initial);
  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, name + '：公共重放失败：' + checked.errors.join('；'));
  assert(proof.mode === 'direct' && proof.root.direct,
    name + '：证书必须是无分支直接证明');
  assert(!checked.trace.assumptions.length &&
    checked.trace.steps.every(entry => !entry.children?.length),
  name + '：公共重放不得出现假设或分支');

  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  const goalOps = used.map(entry => stepName(entry.step));
  const sourceCount = selected.indices.length;
  const outsideNonEmpty = selected.outside.length > 0;
  const singleOther = sourceCount === 2;
  const anchorOne = selected.anchor.value === 1;
  const countOf = op => goalOps.filter(item => item === op).length;
  assert.equal(countOf('x.count-source'), sourceCount,
    name + '：目标依赖链必须实际包含每个未发表来源的 X 计数步骤');
  assert.equal(countOf('source-cover'), (outsideNonEmpty ? 1 : 0) + (singleOther ? 0 : 1),
    name + '：source-cover 次数应只覆盖多个来源的并集上界');
  assert.equal(countOf('source'), outsideNonEmpty ? 2 : 1,
    name + '：总额步骤必在，线外非空时另有线外上界');
  assert.equal(countOf('partition-tight'), outsideNonEmpty ? 1 : 0,
    name + '：partition-tight 只在线外非空时使用');
  assert.equal(countOf('remainder'), anchorOne ? 1 : 2,
    name + '：remainder 数量应与最终收束方式一致');
  assert.equal(countOf('bool.unique-intersection'), anchorOne ? 1 : 0,
    name + '：锚点恰一雷时应复用 bool.unique-intersection');
  assert.equal(countOf('count.fill'), anchorOne ? 0 : 1,
    name + '：只有锚点多雷时才用 count.fill');
  assert(!outsideNonEmpty || goalOps.includes('source-cover'),
    name + '：线外非空时并集上界必须由 source-cover 给出');
  assert.equal(goalOps.length, candidate.steps.length,
    name + '：所有候选步骤都应在目标依赖链上');
  assert.equal(candidate.selection.sourceCount, sourceCount);
  assert.equal(candidate.selection.usesTotalAsUnionExact, !outsideNonEmpty);
  assert.equal(candidate.selection.otherUpper, singleOther ? 'exact' : 'source-cover');
  assert.equal(candidate.selection.finalOperator,
    anchorOne ? 'bool.unique-intersection' : 'count.fill');

  const rendered = View.render(proof, checked.trace.steps);
  assert(rendered, name + '：独立图卡视图未能识别可变来源重放链');
  const sourceCards = sourceCount <= 3 ? 1 : Math.ceil(sourceCount / 2);
  const summaryCards = sourceCount > 3 ? 1 : 0;
  const expectedCards = sourceCards + summaryCards + 3;
  const exactCard = sourceCards + summaryCards;
  assert.equal(rendered.cards.length, expectedCards,
    name + '：实际卡片数必须按来源分页算出');
  assert.equal(rendered.info.sources.length, sourceCount,
    name + '：图卡必须消费同一组可变来源');
  assert.equal(rendered.info.sources.length,
    new Set(rendered.info.sources.map(source => source.clue?.cell).filter(Number.isInteger)).size,
    name + '：每个来源都应保留实际授权线索序号');
  const cardTexts = rendered.cards.map(card => plain(card.title + ' ' + card.text));
  assert(cardTexts[exactCard].includes(`恰有 ${selected.unionCap} 颗雷`),
    name + '：并集精确卡应给出并集读数');
  if (!outsideNonEmpty) {
    assert(!cardTexts[exactCard].includes('全放雷'),
      name + '：outside=0 时图卡必须跳过线外全部放雷的空步骤');
  }
  assert(cardTexts[exactCard + 1].includes(`至少有 ${selected.anchor.value} 颗雷`),
    name + '：独有组卡应推出独有组下界');
  assert(rendered.cards[rendered.cards.length - 1].after[ctx.target.cell] === 0,
    name + '：最后一张卡必须正式推出目标为空');
  for (let index = 0; index < rendered.cards.length - 1; index++)
    assert(rendered.cards[index].after.every((value, cell) =>
      value === rendered.cards[index].before[cell]),
    name + '：最后一张卡之前的卡不得提前改动盘面');
  assert(rendered.cards.some(card => card.opts.letters.has(ctx.target.cell)),
    name + '：目标格必须使用单格字母');
  for (let index = 0; index < sourceCards; index++) {
    const card = rendered.cards[index];
    if (sourceCount > 3) {
      const pageClues = card.references.clues.length;
      assert(pageClues <= 2, name + '：分页卡每页最多列出两个来源');
    }
    const groups = new Set(card.references.groups.map(group =>
      [...new Set(group)].sort((a, b) => a - b).join(',')));
    assert(groups.size <= (sourceCount <= 3 ? 4 : 3),
      name + '：来源卡只能显示当前列出的来源及其并集');
  }
  if (summaryCards) {
    const summary = rendered.cards[sourceCards];
    const pageSums = [];
    for (let start = 0; start < rendered.info.sources.length; start += 2)
      pageSums.push(rendered.info.sources.slice(start, start + 2)
        .reduce((sum, source) => sum + source.value, 0));
    assert.equal(summary.references.groups.length, 0,
      name + '：分页汇总卡不得重涂前面各页的全部格子');
    assert.equal(new Set(summary.references.clues).size, sourceCount,
      name + '：分页汇总卡必须重新指出全部来源');
    for (const pageSum of pageSums)
      assert(cardTexts[sourceCards].includes(`至多有 ${pageSum} 颗雷`),
        name + '：分页汇总卡必须重述每一页的上界');
    assert.equal(summary.opts.regionColors.size, 0,
      name + '：分页汇总卡不得沿用或重新指派颜色');
  }
  if (sourceCount > 3) {
    for (let index = 0; index < sourceCards; index++) {
      const page = rendered.info.sources.slice(index * 2, index * 2 + 2);
      if (page.length !== 2) continue;
      const first = new Set(page[0].cells);
      const second = new Set(page[1].cells);
      const onlyFirst = page[0].cells.filter(cell => !second.has(cell));
      const onlySecond = page[1].cells.filter(cell => !first.has(cell));
      const shared = page[0].cells.filter(cell => second.has(cell));
      const colors = rendered.cards[index].opts.regionColors;
      for (const cell of onlyFirst)
        if (onlyFirst.length > 1)
          assert.equal(colors.get(cell), 'blue',
            name + '：来源页第一来源的独占格应稳定为蓝区');
      for (const cell of onlySecond)
        if (onlySecond.length > 1)
          assert.equal(colors.get(cell), 'orange',
            name + '：来源页第二来源的独占格应稳定为橙区');
      for (const cell of shared)
        if (shared.length > 1)
          assert.equal(colors.get(cell), 'violet',
            name + '：来源页两个来源共有的多格应稳定为紫区');
    }
  }
  const exclusiveCard = rendered.cards[exactCard + 1];
  const finalCard = rendered.cards[rendered.cards.length - 1];
  if (rendered.info.exclusive.length > 1)
    for (const cell of rendered.info.exclusive)
      assert.equal(exclusiveCard.opts.regionColors.get(cell), 'blue',
        name + '：独有组卡中的蓝区应始终表示选定来源的独有格');
  if (rendered.info.otherUnion.length > 1)
    for (const cell of rendered.info.otherUnion)
      assert.equal(exclusiveCard.opts.regionColors.get(cell), 'orange',
        name + '：独有组卡中的橙区应始终表示其他来源的并集');
  if (finalCard && rendered.info.exclusive.length > 1)
    for (const cell of rendered.info.exclusive)
      assert.equal(finalCard.opts.regionColors.get(cell), 'blue',
        name + '：最后一张卡不得把前一张的独有蓝区改派成别的颜色');
  if (finalCard && rendered.info.overlap.length > 1)
    for (const cell of rendered.info.overlap)
      assert.equal(finalCard.opts.regionColors.get(cell), 'orange',
        name + '：最后一张卡中的重叠组应接在独有蓝区之后显示');
  for (const card of rendered.cards) {
    for (const text of [plain(card.title), plain(card.text)]) {
      assert(!/(?:\(\s*\d+\s*[,，]\s*\d+\s*\)|第\s*\d+\s*[行列])/.test(text),
        name + '：视图文本不得出现坐标：' + text);
      assert(!/(假设|反证|分类讨论|枚举|矛盾|名额|容量|份雷|=|≤|≥|\+|−)/.test(text),
        name + '：视图文本必须只用朴素的雷、空语言：' + text);
    }
  }
  const sourceRendered = rendered.info.sources.filter(source => source.clue);
  const listed = new Set(rendered.cards.slice(0, sourceCards)
    .flatMap(card => [...card.references.clues]));
  for (const source of sourceRendered)
    assert(listed.has(source.clue.cell), name + '：来源线索必须在来源卡标出线索序号');

  const baseline = runPublicDefault(ctx);
  const burden = readerBurden(rendered);
  return {
    name,
    N: ctx.N,
    reach: ctx.reach,
    total: ctx.total,
    sourceCount: rendered.info.sources.length,
    sources: rendered.info.sources.map(source => ({
      clue: source.clue, cells: source.cells.slice(), value: source.value,
    })),
    anchor: { cells: rendered.info.anchor.cells.slice(), value: rendered.info.anchor.value },
    union: rendered.info.union.slice(),
    unionSize: rendered.info.union.length,
    outside: rendered.info.outside.slice(),
    exclusive: rendered.info.exclusive.slice(),
    overlap: rendered.info.overlap.slice(),
    otherUnion: rendered.info.otherUnion.slice(),
    unionCap: rendered.info.unionCap,
    otherCap: rendered.info.otherCap,
    remaining: rendered.info.totalValue,
    finalOperator: candidate.selection.finalOperator,
    attempts: attempts[0].attempts,
    selectionBudget: found.stats,
    productionCandidate: {
      entry: 'Source.propose (no options)',
      steps: candidate.steps.map(stepName),
      goalOps,
      publicReplay: checked.ok,
      direct: checked.trace.steps.every(entry => !entry.children?.length),
    },
    cards: rendered.cards.map((card, index) => ({
      number: card.number,
      title: plain(card.title),
      text: plain(card.text),
      colorRegions: coloredAtomCount(card.references.groups),
      regionalColors: new Set(card.opts.regionColors.values()).size,
      listedClues: [...card.references.clues],
    })),
    sourceCards,
    cardCount: rendered.cards.length,
    baselinePublicDefault: {
      ok: baseline.result.ok,
      error: baseline.result.error || null,
      method: baseline.result.method || null,
      ops: baseline.ops,
      publicReplay: baseline.checked?.ok ?? false,
      usesStandaloneCandidate: false,
    },
    readerPending: burden.pending,
    readerBurden: burden,
  };
}

function targetPossibilitiesForPair(ctx, initial, pair) {
  const state = Array.from(initial);
  const unknown = state.flatMap((value, cell) => value === -1 ? [cell] : []);
  const remaining = ctx.total - knownMines(state);
  const seen = new Set();
  const limit = unknown.length <= 24 ? 1 << unknown.length : 0;
  for (let bits = 0; bits < limit; bits++) {
    let count = 0;
    for (let i = 0; i < unknown.length; i++) if (bits & 1 << i) count++;
    if (count !== remaining) continue;
    const set = new Set(unknown.filter((_, i) => bits & 1 << i));
    if (!pair.every(source => source.cells.filter(cell => set.has(cell)).length === source.value))
      continue;
    seen.add(set.has(ctx.target.cell) ? 1 : 0);
  }
  return [...seen].sort();
}

function assertPromotionNeedsAllThree(ctx, initial) {
  const snapshot = snapshotOf(ctx, initial);
  const infos = ctx.clues.map(clue => CrossSource.analyze(ctx, snapshot, {
    cell: clue.cell, value: clue.value,
  }));
  assert(infos.every(Boolean), '推广盘的每条授权线索都必须能重算');
  const pairResults = [];
  for (let i = 0; i < infos.length; i++) for (let j = i + 1; j < infos.length; j++) {
    const pair = [infos[i], infos[j]].map(info => ({
      cells: info.cells.slice(), value: info.need,
    }));
    const possibilities = targetPossibilitiesForPair(ctx, initial, pair);
    assert.deepEqual(possibilities, [0, 1],
      '任意两条来源加总额都必须同时允许目标为雷和目标为空');
    pairResults.push({
      clues: [ctx.clues[i].cell, ctx.clues[j].cell],
      targetPossibilities: possibilities,
    });
  }
  assert.equal(pairResults.length, 3);
  return pairResults;
}

function inspectBudget(ctx, initial) {
  const snapshot = snapshotOf(ctx, initial);
  const none = Source.searchSelections(ctx, snapshot, ctx.target, { subsetWork: 0 });
  assert.equal(none.selections.length, 0, '零子集预算不得生成候选');
  assert.equal(none.stats.workUsed, 0);
  assert.equal(none.stats.exhausted, true);
  const promoted = makeContext(PROMOTED);
  const promotedInitial = Core.parseRows(promoted.N, promoted.rows);
  const promotedSnapshot = snapshotOf(promoted, promotedInitial);
  const one = Source.searchSelections(promoted, promotedSnapshot, promoted.target,
    { subsetWork: 1 });
  assert.equal(one.stats.evaluated, 1, '独立预算只允许评估一个子集');
  assert.equal(one.stats.workUsed, 1);
  assert.equal(one.selections.length, 0,
    '只评估一个二来源子集时，三来源推广必须保持未解');
  return {
    originalZeroBudget: none.stats,
    promotedOneSubsetBudget: one.stats,
    promotedDefault: Source.searchSelections(promoted, promotedSnapshot,
      promoted.target, { maxCandidates: 1 }).stats,
  };
}

function inspectPublishedFacts(ctx, initial) {
  let state = State.createState(ctx, initial, { scope: 'root', version: 2 });
  const prefix = [];
  for (const clue of ctx.clues) {
    const info = CrossSource.analyze(ctx, State.snapshot(state),
      { cell: clue.cell, value: clue.value });
    assert(info, '发表中间事实前必须先重算 X 来源');
    const id = State.nextId(state, 'prop');
    const step = {
      kind: 'operator', op: 'x.count-source',
      args: { clue: { cell: clue.cell, value: clue.value } },
      premises: [],
      claims: [{ id, prop: { theory: 'count', body: {
        cells: info.cells.slice(), side: 'exact', value: info.need,
      } } }],
      children: [],
    };
    const effect = Operators.inspectOperator(ctx, state, step);
    assert(effect, '中间 X 来源事实必须通过公共检查');
    state = State.commitChecked(state, effect);
    assert(state);
    prefix.push(step);
  }
  const snapshot = State.snapshot(state);
  assert(snapshot.facts.length === ctx.clues.length,
    '发表事实后 snapshot.facts 必须非空');
  const candidates = [...Source.propose(ctx, snapshot,
    { type: 'goal', target: ctx.target }, { maxCandidates: 1 })];
  assert.equal(candidates.length, 1, '已发表 exact count 事实必须能作为来源');
  const candidate = candidates[0];
  assert(!candidate.steps.some(step => step.op === 'x.count-source'),
    '已发表来源不得被重新生成为 x.count-source');
  const proof = {
    version: 2, N: ctx.N, rows: ctx.rows.slice(), facts: cloneState(initial),
    clues: normalizeClues(ctx).map(clue => ({ ...clue })), cross: true, reach: ctx.reach,
    total: ctx.total, target: { ...ctx.target }, mode: 'direct',
    root: {
      scope: 'root', imports: [], assumptions: [], direct: true,
      steps: [...prefix, ...candidate.steps], finish: { type: 'goal' },
    },
  };
  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, '已发表来源混合证书未通过公共重放：' + checked.errors.join('；'));
  const rendered = View.render(proof, checked.trace.steps);
  assert(rendered && rendered.info.sources.length === ctx.clues.length,
    '已发表来源混合证书应被视图识别');

  const factSnapshot = {
    st: cloneState(initial), scope: 'root', version: 2,
    facts: snapshot.facts.map(fact => ({
      kind: fact.kind, scope: fact.scope, id: fact.id,
      content: structuredClone(fact.content),
    })),
  };
  const factOnlyContext = { ...ctx, clues: [] };
  const factOnly = [...Source.propose(factOnlyContext, factSnapshot,
    { type: 'goal', target: ctx.target }, { maxCandidates: 1 })];
  assert.equal(factOnly.length, 1, '来源发现不得要求 exact count 事实来自 clue');
  assert(!factOnly[0].steps.some(step => step.op === 'x.count-source'),
    '纯已发表事实来源不得回查 clue');
  return {
    publishedCount: snapshot.facts.length,
    candidateOps: candidate.steps.map(stepName),
    publicReplay: checked.ok,
    factOnlyNoClue: true,
  };
}

function inspectOutsideZero(board) {
  const ctx = makeContext(board);
  const initial = Core.parseRows(ctx.N, ctx.rows);
  const snapshot = snapshotOf(ctx, initial);
  const found = Source.searchSelections(ctx, snapshot, ctx.target, { maxCandidates: 1 });
  assert.equal(found.selections.length, 1, 'outside=0 推广必须找到来源集合');
  const selected = found.selections[0];
  const allUnknown = Array.from(initial).flatMap((value, cell) => value === -1 ? [cell] : []);
  assert.equal(selected.outside.length, 0, '推广盘必须真的没有线外未知格');
  assert.deepEqual(selected.union, allUnknown, '线外为空时并集必须就是全部未定格');
  assert.equal(selected.remaining, selected.unionCap, '总额必须恰好等于并集读数之和');
  const candidate = candidateFromProduction(ctx, initial, ctx.target);
  assert(candidate, 'outside=0 推广必须由生产候选入口找到');
  const ops = candidate.steps.map(stepName);
  assert(!ops.includes('partition-tight'), 'outside=0 不得生成 partition-tight');
  assert.equal(candidate.steps.filter(step => step.kind === 'bound' &&
    step.rule?.type === 'source' && step.rule.from?.[0]?.kind === 'capacity').length, 0,
  'outside=0 不得生成空格组的 capacity source');
  assert(ops.includes('source'), 'outside=0 必须复用 total 作为并集 exact');
  const proof = proofFromCandidate(ctx, candidate, initial);
  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, 'outside=0 公共重放失败：' + checked.errors.join('；'));
  const rendered = View.render(proof, checked.trace.steps);
  assert(rendered && rendered.info.outside.length === 0, 'outside=0 视图必须识别空线外组');

  const loose = { ...ctx, total: ctx.total + 1 };
  const looseSnapshot = snapshotOf(loose, initial);
  assert.equal([...Source.propose(loose, looseSnapshot,
    { type: 'goal', target: loose.target })].length, 0,
  'outside=0 总雷数不再紧时必须停止生成');
  const oneSource = { ...ctx, clues: ctx.clues.slice(0, 1) };
  assert.equal([...Source.propose(oneSource, snapshot,
    { type: 'goal', target: oneSource.target })].length, 0,
  '只剩一个来源时不得生成并集紧界候选');
  const possibilities = targetPossibilitiesForPair(ctx, initial,
    candidate.selection.indices.map(index => found.sources[index]));
  assert.deepEqual(possibilities, [0], 'outside=0 推广的目标确实只能为空');
  return {
    sourceCount: selected.indices.length,
    outside: selected.outside.length,
    unionSize: selected.union.length,
    remaining: selected.remaining,
    ops,
    cardCount: rendered.cards.length,
    looseTotalStops: true,
    singleSourceStops: true,
    targetPossibilities: possibilities,
  };
}

function inspectAnchorTwo(board) {
  const ctx = makeContext(board);
  const initial = Core.parseRows(ctx.N, ctx.rows);
  const candidate = candidateFromProduction(ctx, initial, ctx.target);
  assert(candidate, '多雷锚点盘必须由生产候选入口找到');
  assert.equal(candidate.selection.finalOperator, 'count.fill',
    '锚点多雷时必须走 remainder + count.fill');
  const proof = proofFromCandidate(ctx, candidate, initial);
  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, '多雷锚点公共重放失败：' + checked.errors.join('；'));
  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  const ops = used.map(entry => stepName(entry.step));
  assert.equal(ops.filter(op => op === 'remainder').length, 2,
    '多雷锚点需要独有组和重叠组两次 remainder');
  assert(ops.includes('count.fill') && !ops.includes('bool.unique-intersection'),
    '多雷锚点不得硬用恰一雷的 bool.unique-intersection');
  const rendered = View.render(proof, checked.trace.steps);
  assert(rendered && rendered.cards.length === 4, '多雷锚点仍由四张卡表达');
  const loose = { ...ctx, total: ctx.total - 1 };
  assert.equal([...Source.propose(loose, snapshotOf(loose, initial),
    { type: 'goal', target: loose.target })].length, 0,
  '多雷锚点盘在总雷数不紧时必须停止生成');
  return { ops, cardCount: rendered.cards.length };
}

function inspectXFillProtection() {
  function legacySolve(board) {
    const ctx = makeContext(board);
    const initial = Core.parseRows(ctx.N, ctx.rows);
    const solved = Cross.solveGoal(ctx, initial, board.target, { deadline: Date.now() + 2500 });
    assert(solved, '原 X 零/满线索应保留一步短证');
    assert.equal(solved.steps.length, 1, '原 X 零/满线索证明必须只有一步');
    assert.equal(solved.steps[0].rule?.type, 'x-clue-fill',
      '原 X 零/满线索一步证应继续走 x-clue-fill');
    const snapshot = snapshotOf(ctx, initial);
    const safeTarget = { cell: board.target.cell, value: 0 };
    assert.equal([...Source.propose(ctx, snapshot, { type: 'goal', target: safeTarget })].length, 0,
      '存在 X 零/满线索直接定格时，生产候选不得抢占并换成多卡链');
    return {
      stepCount: solved.steps.length,
      rule: solved.steps[0].rule.type,
      candidateProposals: 0,
    };
  }
  return { zero: legacySolve(X_ZERO), full: legacySolve(X_FULL) };
}

function assertGuards(ctx, initial, canonical, rendered) {
  const changedReach = structuredClone(canonical);
  changedReach.reach = ctx.reach + 1;
  changedReach.clues = changedReach.clues.map(clue => ({
    ...clue, reach: ctx.reach + 1,
  }));
  assert.equal(P.verifyProof(changedReach).ok, false,
    '改变 reach 后公共重放必须拒绝旧 X 来源');
  const changedReading = structuredClone(canonical);
  changedReading.clues[0].value += 1;
  assert.equal(P.verifyProof(changedReading).ok, false,
    '改变授权读数后公共重放必须拒绝旧 X 来源');
  assert.match(Core.clueEvidenceError(ctx.N, ctx.rows, cloneState(initial), [{
    ...ctx.clues[0], value: ctx.clues[0].value + 1,
  }], false, false, false, false, true, {}), /不符/,
  'N/X 原始读数校验必须保持拒绝');
  const first = rendered.info.sources[0];
  const ordinaryStep = {
    kind: 'operator', op: 'count.source', args: {},
    premises: [{ kind: 'clue', cell: first.clue.cell }],
    claims: [{ id: 1, prop: { theory: 'count', body: {
      cells: first.cells.slice(), side: 'exact', value: first.value,
    } } }],
    children: [],
  };
  const ordinaryState = State.createState(ctx, initial, { scope: 'root', version: 2 });
  assert.equal(Operators.inspectOperator(ctx, ordinaryState, ordinaryStep), null,
    '普通八邻线索读取必须继续拒绝 cross 模式');
}

function inspectEvidenceOnly(ctx, initial, canonical, rendered) {
  const evidenceCells = new Set(ctx.clues.map(clue => clue.cell));
  const strippedRows = ctx.rows.map((row, r) => row.split('').map((ch, c) => {
    const cell = r * ctx.N + c;
    return /[0-9]/.test(ch) && !evidenceCells.has(cell) ? '?' : ch;
  }).join(''));
  const strippedBoard = {
    N: ctx.N, cross: true, reach: ctx.reach, total: ctx.total,
    rows: strippedRows, clues: ctx.clues.map(clue => ({ cell: clue.cell, value: clue.value })),
    target: ctx.target,
  };
  const strippedCtx = makeContext(strippedBoard);
  const strippedInitial = Core.parseRows(strippedCtx.N, strippedRows);
  const strippedCandidate = candidateFromProduction(strippedCtx, strippedInitial, strippedCtx.target);
  assert(strippedCandidate, '擦掉非证据数字后应仍能得到生产候选');
  assert.deepEqual(strippedCandidate.steps, canonical.root.steps,
    '生产候选不得读取证据之外的盘面数字');
  const strippedProof = proofFromCandidate(strippedCtx, strippedCandidate, strippedInitial);
  assert(P.verifyProof(structuredClone(strippedProof)).ok,
    '擦掉非证据数字后的公共重放必须通过');
  return true;
}

function inspectViewRejections() {
  // A public-replay-valid extra bound must not be silently dropped by the view.
  const extraCtx = makeContext(ORIGINAL);
  const extraInitial = Core.parseRows(extraCtx.N, extraCtx.rows);
  const extraSnapshot = snapshotOf(extraCtx, extraInitial);
  const extraFound = Source.searchSelections(extraCtx, extraSnapshot,
    extraCtx.target, { maxCandidates: 1 });
  const extraCandidate = candidateFromProduction(extraCtx, extraInitial, extraCtx.target);
  const extraSteps = structuredClone(extraCandidate.steps);
  const partitionAt = extraSteps.findIndex(step => step.rule?.type === 'partition-tight');
  assert(partitionAt >= 0, '无关步骤反例必须从 partition-tight 链构造');
  const nextBoundId = 1 + Math.max(...extraSteps.slice(0, partitionAt + 1)
    .filter(step => step.kind === 'bound').map(step => step.id));
  const totalId = extraSteps.find(step => step.kind === 'bound' &&
    step.rule?.type === 'source' && step.rule.from?.[0]?.kind === 'total').id;
  const unionExactId = extraSteps[partitionAt].id;
  const bumpRefs = value => {
    if (Array.isArray(value)) return value.map(bumpRefs);
    if (!value || typeof value !== 'object') return value;
    if (!value.bound && !value.rule && value.kind === 'bound' &&
        value.id >= nextBoundId && value.scope === 'root')
      return { ...value, id: value.id + 1 };
    return Object.fromEntries(Object.entries(value).map(([key, item]) =>
      [key, bumpRefs(item)]));
  };
  const later = extraSteps.slice(partitionAt + 1).map(step => {
    const bumped = bumpRefs(step);
    if (bumped.kind === 'bound' && bumped.id >= nextBoundId) bumped.id++;
    return bumped;
  });
  const outside = extraFound.selections[0].outside.slice();
  const extra = {
    kind: 'bound', id: nextBoundId,
    bound: { cells: outside, side: 'exact', value: outside.length },
    rule: { type: 'remainder', from: [
      { kind: 'bound', scope: 'root', id: totalId },
      { kind: 'bound', scope: 'root', id: unionExactId },
    ] },
  };
  extraSteps.splice(partitionAt + 1, extraSteps.length - partitionAt - 1, extra, ...later);
  const extraProof = proofFromCandidate(extraCtx, extraCandidate, extraInitial);
  extraProof.root.steps = extraSteps;
  const extraChecked = P.verifyProof(structuredClone(extraProof));
  assert(extraChecked.ok, '无关额外步骤反例必须能通过公共重放');
  const extraAncestors = Certificate.directGoalSteps(extraChecked.trace, extraCtx.target);
  assert.equal(extraAncestors.length, 8,
    '无关额外步骤不得进入目标的实际前提祖先');
  assert.equal(View.render(extraProof, extraChecked.trace.steps), null,
    '完整 trace 含无关额外步骤时视图必须拒绝');
  const misalignedProof = structuredClone(extraProof);
  misalignedProof.root.steps.pop();
  assert.equal(View.render(misalignedProof, extraChecked.trace.steps), null,
    '证明步骤与重放 trace 不一致时视图必须拒绝');

  // A real derived exact count is valid for candidate generation, but this view
  // cannot explain it without a separately rendered prefix.
  const derivedBoard = {
    N: 5, cross: true, reach: 1, total: 4,
    rows: ['1.1.?', '.?.??', '2.???', '.????', '?????'],
    clues: [
      { cell: 0, value: 1 },
      { cell: 2, value: 1 },
      { cell: 10, value: 2 },
    ],
    target: { cell: 5, value: 0 },
  };
  const derivedCtx = makeContext(derivedBoard);
  const derivedInitial = Core.parseRows(derivedCtx.N, derivedCtx.rows);
  const prop1 = { kind: 'prop', scope: 'root', id: 1 };
  const prop2 = { kind: 'prop', scope: 'root', id: 2 };
  const derivedPrefix = [
    { kind: 'operator', op: 'x.count-source', args: { clue: { cell: 0, value: 1 } },
      premises: [], claims: [{ id: 1, prop: { theory: 'count', body: {
        cells: [1, 5], side: 'exact', value: 1,
      } } }], children: [] },
    { kind: 'operator', op: 'x.count-source', args: { clue: { cell: 2, value: 1 } },
      premises: [], claims: [{ id: 2, prop: { theory: 'count', body: {
        cells: [1, 3, 7], side: 'exact', value: 1,
      } } }], children: [] },
    { kind: 'bound', id: 1, bound: { cells: [1, 3, 5, 7], side: 'max', value: 2 },
      rule: { type: 'source-cover', from: [prop1, prop2], replacements: [] } },
    { kind: 'bound', id: 2, bound: {
      cells: [1, 3, 5, 7, 11, 15], side: 'exact', value: 4,
    }, rule: { type: 'source', from: [{ kind: 'total' }] } },
    { kind: 'bound', id: 3, bound: { cells: [11, 15], side: 'max', value: 2 },
      rule: { type: 'source', from: [{ kind: 'capacity', cells: [11, 15] }] } },
    { kind: 'bound', id: 4, bound: { cells: [1, 3, 5, 7], side: 'exact', value: 2 },
      rule: { type: 'partition-tight', from: [
        { kind: 'bound', scope: 'root', id: 2 },
        { kind: 'bound', scope: 'root', id: 1 },
        { kind: 'bound', scope: 'root', id: 3 },
      ] } },
  ];
  let derivedState = State.createState(derivedCtx, derivedInitial, { scope: 'root', version: 2 });
  for (const step of derivedPrefix) {
    const effect = Operators.inspectOperator(derivedCtx, derivedState, step);
    assert(effect, 'derived count 反例的前置步骤必须可公共检查');
    derivedState = State.commitChecked(derivedState, effect);
  }
  const derivedCandidate = [...Source.propose(derivedCtx, State.snapshot(derivedState),
    { type: 'goal', target: derivedCtx.target })][0];
  assert(derivedCandidate, '生产候选仍应接受已经发表的真实 derived count');
  const derivedProof = proofFromCandidate(derivedCtx, derivedCandidate, derivedInitial);
  derivedProof.root.steps = [...derivedPrefix, ...derivedCandidate.steps];
  const derivedChecked = P.verifyProof(structuredClone(derivedProof));
  assert(derivedChecked.ok, '真实 derived count 完整证明必须通过公共重放');
  const derivedAncestors = Certificate.directGoalSteps(derivedChecked.trace, derivedCtx.target);
  assert.equal(derivedAncestors.length, 10,
    'derived count 反例的目标祖先确实覆盖全部十步');
  assert.equal(View.render(derivedProof, derivedChecked.trace.steps), null,
    '来源无法追到授权 X 线索时视图必须拒绝，而不是写无出处计数');

  // A public zero-anchor chain can be replayed, but its other-source upper
  // bounds do not prove those sources already occupy their cap. The reader
  // view must reject the degenerate chain instead of printing that fallacy.
  const zeroBoard = {
    N: 5, cross: true, reach: 1, total: 1,
    rows: ['?????', '??.?.', '?.0.1', '??.?.', '?????'],
    clues: [
      { cell: 12, value: 0 },
      { cell: 14, value: 1 },
    ],
    target: { cell: 13, value: 0 },
  };
  const zeroCtx = makeContext(zeroBoard);
  const zeroInitial = Core.parseRows(zeroCtx.N, zeroCtx.rows);
  const zeroSteps = [
    {
      kind: 'operator', op: 'x.count-source', args: { clue: { cell: 12, value: 0 } },
      premises: [], claims: [{ id: 1, prop: { theory: 'count', body: {
        cells: [7, 11, 13, 17], side: 'exact', value: 0,
      } } }], children: [],
    },
    {
      kind: 'operator', op: 'x.count-source', args: { clue: { cell: 14, value: 1 } },
      premises: [], claims: [{ id: 2, prop: { theory: 'count', body: {
        cells: [9, 13, 19], side: 'exact', value: 1,
      } } }], children: [],
    },
    {
      kind: 'bound', id: 1,
      bound: { cells: [7, 9, 11, 13, 17, 19], side: 'exact', value: 1 },
      rule: { type: 'source', from: [{ kind: 'total' }] },
    },
    {
      kind: 'bound', id: 2, bound: { cells: [7, 11, 17], side: 'exact', value: 0 },
      rule: { type: 'remainder', from: [
        { kind: 'bound', scope: 'root', id: 1 },
        { kind: 'prop', scope: 'root', id: 2 },
      ] },
    },
    {
      kind: 'bound', id: 3, bound: { cells: [13], side: 'max', value: 0 },
      rule: { type: 'remainder', from: [
        { kind: 'prop', scope: 'root', id: 1 },
        { kind: 'bound', scope: 'root', id: 2 },
      ] },
    },
    {
      kind: 'operator', op: 'count.fill', args: {},
      premises: [{ kind: 'bound', scope: 'root', id: 3 }],
      claims: [{ id: 3, prop: { theory: 'bool', body: { cell: 13, val: 0 } } }],
      children: [],
    },
  ];
  const zeroProof = {
    version: 2, N: zeroCtx.N, rows: zeroCtx.rows.slice(), facts: Array.from(zeroInitial),
    clues: normalizeClues(zeroCtx).map(clue => ({ ...clue })),
    cross: true, reach: zeroCtx.reach, total: zeroCtx.total, target: { ...zeroCtx.target },
    mode: 'direct',
    root: {
      scope: 'root', imports: [], assumptions: [], direct: true,
      steps: zeroSteps, finish: { type: 'goal' },
    },
  };
  const zeroChecked = P.verifyProof(structuredClone(zeroProof));
  assert(zeroChecked.ok, '零锚点反例必须能通过公共重放');
  const zeroAncestors = Certificate.directGoalSteps(zeroChecked.trace, zeroCtx.target);
  assert.equal(zeroAncestors.length, 6, '零锚点反例的六步都在目标祖先中');
  assert.equal(View.render(zeroProof, zeroChecked.trace.steps), null,
    '零锚点的其他来源上界不得被写成已经占满');

  return {
    traceMismatchRejected: true,
    extraTraceRejected: true,
    extraPublicSteps: extraProof.root.steps.length,
    extraUsedAncestors: extraAncestors.length,
    derivedCountRejected: true,
    derivedPublicSteps: derivedProof.root.steps.length,
    derivedUsedAncestors: derivedAncestors.length,
    derivedCandidateOps: derivedCandidate.steps.map(stepName),
    zeroAnchorRejected: true,
    zeroPublicSteps: zeroProof.root.steps.length,
    zeroUsedAncestors: zeroAncestors.length,
  };
}

function inspectResearch() {
  const originalCtx = makeContext(ORIGINAL);
  const originalInitial = Core.parseRows(originalCtx.N, originalCtx.rows);
  const originalAdj = Core.buildAdj(originalCtx.N);
  const original = inspectBoard('original', ORIGINAL);
  const promotedCtx = makeContext(PROMOTED);
  const promotedInitial = Core.parseRows(promotedCtx.N, promotedCtx.rows);
  const promotedAdj = Core.buildAdj(promotedCtx.N);
  const promoted = inspectBoard('promoted', PROMOTED);
  const outsideZero = inspectBoard('outside-zero', OUTSIDE_ZERO);
  const anchorTwo = inspectBoard('anchor-two', ANCHOR_TWO);
  const fourSources = inspectBoard('four-source', FOUR_SOURCES);
  const manySix = inspectBoard('many-six', MANY_SIX);

  assert.equal(original.sourceCount, 2, '原盘应使用两条授权来源');
  assert.equal(promoted.sourceCount, 3, '推广盘必须实际使用三条来源');
  assert.equal(outsideZero.sourceCount, 2, 'outside=0 推广使用两条来源');
  assert.equal(anchorTwo.sourceCount, 2, '多雷锚点盘使用两条来源');
  assert.equal(fourSources.sourceCount, 4, '四来源分页盘必须实际使用四条来源');
  assert.equal(manySix.sourceCount, 6, '分页推广盘必须实际使用六条来源');
  assert(original.unionSize !== promoted.unionSize, '推广盘必须改变并集格组');
  assert(original.remaining !== promoted.remaining, '推广盘必须改变总剩余雷数');
  assert(original.cards[0].title !== promoted.cards[0].title,
    '推广盘卡面结论必须随来源数与读数变化');
  assert.notEqual(outsideZero.unionSize, promoted.unionSize, 'outside=0 推广必须改变并集规模');
  assert.equal(fourSources.cardCount, 6, '四来源分页盘实际呈现六张卡');
  assert.equal(fourSources.sourceCards, 2, '四来源分页盘应有两张来源卡');
  assert.equal(manySix.cardCount, 7, '六来源分页盘实际呈现七张卡');
  assert.equal(manySix.sourceCards, 3, '六来源分页盘应有三张来源卡');
  assert.equal(original.cardCount, 4, '原盘实际呈现四张卡');
  assert.equal(promoted.cardCount, 4, '三来源推广实际呈现四张卡');
  assert(fourSources.baselinePublicDefault.ok &&
    fourSources.baselinePublicDefault.publicReplay,
  '四来源分页盘必须由公共默认入口找到并重放');
  assert(fourSources.baselinePublicDefault.ops.includes('x.count-source'),
    '四来源分页盘默认证明必须实际读取 X 来源');
  assert.equal(original.readerPending, false, '原盘全一读数不要求合并不同数值');
  assert.equal(promoted.readerPending, false, '三来源全一读数不要求合并不同数值');
  assert.equal(outsideZero.readerPending, false, 'outside=0 全一读数不要求合并不同数值');
  assert.equal(fourSources.readerPending, false, '四来源全一读数不要求跨卡合并不同页上界');
  assert.equal(manySix.readerPending, false, '六来源全一读数不要求跨卡合并不同页上界');
  assert.equal(anchorTwo.readerPending, true,
    '未分页但读数不全为 1 时也必须标记读者侧 pending');
  assert(anchorTwo.readerBurden.reasons.some(reason => reason.includes('即使未分页')),
    '非分页 pending 必须说明真实数值合并负担');
  assert.deepEqual(originalCtx.adj, originalAdj);
  assert.deepEqual(promotedCtx.adj, promotedAdj);

  const canonicalOriginal = candidateFromProduction(originalCtx, originalInitial, originalCtx.target);
  const canonicalProof = proofFromCandidate(originalCtx, canonicalOriginal, originalInitial);
  const canonicalChecked = P.verifyProof(structuredClone(canonicalProof));
  assert(canonicalChecked.ok);
  const canonicalRendered = View.render(canonicalProof, canonicalChecked.trace.steps);
  assertGuards(originalCtx, originalInitial, canonicalProof, canonicalRendered);
  assert(inspectEvidenceOnly(originalCtx, originalInitial, canonicalProof, canonicalRendered));
  assert.deepEqual(originalCtx.adj, originalAdj);
  assert.deepEqual(promotedCtx.adj, promotedAdj);

  const pairInsufficiency = assertPromotionNeedsAllThree(promotedCtx, promotedInitial);
  const budget = inspectBudget(originalCtx, originalInitial);
  const published = inspectPublishedFacts(originalCtx, originalInitial);
  const loose = { ...originalCtx, total: originalCtx.total - 1 };
  const looseSnapshot = snapshotOf(loose, originalInitial);
  assert.equal([...Source.propose(loose, looseSnapshot,
    { type: 'goal', target: loose.target })].length, 0,
  '总雷数欠紧后候选必须停止生成');
  const looseAttempts = analyzeAttempts(loose, looseSnapshot, loose.target)[0].attempts;
  assert.equal(looseAttempts.find(item => item.id === 'union-tightness').status, 'rejected',
    '欠紧总雷数必须保留未解记录');

  const outsideZeroDetails = inspectOutsideZero(OUTSIDE_ZERO);
  const anchorTwoDetails = inspectAnchorTwo(ANCHOR_TWO);
  const viewRejections = inspectViewRejections();
  const xFillProtection = inspectXFillProtection();

  assert(!Composition.registry.operators[Source.VARIANT],
    '本候选不得注册新算子或新 checker');
  assert.equal(Source.ATTEMPTS, undefined, 'ATTEMPTS 必须移到 support 研究诊断');
  assert.equal(Source.analyzeAttempts, undefined, 'analyzeAttempts 必须移到 support 研究诊断');
  assert.equal(Source.properSolvedCount, undefined, 'properSolvedCount 必须移到 support 研究诊断');
  assert.equal(Source.operators, undefined, 'Source 不应导出 operator 表');
  assert.equal(Source.generateOperators, undefined,
    'generateOperators 包装应留在 support，不应由 source 导出');
  assert.equal(Source.makeGenerateOperators, undefined,
    'source 不得持有依赖 Operators 的 wrapper');
  assert.equal(View.handles('bool.unique-intersection'), true,
    '视图必须识别 bool.unique-intersection 收束');
  const sourceText = fs.readFileSync(path.join(__dirname, '..',
    'proof_x_overlap_tight_source.js'), 'utf8');
  assert(!/require\(['"]\.\/proof_state\.js['"]\)/.test(sourceText),
    'source 不得 require proof_state');
  assert(!/require\(['"]\.\/proof_operators\.js['"]\)/.test(sourceText),
    'source 不得 require proof_operators，避免集成时循环依赖');

  return {
    sourceCase: ORIGINAL_CASE,
    defaultWired: true,
    reason: 'X 来源生成已接入无 options 的公共默认入口；独立视图仍待读者侧验收后接线。',
    integration: {
      defaultWired: true,
      productionCandidateEntry: 'Source.propose(ctx, snapshot, objective)（无 options）',
      patternReplayEntry: 'node hint-tool/check_pattern.js -> 公共 Cert.verifyProof',
      sharedPProveHintUsesCandidate: true,
      sharedProofRenderUsesView: false,
      researchDiagnosticsLocation: 'pattern_cases/x8-7470-r45-support.js',
    },
    original,
    promoted: {
      ...promoted,
      pairInsufficiency,
    },
    outsideZero: {
      ...outsideZero,
      ...outsideZeroDetails,
    },
    anchorTwo: {
      ...anchorTwo,
      ...anchorTwoDetails,
    },
    fourSources,
    manySix,
    xFillProtection,
    viewRejections,
    searchBudget: budget,
    publishedFacts: published,
    guardChecks: {
      adjUnchanged: true,
      changedReachRejected: true,
      changedReadingRejected: true,
      rawNXReadingRejected: true,
      ordinaryClueUnderCrossRejected: true,
      nonEvidenceDigitsIgnored: true,
      traceMismatchRejected: viewRejections.traceMismatchRejected,
      extraTraceRejected: viewRejections.extraTraceRejected,
      derivedCountRejected: viewRejections.derivedCountRejected,
      zeroAnchorRejected: viewRejections.zeroAnchorRejected,
      xZeroOneStepProtected: xFillProtection.zero.stepCount === 1,
      xFullOneStepProtected: xFillProtection.full.stepCount === 1,
    },
    abstractAttempts: {
      location: 'support research diagnostics',
      count: ATTEMPT_IDS.length,
      ids: ATTEMPT_IDS,
      original: original.attempts.map(item => ({ id: item.id, status: item.status })),
      promoted: promoted.attempts.map(item => ({ id: item.id, status: item.status })),
      outsideZero: outsideZero.attempts.map(item => ({ id: item.id, status: item.status })),
      fourSources: fourSources.attempts.map(item => ({ id: item.id, status: item.status })),
    },
  };
}

module.exports = {
  ORIGINAL,
  PROMOTED,
  OUTSIDE_ZERO,
  ANCHOR_TWO,
  FOUR_SOURCES,
  MANY_SIX,
  X_ZERO,
  X_FULL,
  ATTEMPTS,
  ATTEMPT_IDS,
  analyzeAttempts,
  properSolvedCount,
  find,
  inspectResearch,
  makeContext,
  runPublicDefault,
};

if (require.main === module) {
  const report = inspectResearch();
  console.log('PASS x8-7470-r45 generic variable-source X union tightness candidate');
  console.log(JSON.stringify(report, null, 2));
}
