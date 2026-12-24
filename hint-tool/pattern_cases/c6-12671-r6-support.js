'use strict';

/*
 * Shared acceptance for the original and changed-premise boards.
 *
 * Both boards enter the public P.proveHint API with the original minimal
 * evidence and no injected operator services. The resulting direct proof is
 * replayed by P.verifyProof; nothing selects a candidate or fills steps.
 */
const assert = require('node:assert/strict');
const Core = require('../proof_core');
const Certificate = require('../proof_certificate');
const Operators = require('../proof_operators');
const State = require('../proof_state');
const P = require('../prover');
const View = require('../proof_conn_capacity_partition_view');

const STEP_NAMES = ['source', 'remainder', 'remainder', 'count.conn-separator', 'count-fill'];
const FORBIDDEN_COUNT_MODES = ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e'];
const plain = value => String(value).replace(/<[^>]*>/g, '');

function searchContext(ctx) {
  const N = ctx.rows.length;
  const facts = Array.from(Core.parseRows(N, ctx.rows));
  const clues = (ctx.clues || []).map(({ cell, value }) => ({ cell, value }));
  const evidence = structuredClone(ctx.evidence || [
    ...clues.map(clue => ({ kind: 'clue', ...clue })),
    ...(ctx.conn ? [{ kind: 'conn' }] : []),
  ]);
  return {
    N,
    n: N * N,
    rows: ctx.rows.slice(),
    facts,
    clues,
    evidence,
    adj: Core.buildAdj(N),
    conn: ctx.conn === true,
    total: null,
    target: { ...ctx.target },
    version: 2,
    multi: false,
    liar: false,
    wall: false,
    cancellation: false,
    cross: false,
    outside: false,
    quad: false,
    triple: false,
  };
}

function publicInput(ctx) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...ctx.target },
    evidence: [
      ...(ctx.clues || []).map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      ...(ctx.conn ? [{ kind: 'conn' }] : []),
    ],
  };
}

function checkReadableCards(proof, checked, ctx) {
  const rendered = View.render(proof, checked.trace);
  assert(rendered, '三张分隔计数图卡未能识别这条公共证书');
  assert.equal(rendered.cards.length, 3, '应只呈现两张来源格组卡和一张结论卡');
  const titles = rendered.cards.map(card => plain(card.title));
  assert.notEqual(titles[0], titles[1],
    '两张来源卡应使用固定染色区分两组，不能重复同一标题');
  assert.equal(titles[2], 'A是雷', '结论卡标题应直接写 A 是雷');
  assert(titles.every(title => !/[？?]/.test(title) && !/计数|扣减|方法/.test(title)),
    '标题必须直接写事实');
  assert(rendered.text.includes('线索 ①'), '来源卡必须标出授权线索 ①');
  assert(rendered.html.includes('proof-wiki.html#conn-separator'),
    '结论卡必须链接已有的分隔组 Wiki 条目');
  for (const card of rendered.cards) {
    assert.equal(card.opts.letters.get(ctx.target.cell), 'A',
      '每张相关卡都应把目标标为字母 A');
  }
  assert(rendered.cards[0].opts.clueBadges.get(ctx.clues[0].cell) === '①',
    '第一张来源卡缺少线索编号');
  assert(rendered.cards[1].opts.clueBadges.get(ctx.clues[0].cell) === '①',
    '第二张来源卡缺少线索编号');
  for (const side of [rendered.info.first.side, rendered.info.second.side]) {
    assert(side.length > 0, '两侧格组都必须非空');
    if (side.length === 1) {
      assert(rendered.cards[2].opts.letters.has(side[0]) ||
        rendered.cards[2].opts.regionColors.has(side[0]),
      '单格一侧必须在结论卡中用字母或颜色标出');
    } else {
      assert(side.every(cell => rendered.cards[2].opts.regionColors.has(cell)),
        '多格一侧必须在结论卡中完整着色');
    }
  }
  const text = plain(rendered.text + rendered.html);
  assert(!/[=≤≥+×÷−]/.test(text), '图卡不得改用算式：' + text);
  assert(!/(假设|反证|分类讨论|枚举|矛盾|名额|容量|份雷|扣除)/.test(text),
    '图卡只能使用朴素的雷、空语言：' + text);
  assert(!/第\s*\d+\s*[行列]|\(\s*\d+\s*[,，]\s*\d+\s*\)/.test(text),
    '图卡不得出现行列坐标：' + text);
  assert(!/undefined|NaN|\u0001|\u0002/.test(text), '图卡留有未替换标记');
  return rendered;
}

function componentsWithoutTarget(ctx, facts, baseCells, target) {
  const adjacency = ctx.adj || Core.buildAdj(ctx.N);
  const inBase = new Set(baseCells.filter(cell => cell !== target));
  const visited = new Set(), parts = [];
  for (const start of inBase) {
    if (visited.has(start)) continue;
    const queue = [start], part = [];
    visited.add(start);
    for (let at = 0; at < queue.length; at++) {
      const cell = queue[at];
      if (inBase.has(cell)) part.push(cell);
      for (const next of adjacency[cell] || []) {
        if (next === target || visited.has(next) || facts[next] === 0) continue;
        visited.add(next);
        queue.push(next);
      }
    }
    if (part.length) parts.push(part.sort((a, b) => a - b));
  }
  return parts.sort((a, b) => a.length - b.length || a[0] - b[0]);
}

function auditPromotionCondition(ctx, current, proof, used) {
  const target = current.target.cell;
  const source = proof.root.steps.find(step => step.rule?.type === 'source');
  assert(source?.bound?.cells?.includes(target),
    '容量二分的基础来源必须包含目标格');
  const clueRef = source.rule.from?.[0];
  const clue = (current.clues || []).find(item => item.cell === clueRef?.cell);
  assert(clue && clue.value === source.bound.value,
    '来源计数必须来自本轮授权线索的读数');

  const remainders = used.filter(entry => entry.step.rule?.type === 'remainder');
  const sides = remainders.map(entry =>
    entry.step.bound.cells.filter(cell => cell !== target).sort((a, b) => a - b));
  assert(sides.length === 2 && sides.every(side => side.length > 0),
    '两条余量必须给出目标以外的非空两侧');
  assert(!sides[0].some(cell => sides[1].includes(cell)),
    '两条余量的目标以外格组不能重叠');
  const merged = [...sides[0], ...sides[1]].sort((a, b) => a - b);
  const expected = source.bound.cells.filter(cell => cell !== target).sort((a, b) => a - b);
  assert.deepEqual(merged, expected,
    '两侧必须合起来覆盖基础来源删去目标后的全部格子');
  assert(sides.every(side => side.length < source.bound.value),
    '两向余量都要求单侧格数严格少于所需雷数');

  const parts = componentsWithoutTarget(current, current.facts, source.bound.cells, target);
  assert(parts.length >= 2, '删去目标后基础来源必须在放宽图中分成至少两片');
  assert(parts.every(part => sides.some(side => part.every(cell => side.includes(cell)))),
    '每个连通片必须完整落在二分的一侧，不能拆开同一片');

  const audit = ctx.partitionAudit;
  if (audit) {
    assert.equal(source.bound.value, audit.clueValue,
      '推广审计：实际读取的线索雷数应与变更后的读数一致');
    assert.deepEqual(parts.map(part => part.length).sort((a, b) => a - b),
      audit.componentSizes,
      '推广审计：删去目标后的实际连通片组成应命中样例承诺');
    assert.deepEqual(sides.map(side => side.length).sort((a, b) => a - b),
      audit.sideSizes,
      '推广审计：目标推导采用的两侧实际格数应命中样例承诺');
  }
}

function capacityCandidates(ctx, withDerivedCount = false) {
  const facts = Array.from(Core.parseRows(ctx.N, ctx.rows));
  const root = State.createState(ctx, facts, { scope: 'root', version: 2 });
  let state = root;
  if (withDerivedCount) {
    const clue = ctx.clues[0];
    const cells = (ctx.adj?.[clue.cell] || []).filter(cell => facts[cell] === -1).sort((a, b) => a - b);
    state = State.forkState(root, [{
      kind: 'count', cells, side: 'exact', value: clue.value,
    }], { scope: 'case:derived-count' });
  }
  assert(state, '普通计数守卫探针无法建立状态');
  const handle = Operators.generateOperators(ctx, state, {
    type: 'goal', target: { ...ctx.target },
  }, {});
  const found = [];
  try {
    for (let i = 0; i < 2000; i++) {
      const result = handle.advance({ workLeft: 512, checksLeft: 512 });
      if (result.status === 'candidate' && result.candidate.variant === 'remainder-capacity')
        found.push(result.candidate);
      if (result.status === 'done') break;
    }
  } finally {
    handle.close('done');
  }
  return found;
}

function checkOrdinaryGuard(ctx) {
  const allowed = capacityCandidates(ctx);
  assert(allowed.some(candidate => candidate.connPartition === true),
    '普通计数方式应先产出连通分量二分候选，守卫探针才有意义');
  for (const mode of FORBIDDEN_COUNT_MODES) {
    const changed = { ...ctx, [mode]: true };
    const candidates = capacityCandidates(changed, true);
    assert(candidates.some(candidate => candidate.variant === 'remainder-capacity'),
      `已校验 count 事实的普通余量生成不应被 ${mode} 拦住`);
    assert(!candidates.some(candidate => candidate.connPartition === true),
      `新增连通分量二分块必须拒绝 ${mode}`);
  }
}

function find(ctx, initial, target) {
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(ctx.N, ctx.rows)),
    '公共入口必须从原盘出发，不预置源计数或余量');
  assert.deepEqual(target, ctx.target, '样例目标必须与盘面上下文一致');
  const current = searchContext(ctx);
  checkOrdinaryGuard(current);

  const result = P.proveHint(publicInput(current));
  assert(result.ok, '公共 P.proveHint 未找到容量分割证书：' + (result.error || '未知错误'));
  const proof = result.proof;
  assert.equal(proof.mode, 'direct', '公共默认入口应选中无分支直接证明');
  assert(proof.root?.direct && !proof.root.assumptions?.length &&
    !proof.root.imports?.length, '公共入口必须返回无假设的直接证书');
  assert(proof.root.steps.every(step => !step.children?.length),
    '容量分割证书不得包含分支或枚举节点');
  assert.equal(proof.total, null, '不得偷读总雷数');
  assert.deepEqual(proof.clues, current.clues, '只能读取最小提示的授权线索');
  assert.deepEqual(proof.facts, Array.from(current.facts), '证明盘面必须与原盘一致');

  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, '公开证书重放失败：' + (checked.errors || []).join('；'));
  assert(!checked.trace.assumptions.length, '公共重放不得出现假设');
  assert(checked.trace.steps.every(entry => !entry.children?.length),
    '公共重放不得出现分支');

  const used = Certificate.directGoalSteps(checked.trace, current.target);
  assert.deepEqual(used.map(entry => entry.step.op || entry.step.rule?.type), STEP_NAMES,
    '目标依赖链必须是 source → 两次 remainder → conn-separator → 填雷');
  const sourceSteps = proof.root.steps.filter(step => step.rule?.type === 'source');
  assert.equal(sourceSteps.length, 1, '两条余量应共用一次来源计数，不重复生成来源');
  const link = used.find(entry => entry.step.op === 'count.conn-separator');
  const remainders = used.filter(entry => entry.step.rule?.type === 'remainder');
  assert.equal(remainders.length, 2, '两条容量余量都必须实际参与目标推导');
  const baseRefs = remainders.map(entry => JSON.stringify(entry.step.rule.from[0]));
  assert.equal(new Set(baseRefs).size, 1,
    '两条容量余量必须读取同一个已有计数下界');
  const baseRef = remainders[0].step.rule.from[0];
  assert.equal(baseRef.kind, 'bound', '已推导计数必须能作为容量分割的基础来源');
  assert(sourceSteps[0].id === baseRef.id, '两条余量应引用已派生的来源计数事实');
  assert(link && link.premises?.length === 2, '连接分隔必须读取两个来源');
  assert.deepEqual(
    link.premises.map(premise => JSON.stringify([
      premise.ref.kind, premise.ref.scope, premise.ref.id,
    ])).sort(),
    remainders.map(entry => {
      const fact = (entry.facts || []).find(item => item.kind === 'bound');
      return JSON.stringify(['bound', fact.scope, fact.id]);
    }).sort(),
    'conn-separator 的两个来源必须正是两条容量余量',
  );
  auditPromotionCondition(ctx, current, proof, used);
  checkReadableCards(proof, checked, current);
  return proof.root;
}

module.exports = {
  find,
  searchContext,
};
