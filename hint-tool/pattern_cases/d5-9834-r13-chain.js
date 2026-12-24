'use strict';

/*
 * Strict full-chain fixture for the D5-9834 round-13 certificates.
 *
 * The original 5x5 case is solved through the public unified search entry;
 * the count-derived promotion enters the no-options public P.proveHint
 * default. Both are verified by the public certificate replayer and read by
 * proof_domino_partner_exclusion_chain_view.js.
 *
 * Acceptance requires:
 *   - both real 11-step v2 direct certificates (not hand-written fragments);
 *   - exactly 5 original cards and 5 promotion cards, covering every replay
 *     step once without exceeding ten cards;
 *   - direct conclusion titles and complete conditional partner wording;
 *   - public Wiki links for both domino relations;
 *   - strict rejection of fragments, tampered traces, missing steps,
 *     branches, assumptions, and extra unrelated steps.
 */
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Core = require('../proof_core');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Cases = require('../proof_cases');
const DominoImplication = require('../proof_domino_implication');
const Exclusion = require('../proof_domino_partner_exclusion');
const Contact = require('../proof_domino_known_mine_contact');
const PartnerCover = require('../proof_domino_partner_cover');
const ChainView = require('../proof_domino_partner_exclusion_chain_view');
const Prover = require('../prover');
const Original = require('./d5-9834-r13');
const PromotedCount = require('./d5-9834-r13-promoted-count');

const BANNED = /名额|容量|份雷|计数扣减|联立|反证|分类|假设|枚举|矛盾|如果|undefined|NaN|\u0001|\u0002|[=≤≥+−]/;
const plainText = value => String(value).replace(/<[^>]*>/g, '');

function makeContext(def) {
  const board = def.board || def;
  const rows = board.rows.slice();
  const N = board.N || rows.length;
  assert(Core.validRows(N, rows), '盘面编码无效');
  const facts = Array.from(Core.parseRows(N, rows));
  return {
    N, n: N * N, rows, facts, adj: Core.buildAdj(N),
    clues: board.clues.map(clue => ({ cell: clue.cell, value: clue.value })),
    target: { ...board.target }, domino: board.domino === true, version: 2,
  };
}

function generateOriginal() {
  const registry = Composition.createRegistry();
  const runtime = Certificate.createRuntime(registry);
  const ctx = makeContext(Original);
  const initial = Int8Array.from(ctx.facts);
  const generated = Cases.generateProof(ctx, initial, ctx.target, {
    ms: 2000, work: 500000, checks: 12000, maxDepth: 1,
  }, {
    registry,
    replayNode: runtime.replayNode,
    createReplayHandle: runtime.createReplayHandle,
  });
  assert.equal(generated.status, 'proved', '统一入口应找到已完成的直接证明');
  assert.equal(generated.node?.scope, 'root', '统一证明应在根作用域');
  assert.equal(generated.node?.direct, true, '统一证明应为直接证明');
  assert.equal(generated.node?.imports?.length || 0, 0, '统一证明不得有导入');
  assert.equal(generated.node?.assumptions?.length || 0, 0, '统一证明不得有假设');
  assert.equal(generated.node?.steps?.length, 11, '统一入口应自行找到 11 步整链');
  const proof = {
    version: 2,
    mode: 'direct',
    N: ctx.N,
    rows: ctx.rows.slice(),
    facts: Array.from(ctx.facts),
    clues: ctx.clues.map(clue => ({ ...clue })),
    domino: true,
    total: null,
    target: { ...ctx.target },
    root: structuredClone(generated.node),
  };
  const checked = runtime.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, '公共重放失败：' + (checked.errors || []).join('；'));
  const direct = Certificate.verifyProof(structuredClone(proof));
  assert.equal(direct.ok, true, '默认公共校验器应接受同一证明');
  assert.deepEqual(direct.trace, checked.trace, '两个公共重放入口应给出同一轨迹');
  return { ctx, registry, runtime, proof, checked, generated };
}

function checkAcceptance(built) {
  const { ctx, proof, checked } = built;
  assert.equal(proof.total, null, '原盘不得读取总雷数');
  assert.deepEqual(proof.clues, [{ cell: 13, value: 4 }], '原盘只授权线索 13');
  assert.equal(checked.trace.assumptions.length, 0, '直接证明不得引入假设');
  assert.equal(checked.trace.steps.length, 11, '原盘目标链应为 11 步');
  const ops = checked.trace.steps.map(entry => entry.step.op);
  assert.deepEqual(ops, [
    'count.source',
    Contact.OPERATOR,
    'count.remainder',
    DominoImplication.OPERATOR,
    DominoImplication.OPERATOR,
    Exclusion.OPERATOR,
    'bool.count-implication',
    'bool.transitive',
    Contact.OPERATOR,
    'bool.count-implication',
    'bool.cover',
  ], '原盘 11 步公共算子顺序应与语义整链一致');

  const inspected = ChainView.inspect(proof, checked.trace);
  assert.equal(inspected.ok, true, 'strict 整链视图应接受真实证书：' + (inspected.error || ''));
  const rendered = ChainView.render(proof, checked.trace);
  assert(rendered, '真实证书应能渲染');
  const cards = rendered.cards;
  assert.equal(cards.length, 5, '原盘应压缩为恰好 5 张卡');
  assert(cards.length <= 10, '整链卡片数不得超过 10');

  assert.deepEqual(cards.map(card => card.recordIndices), [
    [0, 1, 2],
    [4, 5, 6],
    [8, 9],
    [3, 7],
    [10],
  ], '5 张卡必须按语义覆盖全部 11 步');
  assert.deepEqual(cards.map(card => card.proof.atoms), [
    ['count.source', Contact.OPERATOR, 'count.remainder'],
    [DominoImplication.OPERATOR, Exclusion.OPERATOR, 'bool.count-implication'],
    [Contact.OPERATOR, 'bool.count-implication'],
    [DominoImplication.OPERATOR, 'bool.transitive'],
    ['bool.cover'],
  ], '每张卡的原子组成必须与语义组一致');
  assert.deepEqual(cards.map(card => card.proof.cardReferences), [
    [], [], [], [2], [1, 2, 3, 4],
  ], '跨卡引用只能指向此前已渲染的结论');

  const covered = cards.flatMap(card => card.recordIndices).sort((a, b) => a - b);
  assert.deepEqual(covered, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    '5 张卡必须恰好覆盖全部重放步骤，无遗漏无重复');
  const published = checked.trace.steps.flatMap(entry =>
    entry.step.claims.map(claim => `${entry.scope}:${claim.id}`));
  const cardConclusions = cards.flatMap(card => card.proof.conclusions)
    .map(ref => `${ref.scope}:${ref.id}`);
  assert.equal(new Set(cardConclusions).size, 5, '每张卡应有一个主结论');
  for (const key of cardConclusions)
    assert(published.includes(key), '卡片结论必须来自真实重放：' + key);

  const initial = Array.from(proof.facts);
  for (let index = 0; index < 4; index++) {
    assert.deepEqual(cards[index].before, initial, '前四张卡不得改变盘面');
    assert.deepEqual(cards[index].after, initial, '前四张卡不得提前定格');
  }
  const expectedAfter = initial.slice();
  expectedAfter[proof.target.cell] = 0;
  assert.deepEqual(cards[4].before, initial, '最后一张卡从原始盘面收束');
  assert.deepEqual(cards[4].after, expectedAfter, '最后一张卡只把目标推出为空');
  assert.equal(cards[4].after[proof.target.cell], 0, '目标格 23 必须为空');

  // Direct conclusion titles, plain mine/safe wording, and complete conditions.
  const titles = cards.map(card => plainText(card.title));
  assert(titles[0].endsWith('中至少有一颗雷'), '第 1 卡标题应直接写余下格组至少有一颗雷');
  for (const index of [1, 2, 3]) {
    assert(titles[index].endsWith('为空'), '条件卡的标题应直接写目标为空');
    assert(titles[index].includes('是雷时'), '条件卡标题应写出完整的条件前提');
  }
  assert(titles[4].endsWith('为空'), '最后一张卡标题应直接写目标为空');
  const texts = cards.map(card => plainText(card.text));
  assert(texts[0].includes('已知') && texts[0].includes('雷搭档') &&
    texts[0].includes('至多有一颗雷'), '第 1 卡应写清已知雷接触推出至多一颗雷');
  assert(texts[1].includes('若') && texts[1].includes('搭档') &&
    texts[1].includes('不能再同时是雷') && texts[1].includes('至多有一颗雷'),
  '第 2 卡应保留条件搭档的完整前提，不把未知雷说成已知');
  assert(!texts[1].includes('已知搭档') && !texts[1].includes('A是已知雷'),
    '第 2 卡不得把条件雷写成已知雷');
  assert(texts[2].includes('已知') && texts[2].includes('雷搭档') &&
    texts[2].includes('至多有一颗雷'), '第 3 卡应写清已知雷接触与目标为空');
  assert(texts[3].includes('搭档') && texts[3].includes('第 2 张图卡'),
    '第 4 卡应引用第 2 卡完成传递');
  assert(texts[4].includes('第 1 张图卡') && texts[4].includes('第 2 张图卡') &&
    texts[4].includes('第 3 张图卡') && texts[4].includes('第 4 张图卡') &&
    texts[4].includes('至少有一颗雷'), '第 5 卡应由至少一颗雷和三条条件结论共同收束');
  for (const card of cards) {
    const text = plainText(card.title + ' ' + card.text);
    assert(!/[?？]\s*$/.test(plainText(card.title)), '标题不能是问句：' + card.title);
    assert(!BANNED.test(text), '卡片不得出现抽象术语或未替换标记：' + text);
  }

  // Public Wiki targets and clue/letter presentation.
  assert(rendered.html.includes('proof-wiki.html#domino-known-mine-contact'),
    '卡片应链接到已知雷接触 Wiki 条目');
  assert(rendered.html.includes('proof-wiki.html#domino-partner-exclusion'),
    '卡片应链接到搭档排斥 Wiki 条目');
  const wiki = fs.readFileSync(path.join(__dirname, '..', 'proof-wiki.html'), 'utf8');
  assert(wiki.includes('id="domino-known-mine-contact"'), 'Wiki 应有已知雷接触锚点');
  assert(wiki.includes('id="domino-partner-exclusion"'), 'Wiki 应有搭档排斥锚点');
  assert(cards[0].references.clues.includes(13) &&
    cards[0].opts.clueBadges.has(13), '第 1 卡应标出授权线索序号');
  for (let index = 1; index < cards.length; index++)
    assert.equal(cards[index].opts.letters.get(proof.target.cell), 'A',
      '提出目标关系的卡片应把目标稳定标为 A');

  // The view also re-verifies the whole proof by itself when no trace is given.
  const selfVerified = ChainView.render(proof);
  assert(selfVerified && selfVerified.cards.length === 5,
    '省略 trace 时视图应自行调用公共重放得到同一 5 卡');
  assert.deepEqual(selfVerified.cards.map(card => card.title), cards.map(card => card.title),
    '自行重放与外部重放应得到同一组图卡');

  return {
    cardCount: cards.length,
    titles,
    coveredSteps: covered.length,
    selfVerified: true,
  };
}

function generatePromotedCount() {
  const ctx = makeContext(PromotedCount);
  const result = Prover.proveHint({
    N: ctx.N,
    rows: ctx.rows.slice(),
    domino: true,
    evidence: PromotedCount.evidence.map(item => ({ ...item })),
    target: { ...ctx.target },
  });
  assert.equal(result.ok, true, '无 options 默认入口应找到计数搭档推广：' + (result.error || ''));
  const proof = structuredClone(result.proof);
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root?.direct, true);
  const checked = Certificate.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, '推广默认证明公共重放失败：' + (checked.errors || []).join('；'));
  return { ctx, proof, checked, result };
}

function checkPromotedCountAcceptance(built) {
  const { proof, checked } = built;
  const trace = checked.trace;
  assert.equal(proof.total, null, '计数推广不得读取总雷数');
  assert.deepEqual(proof.clues, PromotedCount.board.clues,
    '计数推广只能读取四条授权线索');
  assert.equal(trace.assumptions.length, 0, '计数推广不得引入假设');
  assert.equal(trace.imports.length, 0, '计数推广不得引入导入');
  assert.equal(trace.steps.length, 11, '计数推广目标链应为 11 步');
  assert.deepEqual(trace.steps.map(entry => entry.step.op), [
    Contact.OPERATOR, 'count.source', 'count.source', 'count.compare',
    'count.source', 'count.source', 'count.compare', 'count.compare',
    'bool.difference-implication', Exclusion.OPERATOR, PartnerCover.OPERATOR,
  ], '计数推广 11 步公共算子顺序不符');

  const inspected = ChainView.inspect(proof, trace);
  assert.equal(inspected.ok, true,
    'strict 整链视图应接受真实计数推广：' + (inspected.error || ''));
  assert.equal(inspected.info.kind, 'count-derived');
  const rendered = ChainView.render(proof, trace);
  assert(rendered, '计数推广应能完整渲染');
  const cards = rendered.cards;
  assert.equal(cards.length, 5, '计数推广 11 步应并入来源、比较、搭档与收束，共 5 张卡');
  assert.deepEqual(cards.map(card => card.recordIndices), [
    [1, 2, 3], [4, 5, 6], [7], [8, 9], [0, 10],
  ], '计数推广应完整覆盖实际重放依赖');
  assert.deepEqual(cards.flatMap(card => card.recordIndices).sort((a, b) => a - b),
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], '计数推广不得漏步或重复使用步骤');
  assert.deepEqual(cards.map(card => card.proof.cardReferences), [
    [], [], [1, 2], [3], [4],
  ], '计数推广的卡片前置引用与真实依赖不符');
  assert.deepEqual(cards.map(card => card.proof.atoms), [
    ['count.source', 'count.source', 'count.compare'],
    ['count.source', 'count.source', 'count.compare'],
    ['count.compare'],
    ['bool.difference-implication', Exclusion.OPERATOR],
    [Contact.OPERATOR, PartnerCover.OPERATOR],
  ], '五张卡应依次合并来源与比较、差分组、条件搭档、接触与覆盖');

  const initial = Array.from(proof.facts);
  for (let index = 0; index < cards.length - 1; index++) {
    assert.deepEqual(cards[index].before, initial, '末卡之前不得改变盘面');
    assert.deepEqual(cards[index].after, initial, '末卡之前不得定格未知格');
  }
  const final = initial.slice();
  final[proof.target.cell] = 0;
  assert.deepEqual(cards[4].before, initial, '末卡应从原始盘面收束');
  assert.deepEqual(cards[4].after, final, '末卡只能把目标格确定为空');

  const titles = cards.map(card => plainText(card.title));
  for (const title of titles)
    assert(!/[?？]\s*$/.test(title), '标题必须直接写结论：' + title);
  assert(titles[0].includes('中恰有') && titles[1].includes('中恰有'),
    '前两张卡标题应直接写出合并格组的雷数');
  assert(titles[2].includes('同为雷或同为空'),
    '共同区比较卡标题应直接写出两个独有格同雷同空');
  assert(titles[3].endsWith('中至多一颗雷'), '条件卡标题应直接写至多一雷结论');
  assert(titles[4].endsWith('为空'), '末卡应直接写目标为空');

  for (const card of cards) {
    const text = plainText(card.title + ' ' + card.text);
    assert(!BANNED.test(text), '整链卡片不得出现抽象术语或未替换标记：' + text);
  }
  const combined = cards.slice(0, 2).map(card => plainText(card.text));
  for (const text of combined)
    assert(text.includes('颗雷') && text.includes('没有重合') &&
      text.includes('合在一起'), '每张来源比较卡应在同一张卡中合并两组计数');
  const difference = plainText(cards[2].text);
  assert(difference.includes('共同区') && difference.includes('只多出') &&
    difference.includes('同为雷或同为空'),
  '共同区比较卡应让读者对照共同部分与两个独有格');
  const conditional = plainText(cards[3].text);
  assert(conditional.includes('同为雷或同为空') && conditional.includes('若是雷') &&
    conditional.includes('搭档') && conditional.includes('不能再同时是雷') &&
    conditional.includes('至多有一颗雷'),
  '条件卡应依次说明雷数相同、唯一搭档和旁格排斥');
  assert(!conditional.includes('已知搭档') && !conditional.includes('是已知雷'),
    '条件卡不得把未知雷写成已知雷');
  const coverText = plainText(cards[4].text);
  assert(coverText.includes('已知') && coverText.includes('雷搭档') &&
    coverText.includes('第 4 张图卡') && coverText.includes('邻格只有') &&
    coverText.includes('至多有一颗雷') && coverText.includes('搭档') &&
    coverText.includes('为空'), '末卡应合并已知雷接触并由两条至多一雷关系推出目标为空');
  assert(coverText.includes('A与E') && coverText.includes('A与B') &&
    !coverText.includes('绿框'),
  '末卡的两格上界应写成 A与E、A与B，不得把单格写成绿框区域');

  const expectedClues = [[14, 21], [17, 20]];
  for (let index = 0; index < expectedClues.length; index++) {
    const actual = cards[index].references.clues.slice().sort((a, b) => a - b);
    assert.deepEqual(actual, expectedClues[index],
      '来源比较卡应标出同卡的两条授权线索：' + expectedClues[index].join('、'));
    for (const clueCell of expectedClues[index])
      assert(cards[index].opts.clueBadges.has(clueCell),
        '来源比较卡缺少授权线索标号：' + clueCell);
  }
  for (const card of cards.slice(2))
    assert(card.references.clues.length === 0 && card.opts.clueBadges.size === 0,
      '比较后的条件与收束卡不得重新引用数字线索');
  assert(cards[3].opts.letters.get(proof.target.cell) === 'A' &&
    cards[4].opts.letters.get(proof.target.cell) === 'A',
  '目标格在排斥关系与最终收束卡中必须显示为 A');

  assert(rendered.html.includes('proof-wiki.html#domino-known-mine-contact') &&
    rendered.html.includes('proof-wiki.html#domino-partner-exclusion'),
  '整链渲染必须链接两张通用关系 Wiki 条目');
  const wiki = fs.readFileSync(path.join(__dirname, '..', 'proof-wiki.html'), 'utf8');
  assert(wiki.includes('id="domino-known-mine-contact"') &&
    wiki.includes('id="domino-partner-exclusion"'), 'Wiki 应保留两个锚点');

  const selfVerified = ChainView.render(proof);
  assert(selfVerified && selfVerified.cards.length === 5,
    '省略 trace 时计数整链视图应自行公共重放得到同一 5 卡');
  assert.deepEqual(selfVerified.cards.map(card => card.title), cards.map(card => card.title));

  return {
    cardCount: cards.length,
    titles,
    coveredSteps: 11,
    selfVerified: true,
  };
}

function checkPromotedCountStrictRejections(built) {
  const { ctx, proof, checked } = built;
  const trace = checked.trace;
  let count = 0;
  const rejected = (proofValue, traceValue, label) => {
    const result = ChainView.inspect(proofValue, traceValue);
    assert.equal(result.ok, false, label + ' 必须被 strict 整链视图拒绝');
    assert.equal(ChainView.analyze(proofValue, traceValue), null,
      label + ' analyze 应返回 null');
    assert.equal(ChainView.render(proofValue, traceValue), null,
      label + ' render 应返回 null');
    count++;
    return result.error;
  };
  const zeroIndex = trace.steps.findIndex(entry =>
    entry.step.op === 'count.compare' &&
    entry.step.claims[0].prop?.theory === 'color-difference' &&
    entry.step.claims[0].prop.body?.value === 0 &&
    entry.step.claims[0].prop.body.positive?.length === 1 &&
    entry.step.claims[0].prop.body.negative?.length === 1);
  assert(zeroIndex >= 0, '默认推广证书应含一条零差比较');

  rejected(proof, trace.steps.slice(0, -1), '缺少末步的片段轨迹');
  rejected(proof, trace.steps, '只有步骤数组的片段轨迹');
  rejected(proof, { ...trace, steps: trace.steps.slice(0, 10) }, '截断的轨迹对象');

  const tamperedPremise = structuredClone(trace);
  tamperedPremise.steps[zeroIndex].step.premises[0].id = 1;
  tamperedPremise.steps[zeroIndex].premises[0].ref.id = 1;
  rejected(proof, tamperedPremise, '篡改计数比较前提的轨迹');

  const tamperedArgs = structuredClone(trace);
  tamperedArgs.steps[zeroIndex].step.args.signs = [1, 1];
  rejected(proof, tamperedArgs, '篡改零差比较符号的轨迹');

  const tamperedState = structuredClone(trace);
  tamperedState.steps[10].after[proof.target.cell] = 1;
  rejected(proof, tamperedState, '篡改末步盘面状态的轨迹');

  const tamperedBefore = structuredClone(trace);
  tamperedBefore.steps[0].before[0] = 0;
  rejected(proof, tamperedBefore, '篡改初始盘面的轨迹');

  const tamperedBranch = structuredClone(trace);
  tamperedBranch.steps[2].children = [{ scope: 'root/step:2/case:0' }];
  rejected(proof, tamperedBranch, '带分支的轨迹');

  const tamperedScope = structuredClone(trace);
  tamperedScope.steps[1].scope = 'root/step:0/case:0';
  rejected(proof, tamperedScope, '非根作用域轨迹');

  const missingProof = structuredClone(proof);
  missingProof.root.steps.splice(zeroIndex, 1);
  assert.equal(Certificate.verifyProof(structuredClone(missingProof)).ok, false,
    '删去零差步骤后公共重放应拒绝');
  rejected(missingProof, undefined, '缺少零差中间步的证明');

  // A public-valid extra implication must still fail strict full-chain coverage.
  const existing = new Set(trace.steps.map(entry => JSON.stringify(entry.step.claims[0].prop)));
  const extraCandidate = [...DominoImplication.generate(ctx, {
    st: ctx.facts.slice(), facts: [], scope: 'root', version: 2,
  })].find(step => !existing.has(JSON.stringify(step.claims[0].prop)));
  assert(extraCandidate, '计数推广盘应存在一条未发表的合法搭档蕴含用于拒绝测试');
  const extraProof = structuredClone(proof);
  const finalStep = extraProof.root.steps.pop();
  const nextId = 1 + Math.max(...extraProof.root.steps.flatMap(step =>
    step.claims.map(claim => claim.id)));
  const extra = structuredClone(extraCandidate);
  extra.claims = [{ id: nextId, prop: structuredClone(extra.claims[0].prop) }];
  finalStep.claims[0].id = nextId + 1;
  extraProof.root.steps.push(extra, finalStep);
  const extraChecked = Certificate.verifyProof(structuredClone(extraProof));
  assert.equal(extraChecked.ok, true,
    '多塞的合法蕴含应通过公共重放，才能检验整链严格性：' +
      (extraChecked.errors || []).join('；'));
  assert.equal(extraChecked.trace.steps.length, 12);
  rejected(extraProof, extraChecked.trace, '含未解释额外步骤的公共有效证明');

  const nonDomino = structuredClone(proof);
  nonDomino.domino = false;
  rejected(nonDomino, undefined, '去掉 [D] 规则的证明');
  const refutation = structuredClone(proof);
  refutation.mode = 'refutation';
  rejected(refutation, undefined, '反设模式证明');
  const withImport = structuredClone(proof);
  withImport.root.imports = [{ kind: 'prop', scope: 'root', id: 99 }];
  rejected(withImport, undefined, '带导入的证明');
  const withAssumption = structuredClone(proof);
  withAssumption.root.assumptions = [{ kind: 'cell', cell: proof.target.cell, val: 1 }];
  rejected(withAssumption, undefined, '带根假设的证明');
  const withBranch = structuredClone(proof);
  withBranch.root.steps[2].children = [{
    scope: 'root/step:2/case:0', imports: [], assumptions: [],
    steps: [], finish: { type: 'goal' },
  }];
  rejected(withBranch, undefined, '根步骤带子分支的证明');
  const wrongBoard = structuredClone(proof);
  wrongBoard.rows[0] = '.F...?';
  rejected(wrongBoard, undefined, '改动盘面事实的证明');

  return { strictRejections: count, extraStepPublicValid: true };
}

function checkStrictRejections(built) {
  const { proof, checked, runtime } = built;
  const trace = checked.trace;
  const rejected = (proofValue, traceValue, label) => {
    const result = ChainView.inspect(proofValue, traceValue);
    assert.equal(result.ok, false, label + ' 必须被 strict 整链视图拒绝');
    assert.equal(ChainView.analyze(proofValue, traceValue), null,
      label + ' analyze 应返回 null');
    assert.equal(ChainView.render(proofValue, traceValue), null,
      label + ' render 应返回 null');
    return result.error;
  };

  rejected(proof, trace.steps.slice(0, -1), '缺少末步的片段轨迹');
  rejected(proof, trace.steps, '只有步骤数组的片段轨迹');
  rejected(proof, { ...trace, steps: trace.steps.slice(0, 9) }, '截断的轨迹对象');

  const tamperPremise = structuredClone(trace);
  tamperPremise.steps[5].step.premises[0].id = 4;
  tamperPremise.steps[5].premises[0].ref.id = 4;
  rejected(proof, tamperPremise, '篡改排斥步骤前提编号的轨迹');

  const tamperState = structuredClone(trace);
  tamperState.steps[10].after[proof.target.cell] = 1;
  rejected(proof, tamperState, '篡改末步盘面状态的轨迹');

  const tamperBranch = structuredClone(trace);
  tamperBranch.steps[4].children = [{ scope: 'root/step:4/case:0' }];
  rejected(proof, tamperBranch, '带分支的轨迹');

  const tamperBefore = structuredClone(trace);
  tamperBefore.steps[0].before[0] = 0;
  rejected(proof, tamperBefore, '篡改初始盘面的轨迹');

  const badScope = structuredClone(trace);
  badScope.steps[5].scope = 'root/step:4/case:0';
  rejected(proof, badScope, '非根作用域轨迹');

  // Public replay must also reject a proof whose exclusion premise changed.
  const badPremiseProof = structuredClone(proof);
  badPremiseProof.root.steps[5].premises[0].id = 4;
  assert.equal(runtime.verifyProof(structuredClone(badPremiseProof)).ok, false,
    '改掉排斥前提的证明必须被公共重放拒绝');
  rejected(badPremiseProof, undefined, '改掉排斥前提的证明');

  // Missing a middle step: both public replay and the view must reject.
  const missingProof = structuredClone(proof);
  missingProof.root.steps.splice(5, 1);
  assert.equal(runtime.verifyProof(structuredClone(missingProof)).ok, false,
    '缺少排斥中间步的证明必须被公共重放拒绝');
  rejected(missingProof, undefined, '缺少排斥中间步的证明');

  // A public-valid proof with one extra unrelated step must still fail strict coverage.
  const extraProof = structuredClone(proof);
  const extra = {
    kind: 'operator', op: DominoImplication.OPERATOR, premises: [], args: {},
    claims: [{ id: 11, prop: DominoImplication.proposition(20, 21) }],
    children: [],
  };
  extraProof.root.steps.splice(10, 0, extra);
  extraProof.root.steps[11].claims[0].id = 12;
  const extraChecked = runtime.verifyProof(structuredClone(extraProof));
  assert.equal(extraChecked.ok, true,
    '多塞的无关搭档蕴含在当前盘面本身应通过公共重放，才能检验视图的整链严格性');
  assert.equal(extraChecked.trace.steps.length, 12);
  rejected(extraProof, extraChecked.trace, '含未解释额外步骤的公共有效证明');

  // Non-[D], refutation, imports, assumptions, and branch-bearing proofs.
  const nonDomino = structuredClone(proof);
  nonDomino.domino = false;
  rejected(nonDomino, undefined, '去掉 [D] 规则的证明');
  const refutation = structuredClone(proof);
  refutation.mode = 'refutation';
  rejected(refutation, undefined, '反设模式证明');
  const withImport = structuredClone(proof);
  withImport.root.imports = [{ kind: 'prop', scope: 'root', id: 99 }];
  rejected(withImport, undefined, '带导入的证明');
  const withAssumption = structuredClone(proof);
  withAssumption.root.assumptions = [{ kind: 'cell', cell: proof.target.cell, val: 1 }];
  rejected(withAssumption, undefined, '带根假设的证明');
  const withBranch = structuredClone(proof);
  withBranch.root.steps[4].children = [{ scope: 'root/step:4/case:0', imports: [], assumptions: [], steps: [], finish: { type: 'goal' } }];
  rejected(withBranch, undefined, '根步骤带子分支的证明');

  // An independently built proof is not this certified chain; render is null.
  const wrongBoard = structuredClone(proof);
  wrongBoard.rows = wrongBoard.rows.slice();
  wrongBoard.rows[4] = 'F....';
  assert.equal(runtime.verifyProof(structuredClone(wrongBoard)).ok, false,
    '改动旗子的盘面必须与保存的 facts 不符并被公共重放拒绝');
  rejected(wrongBoard, undefined, '改动盘面旗子的证明');

  return {
    strictRejections: 17,
    extraStepPublicValid: true,
  };
}

function run() {
  const built = generateOriginal();
  const acceptance = checkAcceptance(built);
  const rejections = checkStrictRejections(built);
  const promotedBuilt = generatePromotedCount();
  const promotedAcceptance = checkPromotedCountAcceptance(promotedBuilt);
  const promotedRejections = checkPromotedCountStrictRejections(promotedBuilt);
  return {
    built, acceptance, rejections,
    promoted: {
      built: promotedBuilt,
      acceptance: promotedAcceptance,
      rejections: promotedRejections,
    },
  };
}

module.exports = {
  BANNED,
  makeContext,
  generateOriginal,
  generatePromotedCount,
  checkAcceptance,
  checkPromotedCountAcceptance,
  checkStrictRejections,
  checkPromotedCountStrictRejections,
  run,
};

if (require.main === module) {
  const result = run();
  console.log('PASS chain · ' + result.acceptance.cardCount + ' 卡覆盖 ' +
    result.acceptance.coveredSteps + ' 步公共重放 · 条件前提/Wiki/自校验通过 · ' +
    result.rejections.strictRejections + ' 项严格拒绝');
  for (const title of result.acceptance.titles)
    console.log('  ' + plainText(title));
  console.log('PASS promoted-chain · ' + result.promoted.acceptance.cardCount +
    ' 卡覆盖 ' + result.promoted.acceptance.coveredSteps +
    ' 步默认证书 · 条件前提/Wiki/自校验通过 · ' +
    result.promoted.rejections.strictRejections + ' 项严格拒绝');
  for (const title of result.promoted.acceptance.titles)
    console.log('  ' + plainText(title));
}
