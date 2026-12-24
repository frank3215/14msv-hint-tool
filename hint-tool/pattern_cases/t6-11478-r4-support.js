'use strict';
const assert = require('node:assert/strict');
const E = require('../engine');
const Core = require('../proof_core');
const P = require('../prover');
const Cert = require('../proof_certificate');
const ProofView = require('../proof_view');
const Find = require('../proof_triple_fill_groups');
const View = require('../proof_triple_fill_groups_view');

function inputOf(ctx, target) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: [
      ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      { kind: 'triple' },
    ],
  };
}

function checkPublic(proof) {
  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => !entry.children.length));
  return checked;
}

function checkReaderCards(rendered, expected) {
  assert(rendered, '读者卡模块应识别该证明');
  assert.equal(rendered.cards.length, 2);
  assert(!/反证|反设|假设|分类|枚举|矛盾|名额|容量|[=+÷×−≤≥]/u.test(rendered.text),
    '读者卡应只用雷、空直接说明：' + rendered.text);
  assert(!/[?？]/u.test(rendered.text), '结论标题必须是事实，不能是问句');
  const [first, second] = rendered.cards;
  assert.equal(first.opts.newCells.size, 0, '第一张卡只给出空格性质');
  assert.deepEqual([...second.opts.newCells].sort((a, b) => a - b), expected.rest);
  assert.equal(second.opts.letters.get(expected.target), 'A', '目标格固定标为 A');
  assert(second.opts.clueBadges.get(expected.clueCell), '第二张卡必须标出线索编号');
  for (const cells of expected.groups)
    assert(cells.every(cell => first.opts.regionColors.has(cell)),
      '每个三格格组都必须染色');
  assert.match(rendered.text, /全(?:是|为)雷|是雷/);
}

function capturePublicCards(render) {
  const original = ProofView.createProofWriter;
  const cards = [];
  ProofView.createProofWriter = ctx => {
    const writer = original(ctx);
    const card = writer.card;
    writer.card = spec => {
      const rendered = card(spec);
      cards.push(rendered);
      return rendered;
    };
    return writer;
  };
  try {
    return { output: render(), cards };
  } finally {
    ProofView.createProofWriter = original;
  }
}

function renderPublic(proof, expected) {
  const html = capturePublicCards(() => P.renderProofHtml(proof));
  const text = capturePublicCards(() => P.renderProofText(proof));
  assert.equal(html.cards.length, 2, '公共 HTML writer 必须实际生成两张卡');
  assert.equal(text.cards.length, 2, '公共文本 writer 必须实际生成同样两张卡');
  assert.deepEqual(html.cards, text.cards, '公共 HTML/文本必须读取相同卡片与图示');
  assert.equal((html.output.match(/data-proof-number="/g) || []).length, 2,
    '最终 HTML 必须只有两张实际证明卡');
  assert.equal((text.output.match(/^第 \d+ 步：/gm) || []).length, 2,
    '最终公共文本必须只有两步');
  assert(!/undefined|NaN/.test(html.output + text.output));
  for (const card of html.cards) {
    assert(html.output.includes(card.title), '公共 HTML 必须展示实际卡片标题');
    assert(html.output.includes(card.text), '公共 HTML 必须展示实际卡片正文');
  }
  const rendered = { html: html.output, text: text.output, cards: html.cards };
  checkReaderCards(rendered, expected);
  const individual = View.renderCards(proof);
  assert(individual, '公共证明应被独立 T view 识别');
  assert.equal(rendered.text, individual.text);
  assert.deepEqual(rendered.cards, individual.cards);
  return rendered;
}

function checkGoalReads(checked, target, expected) {
  const used = Cert.directGoalSteps(checked.trace, target);
  const final = used.find(entry => entry.step.rule?.type === 'remainder' &&
    entry.before[target.cell] === -1 && entry.after[target.cell] === 1);
  assert(final, '公共 goal 读取链必须包含实际推出目标的 remainder');
  assert.deepEqual(final.step.bound, {
    cells: expected.rest, side: 'min', value: expected.rest.length,
  });
  assert.deepEqual(final.refs, final.step.rule.from, '回放读取必须与证书引用一致');
  const clue = final.premises.filter(item => item.ref.kind === 'clue');
  assert.equal(clue.length, 1);
  assert.equal(clue[0].ref.cell, expected.clueCell);
  assert.equal(clue[0].fact.side, 'min');
  assert.equal(clue[0].source.clue.value, expected.clueValue);

  // V1 refs omit scope. Resolve that local scope against the public replay
  // facts, without altering the certificate, trace, or source selection.
  const premises = final.premises.filter(item => item.ref.kind === 'bound');
  assert.equal(premises.length, expected.groups.length,
    '所有格组上界都必须被目标 remainder 实际读取');
  const sources = premises.map(item => {
    const { ref, fact } = item;
    const scope = ref.scope ?? checked.trace.scope;
    const source = checked.trace.steps.find(entry => entry.index < final.index &&
      entry.facts.some(published => published.kind === ref.kind &&
        published.scope === scope && published.id === ref.id));
    assert(source, '读取的格组必须来自此前公共回放发布的事实');
    const published = source.facts.find(value => value.kind === ref.kind &&
      value.scope === scope && value.id === ref.id);
    assert.deepEqual(published.content, fact, '读取值必须等于公共回放发布值');
    assert.equal(source.step.rule.type, 'source');
    assert.equal(source.step.rule.from.length, 1);
    assert.equal(source.step.rule.from[0].kind, 'triple');
    assert.deepEqual(source.refs, source.step.rule.from);
    assert.deepEqual(source.premises[0].fact, fact);
    assert.equal(fact.side, 'max');
    assert.equal(fact.value, fact.cells.length - 1);
    assert(source.reads.some(read => source.step.rule.from[0].cells.includes(read.cell)),
      '三连来源必须实际读取盘面格状态');
    return source;
  });
  assert.equal(new Set(sources).size, expected.groups.length,
    '推广格组必须来自不同的来源步骤');
  assert.deepEqual(sources.map(entry => entry.step.bound.cells.join(',')).sort(),
    expected.groups.map(cells => cells.join(',')).sort());
  assert.equal(checked.trace.steps.length, sources.length + 1,
    '默认证明不得混入目标链以外的步骤');
  return { used, sources, final };
}

function checkReadingModes(ctx, st, target, proof) {
  const adjacency = ctx.adj;
  const before = adjacency.map(cells => cells.slice());
  const clueCell = proof.root.steps.at(-1).rule.from[0].cell;
  for (const mode of ['multi', 'liar', 'wall', 'cancellation', 'cross', 'p', 'e']) {
    const mixed = { ...ctx, [mode]: true };
    assert.equal(Find.physicalClue(mixed, st, clueCell), null,
      mode + ' 不得按普通数字读取线索');
    assert.equal(Find.prove(mixed, st, target), null,
      mode + ' 不得进入 T 普通数字 finder');
    assert.equal(Find.inspectSolution(proof.root, mixed, st, target), null,
      mode + ' 不得按普通数字解释已有证书');
    const incompatible = { ...proof, [mode]: true };
    assert.equal(View.analyze(incompatible), null,
      mode + ' 不得进入 T 普通数字 view');
    assert.equal(View.renderCards(incompatible), null,
      mode + ' 不得生成普通数字读者卡');
  }

  const geometricModes = ['conn', 'outside', 'quad', 'domino', 'snake'];
  for (const rules of [
    ...geometricModes.map(mode => ({ [mode]: true })),
    Object.fromEntries(geometricModes.map(mode => [mode, true])),
  ]) {
    const mixed = { ...ctx, ...rules };
    assert(Find.physicalClue(mixed, st, clueCell), '几何规则组合仍可读取普通数字');
    assert.deepEqual(Find.prove(mixed, st, target), proof.root,
      '几何规则组合应保留同一条 T 证书');
    assert(Find.inspectSolution(proof.root, mixed, st, target),
      '几何规则组合仍可解释既有证书');
    assert(View.analyze({ ...proof, ...rules }),
      '几何规则组合应保留 T 普通数字 view');
    assert.equal(View.renderCards({ ...proof, ...rules }).text,
      View.renderCards(proof).text, '几何规则组合不得改变两卡正文');
  }
  assert.strictEqual(ctx.adj, adjacency, 'finder 不得替换 ctx.adj');
  assert.deepEqual(ctx.adj, before, 'finder 不得改写 ctx.adj');
}

function runCase(ctx, st, target, expected) {
  const input = inputOf(ctx, target);
  const result = P.proveHint(input);
  assert(result.ok, result.error || '默认生产入口未找到三格格组全雷证书');
  const proof = result.proof;
  assert(proof, '默认生产入口必须返回完整证书');
  assert.equal(proof.version, 1);
  assert.equal(proof.mode, 'direct');
  assert.deepEqual(proof.rows, ctx.rows);
  assert.deepEqual(proof.target, target);
  assert.deepEqual(proof.facts, Array.from(st));
  assert.deepEqual(proof.clues, ctx.clues, '只允许输入 evidence 中的数字线索');
  assert.equal(proof.triple, true);
  assert.equal(proof.total, null, '输入没有总雷数证据');
  for (const rule of ['conn', 'outside', 'quad', 'domino', 'multi', 'liar',
    'wall', 'cancellation', 'cross', 'p', 'e', 'snake'])
    assert(!proof[rule], '证书不得添加 evidence 外规则 ' + rule);
  const root = proof.root;
  assert(root?.direct, '默认生产入口必须选择直接证明');
  assert.equal(root.assume, null);
  assert.deepEqual(root.steps.slice(0, -1).map(step => step.rule.type),
    expected.groups.map(() => 'source'));
  assert.equal(root.steps.at(-1).rule.type, 'remainder');
  const rest = expected.rest;
  assert.deepEqual(root.steps.at(-1).bound, { cells: rest, side: 'min', value: rest.length });
  assert.deepEqual(root.steps.at(-1).conclusions,
    rest.map(cell => ({ cell, val: 1 })));
  assert.equal(root.steps.at(-1).rule.from[0].kind, 'clue');
  assert.equal(root.steps.at(-1).rule.from[0].cell, expected.clueCell);
  assert.equal(root.steps.at(-1).rule.from.length, expected.groups.length + 1);

  const checked = checkPublic(proof);
  const clueValue = ctx.clues.find(clue => clue.cell === expected.clueCell).value;
  const reads = checkGoalReads(checked, target, { ...expected, clueValue });
  const rendered = renderPublic(proof, expected);
  checkReadingModes(ctx, st, target, proof);
  for (const kind of ['clue', 'triple']) {
    const reduced = { ...input, evidence: input.evidence.filter(item => item.kind !== kind) };
    assert.equal(P.proveHint(reduced).ok, false,
      '删去 ' + kind + ' 后默认生产入口不得推出目标');
  }
  return { root, proof, checked, rendered, reads };
}

function tripleRulesHold(N, st, mines, omitted) {
  const set = new Set([...st.flatMap((value, cell) => value === 1 ? [cell] : []), ...mines]);
  return E.tripleBlocks(N).every(block => {
    if (omitted && block.length === omitted.length && block.every((cell, i) => cell === omitted[i]))
      return true;
    return !block.every(cell => set.has(cell));
  });
}

function omitTripleWitness(ctx, st, target, clueCell, clueValue, omitted) {
  const adj = Core.buildAdj(ctx.N);
  const unknown = adj[clueCell].filter(cell => st[cell] === -1);
  const known = adj[clueCell].filter(cell => st[cell] === 1).length;
  for (let mask = 0; mask < 1 << unknown.length; mask++) {
    const mines = unknown.filter((_, i) => mask & (1 << i));
    if (mines.includes(target.cell)) continue;
    if (mines.length !== clueValue - known) continue;
    if (!tripleRulesHold(ctx.N, st, mines, omitted)) continue;
    return mines;
  }
  return null;
}

module.exports = { Find, View, inputOf, checkPublic, checkReaderCards, runCase, omitTripleWitness };
