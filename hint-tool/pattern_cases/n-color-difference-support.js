'use strict';

/*
 * Sample-only support for the two [N] color-difference cases.
 *
 * The pure extension is registered by the shared Composition hook, so these
 * helpers exercise the default registry, the existing unified queue and the
 * public certificate replay. Production code never imports this file.
 */

const assert = require('node:assert/strict');
const E = require('../engine');
const Core = require('../proof_core');
const Composition = require('../proof_composition');
const Certificate = require('../proof_certificate');
const Prover = require('../prover');
const State = require('../proof_state');
const Operators = require('../proof_operators');
const Rules = require('../proof_rules');
const Count = require('../count_bounds_core');
const ColorDifference = require('../proof_color_difference');
const ColorDifferenceView = require('../proof_color_difference_view');
const View = require('../proof_view');

function contextFor(board) {
  const N = board.rows.length, n = N * N, wall = board.wall === true;
  const rows = board.rows.slice();
  const facts = Array.from(Core.parseRows(N, rows, wall));
  const cross = board.cross === true;
  const reach = board.reach || 2;
  const clues = (board.clues || []).map(clue => ({
    cell: clue.cell,
    value: clue.value,
    ...(cross ? { cross: true, reach: clue.reach || reach } : {}),
  }));
  assert(Core.validRows(N, rows, wall) && Core.validTarget(board.target, n), '样例盘面或目标无效');
  assert.equal(facts[board.target.cell], -1, '目标格必须是未知格');
  assert.equal(Core.clueEvidenceError(N, rows, facts, clues, board.multi === true,
    board.liar === true, wall, board.cancellation === true, cross), null, '线索证据与盘面不符');
  return {
    ...board, N, n, rows, facts, clues, adj: Core.buildAdj(N),
    cross, reach, cancellation: board.cancellation === true,
    coloring: board.coloring || 'checker',
  };
}

function inputFor(ctx, target = ctx.target) {
  const evidence = [];
  if (ctx.cancellation) evidence.push({ kind: 'cancellation', coloring: ctx.coloring || 'checker' });
  if (ctx.cross) evidence.push({ kind: 'cross', reach: ctx.reach || 2 });
  for (const clue of ctx.clues) evidence.push({ kind: 'clue', cell: clue.cell, value: clue.value });
  if (Number.isInteger(ctx.total)) evidence.push({ kind: 'total', value: ctx.total });
  return { N: ctx.N, rows: ctx.rows.slice(), evidence, target: { ...target } };
}

// Use the default production entry: P.proveHint -> existing unified queue ->
// default Composition registry -> public replay.
function find(ctx, initial, target) {
  const result = Prover.proveHint(inputFor(ctx, target), {});
  return result.ok && result.proof.root?.direct ? result.proof.root : null;
}

function proofObject(ctx, node) {
  return {
    version: 2, mode: 'direct', N: ctx.N, rows: ctx.rows.slice(),
    facts: Array.from(ctx.facts), clues: ctx.clues.map(clue => ({ ...clue })),
    cancellation: ctx.cancellation === true, coloring: ctx.coloring || 'checker',
    ...(ctx.cross ? { cross: true, reach: ctx.reach || 2 } : {}),
    total: ctx.total, target: { ...ctx.target }, root: node,
  };
}

function changedBoard(board, change) {
  const copy = structuredClone(board);
  change(copy);
  return copy;
}

function replaceRowCell(board, cell, char) {
  const row = Math.floor(cell / board.rows.length), col = cell % board.rows.length;
  board.rows[row] = board.rows[row].slice(0, col) + char + board.rows[row].slice(col + 1);
}

const plain = html => String(html).replace(/<[^>]*>/g, '');

function assertReadableText(text) {
  assert(!/名额|容量|坐标|格号/.test(text), '图卡不应使用抽象容量词或坐标：' + text);
  assert(!/[=≤≥−+×÷]/.test(text), '图卡不应直接写算式：' + text);
  assert(!/第\s*\d+\s*[行列]|\(\s*\d+\s*[,，]\s*\d+\s*\)/.test(text), '图卡不应出现行列或坐标：' + text);
}

function assertViewMatches(sample, proof, trace) {
  const rendered = ColorDifferenceView.render(proof, trace);
  assert.equal(rendered.items.length, 2, '两张颜色差卡都应生成');
  assert.deepEqual(rendered.items.map(item => item.op), sample.uses);
  assert.deepEqual(rendered.items.map(item => item.number), [1, 2]);

  const titles = rendered.items.map(item => plain(item.card.title));
  assert.deepEqual(titles, [sample.expect.balanceTitle, sample.expect.boundTitle],
    '两张卡的标题应直接写出颜色组差值或空格分布');
  for (const title of titles) assert(!/目标|绿框|必为雷|必为空/.test(title), '标题不应提前填最终目标');
  assert(rendered.text.includes(sample.expect.balanceTitle));
  assert(rendered.text.includes(sample.expect.boundTitle));
  assert(rendered.html.includes('pcolor-difference-balance'));
  assert(rendered.html.includes('pcolor-difference-upper-bound'));
  assert(rendered.html.includes('wr wr-blue') && rendered.html.includes('wr wr-orange'),
    '两色未知组必须在图上着色');

  const clueCell = sample.board.clues[0].cell;
  const balance = rendered.items[0];
  assert(balance.card.references.clues.includes(clueCell), '颜色差卡应引用线索编号');
  assert.equal(balance.card.opts.clueBadges.get(clueCell), View.caseBadge(0));
  assert(balance.card.opts.useCells.has(clueCell), '线索格应在图上高亮');
  assert.deepEqual(balance.card.references.clues, [clueCell], '颜色差卡只展示本步选中的线索');

  const balanceText = plain(balance.card.text);
  const balanceAnalysis = balance.analysis;
  for (const item of rendered.items) {
    assert(plain(item.card.text).includes('零线索两色雷数相同'), '两卡应直链零线索规则');
    assert(item.card.text.includes('href="proof-wiki.html#n-zero-color"'), '两卡应复用 n-zero-color 锚点');
  }
  assert(balanceText.includes('棋盘格按浅、深两色相间排列'), '首张卡应先定义棋盘浅、深两色');
  assert(balanceText.includes('单格组用字母标出'), '正文应说明单格组改用字母');
  assert(!/一边|两种颜色/.test(balanceText), '正文不能含糊地说两边或两种颜色');
  if (balanceAnalysis.relation.positive.length > 1)
    assert(balanceText.includes('蓝区是浅色未定组'), '蓝区必须明确对应浅色未定组');
  if (balanceAnalysis.relation.negative.length > 1)
    assert(balanceText.includes('橙区是深色未定组'), '橙区必须明确对应深色未定组');

  for (const [label, flags] of [
    ['浅色', balanceAnalysis.positiveFlags], ['深色', balanceAnalysis.negativeFlags],
  ]) {
    assert(balanceText.includes(flags.length ? `已知${label}雷有` : `已知${label}雷没有`),
      '正文必须分别说明已知' + label + '雷或明确写出没有');
    for (const cell of flags) {
      assert(balance.card.references.singles.includes(cell), '已知' + label + '雷应由 api.cell 点名');
      const letter = balance.card.opts.letters.get(cell);
      assert(letter && balanceText.includes(letter), '已知' + label + '雷的字母应进入正文');
      assert(balance.html.includes(`<span class="pbadge">${letter}</span>`),
        '已知' + label + '雷的字母应标在图上');
    }
  }

  const relation = balanceAnalysis.relation;
  if (relation.value > 0) {
    assert(balanceText.includes(`深色已知雷比浅色多 ${relation.value} 颗`),
      '正文必须说明深色已知雷更多');
    assert(balanceText.includes(`浅色未知格要多补 ${relation.value} 颗雷`),
      '正文必须说明浅色未知格要补回');
  } else if (relation.value < 0) {
    assert(balanceText.includes(`浅色已知雷比深色多 ${-relation.value} 颗`),
      '正文必须说明浅色已知雷更多');
    assert(balanceText.includes(`深色未知格要多补 ${-relation.value} 颗雷`),
      '正文必须说明深色未知格要补回');
  } else {
    assert(balanceText.includes('浅色和深色的已知雷一样多'), '正文必须说明两色已知雷相同');
  }

  for (const item of rendered.items) {
    const card = item.card;
    assert.equal(card.after[sample.board.target.cell], -1, '颜色差卡不能提前把最终目标填好');
    assert.deepEqual(Array.from(card.after), Array.from(item.analysis.before));
    assertReadableText(plain(card.title));
    assertReadableText(plain(card.text));
    assert(!/\u0001|\u0002|NaN|undefined/.test(card.title + card.text + item.html),
      '图卡不应残留占位符或无效值');

    const colors = new Set(card.opts.regionColors.values());
    for (const match of (card.title + card.text).matchAll(/wr-token wr-([a-z]+)/g)) {
      assert(colors.has(match[1]), '正文提到的色区在 opts 中必有着色：' + match[1]);
      assert(item.html.includes('wr wr-' + match[1]), '正文提到的色区在 HTML 图上必有阴影：' + match[1]);
    }
    const text = plain(card.title + card.text);
    for (const [label, color] of [['蓝区', 'blue'], ['橙区', 'orange']]) {
      if (!text.includes(label)) continue;
      assert(colors.has(color), '正文提到的 ' + label + ' 必须实际着色');
      assert(item.html.includes('wr wr-' + color), '正文提到的 ' + label + ' 在 HTML 图上必须有阴影');
    }
    for (const group of card.references.groups) {
      if (group.length < 2) continue;
      for (const cell of group) assert(card.opts.regionColors.has(cell), '引用的未知同色组应逐格着色');
    }
  }

  for (const group of [relation.positive, relation.negative])
    for (const cell of group) assert(rendered.items[0].card.opts.regionColors.has(cell));
  const upperRelation = rendered.items[1].analysis.relation;
  const before = rendered.items[1].analysis.before;
  const upperPositive = upperRelation.positive.filter(cell => before[cell] === -1);
  const upperNegative = upperRelation.negative.filter(cell => before[cell] === -1);
  for (const group of [upperRelation.positive, upperRelation.negative]) {
    for (const cell of group.filter(c => before[c] === -1))
      assert(rendered.items[1].card.opts.regionColors.has(cell), '上界卡应给当前未知同色组着色');
  }
  const upperText = plain(rendered.items[1].card.text);
  assert(upperText.includes('沿用前面由零线索两色雷数相同证出的颜色差'),
    '上界卡应回指前面已证的颜色差');
  if (upperPositive.length > 1)
    assert(upperText.includes('蓝区是浅色未定组'), '上界卡应再次说明蓝区对应浅色未定组');
  if (upperNegative.length > 1)
    assert(upperText.includes('橙区是深色未定组'), '上界卡应再次说明橙区对应深色未定组');

  const entries = trace.steps.filter(entry =>
    entry.step.op === ColorDifference.OP_BALANCE || entry.step.op === ColorDifference.OP_UPPER_BOUND);
  const balanceEntry = entries.find(entry => entry.step.op === ColorDifference.OP_BALANCE);
  const upperEntry = entries.find(entry => entry.step.op === ColorDifference.OP_UPPER_BOUND);
  const finishEntry = trace.steps.find(entry => entry.step.op === 'bool.unique-intersection');
  assert(finishEntry, '实际 N 链应以 bool.unique-intersection 收尾');
  const finish = ColorDifferenceView.finishCard(proof, finishEntry,
    { number: 3, writer: rendered.writer, balanceEntry,
      reference: () => `结论 ${upperEntry.index + 1}` });
  assert(finish, '实际 N 链应生成最终单格卡');
  const target = sample.board.target.cell;
  const finishText = plain(finish.card.text);
  const finishHtml = finish.writer.html(proof, [finish.card], []);
  const letter = finish.card.opts.letters.get(target);
  assert(letter, '终点卡应给目标单格字母');
  assert.equal(plain(finish.card.title), `${letter}是雷`, '终点卡标题只写目标单格结论');
  assert.deepEqual(finish.card.references.singles, [target], '终点卡正文只点名目标单格');
  assert.deepEqual(finish.analysis.negative, rendered.items[0].analysis.relation.negative,
    '终点负色组必须与颜色差负组一致');
  assert(finishText.includes('全盘剩下的未翻开格中只有 1 个空格'));
  assert(finishText.includes('由结论 2，橙区至少有 1 个空格'));
  assert(finishText.includes('其他未翻开格全是雷'));
  assert(finishText.includes(`所以${letter}是雷`));
  assertReadableText(plain(finish.card.title));
  assertReadableText(finishText);
  assert(!/名额|容量|坐标|格号/.test(finishText));
  const expectedAfter = Array.from(finish.analysis.before);
  expectedAfter[target] = 1;
  assert.deepEqual(Array.from(finish.card.after), expectedAfter,
    '终点卡只定格 target，其余同时结论不显示');
  for (const cell of finish.analysis.negative)
    assert.equal(finish.card.opts.regionColors.get(cell), 'orange', '负色组固定为橙区');
  assert(finishHtml.includes('wr wr-orange') && !finishHtml.includes('wr wr-blue'),
    '终点卡只显示橙区，不把其他未知格扩成蓝色');
  assert(finishHtml.includes(`<span class="pbadge">${letter}</span>`), '目标字母应标在图上');
  const otherClaims = finishEntry.step.claims.filter(claim =>
    claim.prop.body.val === 1 && claim.prop.body.cell !== target);
  assert(otherClaims.length && otherClaims.every(claim =>
    finish.card.after[claim.prop.body.cell] === finish.analysis.before[claim.prop.body.cell]),
  '其他同时定格不应写入终点卡');

  const notOne = structuredClone(finishEntry);
  notOne.premises.find(premise => premise.ref.kind === 'total').fact.value -= 1;
  assert.equal(ColorDifferenceView.finishCard(proof, notOne,
    { number: 3, writer: rendered.writer, balanceEntry }), null,
  '全盘不是恰有 1 个空格时终点卡应返回 null');
  const noTarget = structuredClone(finishEntry);
  const targetIndex = noTarget.step.claims.findIndex(claim => claim.prop.body.cell === target);
  const targetId = noTarget.step.claims[targetIndex].id;
  noTarget.step.claims.splice(targetIndex, 1);
  noTarget.facts = noTarget.facts.filter(fact => fact.id !== targetId);
  noTarget.after[target] = finishEntry.before[target];
  assert.equal(ColorDifferenceView.finishCard(proof, noTarget,
    { number: 3, writer: rendered.writer, balanceEntry }), null,
  '真实 bool claims 不含 target 时终点卡应返回 null');
  const otherMine = otherClaims[0].prop.body.cell;
  const badNegative = structuredClone(finishEntry);
  const groupPremise = badNegative.premises.find(premise => premise.ref?.id === 2);
  groupPremise.fact.cells = [finish.analysis.negative[0], otherMine];
  if (groupPremise.prop) groupPremise.prop.body.cells = groupPremise.fact.cells.slice();
  assert.equal(ColorDifferenceView.finishCard(proof, badNegative,
    { number: 3, writer: rendered.writer, balanceEntry }), null,
  '终点前提的负色组必须与颜色差结论一致');
  const renumber = value => {
    if (!value || typeof value !== 'object') return;
    if (Number.isInteger(value.id)) value.id += 40;
    Object.values(value).forEach(renumber);
  };
  const shiftedFinish = structuredClone(finishEntry), shiftedBalance = structuredClone(balanceEntry);
  renumber(shiftedFinish); renumber(shiftedBalance);
  assert(ColorDifferenceView.finishCard(proof, shiftedFinish,
    { number: 7, writer: rendered.writer, balanceEntry: shiftedBalance }),
  '终点卡按真实格组和前提匹配，不依赖事实编号');

  const badBalance = structuredClone(balanceEntry);
  badBalance.step.claims[0].prop.body.value += 1;
  badBalance.facts[0].content = structuredClone(badBalance.step.claims[0].prop);
  assert.throws(() => ColorDifferenceView.inspect(proof, badBalance), /颜色差图卡/);

  const badUpper = structuredClone(upperEntry);
  badUpper.step.claims[0].prop.body.value = badUpper.step.claims[0].prop.body.value === 0 ? 1 : 0;
  badUpper.facts[0].content = structuredClone(badUpper.step.claims[0].prop);
  assert.throws(() => ColorDifferenceView.inspect(proof, badUpper), /颜色差图卡/);

  const badPremise = structuredClone(upperEntry);
  badPremise.step.premises[0].id += 10;
  assert.throws(() => ColorDifferenceView.inspect(proof, badPremise), /颜色差图卡/);
  return rendered;
}

function validateViewLayout() {
  const N = 4, rows = ['0...', '....', '....', '....'];
  const proof = {
    version: 2, mode: 'direct', N, rows: rows.slice(),
    facts: Array.from(Core.parseRows(N, rows)), clues: [{ cell: 0, value: 0 }],
    cancellation: true, coloring: 'checker', target: { cell: 15, value: 1 },
  };
  const before = Array.from(Core.parseRows(N, rows));
  const balanceProp = {
    theory: ColorDifference.THEORY,
    body: { positive: [5], negative: [1, 4], side: 'exact', value: 0 },
  };
  const boundProp = { theory: 'count', body: { cells: [1, 4], side: 'max', value: 1 } };
  const balanceEntry = {
    index: 0, step: {
      kind: 'operator', op: ColorDifference.OP_BALANCE, premises: [],
      args: { clue: { cell: 0, value: 0 } }, claims: [{ id: 1, prop: balanceProp }], children: [],
    },
    before: before.slice(), after: before.slice(), premises: [],
    facts: [{ kind: 'prop', scope: 'root', id: 1, content: balanceProp }],
  };
  const upperEntry = {
    index: 1, step: {
      kind: 'operator', op: ColorDifference.OP_UPPER_BOUND,
      premises: [{ kind: 'prop', scope: 'root', id: 1 }], args: {},
      claims: [{ id: 2, prop: boundProp }], children: [],
    },
    before: before.slice(), after: before.slice(),
    premises: [{ ref: { kind: 'prop', scope: 'root', id: 1 }, prop: balanceProp, fact: null }],
    facts: [{ kind: 'prop', scope: 'root', id: 2, content: boundProp }],
  };
  const rendered = ColorDifferenceView.render(proof, [balanceEntry, upperEntry]);
  assert.equal(plain(rendered.items[0].card.title), 'A与橙区雷数相同');
  assert.equal(plain(rendered.items[1].card.title), '橙区至少有 1 个空格');
  const single = rendered.items[0].card;
  const singleText = plain(single.text);
  assert(singleText.includes('橙区是深色未定组'), '多格组仍应说明橙区对应深色未定组');
  assert(singleText.includes('单格组用字母标出'), '单格组应改用字母');
  assert(!singleText.includes('蓝区'), '单格组不应提及图上没有阴影的蓝区');
  assert(singleText.includes('浅色和深色的已知雷一样多'), '正文应说明两色已知雷一样多');
  assert(single.references.singles.includes(5), '单格同色组应使用字母');
  assert.equal(single.opts.letters.get(5), 'A');
  assert(!single.opts.regionColors.has(5), '单格使用字母而非色区');
  assert(rendered.items[0].html.includes('<span class="pbadge">A</span>'));
  assert.equal(single.opts.clueBadges.get(0), View.caseBadge(0));
  assert(!rendered.items[0].card.opts.regionColors.has(0), '已知线索格不进入未知色区');
  const upperText = plain(rendered.items[1].card.text);
  assert(upperText.includes('沿用前面由零线索两色雷数相同证出的颜色差'),
    '单格布局的上界卡也应回指颜色差');
  assert(upperText.includes('橙区是深色未定组') && !upperText.includes('蓝区'),
    '上界卡只说明实际着色的橙区');
}

function assertAtomRejections(ctx, steps) {
  const [balance, upper] = steps;
  const clueCell = balance.args.clue.cell;
  const initial = State.createState(ctx, ctx.facts, { scope: 'root', version: 2 });

  // Both atoms must remain valid without the total, independently of the
  // later total-consuming step.
  const noTotal = { ...ctx, total: null };
  const noTotalInitial = State.createState(noTotal, noTotal.facts, { scope: 'root', version: 2 });
  const balanceEffect = Operators.inspectOperator(noTotal, noTotalInitial, balance);
  assert(balanceEffect, '颜色差原子不应读取总雷数');
  const afterBalanceWithoutTotal = State.commitChecked(noTotalInitial, balanceEffect);
  assert(afterBalanceWithoutTotal && Operators.inspectOperator(noTotal, afterBalanceWithoutTotal, upper),
    '上界原子不应读取总雷数');

  // Change the displayed zero clue to a nonzero clue together with the step.
  const badClueBoard = changedBoard(ctx, board => {
    replaceRowCell(board, clueCell, '1');
    board.clues[0].value = 1;
  });
  const badClueCtx = contextFor(badClueBoard);
  const nonzero = structuredClone(balance);
  nonzero.args.clue.value = 1;
  assert.equal(Operators.inspectOperator(badClueCtx,
    State.createState(badClueCtx, badClueCtx.facts, { scope: 'root', version: 2 }), nonzero), null,
  '非零线索必须被零读数颜色差拒绝');

  // Remove one visible flag adjacent to the zero clue. The signed difference
  // changes, so the old directed relation is no longer accepted.
  const flag = ctx.adj[clueCell].find(cell => ctx.facts[cell] === 1);
  assert(Number.isInteger(flag), '原例必须有一面参与颜色差的已知旗');
  const noFlagBoard = changedBoard(ctx, board => replaceRowCell(board, flag, '?'));
  const noFlagCtx = contextFor(noFlagBoard);
  assert.equal(Operators.inspectOperator(noFlagCtx,
    State.createState(noFlagCtx, noFlagCtx.facts, { scope: 'root', version: 2 }), balance), null,
  '移走参与颜色差的已知旗后应拒绝');

  const balanceAfter = State.commitChecked(initial, Operators.inspectOperator(ctx, initial, balance));
  assert(balanceAfter, '颜色差原子必须可提交');

  // Delete the proven difference premise from the reusable upper-bound step.
  const missingPremise = structuredClone(upper);
  missingPremise.premises = [];
  assert.equal(Operators.inspectOperator(ctx, balanceAfter, missingPremise), null,
    '删去差值前提后上界必须被拒绝');

  // Keep the bound shape valid but change its numerical value.
  const wrongBound = structuredClone(upper);
  wrongBound.claims[0].prop.body.value = wrongBound.claims[0].prop.body.value === 0 ? 1 : 0;
  assert.equal(Operators.inspectOperator(ctx, balanceAfter, wrongBound), null,
    '改动上界数值后必须被拒绝');
}

function validateSample(sample) {
  const ctx = contextFor(sample.board);
  const result = Prover.proveHint(inputFor(ctx), {});
  assert(result.ok && result.proof.root?.direct, '默认生产 P.proveHint 未找到直接证书：' + result.error);
  const checked = Prover.verifyProof(result.proof);
  assert(checked.ok, '公共回放拒绝证书：' + checked.errors.join('；'));
  assertViewMatches(sample, result.proof, checked.trace);
  const used = Certificate.directGoalSteps(checked.trace, ctx.target);
  const names = used.map(entry => entry.step.op || entry.step.rule?.type);
  assert(!names.includes('n-total-quota'), '原子样本不能退回单步总额枚举证书');
  for (const op of sample.uses) assert(names.includes(op), '目标依赖链缺少 ' + op + '：' + names.join(' → '));
  assert(names.indexOf(ColorDifference.OP_BALANCE) < names.indexOf(ColorDifference.OP_UPPER_BOUND),
    '目标依赖链顺序应为颜色差 → 上界');
  assert(names.length >= 3 && !sample.uses.includes(names.at(-1)),
    '两条新关系应交给既有组合规则继续使用');

  const balance = used.find(entry => entry.step.op === ColorDifference.OP_BALANCE).step;
  const upper = used.find(entry => entry.step.op === ColorDifference.OP_UPPER_BOUND).step;
  const difference = balance.claims[0].prop.body;
  const bound = upper.claims[0].prop.body;
  assert.equal(difference.value, sample.expect.difference);
  assert.equal(difference.positive.length, sample.expect.positiveSize);
  assert.equal(difference.negative.length, sample.expect.negativeSize);
  assert.equal(bound.side, 'max');
  assert.equal(bound.value, sample.expect.upperValue);
  assert.deepEqual(upper.premises[0], { kind: 'prop', scope: 'root', id: balance.claims[0].id });
  assertAtomRejections(ctx, [balance, upper]);
  return { names, difference, bound };
}

function validateProductionEntries(sample) {
  const input = inputFor(contextFor(sample.board));
  for (const options of [{ atomicOnly: true }, {}]) {
    const result = Prover.proveHint(input, options);
    assert(result.ok, '生产入口失败：' + result.error);
    const checked = Prover.verifyProof(result.proof);
    assert(checked.ok, '生产入口证书回放失败：' + checked.errors.join('；'));
    const names = result.proof.root.steps.map(step => step.op || step.rule?.type);
    for (const op of sample.uses) assert(names.includes(op), '生产入口未命中 ' + op + '：' + names.join(' → '));
    assert(!names.includes('n-total-quota'), '生产入口退回了旧总额枚举证书');
    assertViewMatches(sample, result.proof, checked.trace);
  }
}

function totalSourceProof(cross = false) {
  const board = cross ? {
    rows: ['F???F', '?.?.?', '??0??', '?.???', '?????'],
    cross: true, reach: 2, coloring: 'checker',
    clues: [{ cell: 12, value: 0 }], total: 2, target: { cell: 6, value: 0 },
  } : {
    rows: ['FF.', '.0.', '???'],
    cancellation: true, coloring: 'checker', total: 2,
    clues: [{ cell: 4, value: 0 }], target: { cell: 2, value: 0 },
  };
  const ctx = contextFor(board);
  const cells = cross ? [6, 8, 16] : [2, 3, 5];
  const prop = Composition.count({ cells, side: 'exact', value: 0 });
  const source = {
    kind: 'operator', op: 'count.source', premises: [{ kind: 'total' }], args: {},
    claims: [{ id: 1, prop }], children: [],
  };
  const fill = {
    kind: 'operator', op: 'count.fill', premises: [{ kind: 'prop', scope: 'root', id: 1 }], args: {},
    claims: cells.map((cell, index) => ({ id: index + 2, prop: Composition.bool(cell, 0) })),
    children: [],
  };
  const root = { scope: 'root', imports: [], assumptions: [], steps: [source, fill], finish: { type: 'goal' } };
  return proofObject(ctx, root);
}

function injectedClueSourceProof(cross = false) {
  const board = cross ? {
    rows: ['.....', '.....', '..0..', '.....', '.....'],
    cross: true, reach: 2, coloring: 'checker',
    clues: [{ cell: 12, value: 0 }], target: { cell: 6, value: 0 },
  } : {
    rows: ['0..', '...', '???'], cancellation: true, coloring: 'checker',
    clues: [{ cell: 0, value: 0 }], target: { cell: 1, value: 0 },
  };
  const ctx = contextFor(board);
  const cells = cross ? [6, 8, 16, 18] : [1, 3, 4];
  const clueCell = cross ? 12 : 0;
  const prop = Composition.count({ cells, side: 'exact', value: 0 });
  const source = {
    kind: 'operator', op: 'count.source', premises: [{ kind: 'clue', cell: clueCell }], args: {},
    claims: [{ id: 1, prop }], children: [],
  };
  const fill = {
    kind: 'operator', op: 'count.fill', premises: [{ kind: 'prop', scope: 'root', id: 1 }], args: {},
    claims: cells.map((cell, index) => ({ id: index + 2, prop: Composition.bool(cell, 0) })),
    children: [],
  };
  const root = { scope: 'root', imports: [], assumptions: [], steps: [source, fill], finish: { type: 'goal' } };
  return { ctx, proof: proofObject(ctx, root) };
}

function validateOrdinaryBoundary() {
  const board = {
    rows: ['0..', '...', '???'], cancellation: true, coloring: 'checker',
    clues: [{ cell: 0, value: 0 }], target: { cell: 1, value: 0 },
  };
  const ctx = contextFor(board);
  const model = [0, 1, 0, 0, 1, 0, 0, 0, 0];
  assert(E.checkConstraint({ kind: 'clue', cell: 0, value: 0, cancellation: true, coloring: 'checker' },
    model, 3), '反例模型应满足 [N] 零读数');
  const crossModel = Array(25).fill(0);
  crossModel[6] = 1;
  assert(E.checkConstraint({ kind: 'clue', cell: 12, value: 0, cross: true, reach: 2 },
    crossModel, 5), '反例模型应满足 [X] 十字零读数');
  const ordinary = Core.clueInfo(ctx.facts, ctx.clues[0], ctx.adj);
  assert.equal(ordinary.m, 0);
  assert.deepEqual(ordinary.U, [1, 3, 4]);
  assert.equal(Count.physicalClue(ctx, ctx.facts, 0), null, '普通物理线索入口必须拒绝 [N] 零线索');
  assert.equal(Count.read({ kind: 'clue', cell: 0, side: 'exact' }, ctx, ctx.facts, new Map()), null,
    '普通 count 不能读取 [N] 线索');

  const crossCtx = contextFor({ ...board, cancellation: false, cross: true });
  const clueUnit = {
    kind: 'derive', rule: { type: 'clue-unit', clue: { cell: 0, value: 0 }, mode: 'all-safe' },
    conclusions: [1, 3, 4].map(cell => ({ cell, val: 0 })),
  };
  for (const [modeCtx, label] of [[ctx, 'N'], [crossCtx, 'X']]) {
    for (const type of ['clue-unit', 'total-partition', 'clue-diff', 'path-quota']) {
      const step = type === 'clue-unit' ? clueUnit
        : { kind: 'derive', rule: { type }, conclusions: [{ cell: 1, val: 0 }] };
      assert.match(Rules.verifyDerive(modeCtx, step, modeCtx.facts, new Map()),
        new RegExp('^\\[' + label + '\\] 模式不能使用普通线索规则'), type + ' 必须在 [' + label + '] 下停用');
    }
  }

  const unknown = [1, 2, 3, 4, 5];
  const totalStep = {
    kind: 'derive', rule: { type: 'total-unit', total: 5, mode: 'all-mine' },
    conclusions: unknown.map(cell => ({ cell, val: 1 })),
  };
  assert.equal(Rules.verifyDerive({ ...ctx, total: 5 }, totalStep, ctx.facts, new Map()), null,
    '[N] 下总雷数规则应继续可用');
  assert.equal(Rules.verifyDerive({ ...crossCtx, total: 5 }, totalStep, crossCtx.facts, new Map()), null,
    '[X] 下总雷数规则应继续可用');

  const bound = { cells: [1, 3, 4], side: 'max', value: 0 };
  const fillStep = {
    kind: 'derive', rule: { type: 'count-fill', from: { kind: 'bound', id: 1 } },
    conclusions: bound.cells.map(cell => ({ cell, val: 0 })),
  };
  assert.equal(Rules.verifyDerive(ctx, fillStep, ctx.facts, new Map([[1, bound]])), null,
    '[N] 下已有界仍应可供 count-fill 消费');
  assert.equal(Rules.verifyDerive(crossCtx, fillStep, crossCtx.facts, new Map([[1, bound]])), null,
    '[X] 下已有界仍应可供 count-fill 消费');

  for (const [cross, label] of [[false, 'N'], [true, 'X']]) {
    const injected = Certificate.verifyProof(injectedClueSourceProof(cross).proof);
    assert(!injected.ok, '公开校验必须拒绝把 [' + label + '] 零线索当作普通 0 邻雷数');
    const total = Certificate.verifyProof(totalSourceProof(cross));
    assert(total.ok, '公开校验应继续接受 [' + label + '] 下由总雷数建立并使用的 count 界：' +
      total.errors.join('；'));
  }
}

function run(samples) {
  validateOrdinaryBoundary();
  validateViewLayout();
  for (const [name, sample] of samples) {
    const checked = validateSample(sample);
    validateProductionEntries(sample);
    console.log('PASS ' + name + ' · ' + checked.names.join(' → ') +
      ' · 差 ' + checked.difference.value + '，' + checked.bound.cells.length + ' 格上界 ' + checked.bound.value +
      ' · 默认 P.proveHint、公共回放、两卡与终点单格卡展示通过');
  }
  console.log('PASS ordinary N/X boundary · 普通线索 derive 与 count.source 伪证拒绝；total 与已证 count 界仍通过');
  console.log('PASS color-difference view · 色区阴影、终点单格结论、线索编号与 HTML/text 对齐');
}

module.exports = { find, validateSample, validateOrdinaryBoundary, validateViewLayout, run };

if (require.main === module) {
  const original = require('./n-color-difference');
  const general = require('./n-color-difference-general');
  run([['n-color-difference', original], ['n-color-difference-general', general]]);
}
