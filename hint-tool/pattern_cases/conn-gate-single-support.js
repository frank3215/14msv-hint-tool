'use strict';

// Acceptance support for the independent single-clue conn-gate-quota view.
// Both positive cases enter the public default P.proveHint with no options,
// replay through P.verifyProof, and render from that real trace.
const assert = require('node:assert/strict');
const { performance } = require('node:perf_hooks');
const Core = require('../proof_core');
const Engine = require('../engine');
const P = require('../prover');
const View = require('../proof_conn_gate_single_view');

const BANNED = /假设|反证|分类|矛盾|名额|容量|份雷|计数扣减|联立|枚举|坐标|切口|遮住|若|undefined|NaN|\u0001|\u0002/;
const ROUTE_BANNED = /假设|反证|分类|矛盾|名额|容量|份雷|计数扣减|联立|枚举|坐标|切口|窄口|遮住|挡住|移除|若|undefined|NaN|\u0001|\u0002/;
const MAX_CARD_TEXT_CHARS = 240;
const plain = value => String(value).replace(/<[^>]*>/g, '');

function assertInputEvidence(board) {
  assert.deepEqual(Object.keys(board).sort(),
    ['clues', 'conn', 'evidence', 'rows', 'target'].sort(),
    '样例盘面字段必须保持最小输入');
  assert.equal(board.conn, true, '样例必须显式启用 [C]');
  assert.equal(Object.prototype.hasOwnProperty.call(board, 'total'), false,
    '样例不能携带未授权总雷数');
  assert(Array.isArray(board.evidence), '样例缺少精确 evidence');
  const conns = board.evidence.filter(item => item?.kind === 'conn');
  assert.deepEqual(conns, [{ kind: 'conn' }], 'evidence 中应恰有一个 conn');
  const clues = board.evidence.filter(item => item?.kind === 'clue')
    .map(item => ({ cell: item.cell, value: item.value }));
  assert.deepEqual(clues, board.clues, '样例线索必须与 evidence 完全一致');
  assert(board.evidence.every(item =>
    item?.kind === 'clue' || item?.kind === 'conn'),
  'evidence 只能包含授权线索和 conn');
  const N = board.rows.length;
  assert(Core.validRows(N, board.rows, false), '样例盘面编码无效');
  const facts = Array.from(Core.parseRows(N, board.rows, false));
  assert.equal(Core.clueEvidenceError(N, board.rows, facts, board.clues,
    false, false, false, false, false), null, '授权线索与盘面不符');
  assert(Core.validTarget(board.target, N * N), '样例目标无效');
  assert.equal(facts[board.target.cell], Core.UNK, '目标格必须未定');
}

function publicInput(board) {
  assertInputEvidence(board);
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence: structuredClone(board.evidence),
  };
}

function possible(board, evidence, opposite = false) {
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
  if (opposite)
    solver.addClause([board.target.value ? -board.target.cell - 1 : board.target.cell + 1]);
  return solver.ok && solver.solve();
}

function withoutEvidence(board, predicate) {
  const other = structuredClone(board);
  other.evidence = other.evidence.filter(item => !predicate(item));
  return other;
}

function assertMathematicallyNecessary(board) {
  assert(possible(board, board.evidence), '授权前提必须有完整 [C] 布局');
  assert.equal(possible(board, board.evidence, true), false,
    '授权前提必须排除目标格取相反状态');
  const noConn = withoutEvidence(board, item => item.kind === 'conn');
  assert(possible(noConn, noConn.evidence, true),
    '去掉 [C] 后目标格应能取相反状态');
  const noClue = withoutEvidence(board, item => item.kind === 'clue');
  assert(possible(noClue, noClue.evidence, true),
    '去掉授权线索后目标格应能取相反状态');
}

function sorted(values) {
  return values.slice().sort((a, b) => a - b);
}

const own = (value, key) => Object.prototype.hasOwnProperty.call(value, key);

function assertRuleShape(fixture, proof, checked) {
  assert.equal(checked.trace.steps.length, 1, '默认证明应恰有一条直接规则');
  const entry = checked.trace.steps[0];
  const rule = entry.step.rule;
  assert.equal(rule.type, 'conn-gate-quota');
  assert.equal(Array.isArray(rule.quotas), false, '原盘与推广必须仍是单线索形式');
  assert.deepEqual(rule.quota, fixture.expectedShape.quota);
  assert.deepEqual(rule.core, fixture.expectedShape.core);
  assert.equal(rule.cap, fixture.expectedShape.cap);
  assert.equal(rule.gates.length, fixture.expectedShape.gates);
  assert.deepEqual(rule.gates.map(gate => gate.residual.length).sort((a, b) => a - b),
    fixture.expectedShape.residualSizes);
  assert.deepEqual(rule.gates.map(gate => gate.witness.kind).sort(),
    fixture.expectedShape.witnessKinds.slice().sort());
  assert.equal(rule.cap < rule.gates.length, true, '独有格总雷数必须严格小于窄口数');
  return entry;
}

function assertCompleteTrace(board, proof, checked) {
  const N = board.rows.length, n = N * N;
  const initial = Array.from(Core.parseRows(N, board.rows, false));
  const expectedAfter = initial.slice();
  expectedAfter[board.target.cell] = board.target.value;
  const trace = checked.trace;

  assert.deepEqual(proof.clues, board.clues, '证明的授权线索必须逐个匹配输入 evidence');
  assert.deepEqual(Array.from(proof.facts), initial);
  assert.equal(proof.root.assume, null);
  assert.equal(own(proof.root, 'assumptions'), false, '直接证明 root 不应带 assumptions');
  assert.equal(own(proof.root, 'imports'), false, '直接证明 root 不应带 imports');
  for (const rule of ['p', 'e', 'snake', 'balance'])
    assert.notEqual(proof[rule], true, `本视图输入不应启用 ${rule}`);

  assert.equal(trace.scope, 'root');
  assert.equal(trace.version, 1);
  assert.equal(trace.status, 'proved');
  assert.deepEqual(trace.finish, { type: 'goal' });
  assert.deepEqual(trace.target, board.target);
  assert.deepEqual(Array.from(trace.before), initial);
  assert.deepEqual(Array.from(trace.assumed), initial);
  assert.deepEqual(Array.from(trace.after), expectedAfter);
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(trace.assumptions, []);
  assert.equal(trace.steps.length, 1);

  const entry = trace.steps[0];
  assert.equal(entry.index, 0);
  assert.equal(entry.scope, 'root');
  assert.equal(entry.version, 1);
  assert.deepEqual(Array.from(entry.before), initial);
  assert.deepEqual(Array.from(entry.after), expectedAfter);
  assert.deepEqual(entry.premises, []);
  assert.deepEqual(entry.refs, []);
  assert.deepEqual(entry.facts, []);
  assert.deepEqual(entry.children, []);
  assert.equal(entry.provider, 'legacy-rules');
  assert.equal(entry.variant, 'conn-gate-quota');
  assert.equal(entry.trust, 'legacy');
  assert.deepEqual(entry.reads,
    initial.map((val, cell) => ({ cell, val })),
    'trace reads 必须完整按格匹配重放前盘面');
  assert.equal(entry.reads.length, n);
  assert.deepEqual(entry.step, proof.root.steps[0]);
}

function assertCardCoverage(card) {
  for (const group of card.references.groups) {
    if (group.length < 2) continue;
    assert(group.every(cell => card.opts.regionColors.has(cell) ||
      card.references.singles.includes(cell)),
    '多格组中的每一格都必须有染色或单格字母');
  }
  for (const cell of card.opts.regionColors.keys()) {
    assert(card.references.groups.some(group => group.includes(cell)),
      '染色不能溢出正文格组');
  }
}

function shownByCard(card, cell) {
  return card.references.singles.includes(cell) ||
    card.opts.regionColors.has(cell);
}

function assertFlagWording(card, knownFlags) {
  const text = plain(card.text);
  if (knownFlags === 0) {
    assert(text.includes('没有已知雷'), '零旗线索必须写“没有已知雷”');
    assert.doesNotMatch(text, /0面旗/, '零旗线索不能写“0面旗”');
  } else {
    assert(text.includes(`已有${knownFlags}面旗`), '线索应显示实际已有旗数');
  }
}

function assertWitnessCard(card, page) {
  assert.match(plain(card.title), /至少有一颗雷$/, '见证卡标题必须直接写结论');
  if (page.length > 1)
    assert.equal(plain(card.title), '每个窄口都至少有一颗雷',
      '合并 known 见证卡标题应写共同结论');
  for (const gate of page) {
    for (const cell of gate.residual)
      assert(shownByCard(card, cell), '见证卡没有标出本页窄口的全部独有格');
    const witness = gate.witness;
    if (witness.kind === 'known') {
      assert(shownByCard(card, witness.a) && shownByCard(card, witness.b),
        '已知雷见证必须标出实际使用的两面旗');
      assert(plain(card.text).includes('连接路线都经过'),
        'known 见证正文应正向说明每条连接路线都要经过这组格');
      assert(plain(card.text).includes('没有绕开通路'),
        'known 见证正文应说明其余可走格没有绕开通路');
      assert(plain(card.text).includes('雷路必经这组格'),
        'known 见证正文应直证雷路必经该组');
      assert(!plain(card.text).includes('遮住'),
        'known 见证正文不能再使用遮住措辞');
    } else if (witness.kind === 'clue') {
      assert(card.references.clues.includes(witness.clue.cell) &&
        card.opts.clueBadges.has(witness.clue.cell),
      'clue 见证必须显示实际使用的授权线索编号');
      assertFlagWording(card, witness.knownFlags);
      assert(shownByCard(card, witness.anchor),
        'clue 见证必须标出窄口外的已知雷');
      assert(witness.cells.every(cell => shownByCard(card, cell)),
        'clue 见证必须标出全部候选格组');
      assert(plain(card.text).includes(`还要放${witness.need}颗雷`),
        'clue 见证应显示实际还差的雷数');
    } else {
      for (const side of witness.sides) {
        assert(card.references.clues.includes(side.clue.cell) &&
          card.opts.clueBadges.has(side.clue.cell),
        'clue-clue 见证必须显示两侧实际使用的线索编号');
        assert(side.cells.every(cell => shownByCard(card, cell)),
          'clue-clue 见证必须标出两侧全部候选格组');
      }
      for (const side of witness.sides) {
        const text = plain(card.text);
        if (side.knownFlags === 0) {
          assert(text.includes('没有已知雷'));
          assert.doesNotMatch(text, /0面旗/);
        } else {
          assert(text.includes(`已有${side.knownFlags}面旗`));
        }
      }
    }
  }
  assertCardCoverage(card);
}

function cardMetrics(card) {
  const groups = card.references.groups
    .map(group => sorted(group).join('-')).join('|') || '-';
  const colors = [...new Set(card.opts.regionColors.values())].join(',') || '-';
  return {
    number: card.number,
    title: plain(card.title),
    chars: plain(card.text).length,
    groups,
    colors,
  };
}

function formatMetrics(metrics) {
  return metrics.map(item =>
    `#${item.number}「${item.title}」正文${item.chars}字 ` +
    `groups=${item.groups} colors=${item.colors}`).join('；');
}

function assertPaginatedCards(name, board, checked, rendered, expected = {}) {
  const cards = rendered.cards;
  const analysis = rendered.analysis;
  const pages = analysis.pages;
  const witnessCards = cards.slice(0, -1);
  const finalCard = cards[cards.length - 1];
  const target = board.target.cell;
  const entry = checked.trace.steps[0];

  assert.equal(analysis.cardCount, cards.length, '分析的卡数必须等于实际卡数');
  assert.equal(cards.length, pages.length + 1, '见证分页之外应恰有一张结论卡');
  assert.equal(witnessCards.length, pages.length, '每页见证应恰有一张卡');
  if (expected.cardCount !== undefined)
    assert.equal(cards.length, expected.cardCount,
      `${name}: 卡数不符合本次分页预期`);
  if (expected.cardTitles)
    assert.deepEqual(cards.map(card => plain(card.title)), expected.cardTitles,
      `${name}: 卡片标题不符`);

  const flattened = pages.flat();
  assert.deepEqual(flattened.map(gate => gate.cells.join(',')).sort(),
    analysis.gates.map(gate => gate.cells.join(',')).sort(),
    '分页必须恰好覆盖每个窄口一次');
  for (const page of pages) {
    assert(page.length >= 1 && page.length <= 3, '见证页必须为 1 到 3 个窄口');
    if (page.every(gate => gate.witness.kind === 'known')) {
      assert(page.length <= 3, 'known 见证每卡最多 3 个');
    } else {
      assert.equal(page.length, 1, 'clue 或 clue-clue 见证必须各自独占一卡');
    }
  }

  for (const card of witnessCards) {
    assert.deepEqual(Array.from(card.before), Array.from(entry.before));
    assert.deepEqual(Array.from(card.after), Array.from(entry.before));
    assert.equal(card.before[target], Core.UNK);
    assert.equal(card.after[target], Core.UNK);
  }
  for (let index = 0; index < pages.length; index++)
    assertWitnessCard(witnessCards[index], pages[index]);

  assert.deepEqual(Array.from(finalCard.before), Array.from(entry.before));
  assert.deepEqual(Array.from(finalCard.after), Array.from(entry.after));
  assert.equal(finalCard.before[target], Core.UNK);
  assert.equal(finalCard.after[target], Core.MINE);
  const targetLetter = finalCard.opts.letters.get(target);
  assert.equal(targetLetter, 'A', '目标必须固定显示为 A');
  assert.equal(plain(finalCard.title), `${targetLetter}是雷`,
    '结论卡标题必须直接写目标为雷');

  assert.deepEqual(sorted(finalCard.references.clues), [analysis.quota.cell],
    '结论卡应只引用配额线索');
  assert(finalCard.opts.clueBadges.has(analysis.quota.cell),
    '结论卡缺少配额线索编号');
  assert.deepEqual(finalCard.references.groups, [analysis.residualUnion],
    '结论卡只能引用残组并集一个格组');
  assert.deepEqual(sorted(Array.from(finalCard.opts.regionColors.keys())),
    analysis.residualUnion, '结论卡只能染残组并集');
  assert(finalCard.opts.regionColors.size === analysis.residualUnion.length &&
    [...finalCard.opts.regionColors.values()].every(color => color === 'blue'),
  '残组并集应统一染成蓝区');
  assert.deepEqual(finalCard.references.singles, [target],
    '结论卡只能给目标单格字母，不能逐个列出残组');
  const finalText = plain(finalCard.text);
  const prior = witnessCards.length === 1
    ? '前一张卡'
    : `前${witnessCards.length}张卡`;
  assert(finalText.includes(`${prior}已经说明`),
    '结论卡必须引用实际显示的见证卡');
  assertFlagWording(finalCard, analysis.quotaM);
  assert(finalText.includes('合起来是蓝区') && finalText.includes('蓝区最多有'),
    '结论卡应使用残组并集的蓝区标签');
  assertCardCoverage(finalCard);

  for (const card of cards) {
    for (const content of [card.title, card.text]) {
      assert.doesNotMatch(plain(content), BANNED, '图卡含有禁用措辞或坐标');
    }
    assert(!/[?？]\s*$/.test(plain(card.title)), '标题必须直接写结论');
    const textLength = plain(card.text).length;
    assert(textLength <= MAX_CARD_TEXT_CHARS,
      `${name}: 第 ${card.number} 张卡正文 ${textLength} 字，超过 ${MAX_CARD_TEXT_CHARS}`);
    if (card.references.groups.some(group => group.length > 1))
      assert.match(plain(card.title + card.text),
        /蓝区|橙区|紫区|青区|粉区|金区|靛区|绿区/,
        '多格组必须显示公共区域标签');
    for (const clue of card.references.clues)
      assert(card.opts.clueBadges.has(clue), '被引用的线索缺少编号');
  }
  assert.doesNotMatch(rendered.text, BANNED);
  assert.doesNotMatch(rendered.html, BANNED);
  assert(rendered.text.includes('线索 ①'), '正文应显示授权线索编号');
  assert(rendered.html.includes('href="proof-wiki.html#conn-gate-quota"'),
    '正文应链接到共享 Wiki 的窄口条目');
  assert(rendered.html.includes('>窄口</a>'), 'Wiki 链接文字应为窄口');
  for (let number = 1; number <= cards.length; number++)
    assert(rendered.html.includes(`data-proof-number="${number}"`),
      `HTML 缺少第 ${number} 张卡的编号`);
  assert.match(rendered.html, /class="pfig"/);
  return cards.map(cardMetrics);
}

function assertCards(fixture, board, checked, rendered) {
  const cards = rendered.cards;
  const analysis = rendered.analysis;
  const route = analysis.route;
  const target = board.target.cell;
  const quota = board.clues[0];
  assert.equal(analysis.mode, 'route', '原盘与推广应自动选择路线表示');
  assert(route && typeof route === 'object', '路线表示必须带独立路线分析');
  assert.equal(cards.length, 2, '路线表示应恰为路线卡和结论卡两张');
  assert.equal(analysis.cardCount, cards.length, '分析的卡数必须等于实际卡数');
  assert.deepEqual(cards.map(card => plain(card.title)), fixture.cardTitles,
    `${fixture.id}: 路线卡片标题不符`);
  const expected = fixture.expectedShape.route;
  assert.equal(route.flags.length, expected.flags, '路线结构必须有两面已知旗');
  assert.equal(route.blueSize, expected.blueSize, '蓝区未定格数不符');
  assert.equal(route.blue.length, route.blueSize, '蓝区格数必须一致');
  assert.equal(route.clueFlags, expected.clueFlags, '线索周围已有旗数不符');
  assert.equal(route.cap, expected.cap, '线索剩余雷数不符');
  assert.equal(route.path.length, route.blueSize + 2, '路线应经过两面旗和全部蓝区格');
  assert.equal(new Set(route.path).size, route.path.length, '路线格不能重复');
  assert.deepEqual(sorted([route.path[0], route.path.at(-1)]), sorted(route.flags),
    '路线两端必须是两面已知旗');
  assert.deepEqual(sorted(route.path.slice(1, -1)), route.blue,
    '路线内部必须恰好是蓝区未定格');
  assert(Array.isArray(route.throughPath) && route.throughPath.length >= 3,
    '必须给出经过A的代表路线');
  assert.equal(new Set(route.throughPath).size, route.throughPath.length,
    '经过A的代表路线不能重复格');
  assert.deepEqual(sorted([route.throughPath[0], route.throughPath.at(-1)]),
    sorted(route.flags), '经过A的代表路线两端必须是两面已知旗');
  assert(route.throughPath.includes(target),
    '经过A的代表路线必须包含目标A');
  const routeAdj = Core.buildAdj(board.rows.length);
  for (let index = 1; index < route.throughPath.length; index++)
    assert(routeAdj[route.throughPath[index - 1]].includes(route.throughPath[index]),
      '经过A的代表路线必须逐格相邻');
  assert.equal(route.clue.cell, quota.cell);
  assert.equal(route.clue.value, quota.value);
  assert(route.avoidingPaths >= 1, '必须存在经过蓝区的连接路线');
  assert(route.throughAPaths >= 1, '必须存在经过A的连接路线');
  assert(route.budgets.graphWork === View.ROUTE_BUDGETS.graphWork &&
    route.budgets.pathNodes === View.ROUTE_BUDGETS.pathNodes,
  '路线搜索必须使用独立预算');
  assert(route.budgets.graphUsed <= route.budgets.graphWork &&
    route.budgets.pathUsed <= route.budgets.pathNodes,
  '路线搜索不能超出预算');

  const [routeCard, finalCard] = cards;
  assert.deepEqual(Array.from(routeCard.before), Array.from(checked.trace.steps[0].before));
  assert.deepEqual(Array.from(routeCard.after), Array.from(checked.trace.steps[0].before));
  assert.deepEqual(Array.from(finalCard.before), Array.from(checked.trace.steps[0].before));
  assert.deepEqual(Array.from(finalCard.after), Array.from(checked.trace.steps[0].after));
  assert.equal(routeCard.before[target], Core.UNK);
  assert.equal(routeCard.after[target], Core.UNK);
  assert.equal(finalCard.before[target], Core.UNK);
  assert.equal(finalCard.after[target], Core.MINE);

  for (const card of cards) {
    assert.deepEqual(sorted(card.references.clues), [quota.cell],
      '路线卡必须且只能引用授权线索');
    assert(card.opts.clueBadges.has(quota.cell), '路线卡缺少线索编号');
    assert.deepEqual(card.references.groups, [route.blue],
      '路线卡必须只引用蓝区格组');
    assert.deepEqual(sorted(card.references.singles), [target],
      '路线卡只能给目标单格标字母');
    assert.deepEqual(sorted(Array.from(card.opts.regionColors.keys())), route.blue,
      '路线卡只能染蓝区格');
    assert([...card.opts.regionColors.values()].every(color => color === 'blue'),
      '蓝区必须统一染成蓝色');
    assert.deepEqual(card.opts.routeSets, [
      sorted([...route.flags, ...route.blue]),
      sorted(route.throughPath),
    ], '路线图必须标出蓝区路线和经过A的代表路线');
    assert.deepEqual(card.opts.routePaths, [
      { id: 'detour', color: '#4ea3ff', cells: route.path },
      { id: 'through-a', color: '#ff9f43', cells: route.throughPath },
    ], '路线图必须画出完整蓝绕路和经过A的短橙路');
    assert.equal(card.opts.letters.get(target), 'A', '目标必须固定显示为A');
    assert.equal(card.opts.letters.size, 1, '路线图只应出现目标单格字母A');
    assert.equal(card.figureCaption,
      '可走路线：蓝线是绕路，橙线是经过A的一条路线。');
    assertCardCoverage(card);
    for (const content of [card.title, card.text, card.figureCaption])
      assert.doesNotMatch(plain(content), ROUTE_BANNED,
        '路线卡含有禁用措辞或坐标');
    assert(!/[?？]\s*$/.test(plain(card.title)), '标题必须直接写结论');
    const textLength = plain(card.text).length;
    assert(textLength <= MAX_CARD_TEXT_CHARS,
      `${fixture.id}: 第 ${card.number} 张卡正文 ${textLength} 字，超过 ${MAX_CARD_TEXT_CHARS}`);
  }

  const fullText = plain(rendered.text);
  assert(fullText.includes('连接两面旗的雷路'), '正文必须直接说明连接雷路');
  assert(fullText.includes('所有雷横、竖、斜相邻都连成一片'),
    '第一卡必须直接说明 [C] 的八邻连通规则');
  assert(fullText.includes('或走遍蓝区'),
    '正文必须正向说明经过A或走遍蓝区');
  assert(fullText.includes('沿蓝线连接两面旗，需要依次走过蓝区全部' +
    `${route.blueSize}格，中间没有跳过其中一格的连线`),
  '路线卡必须说明蓝线路线依次走过全部蓝区格且没有跳过连线');
  assert(fullText.includes('线索 ①'), '正文应显示授权线索编号');
  assert(fullText.includes('A是雷'), '结论卡必须写A是雷');
  if (route.clueFlags === 0) {
    assert(fullText.includes('线索 ①周围没有已知雷'));
    assert(!fullText.includes('0面旗'));
  } else {
    assert(fullText.includes(`线索 ①周围已有${route.clueFlags}面旗`));
  }
  assert(fullText.includes(`读数是${route.clue.value}`));
  assert(fullText.includes(`蓝区恰有${route.cap}颗雷`));
  assert(fullText.includes(`${route.blueSize}个未定格`));
  assert(fullText.includes(`这${route.blueSize}个未定格不能全是雷`));
  assert(fullText.includes(
    '所以完整走过蓝区全部格的这条路线不能全是雷'));
  assert(!fullText.includes('经过蓝区的路线不能全是雷'),
    '不能把只经过蓝区部分格的雷路一并排除');
  assert(!fullText.includes('经过蓝区的路线不能全雷'),
    '不能把只经过蓝区部分格的雷路一并排除');
  assert(fullText.includes('因此连接雷路经过A，A是雷'));
  assert.doesNotMatch(fullText, ROUTE_BANNED);
  assert.doesNotMatch(rendered.html, ROUTE_BANNED);
  assert(!/每个窄口|窄口|遮住|挡住|移除|名额|容量|扣减|联立/.test(fullText),
    '路线卡不能退回窄口、格组扣减或遮住措辞');
  assert(rendered.html.includes('href="proof-wiki.html#conn-gate-quota"'),
    '正文应保留共享 Wiki 链接');
  assert(rendered.html.includes('>雷路</a>'), 'Wiki 链接文字应为雷路');
  assert(rendered.html.includes('class="proute"'), '路径图应显示路线颜色');
  assert(rendered.html.includes('#4ea3ff') && rendered.html.includes('#ff9f43'),
    '路径图应使用蓝、橙两种路线颜色');
  const detourSegments =
    (rendered.html.match(/class="proute-seg" data-route-path="detour"/g) || []).length;
  const throughSegments =
    (rendered.html.match(/class="proute-seg" data-route-path="through-a"/g) || []).length;
  assert.equal(detourSegments, (route.path.length - 1) * 2,
    '两张卡都应画出完整蓝绕路的实际连线');
  assert.equal(throughSegments, (route.throughPath.length - 1) * 2,
    '两张卡都应画出经过A的代表路线实际连线');
  assert(rendered.html.includes('class="proute-content"'),
    '路线卡必须把格内文字与标记置于连线之上');
  assert(rendered.html.includes('z-index:4') && rendered.html.includes('z-index:6'),
    '路线连线应位于格内文字和标记之下');
  assert(rendered.html.includes('pfig-caption'), '路径图应带路线图例');
  for (let number = 1; number <= cards.length; number++)
    assert(rendered.html.includes(`data-proof-number="${number}"`),
      `HTML 缺少第 ${number} 张卡的编号`);
  assert.match(rendered.html, /class="pfig"/);
  return cards.map(cardMetrics);
}

function assertRouteRejections(proof, checked, rendered) {
  const info = View.analyze(proof, checked.trace);
  assert(info, '路线视图基础分析失败');
  const route = View.analyzeRoute(proof, info);
  assert(route, '路线视图未识别路线结构');
  const mutateInfo = (message, mutate) => {
    const bad = structuredClone(info);
    bad.before = Array.from(bad.before);
    mutate(bad);
    assert.equal(View.analyzeRoute(proof, bad), null, message);
  };
  mutateInfo('蓝区一格改为已知空格后路线前提不成立', bad => {
    bad.before[route.blue[0]] = Core.SAFE;
  });
  mutateInfo('蓝区一格改为已知雷后路线前提不成立', bad => {
    bad.before[route.blue[0]] = Core.MINE;
  });
  mutateInfo('盘面出现额外未定格后路线前提不成立', bad => {
    const extra = bad.before.findIndex((value, cell) =>
      value === Core.SAFE && !proof.clues.some(clue => clue.cell === cell));
    assert(extra >= 0);
    bad.before[extra] = Core.UNK;
  });
  mutateInfo('线索剩余雷数等于蓝区格数后路线前提不成立', bad => {
    bad.quotaCap = route.blueSize;
  });
  mutateInfo('线索已有旗数被改写后路线前提不成立', bad => {
    bad.quotaM += 1;
  });
  mutateInfo('目标改为已知旗后路线前提不成立', bad => {
    bad.target = route.flags[0];
  });
  mutateInfo('目标移入蓝区后路线前提不成立', bad => {
    bad.target = route.blue[0];
  });

  const badProof = structuredClone(proof);
  const badTrace = structuredClone(checked.trace);
  badProof.root.steps[0].rule.quotaU =
    badProof.root.steps[0].rule.quotaU.slice(0, -1);
  badTrace.steps[0].step = structuredClone(badProof.root.steps[0]);
  assert.equal(View.render(badProof, badTrace), null,
    '配额线索未知邻格被删去后路线视图必须返回 null');
  assert(rendered.analysis.route, '原路线渲染仍应保留分析结果');
}

function assertStrictRejections(proof, checked) {
  const entry = checked.trace.steps[0];
  const reject = (message, mutate) => {
    const badProof = structuredClone(proof);
    const badTrace = structuredClone(checked.trace);
    mutate?.(badProof, badTrace);
    assert.equal(View.render(badProof, badTrace), null, message);
  };

  // Only a complete one-step replay trace is accepted.
  assert.equal(View.render(proof, [entry]), null,
    '只传步骤数组不是完整 trace，必须返回 null');
  assert.equal(View.render(proof, [entry, structuredClone(entry)]), null,
    '额外重放步骤必须让视图返回 null');
  reject('trace 缺少 assumed 字段必须返回 null', (_, trace) => delete trace.assumed);
  reject('trace 目标被改写必须返回 null', (_, trace) => {
    trace.target = { ...trace.target, value: 1 - trace.target.value };
  });
  reject('trace 最终状态被改写必须返回 null', (_, trace) => {
    trace.after = trace.before.slice();
  });
  reject('trace 带额外假设必须返回 null', (_, trace) => {
    trace.assumptions = [{ kind: 'cell', cell: proof.clues[0].cell, val: 1 }];
  });
  reject('trace 带额外 imports 必须返回 null', (_, trace) => {
    trace.imports = [{ kind: 'clue', cell: proof.clues[0].cell, value: proof.clues[0].value }];
  });

  // Root assumptions/imports and every unsupported rule family are rejected,
  // including variants that only change clue readings.
  reject('root.assumptions 即使为空也必须拒绝', bad => {
    bad.root.assumptions = [];
  });
  reject('root.imports 即使为空也必须拒绝', bad => {
    bad.root.imports = [];
  });
  reject('root.assume 反设必须拒绝', bad => {
    bad.root.assume = { cell: bad.target.cell, val: 1 - bad.target.value };
  });
  for (const rule of [
    'multi', 'liar', 'wall', 'cancellation', 'cross', 'domino',
    'outside', 'quad', 'triple', 'p', 'e', 'snake', 'balance',
  ]) {
    reject(`启用未解释规则 ${rule} 必须返回 null`, bad => {
      bad[rule] = true;
    });
  }

  // The full reads, dependency lists, provider, and authorized clue list must
  // match the single legacy step exactly.
  reject('reads 缺失必须返回 null', (_, trace) => delete trace.steps[0].reads);
  reject('reads 非完整盘面必须返回 null', (_, trace) => {
    trace.steps[0].reads = trace.steps[0].reads.slice(0, -1);
  });
  reject('reads 值与 before 不符必须返回 null', (_, trace) => {
    trace.steps[0].reads[0].val = 1 - trace.steps[0].reads[0].val;
  });
  reject('步骤携带额外 refs 必须返回 null', (_, trace) => {
    trace.steps[0].refs = [{ kind: 'clue', cell: proof.clues[0].cell }];
  });
  reject('步骤携带额外 facts 必须返回 null', (_, trace) => {
    trace.steps[0].facts = [{ kind: 'prop', id: 1 }];
  });
  reject('步骤来源被改写必须返回 null', (_, trace) => {
    trace.steps[0].provider = 'count';
  });
  reject('trace 步骤与证明根步骤不一致必须返回 null', (_, trace) => {
    trace.steps[0].step.rule.cap += 1;
  });
  reject('授权线索读数被改写必须返回 null', bad => {
    bad.clues[0].value += 1;
  });
  reject('规则携带未解释字段必须返回 null', (bad, trace) => {
    bad.root.steps[0].rule.quotas = [];
    trace.steps[0].step = structuredClone(bad.root.steps[0]);
  });

  // A graphically valid gate without a valid known-mine witness is not enough.
  reject('没有真实已知雷两侧见证时视图必须返回 null', (badProof, badTrace) => {
    badProof.root.steps[0].rule.gates[0].witness = {
      kind: 'known',
      a: proof.target.cell,
      b: proof.target.cell,
    };
    badTrace.steps[0].step = structuredClone(badProof.root.steps[0]);
  });

  // Multi-cell cores are outside the accepted single-core form.
  reject('多格公共核必须让视图返回 null', (badProof, badTrace) => {
    const other = badProof.root.steps[0].rule.gates[0].residual[0];
    badProof.root.steps[0].rule.core = sorted([
      ...badProof.root.steps[0].rule.core, other,
    ]);
    badTrace.steps[0].step = structuredClone(badProof.root.steps[0]);
  });
}

function assertThresholdParticipates(board, fixture) {
  const changed = structuredClone(board);
  const clue = changed.clues[0];
  const nextValue = clue.value + 1;
  changed.rows = changed.rows.map((row, r) => {
    if (Math.floor(clue.cell / changed.rows.length) !== r) return row;
    const col = clue.cell % changed.rows.length;
    return row.slice(0, col) + nextValue + row.slice(col + 1);
  });
  clue.value = nextValue;
  for (const item of changed.evidence)
    if (item.kind === 'clue' && item.cell === clue.cell) item.value = nextValue;

  const result = P.proveHint(publicInput(changed));
  assert.equal(result.ok, false,
    `${fixture.id}: 把剩余雷数提高到 gate 数后，默认搜索不应再证目标为雷`);
  assert(possible(changed, changed.evidence, true),
    `${fixture.id}: 达到 gate 数时目标为空必须有合法 [C] 布局`);
  return { nextValue, reason: result.error };
}

function checkSample(name, fixture) {
  const board = fixture.board;
  assertInputEvidence(board);
  assertMathematicallyNecessary(board);

  const started = performance.now();
  const input = publicInput(board);
  const inputBefore = structuredClone(input);
  const found = P.proveHint(input);
  const searchMs = Math.round(performance.now() - started);
  assert(found.ok, `${name}: 默认 P.proveHint 失败：${found.error}`);
  assert.deepEqual(input, inputBefore,
    '生产搜索不得改写输入、evidence 或其顺序');
  const proof = found.proof;
  const checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.version, 1);
  assert.equal(proof.root.direct, true);
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(checked.trace.imports.length, 0);
  assert.equal(checked.trace.steps.every(entry => !entry.children.length), true);
  assert.equal(proof.conn, true);
  assert.equal(proof.total, null, '证明不得附加总雷数');
  assert.deepEqual(proof.clues, board.clues);
  assert.equal(proof.root.steps.length, 1);

  const entry = assertRuleShape(fixture, proof, checked);
  assertCompleteTrace(board, proof, checked);
  assert.equal(entry.step.rule.type, fixture.uses[0]);
  assert.equal(entry.step.conclusions.length, 1);
  assert.deepEqual(entry.step.conclusions[0],
    { cell: board.target.cell, val: board.target.value });

  const noConn = structuredClone(proof);
  noConn.conn = false;
  assert.equal(P.verifyProof(noConn).ok, false,
    '移除 [C] 后，旧证书必须被公共校验拒绝');

  const rendered = View.render(proof, checked.trace);
  assert(rendered, `${name}: 独立单线索窄口视图未识别默认证明`);
  assert.equal(P.renderProofText(proof), rendered.text,
    '公共文本渲染应与路线视图一致');
  assert.equal(P.renderProofHtml(proof), rendered.html,
    '公共 HTML 渲染应与路线视图一致');
  const metrics = assertCards(fixture, board, checked, rendered);
  assertStrictRejections(proof, checked);
  assertRouteRejections(proof, checked, rendered);
  const threshold = assertThresholdParticipates(board, fixture);

  console.log(`C-gate-single ${name}: ${entry.step.rule.gates.length} gates; ` +
    `route blue=${rendered.analysis.route.blueSize}, ` +
    `flags=${rendered.analysis.route.flags.length}, ` +
    `cap=${rendered.analysis.route.cap}; ` +
    `${searchMs} ms; public replay ok; ${rendered.cards.length} cards; ` +
    `strict witness and trace ok; ${formatMetrics(metrics)}`);
  return { proof, checked, rendered, searchMs, threshold };
}

function checkMixedProductionWitnesses() {
  const fixture = require('./conn-gate-quota');
  const board = {
    rows: fixture.board.rows.slice(),
    conn: true,
    clues: structuredClone(fixture.board.clues),
    evidence: [
      ...fixture.board.clues.map(clue => ({ kind: 'clue', ...clue })),
      { kind: 'conn' },
    ],
    target: { ...fixture.board.target },
  };
  const result = P.proveHint(publicInput(board));
  assert(result.ok, '既有 8×8 盘默认证明失败：' + result.error);
  const checked = P.verifyProof(result.proof);
  assert(checked.ok, checked.errors.join('；'));
  const rule = checked.trace.steps[0].step.rule;
  assert.equal(Array.isArray(rule.quotas), false);
  assert(rule.gates.some(gate => gate.witness.kind === 'clue'),
    '既有盘应覆盖明确授权线索计数见证');
  assert(rule.gates.some(gate => gate.witness.kind === 'known'),
    '既有盘应覆盖已知雷两侧见证');
  assert(rule.gates.some(gate => gate.residual.length > 1),
    '既有盘应覆盖多格独有残组的染色');
  const rendered = View.render(result.proof, checked.trace);
  assert(rendered, '视图未识别混合见证的单线索 conn-gate-quota');
  assert.equal(rendered.analysis.mode, 'gate',
    '混合见证盘不属于简洁路线边界，应继续原视图');
  assert.equal(rendered.analysis.route, null);
  const known = rule.gates.filter(gate => gate.witness.kind === 'known').length;
  const special = rule.gates.filter(gate => gate.witness.kind !== 'known').length;
  const expectedCards = 1 + special + Math.ceil(known / 3);
  const metrics = assertPaginatedCards('mixed-witness', board, checked, rendered, {
    cardCount: expectedCards,
  });
  assert(rendered.cards.length > 2, '混合见证应按真实计数见证分页成多卡');
  const pages = rendered.analysis.pages;
  assert.equal(pages.filter(page =>
    page.length === 1 && page[0].witness.kind !== 'known').length, special,
  '每个 clue/clue-clue 见证必须独占一卡');
  assert.equal(pages.filter(page =>
    page.length > 0 && page.every(gate => gate.witness.kind === 'known')).length,
  Math.ceil(known / 3), 'known 见证按每卡最多 3 个分页');
  assert(rendered.cards.some(card => card.references.clues.length > 0));
  assert(rendered.cards.some(card => card.opts.regionColors.size > 0));
  assert.doesNotMatch(rendered.text, BANNED);
  assert(rendered.text.includes('没有已知雷'));
  assert.doesNotMatch(rendered.text, /0面旗/);
  console.log(`PASS mixed-witness · ${rendered.cards.length} cards · ` +
    `known + 明确授权 clue 计数见证 + 多格残组染色 · ${formatMetrics(metrics)}`);
  return { rendered, metrics };
}

function checkKnownPagination() {
  // 这是原四 known 盘的额外未知格变体：首行 cell 0 由已知安全 `?`
  // 改为路线外未定格 `.`，因此不再满足“全部未知格恰为 A∪U”的路线边界，
  // 用于保留原 gate View 的 3+1 见证分页回归。原盘见 checkFourKnownRoute。
  const board = {
    rows: [
      '.??F.?',
      '???.?F',
      '???.4.',
      '????.?',
      '??????',
      '??????',
    ],
    conn: true,
    clues: [{ cell: 16, value: 4 }],
    evidence: [
      { kind: 'clue', cell: 16, value: 4 },
      { kind: 'conn' },
    ],
    target: { cell: 4, value: 1 },
  };
  const result = P.proveHint(publicInput(board));
  assert(result.ok, '6×6 四个 known 窄口盘默认证明失败：' + result.error);
  const proof = result.proof;
  const checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.steps.length, 1);
  const rule = checked.trace.steps[0].step.rule;
  assert.equal(rule.type, 'conn-gate-quota');
  assert.equal(Array.isArray(rule.quotas), false);
  assert.equal(rule.cap, 3);
  assert.equal(rule.gates.length, 4);
  assert(rule.gates.every(gate => gate.witness.kind === 'known'),
    '6×6 分页回归盘应由四个 known 见证组成');
  assert(rule.cap < rule.gates.length, '四窄口必须严格多于剩余三雷');

  const rendered = View.render(proof, checked.trace);
  assert(rendered, '视图未识别 6×6 四个 known 窄口的默认证明');
  assert.equal(rendered.analysis.mode, 'gate',
    '多出一个路线外未定格的四窄口盘应继续原视图');
  assert.equal(rendered.analysis.route, null);
  const metrics = assertPaginatedCards('four-known', board, checked, rendered, {
    cardCount: 3,
  });
  assert.deepEqual(rendered.analysis.pages.map(page => page.length), [3, 1],
    '四个 known 见证应分成 3+1 两张见证卡');
  assert.deepEqual(rendered.analysis.pages.map(page =>
    page.map(gate => gate.witness.kind)), [['known', 'known', 'known'], ['known']]);
  assert.equal(plain(rendered.cards[0].title), '每个窄口都至少有一颗雷');
  assert.equal(plain(rendered.cards[2].title), 'A是雷');
  assert(plain(rendered.cards[2].text).includes('前2张卡已经说明'));
  console.log(`PASS four-known pagination · 3+1 witness cards + final · ` +
    formatMetrics(metrics));
  return { rendered, metrics };
}

function checkFourKnownRoute() {
  const board = {
    rows: [
      '???F.?',
      '???.?F',
      '???.4.',
      '????.?',
      '??????',
      '??????',
    ],
    conn: true,
    clues: [{ cell: 16, value: 4 }],
    evidence: [
      { kind: 'clue', cell: 16, value: 4 },
      { kind: 'conn' },
    ],
    target: { cell: 4, value: 1 },
  };
  const result = P.proveHint(publicInput(board));
  assert(result.ok, '6×6 四蓝格路线盘默认证明失败：' + result.error);
  const proof = result.proof;
  const checked = P.verifyProof(proof);
  assert(checked.ok, checked.errors.join('；'));
  const rule = checked.trace.steps[0].step.rule;
  assert.equal(rule.type, 'conn-gate-quota');
  assert.equal(rule.cap, 3);
  assert.equal(rule.gates.length, 4);
  assert(rule.gates.every(gate => gate.witness.kind === 'known'),
    '6×6 四蓝格原盘应保留四个 known 见证');
  const rendered = View.render(proof, checked.trace);
  assert(rendered, '视图未识别 6×6 四蓝格路线盘的默认证明');
  assert.equal(rendered.analysis.mode, 'route',
    '四蓝格路线盘应由同一路线视图自动识别');
  const route = rendered.analysis.route;
  assert.equal(route.blueSize, 4);
  assert.equal(route.clueFlags, 1);
  assert.equal(route.cap, 3);
  assert.equal(rendered.cards.length, 2);
  assert.deepEqual(rendered.cards.map(card => plain(card.title)),
    ['连接雷路经过A，或走遍蓝区', 'A是雷']);
  const fullText = plain(rendered.text);
  assert(fullText.includes('或走遍蓝区'));
  assert(fullText.includes('线索 ①周围已有1面旗'));
  assert(fullText.includes('蓝区恰有3颗雷'));
  assert(fullText.includes('4个未定格'));
  assert(fullText.includes('这4个未定格不能全是雷'));
  assert(fullText.includes('所以完整走过蓝区全部格的这条路线不能全是雷'));
  assert.doesNotMatch(fullText, ROUTE_BANNED);
  const metrics = rendered.cards.map(cardMetrics);
  console.log(`PASS four-known route · 4 blue cells + 2 cards · ` +
    formatMetrics(metrics));
  return { rendered, metrics };
}

function checkMultiQuotaRejected() {
  const rows = [
    '?????????',
    '????1????',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '???1???.?',
    '?????????',
  ];
  const clues = [
    { cell: 13, value: 1 },
    { cell: 38, value: 1 },
    { cell: 41, value: 1 },
    { cell: 66, value: 1 },
  ];
  const board = {
    rows,
    conn: true,
    clues,
    evidence: [
      ...clues.map(clue => ({ kind: 'clue', ...clue })),
      { kind: 'conn' },
    ],
    target: { cell: 43, value: 1 },
  };
  const result = P.proveHint(publicInput(board));
  assert(result.ok, '多配额负例应由生产入口生成：' + result.error);
  const checked = P.verifyProof(result.proof);
  assert(checked.ok, '多配额负例应通过公共校验：' + checked.errors.join('；'));
  const rule = checked.trace.steps[0].step.rule;
  assert(Array.isArray(rule.quotas) && rule.quotas.length > 1,
    '负例确实进入多配额联合计数分支');
  assert.equal(View.render(result.proof, checked.trace), null,
    '多配额/jointQuotaCapacity 分支必须被单线索视图拒绝');
  console.log('PASS multi-quota rejection · 公共校验通过但独立单线索视图返回 null');
}

function find(ctx, initial, target, fixture, name = fixture.id) {
  assert(fixture, '必须显式传入带精确 evidence 的 fixture');
  if (ctx) {
    assert.deepEqual(ctx.rows, fixture.board.rows);
    assert.deepEqual(ctx.clues, fixture.board.clues);
    assert.deepEqual(ctx.target, fixture.board.target);
  }
  if (initial) {
    assert.deepEqual(Array.from(initial),
      Array.from(Core.parseRows(fixture.board.rows.length, fixture.board.rows, false)));
  }
  if (target) assert.deepEqual(target, fixture.board.target);
  return checkSample(name, fixture).proof.root;
}

function main() {
  const original = require('./conn-gate-single-4x4');
  const promoted = require('./conn-gate-single-promoted');
  const first = checkSample('c-gate-single-4x4', original);
  const second = checkSample('c-gate-single-promoted', promoted);
  checkMixedProductionWitnesses();
  checkKnownPagination();
  checkFourKnownRoute();
  checkMultiQuotaRejected();
  console.log('PASS conn-gate-single-view · 原盘 + 真推广 + 路线表示 + 见证分页 + 见证类型 + 多配额拒绝');
  return { first, second };
}

module.exports = {
  publicInput,
  assertInputEvidence,
  assertMathematicallyNecessary,
  checkSample,
  checkMixedProductionWitnesses,
  checkKnownPagination,
  checkFourKnownRoute,
  checkMultiQuotaRejected,
  find,
  main,
};

if (require.main === module) main();
