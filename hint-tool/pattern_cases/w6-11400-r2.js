'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const E = require('../engine');
const Core = require('../proof_core');
const ProofView = require('../proof_view');
const P = require('../prover');
const Suite = require('./w6-11400-r2-support');
const View = Suite.View;

const original = {
  N: 6,
  rows: ['......', '......', '..j...', '.2a...', '..a...', '......'],
  wall: true,
  clues: [
    { cell: 14, value: 111 },
    { cell: 20, value: 11 },
  ],
  target: { cell: 27, value: 0 },
};

// Promotion changes the run shape, board size, clipped boundary arcs,
// public-cell pattern, and which ring contains the target.
const promoted = {
  N: 5,
  rows: ['.2...', '.....', '2....', '.....', '.....'],
  wall: true,
  clues: [
    { cell: 1, value: 2 },
    { cell: 10, value: 2 },
  ],
  target: { cell: 0, value: 0 },
};

function inputOf(board) {
  return {
    N: board.N,
    rows: board.rows.slice(),
    wall: true,
    target: { ...board.target },
    evidence: board.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
  };
}

function produced(board) {
  const result = P.proveHint(inputOf(board));
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.mode, 'direct');
  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(proof.root.steps.length, 1);
  const step = proof.root.steps[0];
  assert.equal(step.kind, 'derive');
  assert.equal(step.rule?.type, 'wall-unit');
  assert.equal(step.rule.cells.length, 2, '生产证书应列出两条墙线索');
  assert.deepEqual(
    step.rule.cells.slice().sort((a, b) => a - b),
    board.clues.map(clue => clue.cell).sort((a, b) => a - b),
  );
  assert.equal(step.conclusions.length, 1);
  assert.equal(step.conclusions[0].cell, board.target.cell);
  assert.equal(step.conclusions[0].val, board.target.value);
  assert.deepEqual(proof.clues, board.clues, '本轮只携带两条授权线索');
  return proof;
}

function badgeOf(proof, cell) {
  const index = proof.clues.findIndex(clue => clue.cell === cell);
  assert(index >= 0, '图卡引用了未授权线索');
  return String.fromCharCode(0x2460 + index);
}

function checkCardSurface(shown, proof, board, expected) {
  assert(shown, '新生产展示模块应生成排法卡');
  assert.equal(shown.production, true);
  assert.equal(shown.cards.length, 2);
  assert.equal(View.cardCount(proof, Array.from(proof.facts), proof.root.steps[0]), 2);
  const before = Array.from(proof.facts);
  const [first, second] = shown.cards;
  const d = shown.witness;

  assert.deepEqual(first.after, before, '第一卡只列完整源排法，不能提前落子');
  assert.equal(first.opts.newCells.size, 0);
  assert.deepEqual([...second.opts.newCells], [board.target.cell]);
  assert.equal(second.after[board.target.cell], board.target.value);
  assert.deepEqual(Array.from(proof.facts), before, '生成 RGB 图示不能改写证明记录的盘面状态');
  second.after.forEach((value, cell) => {
    if (cell !== board.target.cell)
      assert.equal(value, before[cell], '候选模型不能写入第二张卡的推导状态');
  });

  assert.equal(first.opts.clueBadges.get(d.anchor.cell), badgeOf(proof, d.anchor.cell));
  assert.equal(second.opts.clueBadges.get(d.anchor.cell), badgeOf(proof, d.anchor.cell));
  assert.equal(second.opts.clueBadges.get(d.receiver.cell), badgeOf(proof, d.receiver.cell));
  assert.deepEqual(second.references.clues.slice().sort((a, b) => a - b),
    board.clues.map(clue => clue.cell).sort((a, b) => a - b));
  assert(d.anchorMasks.length > 0 && d.receiverMasks.length > 0);
  assert(first.opts.regionColors.size > 0, '源排法的弧或相邻组要着色');
  assert(second.opts.regionColors.size > 0, '两环公共格要着色');
  assert(first.opts.letters.size > 0, '源排法要用字母标格');
  assert(second.opts.letters.has(board.target.cell), '默认目标格要标字母');

  assert.equal(d.kind, expected.kind);
  assert.deepEqual(d.candidates, expected.candidates);
  assert.deepEqual(d.rows.map(row => row.matches.length), expected.matchCounts);
  assert.deepEqual(d.rows.map(row => row.matches.map(match => match.cells)), expected.matches);
  assert.equal(d.allowedReceiverPatterns.length, expected.allowedPatternCount);

  // Recompute all allowed masks independently for both authorized rings.
  assert.deepEqual(d.anchorMasks,
    Suite.independentMasks(board.N, before, d.anchor));
  assert.deepEqual(d.receiverMasks,
    Suite.independentMasks(board.N, before, d.receiver));
  assert.deepEqual(
    d.receiverPatterns.flatMap(pattern => pattern.masks).sort((a, b) => a - b),
    d.receiverMasks.slice().sort((a, b) => a - b),
    '接收线索周围的每个允许掩码都必须归入同一套公共格类型',
  );

  // Every compatible source/receiver combination fixes the target to one value.
  let jointCombinations = 0;
  for (const row of d.rows) {
    for (const match of row.matches) {
      jointCombinations++;
      const stateA = d.anchorRing.includes(board.target.cell)
        ? Number(row.cells.includes(board.target.cell)) : null;
      const stateB = d.receiverRing.includes(board.target.cell)
        ? Number(match.cells.includes(board.target.cell)) : null;
      assert.equal(stateA ?? stateB, board.target.value);
    }
  }
  assert(jointCombinations > 0);

  const plainText = shown.text;
  const plainSecond = Suite.plain(second.text);
  assert.match(plainText, /线索\s*①/);
  assert.match(plainText, /线索\s*②/);
  assert.doesNotMatch(plainText,
    /名额|容量|份雷计数|份雷|配额|假设|反设|反证|分类|枚举|算式|联立|机器算出|undefined|NaN|[\u0001\u0002]/);
  assert.doesNotMatch(plainText, /[=+×÷≤≥−]/);
  assert.doesNotMatch(plainText, /[?？]/);
  assert.doesNotMatch(plainText, /接收环|从左到右|左格|右格|共有格上的雷位只有/);
  assert.match(plainText, /线索\s*②周围/);
  assert.match(Suite.plain(first.title), /^线索\s*①的雷只有这4种排法$/);
  assert.match(Suite.plain(second.title), /^绿框 [A-Z]为空$/);
  assert.equal((shown.html.match(/data-proof-number="/g) || []).length, 2);
  assert.deepEqual(d.rows.map(row => row.reason?.kind), expected.reasonKinds);

  // Card 2 must not print the shared-cell projection table. Every source row
  // instead carries its own local reason, followed by every compatible
  // complete receiver layout.
  const letterOf = cell => {
    const letter = second.opts.letters.get(cell);
    assert(letter, '第二卡正文点名的格必须有字母');
    return letter;
  };
  d.rows.forEach((row, index) => {
    const sourceLabel = `第${index + 1}种排法`;
    assert(plainSecond.includes(sourceLabel));
    assert(row.reason, '每个源排法都必须带可直接核对的本行理由');
    if (!row.matches.length) {
      assert(plainSecond.includes(`${sourceLabel}（`)
        && plainSecond.includes('行不通'), '不成立的源排法要明确排除');
      return;
    }
    assert(plainSecond.includes(row.matches.length === 1
      ? '只有1种' : `共有${row.matches.length}种`));
    for (const match of row.matches) {
      const received = match.cells.map(letterOf).join('、');
      assert(plainSecond.includes(received),
        '第二卡漏列了线索②周围相容排法：' + received);
    }
  });

  const expectedModels = d.rows.flatMap(row => row.matches.map(match =>
    [...new Set([...row.cells, ...match.cells])].sort((a, b) => a - b)));
  assert.equal(first.opts.scenarioMines, undefined, '第一卡只列源排法，不提前叠加完整模型');
  assert.deepEqual(second.opts.scenarioMines, expectedModels,
    'RGB 圆点必须逐一保留全部相容 source/receiver 模型，不能遗漏、合并或新增');
  assert.equal(second.opts.scenarioDots.labels.length, expectedModels.length);
  const comparisonBoards = [...shown.html.matchAll(
    /data-scenario-board="(\d+)" data-scenario-indices="([^"]+)"/g,
  )].map(match => [match[1], match[2]]);
  assert.deepEqual(comparisonBoards, expectedModels.length <= 3
    ? [['1', expectedModels.map((_, index) => index + 1).join(',')]]
    : [
        ['1', '1,2,3'],
        ['2', expectedModels.slice(3).map((_, index) => index + 4).join(',')],
      ], '每板至多叠红绿蓝3种，第4种必须另图');
  assert.equal((shown.html.match(/data-scenario-legend="/g) || []).length, expectedModels.length);
  second.opts.scenarioDots.labels.forEach(label =>
    assert(shown.html.includes(`>${label}</span>`), `图例漏掉方案说明：${label}`));
  const scenarioDots = [...shown.html.matchAll(
    /class="pscenario-dot" data-scenario="(\d+)" data-cell="(\d+)" data-scenario-color="(red|green|blue)"/g,
  )];
  const renderedModels = expectedModels.map(() => []);
  scenarioDots.forEach(match => {
    const scenario = Number(match[1]);
    renderedModels[scenario - 1].push(Number(match[2]));
    assert.equal(match[3], ['red', 'green', 'blue'][(scenario - 1) % 3],
      '每种方案必须按板内顺序使用红绿蓝');
  });
  assert.deepEqual(renderedModels.map(cells => cells.sort((a, b) => a - b)), expectedModels,
    '每个圆点只对应所属方案的候选雷位');
  const markedCells = new Set(scenarioDots.map(match => Number(match[2])));
  for (let cell = 0; cell < before.length; cell++)
    if (before[cell] !== -1) assert(!markedCells.has(cell), '已知安全格和已知旗不能被画成候选雷');
  assert(!markedCells.has(board.target.cell), '目标格不能显示成任何模型的候选雷');

  assert.equal(shown.text,
    Suite.render(proof, proof.facts, proof.root.steps[0]).text,
    '相同重放状态必须得到相同文字');
  return shown;
}

function checkEvidenceBoundaries(proof, board, before, step) {
  const input = inputOf(board);
  for (const mask of [0, 1, 2]) {
    const evidence = input.evidence.filter((_, index) => mask & (1 << index));
    const result = P.proveHint({ ...input, evidence });
    assert.equal(result.ok, false, '本轮两条授权线索缺一不可');
  }

  // An already-open digit elsewhere contributes only its safe board state.
  if (board.N === 6) {
    const otherRows = board.rows.map((row, r) =>
      r === 3 ? '.3a...' : r === 4 ? '..b...' : row);
    const otherProof = { ...proof, rows: otherRows.slice() };
    const replayed = P.verifyProof(otherProof);
    assert(replayed.ok, replayed.errors.join('；'));
    const shown = Suite.render(otherProof, before, step);
    assert(shown, '不读取其他数字的值时仍应可读');
    assert.equal(shown.text, Suite.render(proof, before, step).text);
  }

  assert(Suite.relation(proof, before, board.target, step));
  assert.deepEqual(View.inspect(proof, before, step), Suite.relation(
    proof, before, board.target, step));
  assert.equal(View.inspect({ ...proof, clues: [proof.clues[0]] }, before, step), null,
    '撤去接收线索后不能展示同一推理');
  const missingEvidence = {
    ...proof,
    evidence: [{ kind: 'clue', ...proof.clues[0] }],
  };
  assert.equal(View.inspect(missingEvidence, before, step), null,
    '本轮 evidence 未授权两条线索时应拒绝展示');

  const wrong = structuredClone(step);
  wrong.conclusions[0].val = 1 - wrong.conclusions[0].val;
  assert.equal(View.inspect(proof, before, wrong), null,
    '不得展示与公共结论不符的排法');
  const filled = before.slice();
  filled[board.target.cell] = board.target.value;
  assert.equal(View.inspect(proof, filled, step), null,
    '目标已落子时不能重放展示');

  const high = { ...proof, cancellation: true };
  assert.equal(View.inspect(high, before, step), null,
    '带符号变体不能按普通 [W] 排法展示');
  const signed = {
    ...proof,
    clues: proof.clues.map((clue, index) =>
      index === 0 ? { ...clue, value: -clue.value } : clue),
  };
  assert.equal(View.findPresentation(signed, before), null,
    '带符号读数不能按普通 [W] 排法展示');

  const shown = Suite.render(proof, before, step);
  const anchorRing = shown.witness.anchorRing.filter(cell => cell >= 0 && before[cell] === -1);
  const flagA = before.slice();
  flagA[anchorRing[0]] = 1;
  assert.equal(View.inspect(proof, flagA, step), null,
    '锚点环出现已知旗时返回 null');
  const receiverOnly = shown.witness.receiverRing.find(cell =>
    cell >= 0 && before[cell] === -1 && !shown.witness.anchorRing.includes(cell));
  const flagB = before.slice();
  flagB[receiverOnly] = 1;
  assert.equal(View.inspect(proof, flagB, step), null,
    '线索②周围出现已知旗时返回 null');

  assert.equal(View.findPresentation(proof, before, { pairBudget: 0 }), null,
    '未列出 pair 时遵守单列遍历预算');
  assert(View.inspect(proof, before, step),
    '证书已列出 pair 时不消耗自动遍历预算');

  if (board.N === 6) {
    // The extra authorized catalog entry has a throwing value getter. The
    // explicit step, automatic pair finder, and card writer must not touch it.
    let touched = 0;
    const extra = { cell: 19 };
    Object.defineProperty(extra, 'value', {
      enumerable: true,
      get() { touched++; throw new Error('unused clue value was read'); },
    });
    const catalogProof = { ...proof, clues: [...proof.clues, extra] };
    let totalReads = 0;
    Object.defineProperty(catalogProof, 'total', {
      enumerable: true,
      get() { totalReads++; throw new Error('total must not be read'); },
    });
    assert(View.inspect(catalogProof, before, step));
    assert(View.findPresentation(catalogProof, before, step));
    assert(View.findPresentation(catalogProof, before));
    assert(View.cards({
      proof: catalogProof, before, step, number: 1,
    }));
    assert.equal(touched, 0, '未参与的其他线索读数 getter 不能被读取');
    assert.equal(totalReads, 0, '总雷数不能被读取');
  }
}

function checkLargeLayoutsDeclined() {
  // Center clue 3 sees a 7-cell open arc after the opened corner clue: it has
  // 5 complete consecutive layouts, above the 4-layout display budget. The
  // ordinary wall-unit pair still proves cell 8 safe, so declining is purely
  // a presentation-budget boundary rather than a mathematical one.
  const large = {
    N: 3,
    rows: ['a..', '.c.', '...'],
    wall: true,
    clues: [
      { cell: 0, value: 1 },
      { cell: 4, value: 3 },
    ],
    target: { cell: 8, value: 0 },
  };
  const before = Array.from(Core.parseRows(3, large.rows, true));
  assert.equal(View.findPresentation(large, before), null);
  const localCorner = Core.wallLocal(3, before, large.clues[0]);
  const localCenter = Core.wallLocal(3, before, large.clues[1]);
  const joint = Core.wallPair(before, localCenter, localCorner);
  assert.deepEqual(Core.wallConclusions(before, joint.layouts), [{ cell: 8, val: 0 }]);
}

function checkUnsupportedReceiverReasonDeclined() {
  // The joint wall-unit certificate fixes cell 4, but the receiver reading
  // 12 mixes a single mine and a two-cell run. There is no simple isolated or
  // single-window row explanation, so the display module must decline.
  const rows = ['?..', '..?', '...'];
  const before = Array.from(Core.parseRows(3, rows, true));
  const clues = [{ cell: 0, value: 2 }, { cell: 5, value: 12 }];
  const proof = {
    N: 3,
    rows,
    wall: true,
    clues,
    target: { cell: 4, value: 1 },
    evidence: clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
  };
  const step = {
    kind: 'derive',
    rule: { type: 'wall-unit', cells: [0, 5] },
    conclusions: [{ cell: 4, val: 1 }],
  };
  const localA = Core.wallLocal(3, before, clues[0]);
  const localB = Core.wallLocal(3, before, clues[1]);
  const joint = Core.wallPair(before, localA, localB);
  assert.deepEqual(Core.wallConclusions(before, joint.layouts), step.conclusions,
    '数学校验证书仍成立，拒绝只来自缺少简单逐行说明');
  assert.equal(View.inspect(proof, before, step), null,
    '接收读数没有简单逐行理由时应返回 null');
  assert.equal(View.findPresentation(proof, before), null);
}

function checkPromotion() {
  const proof = produced(promoted);
  const before = Array.from(proof.facts);
  const step = proof.root.steps[0];
  const explicit = View.findPresentation(proof, before, step);
  const automatic = View.findPresentation(proof, before);
  assert(explicit && automatic);
  assert.deepEqual(automatic.step.rule.cells.slice().sort((a, b) => a - b), [1, 10]);
  assert.deepEqual(automatic.refs, explicit.refs);
  const shown = Suite.render(proof, before, step);
  checkCardSurface(shown, proof, promoted, {
    kind: 'window',
    candidates: [[2, 7], [7, 6], [6, 5], [5, 0]],
    matchCounts: [2, 1, 1, 0],
    matches: [
      [[11, 16], [15, 16]],
      [[6, 11]],
      [[5, 6]],
      [],
    ],
    allowedPatternCount: 3,
    reasonKinds: ['window-multiple', 'window-forced', 'window-full', 'window-impossible-single'],
  });
  assert.match(shown.text, /一段连续2格有雷/);
  assert.match(shown.text, /起点只能在弧的前4格中选定/);
  assert.doesNotMatch(shown.text, /两两分成/);
  assert.match(shown.text, /第4种排法.*行不通/);
  assert.match(shown.text, /与线索\s*②周围同时成立的完整排法共有2种/);
  assert.match(shown.text, /与线索\s*②周围同时成立的完整排法只有1种/);
  const promotedLast = Suite.plain(shown.cards[1].text);
  assert.match(promotedLast, /连续2格必须把它和相邻的一格一起放雷/);
  assert.match(promotedLast, /棋盘外/);
  assert.match(promotedLast, /这一行为空/);
  checkEvidenceBoundaries(proof, promoted, before, step);
  return shown;
}

function checkOriginal() {
  const proof = produced(original);
  const before = Array.from(proof.facts);
  const step = proof.root.steps[0];
  const explicit = View.findPresentation(proof, before, step);
  const automatic = View.findPresentation(proof, before);
  assert(explicit && automatic);
  assert.deepEqual(automatic.step.rule.cells.slice().sort((a, b) => a - b), [14, 20]);
  assert.deepEqual(automatic.refs, explicit.refs);
  assert.deepEqual(explicit.refs, { source: 14, receiver: 20 });
  assert(View.handles(step));
  assert(View.handles(proof, before, step));
  const shown = Suite.render(proof, before, step);
  checkCardSurface(shown, proof, original, {
    kind: 'paired-single',
    candidates: [[13, 8, 15], [13, 8, 21], [13, 9, 21], [7, 9, 21]],
    matchCounts: [1, 1, 1, 1],
    matches: [
      [[13, 15]],
      [[13, 21]],
      [[13, 21]],
      [[21, 25]],
    ],
    allowedPatternCount: 6,
    reasonKinds: ['isolated-full', 'isolated-full', 'isolated-full', 'isolated-forced'],
  });
  assert.match(shown.text, /两两分成3个相邻组/);
  assert.match(shown.text, /沿这条弧从一端到另一端，把格子两两分成3个相邻组/);
  assert.match(shown.text, /前一组若取了后格，后一组的前格就与它相邻/);
  assert.match(shown.text, /完整排法只有下面4种/);
  assert.match(shown.text, /与线索\s*②周围同时成立的完整排法只有1种/);
  const rows = shown.witness.rows;
  assert.deepEqual(rows.slice(0, 3).map(row => row.reason.mines), [
    [13, 15], [13, 21], [13, 21],
  ]);
  assert.deepEqual(rows[3].reason.mines, [21]);
  assert.deepEqual(rows[3].reason.blocked, [27]);
  assert.deepEqual(rows[3].reason.candidates, [25]);
  const w6Plain = Suite.plain(shown.cards[1].text);
  assert.equal((w6Plain.match(/全部2颗互不相邻的单雷，已经放满/g) || []).length, 3,
    'W6 前三行应直接说明已有两颗孤雷占满');
  const w6Last = w6Plain.slice(w6Plain.indexOf('第4种排法'));
  assert.match(w6Last, /其中F是已知单雷，与它紧挨的绿框 I也不能是雷/);
  assert.match(w6Last, /还要放1颗互不相邻的单雷/);
  assert.match(w6Last, /还能放雷的格子只有J，所以J是雷，其余格全空/);
  checkEvidenceBoundaries(proof, original, before, step);
  const fallback = Suite.render(proof, before, step, { scenarioDots: false });
  assert.equal((fallback.html.match(/data-scenario-board=/g) || []).length, 0,
    '关闭 RGB 后保留原逐行图，不生成叠色板');
  assert.equal(fallback.text, shown.text, 'RGB 开关不改变已审核的文字理由');
  assert.equal(fallback.cards.length, 2, 'RGB 开关不改变两张卡的结构');
  return shown;
}

function checkModuleDependencies() {
  const sourcePath = path.join(__dirname, '..', 'proof_wall_enumeration_view.js');
  const source = fs.readFileSync(sourcePath, 'utf8');
  const requires = [...source.matchAll(/require\(['"]([^'"]+)['"]\)/g)]
    .map(match => match[1]);
  assert.deepEqual(requires, ['./engine', './proof_core', './proof_view'],
    '生产展示模块只能依赖 E、Core、View');
  assert.equal(Suite.MAX_LAYOUTS, 4);
  assert.equal(Suite.PAIR_BUDGET, 64);
  const sandbox = {
    HintEngine: E, HintProofCore: Core, HintProofView: ProofView,
  };
  sandbox.self = sandbox;
  vm.runInNewContext(source, sandbox, { filename: sourcePath });
  assert.equal(typeof sandbox.HintWallEnumerationView?.inspect, 'function');
  assert.equal(typeof sandbox.HintWallEnumerationView?.cards, 'function');
}

// Entry used by check_pattern: default production search produces the
// certificate, public replay checks it, and the new view must accept it via
// both the certificate-listed pair and its own budgeted pair selection.
function find(ctx, _before, target) {
  const board = {
    N: ctx.N,
    rows: ctx.rows.slice(),
    wall: true,
    clues: ctx.clues.map(({ cell, value }) => ({ cell, value })),
    target: { ...target },
  };
  const proof = produced(board);
  const state = Array.from(proof.facts);
  assert(View.findPresentation(proof, state, proof.root.steps[0]));
  assert(View.findPresentation(proof, state));
  return proof.root;
}

function run() {
  checkModuleDependencies();
  const shown = checkOriginal();
  console.log('ORIGINAL\n' + shown.text + '\n');
  const promotedShown = checkPromotion();
  console.log('PROMOTED\n' + promotedShown.text + '\n');
  checkLargeLayoutsDeclined();
  checkUnsupportedReceiverReasonDeclined();
  console.log('PASS w6-11400-r2 · 原盘与推广盘均由默认 P.proveHint 自行得到 wall-unit；' +
    '公共重放、新 UMD 展示、逐行理由、pair 预算、无关 getter、缺证据与边界检查通过');
}

if (require.main === module) run();

module.exports = {
  source: {
    path: '/home/cgf/文档/GitHub/14msv-proof-scan-data/baseline-6e07c60/research-cases/6b92436c67292c59.json',
    target: 'cell=27 safe',
    evidence: ['clue14=111', 'clue20=11'],
  },
  board: original,
  promoted,
  request: inputOf,
  find,
  uses: ['wall-unit'],
  maxSteps: 1,
  run,
};
