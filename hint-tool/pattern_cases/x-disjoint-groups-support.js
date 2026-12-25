'use strict';

// Shared checks for the strict [X] disjoint-group View. Every positive case
// enters the real default P.proveHint with no options, then public
// Certificate.verifyProof and the View. The View itself must re-verify through
// the complete public trace on every real entry.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const P = require('../prover');
const Core = require('../proof_core');
const Certificate = require('../proof_certificate');
const View = require('../proof_cross_disjoint_groups_view');
const CP = require('../cross_proof');

const BANNED = /假设|反证|分类|枚举|矛盾|名额|容量|联立|份雷|坐标|模型|可行解|机器得出|绿框|A中|A里面|undefined|NaN|\u0001|\u0002/;
const ARITHMETIC = /[=+≤≥−×÷]/u;
const COORDINATES = /(?:\(\s*\d+\s*[,，]\s*\d+\s*\)|第\s*\d+\s*[行列])/;
const COLOR_NAMES = {
  blue: '蓝区', orange: '橙区', violet: '紫区', mint: '青区',
  rose: '粉区', gold: '金区', indigo: '靛区', lime: '绿区',
};
const sorted = cells => Array.from(cells).sort((a, b) => a - b);
const sameCells = (a, b) => sorted(a).join(',') === sorted(b).join(',');
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, ' ')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<')
  .replace(/&gt;/g, '>')
  .replace(/&amp;/g, '&')
  .replace(/\s+/g, ' ')
  .trim();

function inputFromContext(ctx, target) {
  const reach = ctx.reach ?? 2;
  const evidence = (ctx.clues || []).map(clue => ({
    kind: 'clue',
    cell: clue.cell,
    value: clue.value,
    cross: true,
    reach,
  }));
  if (ctx.total != null) evidence.push({ kind: 'total', value: ctx.total });
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { cell: target.cell, value: target.value },
    evidence,
    cross: true,
    reach,
    ...(ctx.total != null ? { total: ctx.total } : {}),
  };
}

function inputFromBoard(board) {
  return inputFromContext({
    N: board.N || board.rows.length,
    rows: board.rows,
    clues: board.clues,
    total: board.total,
    reach: board.reach ?? 2,
  }, board.target);
}

function find(ctx, _initial, target) {
  const result = P.proveHint(inputFromContext(ctx, target));
  if (!result?.ok) return null;
  const root = result.proof?.root;
  if (root?.steps?.length !== 1 || root.steps[0]?.rule?.type !== 'x-network')
    return null;
  return structuredClone(root);
}

function defaultProof(input, label) {
  const result = P.proveHint(structuredClone(input));
  assert.equal(result.ok, true, `${label}：默认 P.proveHint 没有出证：${result.error || ''}`);
  const proof = result.proof;
  assert.equal(proof.version, 1, `${label}：实际证书应为 v1`);
  assert.equal(proof.mode, 'direct', `${label}：实际证书应为直接证明`);
  assert.equal(proof.cross, true, `${label}：实际证书缺 [X]`);
  assert.equal(proof.root.steps.length, 1, `${label}：实际证书应只有一步`);
  assert.equal(proof.root.steps[0].kind, 'derive');
  assert.equal(proof.root.steps[0].rule.type, 'x-network');
  const checked = Certificate.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, `${label}：公共校验失败：${checked.errors.join('；')}`);
  const trace = checked.trace;
  assert.equal(trace.status, 'proved');
  assert.equal(trace.scope, 'root');
  assert.equal(trace.version, 1);
  assert.equal(trace.steps.length, 1);
  assert.equal(trace.steps[0].provider, 'legacy-rules');
  assert.equal(trace.steps[0].variant, 'x-network');
  assert.equal(trace.steps[0].children.length, 0);
  assert.equal(trace.finish.type, 'goal');
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(trace.assumptions, []);
  return { result, proof, checked, trace };
}

function assertQuantityTable(rendered, label) {
  const info = rendered.analysis;
  const outside = rendered.cards[rendered.cards.length - 1];
  const expected = [];
  rendered.pages.forEach((page, pageIndex) => {
    for (const groupIndex of page.indices) {
      const group = info.groups[groupIndex];
      expected.push({
        groupIndex,
        sourceCard: rendered.cards[pageIndex].number,
        clue: group.clue.cell,
        need: group.need,
      });
    }
  });
  assert.deepEqual(outside.quantityRows, expected,
    label + '：最终数量表没有按来源卡和线索逐组列出所需雷数');
  const visibleFlags = (plain(outside.text).match(/⚑/gu) || []).length;
  assert.equal(visibleFlags, info.remaining + 1,
    label + '：最终卡的 ⚑ 数量与各组所需雷数不符');
  assert.match(outside.text, /href="proof-wiki\.html#x-quota-fill"/,
    label + '：最终卡缺少 x-quota-fill 链接');
  assert.match(plain(outside.text), /各组的雷已够全盘所需，组外格为空/,
    label + '：最终卡缺少总雷数说明链接文字');
  assert.match(plain(outside.text), /每个 ⚑ 只表示这一组要放一颗雷，不表示雷的位置/,
    label + '：最终卡没有说明 ⚑ 只表示组内所需雷数');
}

function assertVisibleCards(rendered, expected, label) {
  const { proof } = expected;
  const info = rendered.analysis;
  assert.equal(rendered.cards.length, 2, label + '：应有两张图卡');
  const [counts, outside] = rendered.cards;
  assert.deepEqual(info.groups.map(group => ({
    clue: group.clue.cell,
    value: group.clue.value,
    cells: group.cells,
    flags: group.flags,
    size: group.size,
    need: group.need,
  })), expected.groups, label + '：Engine.crossRegion 重算的组不符');
  assert.equal(info.outside.join(','), expected.outside.join(','), label + '：组外未定格不符');
  assert.equal(info.boardKnown, expected.boardKnown);
  assert.equal(info.remaining, expected.remaining);
  assert.equal(info.groups.reduce((sum, group) => sum + group.need, 0), info.remaining);
  assertQuantityTable(rendered, label);

  assert.deepEqual(sorted(counts.references.clues), expected.groups.map(group => group.clue));
  assert.deepEqual(sorted(outside.references.clues), expected.groups.map(group => group.clue));
  assert.deepEqual(sorted(counts.opts.clueBadges.keys()), expected.groups.map(group => group.clue));
  assert.deepEqual(sorted(outside.opts.clueBadges.keys()), expected.groups.map(group => group.clue));
  assert.equal(counts.opts.letters.size, 0, label + '：第一张多格组卡不应有字母');
  assert.deepEqual([...outside.opts.letters.entries()], [[proof.target.cell, 'A']],
    label + '：第二张卡只应给目标唯一字母 A');

  for (const card of rendered.cards) {
    const cardText = plain(card.title + ' ' + card.text + ' ' + (card.figureCaption || ''));
    assert(!BANNED.test(cardText), label + '：卡面含禁用词：' + cardText);
    assert(!ARITHMETIC.test(cardText), label + '：卡面要求列算式：' + cardText);
    assert(!COORDINATES.test(cardText), label + '：卡面出现坐标：' + cardText);
    assert(!/[?？]\s*$/.test(plain(card.title)), label + '：标题不能是问句');
    assert.equal(card.recordIndices.length, 1);
    assert.equal(card.recordIndices[0], 0);
  }
  for (let index = 0; index < expected.groups.length; index++) {
    const group = expected.groups[index];
    assert.equal(info.groups[index].need, group.need);
    const color = counts.opts.regionColors.get(group.cells[0]);
    assert(color, `${label}：第 ${index + 1} 组没有颜色`);
    for (const cell of group.cells) {
      assert.equal(counts.opts.letters.has(cell), false, label + '：多格组逐格加字母');
      assert.equal(counts.opts.regionColors.get(cell), color, label + '：组内颜色不一致');
      assert.equal(outside.opts.regionColors.get(cell), color, label + '：两卡颜色不一致');
    }
    assert(counts.references.groups.some(cells => sameCells(cells, group.cells)),
      label + '：第一张卡没有引用完整组');
    assert(outside.references.groups.some(cells => sameCells(cells, group.cells)),
      label + '：第二张卡没有引用完整组');
  }
  assert.equal(new Set(counts.opts.regionColors.values()).size, expected.groups.length,
    label + '：每组应使用不同颜色');
  assert.equal(counts.opts.regionColors.size,
    expected.groups.reduce((sum, group) => sum + group.size, 0));
  assert.equal((rendered.html.match(/class="pfig"/g) || []).length, 2);
  assert.match(rendered.html, /pbadge/);
  assert.match(rendered.html, /wr-blue/);
  assert.match(plain(rendered.text), /A为空/);
  assert.doesNotMatch(plain(rendered.text), /绿框/);
  assert.equal(plain(outside.title), 'A为空');
}

function assertEveryEntryVerifies(proof, trace) {
  const proofBefore = structuredClone(proof);
  const traceBefore = structuredClone(trace);
  const calls = [
    ['analyze', () => View.analyze(proof, trace)],
    ['verify', () => View.verify(proof, trace)],
    ['inspect', () => View.inspect(proof, trace)],
    ['render', () => View.render(proof, trace)],
    ['html', () => View.html(proof, trace)],
    ['text', () => View.text(proof, trace)],
  ];
  for (const [name, run] of calls) {
    const original = Certificate.verifyProof;
    let count = 0;
    Certificate.verifyProof = function (candidate) {
      count++;
      assert.notStrictEqual(candidate, proof,
        `View.${name} 把调用者原证书直接交给了公共校验器`);
      return original.call(this, candidate);
    };
    try {
      run();
    } finally {
      Certificate.verifyProof = original;
    }
    assert(count >= 1, `View.${name} 没有自行调用 Certificate.verifyProof`);
  }
  assert.deepStrictEqual(proof, proofBefore, 'View 修改了调用者的原证书');
  assert.deepStrictEqual(trace, traceBefore, 'View 修改了调用者提供的原 trace');
}

function expectViewReject(label, proof, trace, pattern) {
  const checked = View.verify(proof, trace);
  assert.equal(checked.ok, false, label + '：View.verify 应拒绝');
  if (pattern) assert.match(checked.errors.join(' '), pattern, label + '：拒绝原因不符');
  const inspected = View.inspect(proof, trace);
  assert.equal(inspected.ok, false, label + '：View.inspect 应拒绝');
  for (const [name, run] of [
    ['analyze', () => View.analyze(proof, trace)],
    ['render', () => View.render(proof, trace)],
    ['html', () => View.html(proof, trace)],
    ['text', () => View.text(proof, trace)],
  ]) {
    assert.throws(run, label + `：View.${name} 应拒绝`);
  }
}

function expectPublicValidButViewReject(label, proof, trace, pattern) {
  const publicChecked = Certificate.verifyProof(structuredClone(proof));
  assert.equal(publicChecked.ok, true,
    `${label}：该构造应仍能通过公共纯值校验，以确认拒绝来自严格原值检查：` +
    publicChecked.errors.join('；'));
  expectViewReject(label, proof, trace, pattern);
}

function makeNineGroupInput() {
  const N = 15;
  const centers = [];
  for (const row of [2, 7, 12])
    for (const col of [2, 7, 12]) centers.push(row * N + col);
  const chars = Array.from({ length: N }, () => Array(N).fill('?'));
  for (const center of centers) {
    const r = Math.floor(center / N), c = center % N;
    chars[r][c] = '1';
    const arms = [
      [r - 2, c], [r - 1, c], [r + 1, c], [r + 2, c],
      [r, c - 2], [r, c - 1], [r, c + 1], [r, c + 2],
    ];
    chars[arms[0][0]][arms[0][1]] = '.';
    chars[arms[1][0]][arms[1][1]] = '.';
  }
  chars[0][0] = '.';
  return {
    N,
    rows: chars.map(row => row.join('')),
    target: { cell: 0, value: 0 },
    cross: true,
    reach: 2,
    total: 9,
    evidence: [
      ...centers.map(cell => ({ kind: 'clue', cell, value: 1, cross: true, reach: 2 })),
      { kind: 'total', value: 9 },
    ],
    centers,
  };
}

async function main() {
  const original = require('./x-disjoint-groups-original');
  const promoted = require('./x-disjoint-groups-promoted');
  const originalInput = inputFromBoard(original.board);
  const promotedInput = inputFromBoard(promoted.board);

  const parentPath = path.resolve(__dirname, '../../../14msv-proof-scan-data/wiki-x-quota-parent-math.json');
  if (fs.existsSync(parentPath)) {
    const parent = JSON.parse(fs.readFileSync(parentPath, 'utf8'));
    assert.deepEqual(originalInput, parent.input,
      '原例 input 与父层真实 no-options 输入不一致');
    const actual = defaultProof(originalInput, '原例');
    assert.deepEqual(actual.proof.root, parent.result.proof.root,
      '原例默认生产证明的 root 与父层记录不一致');
  }

  const originalRun = defaultProof(originalInput, '原例');
  const originalExpected = {
    proof: originalRun.proof,
    groups: [
      { clue: 0, value: 2, cells: [2, 6, 12], flags: [1], size: 3, need: 1 },
      { clue: 5, value: 2, cells: [3, 11, 17], flags: [4], size: 3, need: 1 },
      { clue: 30, value: 2, cells: [18, 24, 32], flags: [31], size: 3, need: 1 },
    ],
    outside: [14],
    boardKnown: 3,
    remaining: 3,
  };
  assertEveryEntryVerifies(originalRun.proof, originalRun.trace);
  for (const engine of [
    View.render(structuredClone(originalRun.proof), structuredClone(originalRun.trace)),
    View.render(structuredClone(originalRun.proof), structuredClone(originalRun.trace), { writer: undefined }),
  ]) assertVisibleCards(engine, originalExpected, '原例');
  assert.deepEqual([...View.html(originalRun.proof, originalRun.trace).matchAll(/wr-blue/g)].length >= 1, true);
  assert.match(View.text(originalRun.proof, originalRun.trace), /蓝区恰有 1 颗雷/);

  const promotedRun = defaultProof(promotedInput, '推广');
  const promotedExpected = {
    proof: promotedRun.proof,
    groups: [
      { clue: 0, value: 2, cells: [2, 9, 18], flags: [1], size: 3, need: 1 },
      { clue: 8, value: 3, cells: [17, 26], flags: [6, 7], size: 2, need: 1 },
      { clue: 72, value: 3, cells: [54, 63, 73, 74], flags: [], size: 4, need: 3 },
      { clue: 80, value: 4, cells: [62, 71, 78], flags: [79], size: 3, need: 3 },
    ],
    outside: [40],
    boardKnown: 4,
    remaining: 8,
  };
  const promotedRendered = View.render(
    structuredClone(promotedRun.proof), structuredClone(promotedRun.trace));
  assertVisibleCards(promotedRendered, promotedExpected, '推广');
  assert.deepEqual(promotedRun.proof.root.steps[0].conclusions.map(item =>
    ({ cell: item.cell, val: item.val })).sort((a, b) => a.cell - b.cell), [
    { cell: 40, val: 0 }, { cell: 62, val: 1 }, { cell: 71, val: 1 }, { cell: 78, val: 1 },
  ]);
  assert.match(plain(promotedRendered.cards[0].title), /青区全为雷/);
  assert.match(plain(promotedRendered.cards[0].title), /紫区恰有 3 颗雷/);
  assert.match(plain(promotedRendered.text), /全盘共有 12 颗雷/);

  for (let index = 0; index < 4; index++) {
    const weakened = structuredClone(promotedInput);
    weakened.evidence.splice(index, 1);
    const result = P.proveHint(weakened);
    assert.equal(result.ok, false, `推广盘撤去第 ${index + 1} 条线索后仍由默认入口出证`);
  }
  for (const total of [11, 13]) {
    const changed = structuredClone(promotedInput);
    changed.total = total;
    changed.evidence[changed.evidence.length - 1].value = total;
    assert.equal(P.proveHint(changed).ok, false, `推广盘总雷数改为 ${total} 后仍由默认入口出证`);
  }
  {
    const changed = structuredClone(promotedInput);
    changed.rows[0] = '1' + changed.rows[0].slice(1);
    changed.evidence[0].value = 1;
    assert.equal(P.proveHint(changed).ok, false, '推广盘把一条读数改小后仍由默认入口出证');
  }

  const nineInput = makeNineGroupInput();
  const nineRun = defaultProof(nineInput, '九组边界');
  const nineRendered = View.render(
    structuredClone(nineRun.proof), structuredClone(nineRun.trace));
  assert.equal(nineRendered.analysis.groups.length, 9);
  assert.deepEqual(nineRendered.pages.map(page => page.indices.length), [4, 4, 1]);
  assert.equal(nineRendered.cards.length, Math.ceil(9 / 4) + 1);
  assert.deepEqual(nineRendered.cards.map(card =>
    new Set(card.opts.regionColors.values()).size), [4, 4, 1, 0]);
  assert.deepEqual([...nineRendered.cards[3].opts.letters.entries()], [[0, 'A']]);
  assert.equal(nineRendered.cards[3].references.clues.length, 9);
  assert.equal(nineRendered.cards[3].opts.regionColors.size, 0);
  assert.doesNotMatch(nineRendered.cards[3].text, /wr-(?:blue|orange|violet|mint)/);
  for (const label of [
    '第 1 张卡·线索 ①的组',
    '第 1 张卡·线索 ④的组',
    '第 2 张卡·线索 ⑤的组',
    '第 2 张卡·线索 ⑧的组',
    '第 3 张卡·线索 ⑨的组',
  ]) assert(plain(nineRendered.cards[3].text).includes(label),
    '九组分页最终卡没有用源卡号和线索号引用 ' + label);
  assertQuantityTable(nineRendered, '九组分页');
  assert.match(plain(nineRendered.text), /A为空/);
  assert.doesNotMatch(plain(nineRendered.text), /绿框/);
  assert.equal(plain(nineRendered.cards[3].title), 'A为空');

  {
    // Renderer boundary only: this public certificate is built directly with
    // CP.networkStep, not default P.proveHint, and is kept out of the public
    // default-proof artifact. It checks a one-cell group plus two outside cells.
    const edgeInput = {
      N: 6,
      rows: ['1F.???', '??????', '??.???', '??????', '??????', '??...2'],
      target: { cell: 14, value: 0 },
      cross: true,
      reach: 2,
      total: 3,
      evidence: [
        { kind: 'clue', cell: 0, value: 1, cross: true, reach: 2 },
        { kind: 'clue', cell: 35, value: 2, cross: true, reach: 2 },
        { kind: 'total', value: 3 },
      ],
    };
    const edgeFacts = Core.parseRows(6, edgeInput.rows, false);
    const edgeClues = edgeInput.evidence.filter(item => item.kind === 'clue')
      .map(item => ({ ...item }));
    const edgeCtx = {
      N: 6,
      n: 36,
      rows: edgeInput.rows,
      facts: edgeFacts,
      clues: edgeClues,
      adj: Core.buildAdj(6),
      cross: true,
      reach: 2,
      total: 3,
      target: edgeInput.target,
    };
    const edgeStep = CP.networkStep(edgeCtx, edgeFacts, edgeClues, true);
    assert(edgeStep);
    const edgeProof = {
      version: 1,
      mode: 'direct',
      N: 6,
      rows: edgeInput.rows.slice(),
      facts: Array.from(edgeFacts),
      clues: edgeClues.map(clue => ({
        cell: clue.cell, value: clue.value, cross: true, reach: 2,
      })),
      cross: true,
      reach: 2,
      total: 3,
      target: edgeInput.target,
      root: { assume: null, direct: true, steps: [edgeStep] },
    };
    const edgePublic = Certificate.verifyProof(structuredClone(edgeProof));
    assert.equal(edgePublic.ok, true, edgePublic.errors.join('；'));
    const edge = View.render(structuredClone(edgeProof), structuredClone(edgePublic.trace));
    assert.deepEqual(edge.analysis.groups.map(group => ({
      cells: group.cells, size: group.size, need: group.need,
    })), [
      { cells: [2], size: 1, need: 0 },
      { cells: [33, 34], size: 2, need: 2 },
    ]);
    assert.deepEqual(edge.analysis.outside, [14, 32]);
    assert.deepEqual([...edge.cards[0].opts.letters.entries()], [[2, 'B']]);
    assert.deepEqual([...edge.cards[1].opts.letters.entries()].sort((a, b) => a[0] - b[0]),
      [[2, 'B'], [14, 'A']]);
    assert.match(plain(edge.cards[0].title), /^B为空、蓝区全为雷$/);
    const outsideColor = edge.cards[1].opts.regionColors.get(14);
    assert.equal(edge.cards[1].opts.regionColors.get(32), outsideColor);
    assert.equal(COLOR_NAMES[outsideColor], '橙区');
    assert.equal(plain(edge.cards[1].title), '橙区全为空');
    assert.match(plain(edge.cards[1].text), /A在橙区内/);
    assert.equal(edge.cards[1].opts.regionColors.get(33), 'blue');
    assert.equal(edge.cards[1].opts.regionColors.get(34), 'blue');
    assertQuantityTable(edge, '单格组与多个组外格 renderer 边界');
  }

  {
    // Presentation-only multi-outside example. It uses a real default proof;
    // no certificate fields are hand-filled and the checker's math is unchanged.
    const board = structuredClone(original.board);
    const row = board.rows[2].split('');
    row[3] = '.';
    board.rows[2] = row.join('');
    const multiInput = inputFromBoard(board);
    const multiRun = defaultProof(multiInput, '多组外格呈现');
    assertEveryEntryVerifies(multiRun.proof, multiRun.trace);
    assert.deepEqual(multiRun.proof.root.steps[0].conclusions
      .map(item => ({ cell: item.cell, val: item.val }))
      .sort((a, b) => a.cell - b.cell), [
      { cell: 14, val: 0 }, { cell: 15, val: 0 },
    ]);
    const multiRendered = View.render(
      structuredClone(multiRun.proof), structuredClone(multiRun.trace));
    const counts = multiRendered.cards[0];
    const outside = multiRendered.cards[1];
    assert.equal(multiRendered.cards.length, 2);
    assert.deepEqual(multiRendered.analysis.outside, [14, 15]);
    assert.equal(plain(outside.title), '青区全为空');
    assert.match(plain(outside.text), /A在青区内/);
    assert.deepEqual([...outside.opts.letters.entries()], [[14, 'A']]);
    assert.equal(outside.opts.regionColors.get(14), 'mint');
    assert.equal(outside.opts.regionColors.get(15), 'mint');
    for (const group of multiRendered.analysis.groups) {
      const color = counts.opts.regionColors.get(group.cells[0]);
      for (const cell of group.cells)
        assert.equal(outside.opts.regionColors.get(cell), color,
          '多组外格最终卡挪动了前一组颜色');
    }
    assert.equal(outside.after[14], 0);
    assert.equal(outside.after[15], 0);
    assertQuantityTable(multiRendered, '默认多组外格呈现');
  }

  const baseProof = promotedRun.proof, baseTrace = promotedRun.trace;
  expectViewReject('缺 trace', baseProof, undefined, /trace/);
  expectViewReject('只给 steps', baseProof, { steps: baseTrace.steps }, /trace/);
  {
    const trace = structuredClone(baseTrace);
    trace.extra = 1;
    expectViewReject('trace 多顶层字段', baseProof, trace, /trace/);
  }
  {
    const trace = structuredClone(baseTrace);
    trace.extra = undefined;
    expectViewReject('trace 多 undefined 字段', baseProof, trace, /trace/);
  }
  {
    const trace = structuredClone(baseTrace);
    trace.steps[0].provider = 'forged';
    expectViewReject('trace 字段被改', baseProof, trace, /trace/);
  }
  {
    const trace = structuredClone(baseTrace);
    delete trace.steps[0].facts;
    expectViewReject('trace 少字段', baseProof, trace, /trace/);
  }
  {
    const trace = structuredClone(baseTrace);
    trace.steps.push(structuredClone(trace.steps[0]));
    expectViewReject('trace 多一步', baseProof, trace, /trace/);
  }
  {
    const trace = structuredClone(baseTrace);
    trace.assumptions = [{ kind: 'cell', cell: 40, val: 1 }];
    expectViewReject('trace 带 assumption', baseProof, trace, /trace/);
  }
  {
    const trace = structuredClone(baseTrace);
    trace.imports = [{ kind: 'prop', scope: 'root', id: 9 }];
    expectViewReject('trace 带 import', baseProof, trace, /trace/);
  }
  {
    const proof = structuredClone(baseProof);
    proof.root.imports = [];
    expectViewReject('root 带 imports 字段', proof, baseTrace);
  }
  {
    const proof = structuredClone(baseProof);
    proof.imports = [];
    expectViewReject('proof 顶层带 imports 字段', proof, baseTrace, /导入或假设/);
  }
  {
    const proof = structuredClone(baseProof);
    proof.root.assume = { kind: 'cell', cell: 40, val: 1 };
    expectViewReject('root 带反设', proof, baseTrace);
  }
  {
    const proof = structuredClone(baseProof);
    proof.root.steps[0].rule.groups[0].cells = [2, 9];
    expectViewReject('伪造 rule.groups', proof, baseTrace);
  }
  {
    const proof = structuredClone(baseProof);
    proof.root.steps[0].rule.fixed[0] = 99;
    expectViewReject('伪造 rule.fixed', proof, baseTrace);
  }
  {
    const proof = structuredClone(baseProof);
    proof.root.steps[0].rule.pins = [{ g: 0, count: 0 }];
    expectViewReject('伪造 rule.pins', proof, baseTrace);
  }
  {
    const proof = structuredClone(baseProof);
    proof.root.steps[0].rule.clues[0].value = 1;
    expectViewReject('改写线索读数', proof, baseTrace);
  }
  {
    const proof = structuredClone(baseProof);
    proof.root.steps[0].conclusions.push({ cell: 2, val: 1 });
    expectViewReject('增加无法解释的结论', proof, baseTrace);
  }
  {
    const proof = structuredClone(baseProof);
    proof.total = 13;
    proof.root.steps[0].rule.total = 13;
    expectViewReject('总雷数被改', proof, baseTrace);
  }

  const traceStrictRejections = [
    ['trace 数组普通 extra', trace => { trace.steps[0].facts.extra = 0; }],
    ['trace 数组 undefined extra', trace => { trace.steps[0].facts.extra = undefined; }],
    ['trace 数组 symbol 字段', trace => {
      trace.steps[0].facts[Symbol.for('x-disjoint-trace-extra')] = 0;
    }],
    ['trace 数组不可枚举字段', trace => {
      Object.defineProperty(trace.steps[0].facts, 'hidden', {
        value: 0, writable: true, enumerable: false, configurable: true,
      });
    }],
    ['trace 数组洞', trace => {
      trace.steps[0].facts = new Array(1);
    }],
    ['trace 已有数组下标改为不可枚举', trace => {
      Object.defineProperty(trace.steps[0].before, '0', {
        value: trace.steps[0].before[0],
        writable: true, enumerable: false, configurable: true,
      });
    }],
    ['trace 普通对象 symbol 字段', trace => {
      trace.finish[Symbol.for('x-disjoint-finish-extra')] = 0;
    }],
    ['trace 普通对象不可枚举字段', trace => {
      Object.defineProperty(trace.finish, 'hidden', {
        value: 0, writable: true, enumerable: false, configurable: true,
      });
    }],
    ['trace 访问器字段', trace => {
      Object.defineProperty(trace.finish, 'type', {
        enumerable: true, configurable: true, get: () => 'goal',
      });
    }],
    ['trace 不可写字段', trace => {
      Object.defineProperty(trace.finish, 'type', {
        value: 'goal', writable: false, enumerable: true, configurable: true,
      });
    }],
    ['trace finish 换成 Date', trace => {
      trace.finish = Object.assign(new Date(0), structuredClone(trace.finish));
    }],
    ['trace finish 换成 Map', trace => {
      trace.finish = Object.assign(new Map(), structuredClone(trace.finish));
    }],
    ['trace 空数组换成 typed array', trace => {
      trace.imports = new Uint8Array(0);
    }],
  ];
  for (const [label, mutate] of traceStrictRejections) {
    const trace = structuredClone(baseTrace);
    mutate(trace);
    expectPublicValidButViewReject(label, baseProof, trace, /trace/);
  }

  const proofStrictRejections = [
    ['proof stats 换成 Date', proof => {
      proof.stats = Object.assign(new Date(0), structuredClone(proof.stats));
    }],
    ['proof stats 换成 Map', proof => {
      proof.stats = Object.assign(new Map(), structuredClone(proof.stats));
    }],
    ['proof stats 换成 typed array', proof => {
      proof.stats = new Uint8Array(0);
    }],
    ['proof stats 含数组 extra', proof => {
      proof.stats.extra = [0];
      proof.stats.extra.note = undefined;
    }],
    ['proof stats 含数组洞', proof => {
      const holes = new Array(1);
      proof.stats.holes = holes;
    }],
    ['proof stats 含 symbol 字段', proof => {
      proof.stats[Symbol.for('x-disjoint-proof-extra')] = 0;
    }],
    ['proof stats 含不可枚举字段', proof => {
      Object.defineProperty(proof.stats, 'hidden', {
        value: 0, writable: true, enumerable: false, configurable: true,
      });
    }],
    ['proof stats 含访问器字段', proof => {
      Object.defineProperty(proof.stats, 'computed', {
        enumerable: true, configurable: true, get: () => 0,
      });
    }],
    ['proof rule.fixed 含数组 extra', proof => {
      proof.root.steps[0].rule.fixed.extra = undefined;
    }],
    ['proof rule.fixed 含 symbol 字段', proof => {
      proof.root.steps[0].rule.fixed[Symbol.for('x-disjoint-fixed-extra')] = 0;
    }],
    ['proof rule.fixed 含不可枚举字段', proof => {
      Object.defineProperty(proof.root.steps[0].rule.fixed, 'hidden', {
        value: 0, writable: true, enumerable: false, configurable: true,
      });
    }],
    ['proof 顶层字段不可写', proof => {
      Object.defineProperty(proof, 'version', {
        value: 1, writable: false, enumerable: true, configurable: true,
      });
    }],
  ];
  for (const [label, mutate] of proofStrictRejections) {
    const proof = structuredClone(baseProof);
    mutate(proof);
    expectPublicValidButViewReject(label, proof, baseTrace, /证明/);
  }

  {
    const two = structuredClone(baseProof);
    const facts = Core.parseRows(9, promotedInput.rows, false);
    const clues = promotedInput.evidence.filter(item => item.kind === 'clue')
      .map(item => ({ cell: item.cell, value: item.value, cross: true, reach: 2 }));
    const ctx = {
      N: 9,
      n: 81,
      rows: promotedInput.rows,
      facts,
      clues,
      adj: Core.buildAdj(9),
      cross: true,
      reach: 2,
      total: 12,
      target: promotedInput.target,
    };
    let state = Int8Array.from(facts);
    const first = CP.networkStep(ctx, state, clues, true, ['62,71,78']);
    assert(first);
    for (const item of first.conclusions) state[item.cell] = item.val;
    const second = CP.networkStep(ctx, state, clues, true, ['40']);
    assert(second);
    two.root.steps = [first, second];
    const publicChecked = Certificate.verifyProof(structuredClone(two));
    assert.equal(publicChecked.ok, true, '两步公共证书应通过公共校验');
    assert.equal(publicChecked.trace.steps.length, 2);
    expectViewReject('公共有效但多了一步', two, publicChecked.trace, /恰好一条/);
  }

  {
    // The withdrawn star-cluster board still has a public x-network proof,
    // but its clue-1 and clue-2 unknown crosses overlap. This View must refuse
    // to turn that shared-mask proof into disjoint-group cards.
    const overlapping = {
      N: 9,
      rows: [
        '2F..?????', '.??1?????', '.????????', '.1?.?????',
        '????????.', '???1?????', '????????.', '???.????F', '??????..2',
      ],
      clues: [
        { cell: 28, value: 1 }, { cell: 12, value: 1 }, { cell: 48, value: 1 },
        { cell: 0, value: 2 }, { cell: 80, value: 2 },
      ],
      target: { cell: 44, value: 0 },
      total: 7,
      cross: true,
      reach: 2,
    };
    const input = inputFromBoard(overlapping);
    const run = defaultProof(input, '重叠组公共证书');
    const checked = View.verify(structuredClone(run.proof), structuredClone(run.trace));
    assert.equal(checked.ok, false);
    assert.match(checked.errors.join(' '), /重叠/);
    expectViewReject('重叠组', run.proof, run.trace, /重叠/);
  }

  console.log('PASS x-disjoint-groups-support · 每卡4组；九组4卡；最终可数量表；多组外格稳定染色；严格拒绝通过');
}

module.exports = { inputFromContext, inputFromBoard, find, main };

if (require.main === module)
  main().catch(error => {
    console.error('FAIL: ' + (error?.stack || error));
    process.exitCode = 1;
  });
