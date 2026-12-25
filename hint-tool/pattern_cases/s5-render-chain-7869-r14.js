'use strict';

/*
 * Frozen S5 render regression:
 *   normal:S:5x5/[S]5x5-10-7869@r14
 *
 * The real no-options public provider finds:
 *   source -> [S] partner cover -> connected small region -> count-fill
 * The partner cover changes the board before the region atom, and the final
 * fill changes it again.  Every public card is checked against that timing.
 */

const assert = require('node:assert/strict');
const P = require('../prover.js');
const Core = require('../proof_core.js');
const View = require('../proof_connected_small_region_view.js');

const N = 5;
const ROWS = ['1FFF?', '??7F?', '.FFF?', '..4?.', '.....'];
const TARGET = { cell: 19, value: 0 };
const CLUE = { cell: 17, value: 4 };
const EVIDENCE = [{ kind: 'clue', cell: CLUE.cell, value: CLUE.value }, { kind: 'snake' }];
const OPS = [
  'source',
  'bool.domino-partner-cover-safe',
  'count.connected-small-region-empty',
  'count-fill',
];
const TITLES = ['蓝区恰有 1 颗雷', 'B为空', '蓝区全为空'];
const CARD_MAPPING = [[0], [1], [2, 3]];

function publicInput() {
  return {
    N, rows: ROWS.slice(), target: { ...TARGET },
    evidence: structuredClone(EVIDENCE), snake: true,
  };
}

function figureStates(cardHtml) {
  const states = Array(N * N).fill(undefined);
  for (const match of cardHtml.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const row = Number(match[2]) - 1, col = Number(match[3]) - 1;
    const cell = row * N + col;
    const classes = match[1].trim().split(/\s+/);
    let value;
    if (classes.some(name => ['flag', 'mine'].includes(name))) value = 1;
    else if (classes.some(name => ['known', 'q', 'safe', 'hl'].includes(name))) value = 0;
    else if (classes.includes('blank')) value = -1;
    else assert.fail('公共 HTML 含未知格子样式：' + match[1]);
    assert.equal(states[cell], undefined, '公共 HTML 重复画出同一格');
    states[cell] = value;
  }
  assert(states.every(value => value !== undefined), '公共 HTML 没有画全盘面');
  return states;
}

function assertMinimalEvidence(proof, trace) {
  assert.equal(proof.snake, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, [CLUE]);
  for (const name of ['conn', 'domino', 'outside', 'quad', 'triple', 'multi',
    'liar', 'wall', 'cross', 'e', 'p', 'cancellation'])
    assert(!proof[name], '最小证据下不得启用 ' + name);
  assert.equal(proof.root.imports.length, 0);
  assert.equal(proof.root.assumptions.length, 0);
  for (const entry of trace.steps) {
    assert.equal(entry.step.kind === 'operator' ? entry.step.children?.length || 0 : 0, 0);
    const from = entry.step.rule?.from;
    const refs = [
      ...(entry.step.premises || []),
      ...(Array.isArray(from) ? from : from ? [from] : []),
    ];
    for (const ref of refs) {
      if (ref.kind !== 'clue') continue;
      assert.equal(ref.cell, CLUE.cell);
      assert(ref.value === undefined || ref.value === CLUE.value);
    }
  }
}

let cached = null;
function find(ctx, initial, target) {
  if (cached) return cached.proof.root;
  const input = publicInput();
  assert.deepEqual(ctx.rows, input.rows);
  assert.deepEqual(ctx.clues, [CLUE]);
  assert.deepEqual(ctx.target, input.target);
  assert.deepEqual(ctx.evidence, input.evidence);
  assert.equal(ctx.snake, true);
  assert.deepEqual(Array.from(initial), Array.from(Core.parseRows(N, ROWS)));

  const supplied = structuredClone(input);
  const found = P.proveHint(supplied);
  assert.equal(found.ok, true, '无选项公共入口失败：' + found.error);
  assert.deepEqual(supplied, input, '公共入口不得扩张最小证据或修改输入');
  const proof = found.proof;
  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, checked.errors.join('；'));
  const trace = checked.trace;
  const ops = trace.steps.map(entry => entry.step.op || entry.step.rule?.type);
  assert.deepEqual(ops, OPS, '公共搜索必须走完整四步链');
  assert.deepEqual(Array.from(trace.steps[2].after), Array.from(trace.steps[1].after));
  const changed = trace.steps[3].before
    .flatMap((value, cell) => value !== trace.steps[3].after[cell] ? [cell] : []);
  assert.deepEqual(changed, [19, 23, 24]);
  assert.equal(trace.steps.at(-1).after[TARGET.cell], TARGET.value);
  assertMinimalEvidence(proof, trace);

  // The View independently verifies the proof and the exact complete trace.
  const rendered = View.render(structuredClone(proof), structuredClone(trace));
  assert(rendered, '完整链 View 必须接受已校验的完整 trace');
  assert.equal(rendered.cards.length, 3, '零上界与填格合并后实际应呈现三张卡');
  assert.deepEqual(rendered.cards.map(card => card.recordIndices), CARD_MAPPING,
    '三张卡必须依次覆盖四步，合并卡归属第 3、4 步');
  assert.deepEqual(rendered.cards.flatMap(card => card.recordIndices).slice().sort((a, b) => a - b),
    [0, 1, 2, 3], 'recordIndices 必须覆盖整条 trace');
  for (const card of rendered.cards) {
    const lastIndex = card.recordIndices.at(-1);
    assert.deepEqual(Array.from(card.after), Array.from(trace.steps[lastIndex].after),
      'View 图卡的盘面必须停在最后归属步骤之后');
  }
  assert.deepEqual(Array.from(rendered.cards[2].before), Array.from(trace.steps[2].before),
    '合并卡必须从零上界步骤之前起画');
  const badTrace = structuredClone(trace);
  badTrace.steps[2].scope = 'root/other';
  assert.throws(() => View.render(structuredClone(proof), badTrace),
    /完整 trace 不一致/, 'View 不得信任与公共重放不符的 trace');
  const lateSafe = structuredClone(trace);
  const lateCell = lateSafe.steps.at(-1).after.findIndex(value => value === -1);
  assert(lateCell >= 0, '真实盘面应保留未定格供严格时序拒绝测试');
  lateSafe.steps.at(-1).after[lateCell] = 0;
  assert.throws(() => View.render(structuredClone(proof), lateSafe),
    /完整 trace 不一致/, 'View 不得接受 supplied trace 末尾补出安全格');
  const lateMine = structuredClone(trace);
  lateMine.steps.at(-1).after[lateCell] = 1;
  assert.throws(() => View.render(structuredClone(proof), lateMine),
    /完整 trace 不一致/, 'View 不得接受 supplied trace 末尾补出雷格');
  const badProof = structuredClone(proof);
  badProof.root.steps[2].claims[0].prop.body.value = 1;
  assert.throws(() => View.render(badProof, structuredClone(trace)),
    /Certificate\.verifyProof 失败/, 'View 必须独立拒绝未通过公共重放的证明');

  // Both public renderers must consume that same complete proof.
  const text = P.renderProofText(structuredClone(proof));
  const html = P.renderProofHtml(structuredClone(proof));
  assert.equal(typeof text, 'string');
  assert.equal(typeof html, 'string');
  assert(html.length > 0);
  assert(!/尚未支持|undefined|NaN/.test(text + html));
  const lines = text.split('\n');
  assert.equal(lines[0], '定理：目标必为空。');
  assert.equal(lines.at(-1), '综上，目标必为空。');
  const cardLines = lines.slice(1, -1);
  assert.equal(cardLines.length, 3, '公共文本必须呈现合并后的三张卡');
  assert.deepEqual(cardLines.map(line => line.match(/^第 \d+ 步：([^。]+)。/)?.[1]), TITLES);
  assert(cardLines[0].includes('由线索 ①'));
  assert(cardLines[1].includes('[S]') && cardLines[1].includes('由结论 1'));
  assert(cardLines[2].includes('放不下这么多雷') && cardLines[2].includes('蓝区中没有雷') &&
    cardLines[2].includes('蓝区全为空'));

  const cardsHtml = html.split(/(?=<div data-proof-scope=)/).slice(1);
  assert.equal(cardsHtml.length, 3, '公共 HTML 必须呈现合并后的三张卡');
  assert.deepEqual([...html.matchAll(/data-proof-title="([^"]*)"/g)].map(match => match[1]), TITLES);
  for (let i = 0; i < cardsHtml.length; i++) {
    const lastIndex = rendered.cards[i].recordIndices.at(-1);
    assert.deepEqual(figureStates(cardsHtml[i]), Array.from(trace.steps[lastIndex].after),
      `第 ${i + 1} 张公共 HTML 图的盘面时序不符`);
  }
  assert.deepEqual(figureStates(cardsHtml[1]).slice(19, 25), [-1, -1, -1, 0, -1, -1],
    '搭档覆盖卡后只把第 22 格记成安全，蓝区仍为未知格');
  assert.deepEqual(figureStates(cardsHtml[2]).slice(19, 25), [0, -1, -1, 0, 0, 0],
    '合并卡在填格后把蓝区标成安全');

  cached = found;
  return found.proof.root;
}

module.exports = {
  id: 'normal:S:5x5/[S]5x5-10-7869@r14',
  board: {
    rows: ROWS.slice(), snake: true, clues: [CLUE],
    evidence: structuredClone(EVIDENCE), target: { ...TARGET },
  },
  find,
  uses: OPS,
  maxSteps: 4,
};
