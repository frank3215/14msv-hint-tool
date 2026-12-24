'use strict';
const assert = require('node:assert/strict');
const P = require('../prover');
const Rules = require('../proof_rules');
const Core = require('../proof_core');
const View = require('../proof_view');
const Audit = require('../scan_proof_audit');

const board = {
  rows: ['.....', '14...', '.....', '....1', '.....'],
  clues: [{ cell: 5, value: 1 }, { cell: 6, value: 4 }],
  target: { cell: 2, value: 1 },
};

function request(b, target = b.target) {
  return {
    N: b.rows.length,
    rows: b.rows.slice(),
    evidence: b.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
    target,
  };
}

function localClueDiffProof(b, target = b.target) {
  const N = b.rows.length, facts = Core.parseRows(N, b.rows), adj = Core.buildAdj(N);
  const clues = b.clues.map(({ cell, value }) => ({ cell, value }));
  const ctx = {
    N, n: N * N, rows: b.rows, clues, adj, multi: false, liar: false, wall: false,
    conn: false, outside: false, quad: false, triple: false, domino: false, facts, target,
  };
  const step = [...Rules.createLocalRules(ctx).alternates(facts)].find(s =>
    s.rule?.type === 'clue-diff' &&
    s.conclusions.some(x => x.cell === target.cell && x.val === target.value));
  assert(step, '生产规则未给出目标格的 clue-diff 备选');
  return {
    version: 1, mode: 'direct', N, rows: b.rows.slice(), facts: Array.from(facts), clues,
    conn: false, outside: false, quad: false, triple: false, domino: false, total: null, target,
    root: { assume: null, direct: true, steps: [step] },
  };
}

function renderBoth(proof) {
  const original = View.createProofWriter, cards = [];
  View.createProofWriter = ctx => {
    const writer = original(ctx), card = writer.card;
    writer.card = spec => {
      const result = card(spec);
      cards.push(result);
      return result;
    };
    return writer;
  };
  let html, text;
  try {
    html = P.renderProofHtml(proof);
    text = P.renderProofText(proof);
  } finally {
    View.createProofWriter = original;
  }
  assert.equal(cards.length, 2, 'HTML 与文本都必须经 createProofWriter 生成同一张卡');
  assert.equal(cards[0].title, cards[1].title);
  assert.equal(cards[0].text, cards[1].text);
  assert(!/undefined|NaN|\u0001|\u0002/.test(html + text));
  return { html, text, card: cards[0] };
}

function assertReadable(input, proof) {
  assert(P.verifyProof(proof).ok, '公共校验器拒绝了代表证书');
  const rendered = renderBoth(proof);
  const audit = Audit.auditProof(input, { proof });
  assert.equal(audit.classification, 'verified-simple-candidate', audit.reason);
  assert(!audit.flags.includes('arithmetic-text'));
  return rendered;
}

function rotate90(b) {
  const N = b.rows.length;
  const map = cell => {
    const r = Math.floor(cell / N), c = cell % N;
    return c * N + (N - 1 - r);
  };
  const grid = Array(N * N);
  [...b.rows.join('')].forEach((ch, cell) => { grid[map(cell)] = ch; });
  return {
    rows: Array.from({ length: N }, (_, r) => grid.slice(r * N, r * N + N).join('')),
    clues: b.clues.map(q => ({ cell: map(q.cell), value: q.value })),
    target: { cell: map(b.target.cell), value: b.target.value },
  };
}

function find() {
  // 原盘：生产入口自己找到既有 clue-diff；这里只验证展示，不补算子。
  const input = request(board);
  const found = P.proveHint(input);
  assert(found.ok, found.error);
  assert.equal(found.proof.version, 1);
  assert.deepEqual(found.proof.root.steps.map(s => s.rule?.type), ['clue-diff']);
  const shown = assertReadable(input, found.proof);
  assert.match(shown.text, /共同区里的雷数两边相同/);
  assert.match(shown.text, /条纹区恰有 1 颗雷/);
  assert.match(shown.text, /蓝区这 3 格/);
  assert.match(shown.text, /蓝区全为雷/);
  assert.match(shown.html, /wr-token wr-shared/);
  assert.match(shown.html, /wr-token wr-blue/);

  // 不同朝向、不同尺寸与读数的同一结构仍由生产入口给出 clue-diff。
  for (const variant of [
    rotate90(board),
    { rows: ['....', '25..', '....', '....'], clues: [{ cell: 4, value: 2 }, { cell: 5, value: 5 }], target: { cell: 2, value: 1 } },
    { rows: ['F....', '25...', '.....', '....1', '.....'], clues: [{ cell: 5, value: 2 }, { cell: 6, value: 5 }], target: { cell: 2, value: 1 } },
  ]) {
    const req = request(variant);
    const result = P.proveHint(req);
    assert(result.ok, result.error);
    assert.deepEqual(result.proof.root.steps.map(s => s.rule?.type), ['clue-diff']);
    assertReadable(req, result.proof);
  }

  // 雷/空两个方向都走同一适配；当默认搜索另选更短算子时，用生产规则备选校验展示。
  const safeBoard = { rows: ['....', '11..', '....', '....'], clues: [{ cell: 4, value: 1 }, { cell: 5, value: 1 }], target: { cell: 2, value: 0 } };
  const safeInput = request(safeBoard), safeProof = localClueDiffProof(safeBoard);
  assertReadable(safeInput, safeProof).text.match(/蓝区均为空/);

  // A、B 都还有未知独有格时不适用该简化，原模板和原审计结果保留。
  const fallbackBoard = { rows: ['.1.4.', '.....', '.....', '.....', '.....'], clues: [{ cell: 1, value: 1 }, { cell: 3, value: 4 }], target: { cell: 4, value: 1 } };
  const fallbackProof = localClueDiffProof(fallbackBoard);
  assert(P.verifyProof(fallbackProof).ok);
  const fallbackText = P.renderProofText(fallbackProof);
  assert.match(fallbackText, /相减抵消/);
  assert(!/共同区里的雷数两边相同/.test(fallbackText));
  assert.equal(Audit.auditProof(request(fallbackBoard), { proof: fallbackProof }).needsHumanReview, true);
  return found.proof.root;
}

module.exports = {
  source: { rank: 1, fallback: false },
  board,
  find,
  uses: ['clue-diff'],
  maxSteps: 1,
};
