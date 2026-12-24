'use strict';
const assert = require('node:assert/strict');
const P = require('../prover');
const Cert = require('../proof_certificate');
const View = require('../proof_view');

const original = {
  rows: [
    '1FF..',
    '14F..',
    '24F..',
    'FF3.1',
    '.....',
  ],
  conn: true,
  clues: [{ cell: 17, value: 3 }],
  target: { cell: 23, value: 0 },
};

function request(board) {
  const evidence = board.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value }));
  if (board.conn) evidence.push({ kind: 'conn' });
  return {
    N: board.rows.length,
    rows: board.rows.slice(),
    evidence,
    target: { ...board.target },
  };
}

function proveChecked(board, label) {
  const input = request(board);
  const result = P.proveHint(input);
  assert(result.ok, `${label}默认入口未找到证明：${result.error}`);
  assert.equal(result.proof.mode, 'direct', `${label}必须直接证明目标`);
  assert.equal(result.proof.root.direct, true);
  assert.deepEqual(result.proof.root.assumptions, [], `${label}不得引入目标假设`);
  assert(result.proof.root.steps.every(step => !step.children?.length), `${label}不得分类讨论`);
  assert.deepEqual(result.proof.clues, board.clues, `${label}只读显式线索证据的读数`);

  const checked = P.verifyProof(result.proof);
  assert(checked.ok, `${label}公共重放失败：${checked.errors.join('；')}`);
  const used = Cert.directGoalSteps(checked.trace, board.target);
  assert.deepEqual(
    used.map(entry => entry.step.op || entry.step.rule?.type),
    ['source', 'count.conn-separator', 'remainder'],
    `${label}目标依赖链必须实际经过既有三原子`
  );
  return { result, used };
}

function checkOriginal(ctx) {
  const board = {
    rows: ctx.rows,
    conn: ctx.conn,
    clues: ctx.clues,
    target: ctx.target,
  };
  const { result, used } = proveChecked(board, '原盘');
  assert.deepEqual(result.proof.clues, [{ cell: 17, value: 3 }]);
  assert.deepEqual(used[0].step.bound, {
    cells: [13, 18, 21, 22, 23],
    side: 'exact',
    value: 1,
  });
  assert.deepEqual(used[1].step.claims[0].prop.body, {
    cells: [13, 18, 21, 22],
    side: 'min',
    value: 1,
  });
  assert.deepEqual(used[2].step.bound, {
    cells: [23],
    side: 'max',
    value: 0,
  });

  const cards = [];
  const makeWriter = View.createProofWriter;
  View.createProofWriter = ctx => {
    const writer = makeWriter(ctx);
    const makeCard = writer.card;
    writer.card = spec => {
      const card = makeCard(spec);
      cards.push(card);
      return card;
    };
    return writer;
  };
  let text;
  try {
    text = P.renderProofText(result.proof);
  } finally {
    View.createProofWriter = makeWriter;
  }
  assert.equal(cards.length, 3, '原盘应写出三张结论卡');
  assert(cards.every(card => card.references.clues.every(cell => cell === 17)),
    '所有图卡只能引用线索 17');
  assert(!/假设|反证|分类讨论|名额|容量|份雷计数/.test(text),
    '正文不得出现反设、分类或抽象配额术语');
  return result.proof.root;
}

function checkPromotion() {
  const promoted = {
    rows: [
      '0000',
      '00F0',
      '002.',
      '00..',
    ],
    conn: true,
    clues: [{ cell: 10, value: 2 }],
    target: { cell: 15, value: 0 },
  };
  const { used } = proveChecked(promoted, '推广盘');
  assert.deepEqual(used[0].step.bound, {
    cells: [11, 14, 15],
    side: 'exact',
    value: 1,
  });
  assert.deepEqual(used[1].step.claims[0].prop.body, {
    cells: [11],
    side: 'min',
    value: 1,
  });
  assert.deepEqual(used[2].step.bound, {
    cells: [14, 15],
    side: 'max',
    value: 0,
  });
}

function find(ctx) {
  const root = checkOriginal(ctx);
  checkPromotion();
  return root;
}

module.exports = {
  board: original,
  find,
  uses: ['source', 'count.conn-separator', 'remainder'],
  maxSteps: 3,
  reject: {
    op: 'count.conn-separator',
    change: board => { board.conn = false; },
  },
};
