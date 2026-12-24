'use strict';

const assert = require('node:assert/strict');
const P = require('../prover');
const Cert = require('../proof_certificate');
const View = require('../proof_view');

// O5-10620-r15 的独立研究样例。
// 父代理修复默认排序和正向卡文后，直接验证默认生产入口及公共 writer。
function renderBoth(proof) {
  const original = View.createProofWriter, cards = [];
  View.createProofWriter = ctx => {
    const writer = original(ctx), card = writer.card;
    writer.card = spec => {
      const result = card(spec);
      cards.push({ result, before: spec.before.slice(), conclusions: spec.conclusions });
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
  assert.equal(cards.length, 2, 'HTML 与文本都应通过公共 writer 生成同一张卡');
  assert.equal(cards[0].result.title, cards[1].result.title);
  assert.equal(cards[0].result.text, cards[1].result.text);
  assert(!/undefined|NaN|\u0001|\u0002/.test(html + text));
  return { html, text, cards };
}

function find(ctx, st, target) {
  const input = {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: [
      ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      { kind: 'outside' },
    ],
  };
  const result = P.proveHint(input);
  assert(result.ok, result.error);

  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.outside, true);
  assert.equal(proof.total, null, '不得读取总雷数');
  assert.deepEqual(proof.clues, [{ cell: 16, value: 4 }], '不得引入其他数字线索');
  assert.deepEqual(proof.facts, Array.from(st));

  const checked = P.verifyProof(JSON.parse(JSON.stringify(proof)));
  assert(checked.ok, checked.errors.join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => entry.children.length === 0));

  const used = Cert.directGoalSteps(checked.trace, target);
  assert.equal(used.length, 1);
  const step = used[0].step;
  assert.equal(step.kind, 'operator');
  assert.equal(step.op, 'bool.outside-corner-quota');
  assert.deepEqual(
    step.premises.map(ref => ({ kind: ref.kind, cell: ref.cell })),
    [{ kind: 'clue', cell: 16 }],
  );
  assert.deepEqual(
    step.claims.map(({ prop }) => prop.body),
    [{ cell: 20, val: 1 }],
  );
  assert.deepEqual(step.args, { pair: [21, 20], edge: [16, 15], val: 0 });

  // 核对证书实际采用的共边方块与计数组，不补线索或手填证明。
  const { pair: [a, b], edge: [h, k] } = step.args;
  const adjacent = (x, y) =>
    Math.abs(Math.floor(x / ctx.N) - Math.floor(y / ctx.N)) +
      Math.abs(x % ctx.N - y % ctx.N) === 1;
  assert.equal(new Set([a, b, h, k]).size, 4);
  assert(adjacent(h, k) && adjacent(h, a) && adjacent(k, b) && adjacent(a, b));
  assert.equal(st[h], 0);
  assert.equal(st[k], 1);
  assert.equal(st[a], -1);
  assert.equal(st[b], -1);
  assert.deepEqual(used[0].refs, [{ kind: 'clue', cell: 16 }]);
  assert.deepEqual(used[0].premises[0].fact, {
    cells: [20, 21, 22], side: 'exact', value: 2,
  });
  assert.deepEqual(
    used[0].reads.slice().sort((x, y) => x.cell - y.cell),
    [10, 11, 12, 15, 16, 17].map(cell => ({ cell, val: st[cell] })),
    '读取链只能使用线索周围及该方块的已知雷/安全状态',
  );

  const shown = renderBoth(proof);
  for (const { result: card, before, conclusions } of shown.cards) {
    assert.deepEqual(before, Array.from(st));
    assert.deepEqual(conclusions, [{ cell: 20, val: 1 }]);
    assert.deepEqual(card.references.clues, [16]);
    assert.deepEqual([...card.opts.useCells], [16]);
    assert.deepEqual([...card.opts.clueBadges], [[16, '①']]);
    assert.deepEqual(card.references.groups, [[20, 21, 22], [22]]);
    assert.deepEqual(new Set(card.references.singles), new Set([20, 16, 15, 21, 22]));
    assert.deepEqual([...card.opts.regionColors], [
      [20, 'blue'], [21, 'blue'], [22, 'blue'],
    ]);
    assert.deepEqual([...card.opts.newCells], [20]);
    const title = card.title.replace(/<[^>]*>/g, '');
    assert.equal(title, `绿框 ${card.opts.letters.get(target.cell)}有雷`);
    assert.match(card.text, /proof-wiki\.html#outside-checkerboard/);
  }
  assert.match(shown.html, /wr-token wr-blue/);
  assert.match(shown.text, /由线索 ①，蓝区恰有 2 颗雷/);
  assert.match(shown.text, /所以这两格中至少有一个雷/);
  assert.match(shown.text, /雷必然带出绿框 .*里的雷/);
  assert.doesNotMatch(shown.text,
    /假设|反设|反证|矛盾|分类|枚举|若|如果|名额|容量|空位|雷位|联立|总雷|坐标|cell|[=+−]/);
  assert.deepEqual([...shown.text.matchAll(/线索\s*([①-⑳])/g)].map(m => m[1]), ['①']);

  console.log('PASS O5-10620-r15 默认入口、公共回放、几何读取链与正向图卡');
  return proof.root;
}

module.exports = {
  source: {
    rank: 1,
    fallback: false,
    note: '22cace3706a13e4d.json：target=20 雷，最小证据只有 clue 16=4 与 [O]',
  },
  board: {
    rows: [
      '22?FF',
      'FF23.',
      'F411.',
      'F4?22',
      '.....',
    ],
    outside: true,
    clues: [{ cell: 16, value: 4 }],
    target: { cell: 20, value: 1 },
  },
  find,
  uses: ['bool.outside-corner-quota'],
  maxSteps: 1,
};
