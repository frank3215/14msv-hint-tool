'use strict';

const assert = require('node:assert/strict');
const P = require('../prover');
const CoverView = require('../proof_outside_neighbor_cover_view');

const plain = value => String(value).replace(/<[^>]*>/g, '');

function inputFrom(ctx, target) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: [
      ...ctx.clues.map(({ cell, value }) => ({ kind: 'clue', cell, value })),
      { kind: 'outside' },
    ],
  };
}

// Both fixtures call the same default production search. The promoted board
// must require both authorized clues; dropping either one makes the default
// production entry return a counterexample instead of a proof.
function find(ctx, initial, target) {
  const result = P.proveHint(inputFrom(ctx, target));
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.outside, true);
  assert.equal(proof.total, null, '本样例不得读取总雷数');
  assert.deepEqual(
    proof.clues.map(({ cell, value }) => ({ cell, value })).sort((a, b) => a.cell - b.cell),
    ctx.clues.map(({ cell, value }) => ({ cell, value })).sort((a, b) => a.cell - b.cell),
    '证明只能使用本轮授权的线索',
  );
  assert.deepEqual(proof.root.steps.map(step => step.op), [CoverView.OP]);
  assert.equal(proof.root.assumptions.length, 0);
  assert(proof.root.steps.every(step => !step.children?.length));

  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, (checked.errors || []).join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert(checked.trace.steps.every(entry => !entry.children?.length));
  assert.equal(checked.trace.steps.length, 1);
  const entry = checked.trace.steps[0];
  assert.equal(entry.step.op, CoverView.OP);
  assert.deepEqual(entry.step.premises.map(ref => ref.kind), ctx.clues.map(() => 'clue'));
  assert.deepEqual(entry.step.premises.map(ref => ref.cell).sort((a, b) => a - b),
    ctx.clues.map(clue => clue.cell).sort((a, b) => a - b));

  const info = CoverView.inspect(proof, entry);
  assert(info, '独立图卡检查器应接受公共重放条目');
  assert.deepEqual(info.conclusions, [{ cell: target.cell, val: 0 }]);
  assert.equal(info.after[target.cell], 0);
  const unknownOrth = info.orth.filter(cell => info.before[cell] === -1);
  assert(unknownOrth.length > 0);
  assert.deepEqual(
    [...new Set(info.premises.flatMap(item => item.covered))].sort((a, b) => a - b),
    unknownOrth.slice().sort((a, b) => a - b),
    '每个未知正交邻都必须被计数前提覆盖',
  );
  assert(info.premises.every(item => item.covered.length > 0));
  if (ctx.clues.length > 1) {
    assert.equal(info.premises.length, ctx.clues.length);
    assert(info.premises.every(item => item.covered.length === 1),
      '推广盘需要两条线索各挡一个不同方向');
    for (const omitted of ctx.clues) {
      const reduced = {
        ...ctx,
        clues: ctx.clues.filter(clue => clue !== omitted),
      };
      const alternate = P.proveHint(inputFrom(reduced, target));
      assert.equal(alternate.ok, false,
        `撤去线索 ${omitted.cell} 后，同一生产入口不应再证明目标`);
    }
  }

  const withoutOutside = structuredClone(proof);
  withoutOutside.outside = false;
  assert.throws(() => CoverView.inspect(withoutOutside, entry), /\[O\]/);
  for (let i = 0; i < entry.premises.length; i++) {
    const missing = structuredClone(entry);
    missing.premises.splice(i, 1);
    if (Array.isArray(missing.step.premises)) missing.step.premises.splice(i, 1);
    assert.throws(() => CoverView.inspect(proof, missing), /前提|方向/);
  }
  const changed = structuredClone(entry);
  changed.premises[0].fact.value += 1;
  assert.throws(() => CoverView.inspect(proof, changed), /一颗雷/);

  const built = CoverView.card(proof, entry, { number: 1 });
  assert(built, '生产证书应生成一张图卡');
  const card = built.card;
  assert.equal(plain(card.title), 'A为空');
  assert.deepEqual(Array.from(card.after), info.after);
  assert(card.opts.newCells.has(target.cell));
  assert.equal(card.opts.letters.get(target.cell), 'A', '目标格必须固定使用字母 A');
  for (const cell of unknownOrth) {
    assert(card.opts.letters.has(cell), '每个未知正交邻都必须有单格字母');
    assert(card.opts.regionColors.has(cell), '每个未知正交邻都必须落入染色格组');
  }
  for (const cell of info.safe) {
    if (!proof.clues.some(clue => clue.cell === cell))
      assert(card.opts.letters.has(cell), '已知安全的非线索邻格也应有单格字母');
  }
  assert.deepEqual(
    [...card.opts.clueBadges.keys()].sort((a, b) => a - b),
    proof.clues.map(clue => clue.cell).sort((a, b) => a - b),
  );
  for (const item of info.premises)
    for (const cell of item.remaining.cells)
      assert(card.opts.regionColors.has(cell), '计数格组中的每个未定格都必须染色');

  const text = plain(card.text);
  assert.match(text, /线索 ①/);
  assert.match(text, /内部雷没有四邻出口/);
  assert.match(text, /绿框 A为空/);
  assert.doesNotMatch(text, /名额|容量|份雷|配额|空位|雷位/);
  assert.doesNotMatch(text, /枚举|搜索|逐个尝试|假设|反设|反证|矛盾|分类|如果|若/);

  const shown = CoverView.render(proof, checked.trace, { number: 1 });
  assert.equal(shown.cards.length, 1);
  assert.deepEqual(shown.cards[0], card);
  assert.match(shown.html, /wr-blue|wr-orange|wr-violet/);
  assert.match(shown.html, /pbadge/);
  assert.match(shown.html, /class="[^"]*\btarget\b/);
  assert.match(shown.text, /绿框 A为空/);
  return proof.root;
}

module.exports = { find, inputFrom };
