'use strict';
// Original zero-premise [O] view regression: the target is an interior cell
// whose four orthogonal neighbours are all revealed safe cells. The checker
// accepts zero premises; the view must accept them too, render the public
// text/HTML, and keep the edge, open-neighbour and premise-count guards.
const assert = require('node:assert/strict');
const P = require('../prover');
const View = require('../proof_outside_neighbor_cover_view');

const plain = value => String(value).replace(/<[^>]*>/g, '');

function inputFrom(ctx, target) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: structuredClone(ctx.evidence),
    outside: true,
  };
}

function find(ctx, initial, target) {
  const input = inputFrom(ctx, target);
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.outside, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, []);
  assert.deepEqual(proof.target, target);
  assert.deepEqual(proof.rows, ctx.rows);
  assert.deepEqual(proof.facts, Array.from(initial));
  assert.deepEqual(proof.root.steps.map(step => step.op), ['bool.outside-neighbor-cover']);
  assert.equal(proof.root.assumptions.length, 0);
  assert.deepEqual(proof.root.steps[0].premises, []);
  assert(proof.root.steps.every(step => !step.children?.length));

  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, (checked.errors || []).join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(checked.trace.steps.length, 1);
  const entry = checked.trace.steps[0];
  assert.equal(entry.step.op, 'bool.outside-neighbor-cover');
  assert.deepEqual(entry.step.premises, []);
  assert.deepEqual(entry.premises, []);
  assert.deepEqual(entry.reads.map(read => read.cell).sort((a, b) => a - b), [43, 50, 52, 59]);
  assert(entry.reads.every(read => read.val === 0));

  const publicText = P.renderProofText(structuredClone(proof), input);
  const publicHtml = P.renderProofHtml(structuredClone(proof), input);
  const rendered = View.render(proof, checked.trace);
  assert.equal(rendered.cards.length, 1);
  const card = rendered.cards[0];
  assert.equal(plain(card.title), 'A为空');
  assert.deepEqual(Array.from(card.after), checked.trace.after);
  assert.equal(card.opts.letters.get(target.cell), 'A', '目标字母整篇固定为 A');
  for (const cell of [43, 50, 52, 59])
    assert(card.opts.letters.has(cell), '四邻只以单格字母标记，不读取数字值');
  assert.equal(card.opts.clueBadges.size, 0);
  assert.equal(card.opts.regionColors.size, 0);

  const text = plain(card.text);
  assert.match(text, /板内的一颗雷必须/);
  assert.match(text, /这四格全是空/);
  assert.match(text, /A在棋盘内部/);
  assert.match(text, /四邻都没有雷/);
  assert.match(text, /接不上任何正交雷路/);
  assert.match(text, /绿框 A为空/);
  assert.doesNotMatch(text, /未定的邻格|读数是|线索|这些方向没有雷/);
  assert.doesNotMatch(text, /[0-9]/);
  assert.doesNotMatch(text, /名额|容量|份雷|配额|枚举|搜索|假设|反设|反证|矛盾|分类|如果|若/);

  assert.match(publicText, /第 1 步：A为空/);
  assert.match(publicText, /这四格全是空/);
  assert.match(publicText, /A在棋盘内部/);
  assert.doesNotMatch(publicText, /未定的邻格|这些方向没有雷/);
  assert.match(publicHtml, /data-proof-number="1"/);
  assert.match(publicHtml, /proof-wiki\.html#outside-neighbor-cover/);
  assert.match(publicHtml, /pbadge/);

  // Keep the other checker/view guards: edge target, uncovered unknown
  // neighbour, and more than four premises are still rejected.
  const edgeEntry = structuredClone(entry);
  edgeEntry.step.claims[0].prop.body.cell = 0;
  assert.throws(() => View.inspect(proof, edgeEntry), /板内格/);
  const openProof = structuredClone(proof);
  openProof.rows[6] = '..2..222';
  const openEntry = structuredClone(entry);
  openEntry.before[52] = -1;
  openEntry.reads = openEntry.reads.filter(read => read.cell !== 52);
  assert.throws(() => View.inspect(openProof, openEntry), /仍有未知正交邻格/);
  const tooMany = structuredClone(entry);
  tooMany.premises = Array(5).fill(entry.premises[0]);
  assert.throws(() => View.inspect(proof, tooMany), /缺少逐项覆盖四邻的计数前提/);
  const notArray = structuredClone(entry);
  notArray.premises = null;
  assert.throws(() => View.inspect(proof, notArray), /缺少逐项覆盖四邻的计数前提/);
  return proof.root;
}

module.exports = {
  id: 'normal:O:8x8/[O]8x8-26-8554@r11',
  board: {
    rows: ['.3......', '...3....', '........', '........',
      '....FFFF', '...5F44F', '..2.?222', '...2.1..'],
    outside: true,
    clues: [],
    target: { cell: 51, value: 0 },
    evidence: [{ kind: 'outside' }],
  },
  find,
  uses: ['bool.outside-neighbor-cover'],
  maxSteps: 1,
};
