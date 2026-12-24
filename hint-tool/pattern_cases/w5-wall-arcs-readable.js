'use strict';
const assert = require('node:assert/strict');
const Core = require('../proof_core'), P = require('../prover'), View = require('../proof_view');
const Wall = require('../proof_wall_readable');

const board = {
  rows: ['....F', '..bc.', '.....', '...ba', '.....'],
  wall: true,
  clues: [{ cell: 18, value: 12 }, { cell: 19, value: 11 }],
  target: { cell: 17, value: 0 },
};

// Independent local oracle for display facts, not a source of card text.
// It reads only exact clue evidence and known states, never other board values.
function oracle(ctx, before, d) {
  const offsets = [[-1,-1],[-1,0],[-1,1],[0,1],[1,1],[1,0],[1,-1],[0,-1]];
  const ring = id => offsets.map(([dr, dc]) => {
    const r = Math.floor(id / ctx.N) + dr, c = id % ctx.N + dc;
    return r < 0 || c < 0 || r >= ctx.N || c >= ctx.N ? -1 : r * ctx.N + c;
  });
  const rings = ctx.clues.map(c => ring(c.cell));
  const variables = [...new Set(rings.flat().filter(c => c >= 0 && before[c] === -1))];
  const models = [];
  function runValue(bits) {
    if (bits.every(Boolean)) return 8;
    const cut = bits.indexOf(false), runs = [];
    let n = 0;
    for (let i = 1; i <= 8; i++) {
      if (bits[(cut + i) % 8]) n++;
      else if (n) { runs.push(n); n = 0; }
    }
    return Number(runs.sort((a, b) => a - b).join(''));
  }
  for (let m = 0; m < 2 ** variables.length; m++) {
    const mines = new Set(Array.from(before).flatMap((v, i) => v === 1 ? [i] : []));
    variables.forEach((c, i) => { if (m & 2 ** i) mines.add(c); });
    if (ctx.clues.every((clue, i) => runValue(rings[i].map(c => mines.has(c))) === clue.value))
      models.push(mines);
  }
  assert(models.length, '局部证据必须相容');
  for (const mines of models) {
    for (const g of d.groups) assert.equal(g.filter(c => mines.has(c)).length, 1);
    assert.equal(d.unique.filter(c => mines.has(c)).length, 1);
    assert(d.boundary.some(e => e.every(c => mines.has(c))));
    for (const c of d.interior) assert(!mines.has(c));
  }
}

function check(ctx, initial, target) {
  const start = Array.from(initial);
  const root = Wall.findRoot(ctx, initial, target);
  assert(root, '原型 planner 必须自行找到证书');
  assert.deepEqual(Array.from(initial), start, 'find 不可改变调用者的 before');
  const proof = { ...ctx, version: 1, mode: 'direct', facts: start, root, target };
  assert(P.verifyProof(proof).ok, '重用 wall-unit 的公共重放');
  const before = start.slice();
  for (const step of root.steps.slice(0, -1))
    step.conclusions.forEach(x => { before[x.cell] = x.val; });
  const last = root.steps.at(-1), saved = before.slice();
  const shown = Wall.render({ ...ctx, target }, before, last, { first: 5 });
  assert(shown);
  assert.equal(shown.cards.length, 4);
  assert.deepEqual(before, saved, 'render 不可修改 before');
  assert.equal(before[target.cell], -1);
  assert.equal(shown.cards[3].after[target.cell], 0);
  for (const card of shown.cards.slice(0, 3)) {
    assert.deepEqual(card.after, before, '计数组卡不能提前填最终结论');
    assert.equal(card.opts.newCells.size, 0);
  }
  assert.deepEqual([...shown.cards[3].opts.newCells].sort((a,b) => a-b),
    last.conclusions.map(x => x.cell).sort((a,b) => a-b));
  assert.deepEqual([...shown.cards[0].opts.clueBadges.keys()], [shown.witness.source.cell]);
  for (const c of shown.witness.sourceSafe) {
    assert.equal(before[c], 0);
    assert(shown.cards[0].references.singles.includes(c), '源环所有已知空格必须在图上标字母');
    assert(shown.cards[0].opts.letters.has(c));
  }
  for (const card of shown.cards) {
    for (const [c] of card.opts.letters)
      assert(card.references.singles.includes(c), '字母只标本卡点名单格');
    for (const g of [...shown.witness.groups, shown.witness.unique].filter(g => g.length > 1))
      if (g.every(c => card.opts.regionColors.has(c)))
        assert(g.every(c => card.opts.regionColors.get(c) === card.opts.regionColors.get(g[0])));
  }
  const fresh = View.createProofWriter(ctx);
  assert.equal(shown.text, fresh.text(shown.cards), '文字与 HTML 共用 card 数据');
  assert.equal(shown.html, fresh.html(ctx, shown.cards));
  assert.match(shown.text, /各有一颗雷/);
  assert.match(shown.text, /恰有最后一颗雷/);
  assert.match(shown.text, /双雷必须跨过/);
  assert.match(shown.cards[3].text, /这一雷在两端/);
  assert.match(shown.cards[3].text, /所以中间/);
  assert(!/名额|容量|算式|联立|假设|反设|若|分类|枚举|逐格对齐|[=+×÷≤≥]|undefined|NaN/.test(shown.text));
  assert(!/[\u0001\u0002]/.test(shown.text + shown.html));
  oracle(ctx, before, shown.witness);
  return { root, proof, before, last, shown };
}

function find(ctx, initial, target) {
  const result = check(ctx, initial, target), { before, last, shown } = result;
  assert.equal(shown.witness.unique.length, 3);
  assert.deepEqual(shown.witness.groups.map(g => g.length), [2, 2]);
  assert.equal(result.root.steps.length, 1);
  // An extra visible clue can change its display but never supply its number.
  const other = { ...ctx, rows: ctx.rows.map((s, r) => r === 1 ? '..88.' : s) };
  assert.deepEqual(Wall.find(other, before, target), last);
  assert.deepEqual(Wall.find({ ...ctx, total: 999 }, before, target), last);
  for (const removed of ctx.clues)
    assert.equal(Wall.inspect({ ...ctx, clues: ctx.clues.filter(c => c.cell !== removed.cell) },
      before, last), null);
  const extra = { ...ctx, evidence: [...ctx.clues.map(c => ({ kind: 'clue', ...c })),
    { kind: 'total', value: 10 }] };
  assert(Wall.inspect(extra, before, last), '授权总量可以存在，但本性质不得读取它');
  assert.equal(Wall.inspect({ ...ctx, evidence: [{ kind: 'clue', ...ctx.clues[0] }] },
    before, last), null, '选中的另一条线索必须在真实 evidence 中');
  const injected = structuredClone(last);
  injected.rule.cells.push(7);
  assert.equal(Wall.inspect(ctx, before, injected), null);
  const wrong = structuredClone(last);
  wrong.conclusions[0].val = 1;
  assert.equal(Wall.inspect(ctx, before, wrong), null);
  const prefilled = before.slice();
  prefilled[target.cell] = 0;
  assert.equal(Wall.inspect(ctx, prefilled, last), null);
  const broken = before.slice();
  broken[shown.witness.sourceSafe[0]] = -1;
  assert.equal(Wall.inspect(ctx, broken, last), null, '去掉源环空格就不能原样解释');
  for (const [cell, value] of [[19, 1], [18, 13]]) {
    const clues = ctx.clues.map(c => c.cell === cell ? { cell, value } : c);
    const rows = ctx.rows.slice();
    const row = Math.floor(cell / ctx.N), column = cell % ctx.N;
    const chars = [...rows[row]];
    chars[column] = require('../engine').clueCode(value, true);
    rows[row] = chars.join('');
    assert.equal(Wall.find({ ...ctx, rows, clues }, Core.parseRows(ctx.N, rows, true), target), null);
  }
  return production(ctx,target);
}

function production(ctx,target){
  const result=P.proveHint({N:ctx.N,rows:ctx.rows,wall:true,target,
    evidence:ctx.clues.map(c=>({kind:'clue',...c})).concat({kind:'wall'})},
    {preferences:{avoidRefutation:true,avoidCases:true,avoidArithmetic:true,avoidImplications:true,avoidAttention:true}});
  assert(result.ok,result.error);
  assert(P.verifyProof(result.proof).ok);
  assert.equal(result.proof.mode,'direct');
  const before=result.proof.facts.slice(),shown=[];
  for(const step of result.proof.root.steps){
    const card=Wall.render(result.proof,before,step);
    if(card)shown.push(card);
    for(const x of step.conclusions||[])before[x.cell]=x.val;
  }
  assert(shown.length,'默认生产证明必须实际采用可读的弧关系');
  assert.match(P.renderProofHtml(result.proof),/pwall-arcs-readable/);
  const text=P.renderProofText(result.proof);
  assert.match(text,/双雷.*跨过/);
  assert(!/名额|容量|扣减|假设|反设|分类讨论|NaN|undefined/.test(text));
  assert.equal(P.proofComplexity(result.proof).steps,4);
  return result.proof.root;
}

module.exports = { board, find, uses: ['wall-unit'], maxSteps: 1, check,production };
