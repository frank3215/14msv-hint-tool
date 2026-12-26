'use strict';
// Original total-only [C] view regression: evidence authorizes conn + total 14
// and no numeric clues. The default production entry must find the existing
// source(total) + bool.conn-single-connector-safe certificate, verify it, and
// render both public text and HTML without inventing any clue value.
const assert = require('node:assert/strict');
const P = require('../prover');
const Cert = require('../proof_certificate');
const View = require('../proof_conn_reach_group_view');

const plain = value => String(value).replace(/<[^>]*>/g, '');

function inputFrom(ctx, target) {
  return {
    N: ctx.N,
    rows: ctx.rows.slice(),
    target: { ...target },
    evidence: structuredClone(ctx.evidence),
    conn: ctx.conn,
    total: ctx.total,
  };
}

function checkNearZeroRegression() {
  const rows = ['?????', '?.???', '??1??', '???.?', '.???F'];
  const input = {
    N: 5,
    rows,
    target: { cell: 6, value: 0 },
    evidence: [{ kind: 'clue', cell: 12, value: 1 }, { kind: 'conn' }],
    conn: true,
  };
  const result = P.proveHint(structuredClone(input));
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.conn, true);
  assert.equal(proof.total, null);
  assert.deepEqual(proof.clues, [{ cell: 12, value: 1 }]);
  assert.deepEqual(proof.target, { cell: 6, value: 0 });
  assert.deepEqual(proof.rows, rows);
  assert.deepEqual(proof.root.steps.map(step => step.op || step.rule?.type),
    ['source', 'bool.conn-single-connector-safe']);
  assert.equal(proof.root.assumptions.length, 0);

  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, (checked.errors || []).join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(checked.trace.steps.length, 2);
  const publicText = P.renderProofText(structuredClone(proof), structuredClone(input));
  const publicHtml = P.renderProofHtml(structuredClone(proof), structuredClone(input));
  const rendered = View.renderTrace(proof, checked.trace);
  assert.equal(rendered.items.length, 2);
  const link = rendered.items.find(item => item.kind === 'connector');
  assert(link, 'near=0 回归应生成连接卡');
  assert.deepEqual(link.analysis.near, []);
  assert.deepEqual(link.analysis.group, [6, 18]);
  assert.deepEqual(link.analysis.blocks, [[24]]);
  assert.equal(plain(link.card.title), 'A为空');
  assert.equal(link.card.opts.letters.get(6), 'A');
  assert(link.card.opts.letters.has(24), '单格已知雷块应有单格字母');
  assert.deepEqual([...new Set(link.card.opts.regionColors.values())].sort(), ['blue'],
    'near=0 通用分支仍应登记并显示目标所在蓝区');
  assert(link.card.references.groups.some(group =>
    group.length === 2 && group[0] === 6 && group[1] === 18),
  'near=0 通用分支必须完整登记目标所在格组');

  const linkText = plain(link.card.text);
  assert.match(linkText, /暂时允许蓝区以外的未知格都能经过/);
  assert.match(linkText, /各片中的已知雷都必须接入同一片雷区/);
  assert.match(linkText, /A在该格组外没有可通行邻格/);
  assert.match(linkText, /放不下第二颗同组雷把A接进雷区/);
  assert.match(linkText, /A的邻格只有已翻开的安全格/);
  assert.match(linkText, /A不挨任何已有雷，所以A必为空/);
  assert.doesNotMatch(linkText, /如果|若|A中|除A外没有同组雷格能把A接到全部已知雷/);
  assert.match(publicText, /第 2 步：A为空/);
  assert.match(publicText, /暂时允许蓝区以外的未知格都能经过/);
  assert.match(publicHtml, /data-proof-number="2"/);
  assert.match(publicHtml, /wr-blue/);
}

function find(ctx, initial, target) {
  const input = inputFrom(ctx, target);
  const result = P.proveHint(input);
  assert(result.ok, result.error);
  const proof = result.proof;
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.conn, true);
  assert.equal(proof.total, 14);
  assert.deepEqual(proof.clues, []);
  assert.deepEqual(proof.target, target);
  assert.deepEqual(proof.rows, ctx.rows);
  assert.deepEqual(proof.facts, Array.from(initial));
  assert.deepEqual(proof.root.steps.map(step => step.op || step.rule?.type),
    ['source', 'bool.conn-single-connector-safe']);
  assert.equal(proof.root.assumptions.length, 0);
  assert(proof.root.steps.every(step => !step.children?.length));

  const checked = P.verifyProof(structuredClone(proof));
  assert(checked.ok, (checked.errors || []).join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(checked.trace.steps.length, 2);
  assert.deepEqual(Cert.directGoalSteps(checked.trace, target).map(entry => entry.index), [0, 1]);

  const publicText = P.renderProofText(structuredClone(proof), input);
  const publicHtml = P.renderProofHtml(structuredClone(proof), input);
  const rendered = View.renderTrace(proof, checked.trace);
  assert.equal(rendered.items.length, 2);
  assert.deepEqual(rendered.items.map(item => item.kind), ['count', 'connector']);
  const [count, link] = rendered.items;
  assert.equal(plain(count.card.title), '蓝区恰有一颗雷');
  assert.equal(plain(link.card.title), 'A为空');
  assert.deepEqual(count.card.after, checked.trace.steps[0].before);
  assert.deepEqual(link.card.after, checked.trace.after);
  for (const card of rendered.cards) {
    assert.equal(card.opts.letters.get(target.cell), 'A', '目标字母整篇固定为 A');
    assert.equal(card.opts.clueBadges.size, 0, '总雷数证据不得外加任何数字线索');
  }
  assert.deepEqual([...new Set(link.card.opts.regionColors.values())].sort(),
    ['blue', 'orange'], '连接卡应同时显示目标所在蓝区与已知雷放宽块');

  const linkText = plain(link.card.text);
  assert.match(linkText, /蓝区唯一的一颗雷必须挨着已有雷，才能接入雷区/);
  assert.match(linkText, /已有雷在橙区里/);
  assert.match(linkText, /A的邻格只有已翻开的安全格和同属蓝区的另外两格/);
  assert.match(linkText, /A不挨任何已有雷，所以A为空/);
  assert.doesNotMatch(linkText, /如果|若|A中|除A外没有同组雷格能把A接到全部已知雷/);
  assert(linkText.length <= 130, '结论卡正文应约 100 字');
  assert.doesNotMatch(linkText, /证明没有授权线索|名额|容量|份雷|联立|反证|分类|假设|枚举|搜索/);

  assert.match(publicText, /第 1 步：蓝区恰有一颗雷/);
  assert.match(publicText, /第 2 步：A为空/);
  assert.match(publicText, /蓝区唯一的一颗雷必须挨着已有雷/);
  assert.match(publicText, /A不挨任何已有雷，所以A为空/);
  assert.doesNotMatch(publicText, /如果|若|A中|除A外没有同组雷格能把A接到全部已知雷/);
  assert.doesNotMatch(publicText, /证明没有授权线索/);
  assert.match(publicHtml, /data-proof-number="1"/);
  assert.match(publicHtml, /data-proof-number="2"/);
  assert.match(publicHtml, /wr-blue/);
  assert.match(publicHtml, /wr-orange/);

  // The relaxed guard accepts empty clues but keeps the existing source and
  // clue-format boundary checks intact.
  const badClues = structuredClone(proof);
  badClues.clues = null;
  assert.throws(() => View.renderTrace(badClues, checked.trace), /授权线索列表无效/);
  const badClue = structuredClone(proof);
  badClue.clues = [{ cell: 0, value: 1 }];
  assert.throws(() => View.renderTrace(badClue, checked.trace), /授权线索与盘面数字不符/);
  const noTotal = structuredClone(proof);
  noTotal.total = null;
  assert.throws(() => View.renderTrace(noTotal, checked.trace), /公共完整重放失败/);
  checkNearZeroRegression();
  return proof.root;
}

module.exports = {
  id: 'normal:C:6x6/[C]6x6-14-12722@r28',
  board: {
    rows: ['FFF?10', '23?F21', '1?24F?', 'F4F5F.', '3FFF?.', 'F34F..'],
    conn: true,
    total: 14,
    clues: [],
    target: { cell: 35, value: 0 },
    evidence: [{ kind: 'conn' }, { kind: 'total', value: 14 }],
  },
  find,
  uses: ['source', 'bool.conn-single-connector-safe'],
  maxSteps: 2,
};
