'use strict';

// Focused public-entry replay for an independently wired M snapshot.
// It deliberately does not require m5-12885-r10-research.js, whose exhaustive
// 13183-configuration math check has already passed and is not rerun here.

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Certificate = require('../proof_certificate.js');
const Engine = require('../engine.js');
const GroupBounds = require('../proof_weighted_group_bounds.js');
const Prover = require('../prover.js');
const Audit = require('../scan_proof_audit.js');
const WeightedView = require('../proof_weighted_group_bounds_view.js');
const Support = require('./m-weighted-group-bounds-support.js');

const ROOT = path.join(__dirname, '..');

function cleanProof(proof) {
  const out = structuredClone(proof);
  delete out.stats;
  return out;
}

function plain(value) {
  return String(value || '').replace(/<br>/g, ' ').replace(/<[^>]*>/g, '');
}

function publicCase(name, input, proof, expected) {
  const clean = cleanProof(proof);
  const verification = Prover.verifyProof(structuredClone(clean));
  assert.equal(verification.ok, true, name + ' 公共重放');
  const trace = Certificate.verifyProof(structuredClone(clean)).trace;
  const rendered = WeightedView.render(
    structuredClone(clean), structuredClone(trace));
  const html = Prover.renderProofHtml(structuredClone(clean));
  const text = Prover.renderProofText(structuredClone(clean));
  const audit = Audit.auditProof(structuredClone(input), {
    ok: true, proof: structuredClone(clean),
  });
  assert.equal(rendered.cards.length, expected.cards, name + ' View 卡数');
  assert.equal(rendered.cards.map(card => plain(card.title)).join('|'),
    expected.titles.join('|'), name + ' 标题');
  assert.equal(html.length, expected.htmlLength, name + ' 公共 HTML 长度');
  assert.equal(text.length, expected.textLength, name + ' 公共文本长度');
  assert.equal(audit.classification, 'verified-simple-candidate',
    name + ' Audit 分类');
  assert.deepEqual(audit.unmet, [], name + ' Audit 未满足项');
  assert.equal(audit.renderedCardCount, expected.cards, name + ' Audit 卡数');
  assert.match(text, /计两次/u, name + ' 公共文本须显示双计次');
  assert.match(text, /只计一次/u, name + ' 公共文本须显示单计次');
  assert.doesNotMatch(
    text,
    /少于|达不到|仍少于|不能再|如果|若.*则|反设|反证|假设/u,
    name + ' 公共文本不得使用反设或否定假设',
  );
  for (const card of rendered.cards) {
    assert.doesNotMatch(
      plain(card.text),
      /少于|达不到|仍少于|不能再|如果|若.*则|反设|反证|假设/u,
      name + ' 卡片正文不得使用反设或否定假设',
    );
  }
  console.log(
    `PASS public-${name} · ${clean.root.steps.map(step =>
      step.op || step.rule?.type).join(' → ')} · ` +
    `${rendered.cards.length} cards · HTML ${html.length} · text ${text.length} · ` +
    `Audit ${audit.classification}`,
  );
}

function checkK2IntervalAndWeights(k2Input, k2Proof) {
  const trace = Certificate.verifyProof(structuredClone(k2Proof)).trace;
  const middle = trace.steps[1];
  const ctx = Support.contextOf(k2Input);
  const info = GroupBounds.analyzeWithPremises(
    ctx,
    {
      st: middle.before.slice(), facts: middle.facts,
      scope: 'root', version: 2,
    },
    middle.step.args, middle.premises,
  );
  assert(info);
  assert.equal(info.minGroup, 1);
  assert.equal(info.maxGroup, 2, '公开来源必须保留非退化区间上界');
  const weights = cells => cells.map(cell =>
    Engine.mineWeight(Math.floor(cell / ctx.N), cell % ctx.N, true));
  assert.deepEqual([...new Set(weights(info.group))], [2]);
  assert.deepEqual([...new Set(weights(info.rest))].sort(), [1, 2]);
  const published = middle.step.claims.map(claim => claim.prop.body.side);
  assert.deepEqual(published, ['min'],
    '该公开步骤只发布有信息的下界，未发布的上界仍由组大小给出');
  console.log(
    'PASS public-weight-range · full weight range {1,2}; k=2 middle group ' +
      'weight 2 with rest weights {1,2}; count interval 1..2 retained',
  );
}

function checkGuards() {
  for (const [name, proof] of [
    ['unsupported-wide', Support.buildUnsupportedGroupProof()],
    ['extra-source', Support.buildExtraSourceProof()],
  ]) {
    const input = name === 'unsupported-wide'
      ? Support.inputOf(Support.UNSAFE_GROUP_BOARD)
      : Support.inputOf(Support.ORIGINAL_BOARD);
    const clean = cleanProof(proof);
    const verified = Prover.verifyProof(structuredClone(clean));
    assert.equal(verified.ok, true, name + ' 数学回放应通过');
    const trace = Certificate.verifyProof(structuredClone(clean)).trace;
    for (const entry of [WeightedView.inspect, WeightedView.render]) {
      assert.throws(() => entry(structuredClone(clean), structuredClone(trace)),
        name + ' 严格 View 应拒绝');
    }
    assert.throws(() => Prover.renderProofHtml(structuredClone(clean)),
      /尚未支持的计数图卡：weighted\.group-bounds/u,
      name + ' 公共 Writer 应保守拒绝');
    const audit = Audit.auditProof(structuredClone(input), {
      ok: true, proof: structuredClone(clean),
    });
    assert.equal(audit.classification, 'unreviewed', name + ' Audit 不豁免');
    console.log(`PASS guard-${name} · math ok · strict view rejected · Audit unreviewed`);
  }
}

function checkPageWiring() {
  for (const file of ['index.html', 'index-friendly.html']) {
    const source = fs.readFileSync(path.join(ROOT, file), 'utf8');
    const mathAt = source.indexOf('proofWeightedGroupBoundsScript');
    const compositionAt = source.indexOf('proofCompositionScript');
    const viewAt = source.indexOf('proofWeightedGroupBoundsViewScript');
    const algebraAt = source.indexOf('proofAlgebraViewScript');
    assert(mathAt >= 0 && mathAt < compositionAt, file + ' 数学模块脚本顺序');
    assert(viewAt >= 0 && viewAt < algebraAt, file + ' 严格 View 脚本顺序');
    assert.match(source, /weighted\.group-bounds/, file + ' registry 就绪断言');
    for (const css of ['.pfig-caption', '.wr-violet', '.wr-blue', '.wr-orange'])
      assert(source.includes(css), file + ' 缺少共享配色 ' + css);
  }
  console.log('PASS public-pages · math before composition · view before algebra · CSS present');
}

function run() {
  Support.runAll();
  const originalInput = Support.inputOf(Support.ORIGINAL_BOARD);
  const original = Support.defaultProof(Support.ORIGINAL_BOARD);
  const k2Input = Support.inputOf(Support.K2_BOARD);
  const k2 = Support.defaultProof(Support.K2_BOARD);
  const strongInput = Support.inputOf(Support.K2_BOARD);
  const strong = Support.buildManualK2Proof();
  publicCase('original', originalInput, original.proof, {
    cards: 2,
    titles: ['蓝区恰有一颗雷', '紫区全是雷'],
    htmlLength: 5325,
    textLength: 351,
  });
  publicCase('k2', k2Input, k2.proof, {
    cards: 3,
    titles: ['蓝区恰有一颗雷', '橙区至少有一颗雷', '紫区全为空'],
    htmlLength: 12418,
    textLength: 550,
  });
  publicCase('strong-k2', strongInput, strong, {
    cards: 4,
    titles: [
      '蓝区、橙区恰有两颗雷',
      '蓝区恰有一颗雷',
      '橙区恰有一颗雷',
      '紫区全为空',
    ],
    htmlLength: 16809,
    textLength: 693,
  });
  checkK2IntervalAndWeights(k2Input, k2.proof);
  checkGuards();
  checkPageWiring();
}

module.exports = Object.freeze({ run });

if (require.main === module) run();
