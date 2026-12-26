'use strict';
// Default-entry regression for the [T] + [R] non-direct gap:
// original frozen input + a genuinely changed promoted board, both proved by
// the same production entry and replayed by the public verifier.  Removing a
// key premise must reject both the certificate step and the default search.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const P = require('./prover');
const Core = require('./proof_core');
const Certificate = require('./proof_certificate');
const Audit = require('./scan_proof_audit');
const Count = require('./count_bounds_core');
const AlgebraView = require('./proof_algebra_view');
const Support = require('./pattern_cases/basic-next-t-nondirect-support');

const INPUT_PATH = '/home/cgf/文档/GitHub/14msv-proof-scan-data/dsh-dispatch-first-wave-candidates-20261225-164233-2642984-current/inputs/fw28-T-s8-nondirect-3cf0e636.proverInput.json';
const INPUT_SHA = '39e505af669f11296ed3f3177bd1cc05599c77e490c415fa5eceff9280c35546';
const EVIDENCE_SHA = '9356355996fe36fcad8f0325df62c056be1f1eda7f5477cb33896bf612949bd9';
const ROWS_SHA = '3f612086629c90a0d75fe100007112420d73b2e3f6737a552fe7ff8adf70a8fa';
const BANNED = /反证|反设|假设|如果|若|矛盾|分类|枚举|名额|容量|份雷|联立|可行解|undefined|NaN|\u0001|\u0002/;
const FORMULA = /[+≤=]/;
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const plain = value => String(value)
  .replace(/<br\s*\/?>/gi, '\n')
  .replace(/<[^>]*>/g, '')
  .replace(/&lt;/g, '<')
  .replace(/&gt;/g, '>')
  .replace(/&amp;/g, '&');

function checkFrozenInput() {
  const text = fs.readFileSync(INPUT_PATH, 'utf8');
  assert.equal(sha256(text), INPUT_SHA, '冻结 input 文件哈希不符');
  const input = JSON.parse(text);
  assert.equal(sha256(JSON.stringify(input.evidence)), EVIDENCE_SHA, '最小 evidence 哈希不符');
  assert.equal(sha256(JSON.stringify(input.rows)), ROWS_SHA, 'rows 哈希不符');
  assert.deepEqual(input.target, { cell: 39, value: 1 });
  assert.deepEqual(input.evidence, [{ kind: 'triple' }, { kind: 'total', value: 26 }]);
  assert.equal(input.N, 8);
  assert.equal(input.triple, true);
  assert.equal(input.total, 26);
  return input;
}

function checkDirectProof(input, label) {
  const before = JSON.stringify(input);
  const result = P.proveHint(structuredClone(input));
  assert.equal(JSON.stringify(input), before, label + '：默认入口不得修改输入');
  assert.equal(result.ok, true, label + '：默认 P.proveHint 未出证：' + (result.error || ''));
  const proof = result.proof;
  assert.equal(proof.version, 1);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.root.direct, true);
  assert.equal(proof.root.assume, null);
  assert.equal(proof.root.steps.length, 1);
  const step = proof.root.steps[0];
  assert.equal(step.kind, 'derive');
  assert.equal(step.rule.type, 'total-triple-capacity');
  assert.deepEqual(step.conclusions, [{ cell: input.target.cell, val: 1 }]);
  assert.deepEqual(proof.target, input.target);
  assert.deepEqual(proof.rows, input.rows);
  assert.deepEqual(proof.facts, Array.from(Core.parseRows(input.N, input.rows, false)));
  assert.deepEqual(proof.clues, [], label + '：不得加入数字线索');
  assert.equal(proof.triple, true);
  assert.equal(proof.total, input.total);
  const checked = P.verifyProof(structuredClone(proof));
  assert.equal(checked.ok, true, label + '：公共 verifyProof 失败：' + (checked.errors || []).join('；'));
  assert.equal(checked.trace.assumptions.length, 0);
  assert.equal(checked.trace.steps.length, 1);
  assert.equal(checked.trace.steps[0].children?.length || 0, 0);
  assert.deepEqual(Certificate.directGoalSteps(checked.trace, input.target).map(entry => entry.index), [0]);
  assert.deepEqual(P.proofComplexity(proof), { steps: 2, branches: 0 });
  const text = P.renderProofText(structuredClone(proof));
  const html = P.renderProofHtml(structuredClone(proof));
  assert(html.length > 0, label + '：公共 HTML 为空');
  const body = plain(text).split('\n').filter(line => !/^定理/.test(line.trim())).join('\n');
  assert(!BANNED.test(body), label + '：直接证明含反证/分类/容量套话：' + body);
  assert(!FORMULA.test(body), label + '：直接证明正文出现算式符号：' + body);
  const htmlPlain = plain(html);
  assert(htmlPlain.includes('组外未知格全是雷'), label + '：HTML 应使用同一空位模板正文');
  assert(!/至多有 \d+ 颗雷/.test(htmlPlain), label + '：HTML 不应回到容量上界累加');
  assert(html.includes('ptriple-line'), label + '：第一张图应画出三连线');
  assert(!/undefined|NaN/.test(text + html), label + '：公共输出含 undefined/NaN');
  const audit = Audit.auditProof(input, result);
  assert.equal(audit.verified, true, label + '：审计未验证');
  assert.deepEqual(audit.unmet, [], label + '：偏好未满足：' + audit.unmet.join(','));
  assert(audit.flags.includes('mode-direct'));
  for (const flag of ['mode-refutation', 'root-refutation', 'assumptions-traversed',
    'text-refutation-detected', 'arithmetic-text', 'definite-reject'])
    assert(!audit.flags.includes(flag), label + '：审计出现拒绝标记 ' + flag);
  assert.equal(audit.renderedCardCount, 2, label + '：应为两张直接卡');
  assert(audit.usedOperators.includes('total-triple-capacity'));
  console.log('INFO ' + label + ' · ' + proof.root.steps[0].rule.type +
    ' · 2卡0分支 · audit=' + audit.classification + ' · unmet=[]');
  return { proof, audit, text };
}

function ruleSummary(proof) {
  const rule = proof.root.steps[0].rule;
  const caps = rule.caps;
  const sum = caps.find(step => step.rule?.type === 'sum');
  const sources = caps.filter(step => step.rule?.type === 'source');
  const capacityRefs = sum ? sum.rule.from.filter(ref => ref.kind === 'capacity') : [];
  const bound = rule.from.kind === 'bound'
    ? caps.find(step => step.id === rule.from.id)?.bound : null;
  return {
    sourceValues: sources.map(step => step.bound.value).sort((a, b) => a - b),
    sourceCellCounts: sources.map(step => step.bound.cells.length).sort((a, b) => a - b),
    capacityGroupSizes: capacityRefs.map(ref => ref.cells.length).sort((a, b) => a - b),
    capacity: bound?.value ?? null,
    boundCells: bound?.cells.length ?? null,
  };
}

function checkOriginal(input) {
  const { proof, text } = checkDirectProof(input, '原例');
  assert.match(text, /盘面已有 18 颗雷/);
  assert.match(text, /还需 8 颗雷/);
  assert.match(text, /只有 3 个空格/);
  assert.match(text, /三组三连各至少有一格空/);
  assert.match(text, /不确定是哪一格/);
  assert.match(text, /组外未知格全是雷/);
  assert.match(text, /绿框必为雷/);
  assert(!/容量|名额|份雷|至多有 7 颗雷/.test(text),
    '原例正文不应再出现容量上界累加：' + text);
  const summary = ruleSummary(proof);
  assert.deepEqual(summary.sourceValues, [1, 1, 2]);
  assert.deepEqual(summary.capacityGroupSizes, [3]);
  assert.equal(summary.capacity, 7);
  assert.equal(summary.boundCells, 10);
  assert.equal(proof.target.cell, 39);
  assert.equal(proof.target.value, 1);

  // Authorization boundary: opened numbers are safe facts only.  Replacing
  // every digit by '?' preserves facts and must produce the same certificate
  // without ever reading any numeric clue value.
  const safeOnly = structuredClone(input);
  safeOnly.rows = input.rows.map(row => row.replace(/[0-9]/g, '?'));
  const safeResult = P.proveHint(structuredClone(safeOnly));
  assert.equal(safeResult.ok, true, '仅安全格盘面默认入口失败：' + safeResult.error);
  assert.equal(safeResult.proof.mode, 'direct');
  assert.equal(safeResult.proof.root.steps[0].rule.type, 'total-triple-capacity');
  assert.deepEqual(safeResult.proof.root.steps[0].rule, proof.root.steps[0].rule,
    '数字线索值不得参与目标推导');
  assert(P.verifyProof(structuredClone(safeResult.proof)).ok);
  return { proof, input };
}

function checkPromoted() {
  const board = Support.PROMOTED_BOARD;
  const input = {
    N: board.rows.length,
    rows: board.rows.slice(),
    target: { ...board.target },
    evidence: structuredClone(board.evidence),
    triple: true,
    total: board.total,
  };
  const { proof, text } = checkDirectProof(input, '真推广');
  assert.match(text, /盘面已有 0 颗雷/);
  assert.match(text, /还需 7 颗雷/);
  assert.match(text, /只有 3 个空格/);
  assert.match(text, /三组三连各至少有一格空/);
  assert.match(text, /不确定是哪一格/);
  assert.match(text, /组外未知格全是雷/);
  assert.match(text, /绿框必为雷/);
  assert(!/容量|名额|份雷|至多有 6 颗雷/.test(text),
    '推广例正文不应再出现容量上界累加：' + text);
  const summary = ruleSummary(proof);
  assert.deepEqual(summary.sourceValues, [2, 2, 2]);
  assert.deepEqual(summary.capacityGroupSizes, []);
  assert.equal(summary.capacity, 6);
  assert.equal(summary.boundCells, 9);
  assert.equal(input.N, 6);
  assert.equal(input.total, 7);
  assert.equal(proof.target.cell, 5);
  return { proof, input, summary };
}

function checkRejections(original, originalProof, promoted, promotedProof) {
  const originalStep = originalProof.root.steps[0];
  const promotedStep = promotedProof.root.steps[0];
  Support.assertOperatorRejects(Support.ORIGINAL_BOARD, originalStep,
    board => { board.total = 25; board.evidence = [{ kind: 'triple' }, { kind: 'total', value: 25 }]; },
    '原例总雷数 26→25（剩余 7 不再超过上界 7）');
  Support.assertOperatorRejects(Support.ORIGINAL_BOARD, originalStep,
    board => { board.triple = false; board.evidence = [{ kind: 'total', value: 26 }]; },
    '原例移除 [T] 无三连');
  Support.assertOperatorRejects(Support.ORIGINAL_BOARD, originalStep,
    board => { board.rows = board.rows.slice(); board.rows[5] = 'FF3???F?'; },
    '原例移除三连中的旗 45');
  Support.assertOperatorRejects(Support.PROMOTED_BOARD, promotedStep,
    board => { board.total = 6; board.evidence = [{ kind: 'triple' }, { kind: 'total', value: 6 }]; },
    '推广例总雷数 7→6（剩余 6 不再超过上界 6）');
  Support.assertOperatorRejects(Support.PROMOTED_BOARD, promotedStep,
    board => { board.triple = false; board.evidence = [{ kind: 'total', value: 7 }]; },
    '推广例移除 [T] 无三连');

  const noTotal = structuredClone(original);
  noTotal.evidence = [{ kind: 'triple' }];
  noTotal.total = undefined;
  Support.assertDefaultRejects(noTotal, '原例移除总雷数');
  const lowerTotal = structuredClone(original);
  lowerTotal.evidence = [{ kind: 'triple' }, { kind: 'total', value: 25 }];
  lowerTotal.total = 25;
  Support.assertDefaultRejects(lowerTotal, '原例总雷数 26→25');
  const noTriple = structuredClone(original);
  noTriple.evidence = [{ kind: 'total', value: 26 }];
  noTriple.triple = false;
  Support.assertDefaultRejects(noTriple, '原例移除 [T] 无三连');
  const promotedLower = structuredClone(promoted);
  promotedLower.evidence = [{ kind: 'triple' }, { kind: 'total', value: 6 }];
  promotedLower.total = 6;
  Support.assertDefaultRejects(promotedLower, '推广例总雷数 7→6');
  const promotedNoTriple = structuredClone(promoted);
  promotedNoTriple.evidence = [{ kind: 'total', value: 7 }];
  promotedNoTriple.triple = false;
  Support.assertDefaultRejects(promotedNoTriple, '推广例移除 [T] 无三连');
}

function checkGroupCountVariation() {
  // One disjoint leaf triple is enough: variable group count must not be
  // hardcoded to three.  This is a key-condition change (1 group, 4 unknown
  // cells, 1 empty) from the original/promoted examples.
  const input = {
    N: 4,
    rows: ['....', '????', '????', '????'],
    target: { cell: 3, value: 1 },
    evidence: [{ kind: 'triple' }, { kind: 'total', value: 3 }],
    triple: true,
    total: 3,
  };
  const result = P.proveHint(structuredClone(input), {
    alternatives: true,
    preferences: { avoidRefutation: true, avoidCases: true, avoidAttention: true },
  });
  assert.equal(result.ok, true, result.error);
  assert.equal(result.method, '总雷数与无三连');
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.root.steps[0].rule.type, 'total-triple-capacity');
  assert(P.verifyProof(structuredClone(result.proof)).ok);
  const text = P.renderProofText(structuredClone(result.proof));
  const html = P.renderProofHtml(structuredClone(result.proof));
  assert.match(text, /这组三连至少有一格空/);
  assert.match(text, /只有 1 个空格/);
  assert.match(text, /全部空格都在这组里/);
  assert.match(text, /组外未知格全是雷/);
  assert.match(text, /绿框 A不在这组里/);
  assert(!/三组|容量|名额|份雷|[+≤=]/.test(text.split('\n').filter(line => !/^定理/.test(line.trim())).join('\n')));
  assert.equal((html.match(/class="ptriple-line"/g) || []).length, 1);
  const audit = Audit.auditProof(input, result);
  assert.deepEqual(audit.unmet, []);
  assert.equal(audit.renderedCardCount, 2);
  console.log('INFO 关键条件不同（1组/4未知格/1空）· total-triple-capacity · 2卡0分支 · audit=' + audit.classification + ' · unmet=[]');
}

function checkUnsupportedTemplate() {
  // A clique cap is a valid certificate but is not the leaf-triple empty
  // template.  The public writer must not disguise it as the new simple
  // template, and the default search must not select it as a direct human
  // proof when other candidates exist; preference truth is left to audit.
  const input = {
    N: 4,
    rows: ['?F?.', 'F..?', '?.??', 'F???'],
    target: { cell: 3, value: 1 },
    evidence: [{ kind: 'triple' }, { kind: 'total', value: 5 }],
    triple: true,
    total: 5,
  };
  const result = P.proveHint(structuredClone(input), {
    alternatives: true,
    preferences: { avoidRefutation: true, avoidCases: true, avoidAttention: true },
  });
  assert.equal(result.ok, true, result.error);
  assert(!result.proof.root.steps.some(step => step.rule?.type === 'total-triple-capacity'),
    '不支持空位模板的容量证法不得作为默认人类证明');
  const audit = Audit.auditProof(input, result);
  assert(audit.unmet.includes('avoidArithmetic'),
    '改选的算术候选必须诚实标出未满足避免算式偏好');
  const board = Support.clone(Support.ORIGINAL_BOARD);
  board.rows = input.rows.slice();
  board.target = { ...input.target };
  board.total = input.total;
  board.evidence = structuredClone(input.evidence);
  const ctx = Support.contextFrom(board);
  const old = Count.prove(ctx, ctx.facts, ctx.target);
  assert.equal(old?.steps?.[0]?.rule?.type, 'total-triple-capacity');
  assert.equal(old.steps[0].rule.caps[0].rule.type, 'clique');
  assert.throws(() => AlgebraView.totalCapacityCards(
    { facts: ctx.facts, clues: [], triple: true, total: ctx.total, target: ctx.target },
    old.steps[0], ctx.facts, ctx, 1), /不支持空位模板/,
    '非叶三连的旧容量证法不能冒充空位模板人证');
  console.log('INFO 复杂不支持模板：默认入口改选其它候选（audit.unmet=' +
    JSON.stringify(audit.unmet) + '），旧 clique 证法不被新模板冒充');
}

function main() {
  const input = checkFrozenInput();
  const original = checkOriginal(input);
  const promoted = checkPromoted();
  checkRejections(input, original.proof, promoted.input, promoted.proof);
  checkGroupCountVariation();
  checkUnsupportedTemplate();
  console.log('PASS: [T]+总雷数默认入口直接证明；原例与真推广均由同一入口生成并公共重放；关键前提移除后拒绝');
}

main();
