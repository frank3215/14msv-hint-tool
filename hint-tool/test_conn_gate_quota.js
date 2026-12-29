'use strict';
const assert = require('node:assert/strict');
const Core = require('./proof_core');
const Rules = require('./proof_rules');
const Cert = require('./proof_certificate');
const ProofSearch = require('./proof_search');
const Prover = require('./prover');

const DEFAULT_ROWS = [
  '........',
  '3.3.3.FF',
  '..213.42',
  '..3.3F?0',
  '......?1',
  '......F2',
  '.....4F?',
  '........',
];
const DEFAULT_CLUES = [{ cell: 8, value: 3 }, { cell: 12, value: 3 }];
const DEFAULT_TARGET = { cell: 9, value: 1 };

const THREE_GATE_ROWS = [
  '????????',
  'F......F',
  '.??????.',
  '.??2???.',
  '........',
  '????????',
  '????????',
  '????????',
];

function context(rows, clues, target) {
  const N = rows.length;
  const facts = Array.from(Core.parseRows(N, rows, false));
  return {
    N, n: N * N, rows, facts, clues,
    adj: Core.buildAdj(N), conn: true, target,
  };
}

function verifiedStep(ctx, step) {
  const checked = Cert.verifyProof({
    ...ctx,
    version: 1,
    mode: 'direct',
    root: { direct: true, steps: [step] },
  });
  assert.ok(checked.ok, checked.errors.join('；'));
  return checked;
}

{
  const ctx = context(DEFAULT_ROWS, DEFAULT_CLUES, DEFAULT_TARGET);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, DEFAULT_TARGET);
  assert.ok(step, '默认盘面应发现 conn-gate-quota');
  assert.equal(step.rule.type, 'conn-gate-quota');
  assert.equal(step.rule.core[0], 9);
  assert.equal(step.rule.cap, 3);
  assert.equal(step.rule.gates.length, 4);
  assert.deepEqual(step.conclusions, [{ cell: 9, val: Core.MINE }]);
  verifiedStep(ctx, step);

  const result = ProofSearch.proveHint({
    N: 8,
    rows: DEFAULT_ROWS,
    evidence: [...DEFAULT_CLUES.map(c => ({ kind: 'clue', ...c })), { kind: 'conn' }],
    target: DEFAULT_TARGET,
  }, { preferences: { avoidRefutation: true } });
  assert.ok(result.ok, result.error || result.proof?.verifyErrors?.join('；'));
  assert.equal(result.proof.mode, 'direct');
  assert.deepEqual(result.proof.root.steps.map(s => s.rule?.type), ['conn-gate-quota']);
  assert.equal(result.proof.selection.unmet.length, 0);
  const text = Prover.renderProofText(result.proof);
  const html = Prover.renderProofHtml(result.proof);
  assert.doesNotMatch(text, /未知推导规则|undefined|NaN/);
  assert.doesNotMatch(html, /未知推导规则|undefined|NaN/);
  assert.doesNotMatch(text, /去掉公共格|切口清空|切口为空|都是雷路必经切口/);
  assert.doesNotMatch(html, /去掉公共格|切口清空|切口为空|都是雷路必经切口/);
  assert.doesNotMatch(text, /此时还不预设两侧已有雷|此时不预设两侧已有雷/);
  assert.doesNotMatch(html, /此时还不预设两侧已有雷|此时不预设两侧已有雷/);
  assert.doesNotMatch(text, /名额/);
  assert.doesNotMatch(html, /名额/);
  assert.match(text, /在已经找到并校验的 4 个窄口里/);
  assert.match(text, /同时属于全部 4 个/);
  assert.match(text, /同时影响的窄口数量/);
  assert.match(text, /优先枚举点/);
  assert.match(text, /恰好是线索②（\(2,5\)=3）的全部未知邻格/);
  assert.match(text, /还剩 3 颗雷/);
  assert.match(text, /正好有 3 颗雷/);
  assert.ok(text.indexOf('同时影响的窄口数量') < text.indexOf('若目标无雷'), '选点理由应先于“若目标无雷”');
  assert.match(html, /在已经找到并校验的 4 个窄口里/);
  assert.match(html, /同时属于全部 4 个/);
  assert.ok(html.indexOf('同时影响的窄口数量') < html.indexOf('若目标无雷'), 'HTML 选点理由应先于“若目标无雷”');
  assert.match(text, /这个分支立即矛盾/);
  assert.match(html, /这个分支立即矛盾/);
  assert.doesNotMatch(text, /最自然|全盘最优|穷尽全盘|旗雷/);
  assert.doesNotMatch(html, /最自然|全盘最优|穷尽全盘|旗雷/);
  assert.match(text, /线索①/);
  assert.match(html, /线索①/);
  assert.match(text, /\(2,1\)=3/);
  assert.match(text, /窄口④/);
  assert.match(html, /什么是窄口？/);
  assert.match(html, /proof-wiki\.html#conn-gate-quota/);
  assert.ok(text.includes('\n窄口①'), '纯文本中每个窄口应换行');
  assert.ok(html.includes('>窄口</a>①') && html.includes('<br>窄口②'), 'HTML 中每个窄口应换行');
  for (const tag of ['窄口①（', '窄口②（', '窄口③（', '窄口④（']) {
    assert.ok(text.includes(tag), `纯文本每次提到 ${tag} 都应重复包含格子`);
  }
  assert.ok(html.includes('>窄口</a>①'), '第一次出现的窄口应链接到 Wiki');
  for (const tag of ['窄口①（', '窄口②（', '窄口③（', '窄口④（']) {
    assert.ok(html.includes(tag), `HTML 后续提到 ${tag} 都应重复包含格子`);
  }
}

{
  const ctx = context(THREE_GATE_ROWS, [{ cell: 27, value: 2 }], { cell: 11, value: 1 });
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, ctx.target);
  assert.ok(step, '泛化三通道棋盘应触发');
  assert.equal(step.rule.gates.length, 3);
  assert.equal(step.rule.cap, 2);
  verifiedStep(ctx, step);

  const proof = {
    version: 1, N: 8, rows: THREE_GATE_ROWS, facts: Array.from(ctx.facts),
    clues: ctx.clues, conn: true, target: ctx.target, mode: 'direct',
    root: { direct: true, steps: [step] },
  };
  const text = Prover.renderProofText(proof);
  const html = Prover.renderProofHtml(proof);
  assert.match(text, /在已经找到并校验的 3 个窄口里/);
  assert.match(html, /在已经找到并校验的 3 个窄口里/);
  assert.match(text, /同时属于全部 3 个/);
  assert.match(html, /同时属于全部 3 个/);
  assert.doesNotMatch(text, /四个窄口/);
  assert.doesNotMatch(html, /四个窄口/);
}

{
  const rows = [
    '?????????',
    '????F????',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '????F??.?',
    '?????????',
  ];
  const result = ProofSearch.proveHint({
    N: 9, rows,
    evidence: [{ kind: 'clue', cell: 38, value: 1 }, { kind: 'clue', cell: 41, value: 1 }, { kind: 'conn' }],
    target: { cell: 43, value: 1 },
  }, { preferences: { avoidRefutation: true } });
  assert.ok(result.ok, result.error || result.proof?.verifyErrors?.join('；'));
  assert.ok(Cert.verifyProof(result.proof).ok);
  const rule = result.proof.root.steps[0].rule;
  assert.equal(rule.type, 'conn-gate-quota');
  assert.equal(rule.gates.length, 3);
  assert.ok(rule.gates.every(g => g.cells.includes(43)), '目标应同时属于全部 3 个窄口');
  const text = Prover.renderProofText(result.proof);
  const html = Prover.renderProofHtml(result.proof);
  for (const out of [text, html]) {
    assert.match(out, /\(4,4\)、\(5,4\)、\(6,4\)/);
    assert.match(out, /\(4,5\)、\(5,5\)、\(6,5\)/);
    assert.match(out, /恰好是它的全部未知邻格/);
    assert.match(out, /所以这组正好有 1 颗雷/);
    assert.match(out, /这些线索看到的独有格互不重叠/);
    assert.match(out, /所以残组总共有 2 颗雷/);
    assert.match(out, /在已经找到并校验的 3 个窄口里/);
    assert.match(out, /同时属于全部 3 个/);
    assert.match(out, /同时影响的窄口数量/);
    assert.ok(out.indexOf('同时影响的窄口数量') < out.indexOf('若目标无雷'));
    assert.doesNotMatch(out, /残组总共至多|全盘最优|穷尽全盘|旗雷/);
  }
}

{
  // 容量等于通道数时，公共核可以为空，算子不得触发。
  const rows = THREE_GATE_ROWS.slice();
  rows[3] = '.??3???.';
  const ctx = context(rows, [{ cell: 27, value: 3 }], { cell: 11, value: 1 });
  assert.equal(Rules.findConnGateQuotaStep(ctx, ctx.facts, ctx.target), null);
}

{
  const ctx = context(DEFAULT_ROWS, DEFAULT_CLUES, DEFAULT_TARGET);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, DEFAULT_TARGET);
  const check = rule => Rules.verifyDerive(ctx, { ...step, rule }, ctx.facts, null);

  const tooLargeCap = JSON.parse(JSON.stringify(step.rule));
  tooLargeCap.cap = 4;
  assert.match(check(tooLargeCap), /配额|容量/);

  const badWitness = JSON.parse(JSON.stringify(step.rule));
  badWitness.gates[0].witness.b = 0;
  assert.ok(check(badWitness), '非已知雷见证必须被拒绝');

  const fakeCut = JSON.parse(JSON.stringify(step.rule));
  fakeCut.gates[3].witness = { kind: 'known', a: 14, b: 14 };
  assert.ok(check(fakeCut), '相同见证不能构成割');

  const overlap = JSON.parse(JSON.stringify(step.rule));
  overlap.gates[1].residual = [3];
  overlap.gates[1].cells = [9, 3];
  assert.ok(check(overlap), '残组越界/不一致必须被拒绝');

  const missingClue = JSON.parse(JSON.stringify(step.rule));
  missingClue.quota.cell = 10;
  assert.match(check(missingClue), /证据/);
}

{
  // 已知雷在完整盘面中已被安全格屏障断开时，违反 [C] 全局前提，校验器必须拒绝。
  const rows = ['..F..', '..1..', '?????', '.....', 'F...F'];
  const ctx = context(rows, [{ cell: 7, value: 1 }], { cell: 19, value: 1 });
  const info = Core.clueInfo(ctx.facts, ctx.clues[0], ctx.adj);
  const rule = {
    type: 'conn-gate-quota',
    quota: { cell: 7, value: 1 },
    core: [19],
    cap: 0,
    quotaM: info.m,
    quotaU: info.U.slice().sort((a, b) => a - b),
    gates: [{
      cells: [3, 19],
      residual: [3],
      witness: { kind: 'known', a: 2, b: 24 },
    }],
  };
  assert.match(Rules.validateConnGateQuotaRule(rule, ctx, ctx.facts), /切口/);
}

{
  // 多配额 + 多格核 + 饱和线索钉空：T2 结构的独立拒绝测试，防止放宽校验。
  const rows = [
    '???????.1',
    '????F??F?',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '????F??.?',
    '?????????',
  ];
  const clues = [{ cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 8, value: 1 }];
  const target = { cell: 43, value: 1 };
  const ctx = context(rows, clues, target);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, target);
  assert.ok(step, '多配额多核盘应生成步骤');
  assert.ok(Array.isArray(step.rule.quotas) && step.rule.quotas.length >= 2, '应引用>=2条配额线索');
  assert.ok(step.rule.core.length >= 2 && step.rule.core.includes(43), 'core 应含目标且>=2格');
  assert.ok(step.rule.gates.length >= 3, '应至少3个通道');
  verifiedStep(ctx, step);

  const proof = {
    version: 1, N: 9, rows, facts: Array.from(ctx.facts), clues, conn: true,
    target, mode: 'direct', root: { direct: true, steps: [step] },
  };
  const text = Prover.renderProofText(proof);
  const html = Prover.renderProofHtml(proof);
  for (const out of [text, html]) {
    assert.match(out, /核格之间分不出高下/);
    assert.ok(out.indexOf('公共核里若有雷') < out.indexOf('分不出高下'), '多核应先说明 pins 钉空');
    assert.ok(out.indexOf('分不出高下') < out.indexOf('优先枚举点'));
    assert.ok(out.indexOf('优先枚举点') < out.indexOf('若目标无雷'));
    assert.doesNotMatch(out, /唯一最好|唯一优先|最自然|全盘最优|穷尽全盘|旗雷/);
  }

  const check = rule => Rules.verifyDerive(ctx, { ...step, rule }, ctx.facts, null);

  // 移除钉空前提却保留多核：必须拒绝（其余核格未被证明安全）。
  const noPin = JSON.parse(JSON.stringify(step.rule));
  noPin.pins = [];
  assert.match(check(noPin), /钉空|饱和|公共核/);

  // 钉空线索不在证据中：必须拒绝。
  const badPinClue = JSON.parse(JSON.stringify(step.rule));
  badPinClue.pins[0].clue = { cell: 999, value: 1 };
  assert.match(check(badPinClue), /证据/);

  // 篡改联合容量：必须拒绝。
  const badCap = JSON.parse(JSON.stringify(step.rule));
  badCap.cap = step.rule.cap + 1;
  assert.match(check(badCap), /联合容量|容量/);

  // 残组重叠（重复计入）：必须拒绝。
  const overlap = JSON.parse(JSON.stringify(step.rule));
  overlap.gates[1].residual = overlap.gates[0].residual.slice();
  overlap.gates[1].cells = [...new Set([...overlap.core, ...overlap.gates[1].residual])].sort((a, b) => a - b);
  assert.match(check(overlap), /不交|重复|残组/);

  // 结论不是目标格：必须拒绝。
  const badConcl = Rules.verifyDerive(ctx, { ...step, conclusions: [{ cell: 7, val: Core.MINE }] }, ctx.facts, null);
  assert.ok(badConcl, '错误结论必须被拒绝');
}

{
  // R3-Z1：全盘无旗，clue-clue 双线索锚点。校验器必须独立重放两条容量义务与割分离。
  const rows = [
    '?????????',
    '????1????',
    '???.....?',
    '???..??.?',
    '??1..1?.?',
    '???..??.?',
    '???.....?',
    '???1???.?',
    '?????????',
  ];
  const clues = [{ cell: 13, value: 1 }, { cell: 38, value: 1 }, { cell: 41, value: 1 }, { cell: 66, value: 1 }];
  const target = { cell: 43, value: 1 };
  const ctx = context(rows, clues, target);
  const step = Rules.findConnGateQuotaStep(ctx, ctx.facts, target);
  assert.ok(step, '零旗双线索盘应生成 clue-clue 步骤');
  assert.ok(step.rule.gates.some(g => g.witness && g.witness.kind === 'clue-clue'), '至少一个 gate 用 clue-clue 见证');
  verifiedStep(ctx, step);
  const check = rule => Rules.verifyDerive(ctx, { ...step, rule }, ctx.facts, null);

  // 第二侧候选区不是该线索的未知邻格：必须拒绝。
  const badSide = JSON.parse(JSON.stringify(step.rule));
  badSide.gates[1].witness.cells2 = [21, 22];
  assert.ok(check(badSide), '越界候选区必须被拒绝');

  // 两侧挂同一条线索（不能强迫两颗不同雷）：必须拒绝。
  const sameClue = JSON.parse(JSON.stringify(step.rule));
  sameClue.gates[1].witness.clue2 = JSON.parse(JSON.stringify(sameClue.gates[1].witness.clue1));
  assert.ok(check(sameClue), '同一线索充当两侧必须被拒绝');

  // 虚报容量义务 need：重算不一致必须拒绝。
  const fakeNeed = JSON.parse(JSON.stringify(step.rule));
  fakeNeed.gates[1].witness.need2 = 5;
  assert.ok(check(fakeNeed), '虚报 need 必须被拒绝');

  // 把第二侧改到与第一侧同一区域（删 gate 后同分量）：必须拒绝。
  const sameComp = JSON.parse(JSON.stringify(step.rule));
  sameComp.gates[1].witness.clue2 = { cell: 13, value: 1 };
  sameComp.gates[1].witness.cells2 = [21, 22, 23];
  sameComp.gates[1].witness.need2 = 1;
  sameComp.gates[1].witness.outside2 = 0;
  assert.ok(check(sameComp), '两侧不分离的假割必须被拒绝');
}

console.log('PASS test_conn_gate_quota');
