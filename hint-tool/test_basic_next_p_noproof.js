'use strict';

/*
 * Dedicated acceptance for the basic-next P no-proof gap.
 *
 * The frozen input is read-only. Positive discovery always calls the
 * production Prover.proveHint(input) without options, then replays through
 * the public verifier and renders with the public text/HTML entry points.
 * The same command also verifies the two fixture reject cases explicitly.
 */
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const Prover = require('./prover.js');
const Core = require('./proof_core.js');
const State = require('./proof_state.js');
const Operators = require('./proof_operators.js');
const Simple = require('./proof_wall2_simple.js');
const Wall2 = require('./wall2_core.js');
const Audit = require('./scan_proof_audit.js');
const Support = require('./pattern_cases/basic-next-p-noproof-support.js');
const Original = require('./pattern_cases/basic-next-p-noproof-original.js');
const Promoted = require('./pattern_cases/basic-next-p-noproof-promoted.js');

const clone = value => structuredClone(value);
const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const plainText = value => String(value).replace(/<[^>]*>/g, '');
const BANNED =
  /段分配|预算|名额|容量|坐标|算式|计数扣减|联立|反证|分类|假设|矛盾|份雷|枚举|undefined|NaN/;

function frozenInput() {
  const raw = fs.readFileSync(Support.FROZEN_INPUT_PATH);
  assert.equal(sha256(raw), Support.FROZEN_INPUT_SHA,
    '冻结 input 文件 SHA-256 不符');
  const input = JSON.parse(raw.toString('utf8'));
  assert.deepEqual(Object.keys(input).sort(),
    ['N', 'evidence', 'p', 'rows', 'target']);
  assert.equal(input.N, 8);
  assert.equal(input.p, true);
  assert.deepEqual(input.target, { cell: 7, value: 0 });
  assert.deepEqual(input.evidence, [
    { kind: 'clue', cell: 6, value: 1, p: true },
    { kind: 'clue', cell: 22, value: 2, p: true },
  ]);
  assert.equal(sha256(JSON.stringify(input.evidence)),
    Support.FROZEN_EVIDENCE_SHA, '冻结 evidenceSha256 不符');
  assert.equal(sha256(JSON.stringify(input.rows)),
    Support.FROZEN_ROWS_SHA, '冻结 rowsSha256 不符');
  return input;
}

function enumerateModels(input) {
  const N = input.N;
  const facts = Array.from(Core.parseRows(N, input.rows));
  const clues = input.evidence.filter(item => item.kind === 'clue');
  const related = new Set();
  for (const clue of clues)
    for (const cell of Wall2.ring(N, clue.cell))
      if (cell >= 0 && facts[cell] === -1) related.add(cell);
  const vars = [...related].sort((a, b) => a - b);
  const models = [];
  for (let mask = 0; mask < (1 << vars.length); mask++) {
    const st = Array.from(facts);
    vars.forEach((cell, index) => { st[cell] = (mask >> index) & 1; });
    const board = st.map(value => value === 1 ? 1 : 0);
    if (!clues.every(clue => {
      const digit = input.rows[Math.floor(clue.cell / N)][clue.cell % N];
      return Number(digit) === clue.value &&
        Wall2.clue(board, N, clue.cell) === clue.value;
    })) continue;
    models.push({ vars, st });
  }
  return { vars, models };
}

function figureStates(html, N) {
  const states = new Map();
  for (const match of html.matchAll(
    /<div class="pc ([^"]+)" style="grid-row:(\d+);grid-column:(\d+)"/g)) {
    const cell = (Number(match[2]) - 1) * N + Number(match[3]) - 1;
    const classes = match[1].split(/\s+/);
    const value = classes.includes('mine') || classes.includes('flag') ? 1
      : classes.includes('safe') || classes.includes('q') ||
        classes.includes('known') || classes.includes('hl') ? 0
        : classes.includes('blank') ? -1 : undefined;
    assert.notEqual(value, undefined, '未知的公共棋盘样式：' + match[1]);
    states.set(cell, value);
  }
  assert.equal(states.size, N * N, '公共 HTML 必须画全盘');
  return Array.from({ length: N * N }, (_, cell) => states.get(cell));
}

function checkFixture(fixture, label) {
  const ctx = Support.context(fixture.board);
  const input = Support.publicInput(ctx);
  const inputBefore = clone(input);
  const result = Prover.proveHint(clone(input));
  assert.deepEqual(input, inputBefore, label + ': 生产入口不得改写 input');
  assert.equal(result.ok, true,
    label + ': 默认无 options Prover.proveHint 失败：' + (result.error || ''));
  const proof = result.proof;
  assert.equal(proof.version, 2, label + ': 必须返回 v2 证明');
  assert.equal(proof.mode, 'direct', label + ': 必须返回直接证明');
  assert.equal(proof.p, true, label + ': 必须处于 [P] 模式');
  assert.deepEqual(proof.rows, input.rows);
  assert.deepEqual(proof.target, input.target);
  assert.deepEqual(proof.facts, Array.from(Core.parseRows(input.N, input.rows)));
  assert.deepEqual(proof.clues,
    input.evidence.map(({ cell, value }) => ({ cell, value })),
    label + ': proof clues 只能含原始最小线索');
  assert.equal(proof.root.steps.length, 1, label + ': 应为一步直接证明');
  const step = proof.root.steps[0];
  assert.equal(step.kind, 'operator');
  assert.equal(step.op, fixture.op);
  assert.deepEqual(step.args, fixture.expectedArgs,
    label + ': 证书参数必须来自当前盘面关系');
  assert.deepEqual(step.claims.map(claim => claim.prop.body), fixture.expected,
    label + ': 逐格声明不符');
  assert.deepEqual(step.premises, []);
  assert.deepEqual(step.children, []);
  assert.equal(proof.verified, true);
  assert.deepEqual(proof.verifyErrors, []);

  const checked = Prover.verifyProof(clone(proof));
  assert.equal(checked.ok, true,
    label + ': 公共证书重放失败：' + (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert.equal(trace.status, 'proved');
  assert.deepEqual(trace.assumptions, []);
  assert.equal(trace.steps.length, 1);
  assert.equal(trace.steps[0].step.op, fixture.op);
  assert.equal(trace.steps[0].children.length, 0);
  assert.equal(trace.steps[0].trust, 'atomic');

  // The same finder used by check_pattern must return the production root.
  const foundRoot = Support.find(Support.context(fixture.board),
    ctx.facts, ctx.target);
  assert.equal(foundRoot.steps.length, 1);
  assert.equal(foundRoot.steps[0].op, fixture.op);

  // Public text/HTML must be readable and show one real card.
  const text = Prover.renderProofText(clone(proof), clone(input));
  const html = Prover.renderProofHtml(clone(proof), clone(input));
  assert.equal(text.includes('尚未支持'), false, label + ': Text 不得报尚未支持');
  assert.equal(html.includes('尚未支持'), false, label + ': Html 不得报尚未支持');
  assert.equal(BANNED.test(plainText(text)), false,
    label + ': Text 含禁用措辞');
  assert.equal(BANNED.test(plainText(html)), false,
    label + ': Html 含禁用措辞');
  assert(text.includes('定理：目标必为空。'), label + ': 缺少定理行');
  assert(text.includes('第 1 步：A为空。'), label + ': 缺少目标标题');
  assert(text.includes('[P]'), label + ': 正文必须说明 [P] 规则');
  assert(text.includes('线索 ①') && text.includes('线索 ②'),
    label + ': 正文必须引用两条授权线索');
  assert((html.match(/data-proof-number=/g) || []).length === 1,
    label + ': 应呈现一张图卡');
  assert(html.includes('pwall2-simple-card'));
  assert(html.includes('①') && html.includes('②'),
    label + ': HTML 必须标出两条线索编号');
  const after = Array.from(Core.parseRows(input.N, input.rows));
  for (const claim of fixture.expected) after[claim.cell] = claim.val;
  assert.deepEqual(figureStates(html, input.N), after,
    label + ': HTML 盘面必须等于该步 after');
  assert.equal(after[input.target.cell], input.target.value,
    label + ': 图卡必须推出目标');

  // Public audit still sees one rendered card; the new operator is outside
  // scan_proof_audit's own whitelist (not in this task's write set).
  const audited = Audit.auditProof(clone(input), clone(result));
  assert.equal(audited.verified, true, label + ': 公共审计重放失败');
  assert.equal(audited.renderedCardCount, 1, label + ': 审计实际卡数应为 1');
  assert(audited.usedOperators.includes(fixture.op));
  assert(audited.flags.includes('formal-verified'));
  assert(audited.flags.includes('evidence-boundary-verified'));
  assert(audited.flags.includes('certificate-v2'));
  assert(audited.flags.includes('mode-direct'));

  // Independent model check: every model of the two minimal clues and board
  // facts must make the claimed cells safe.
  const { models } = enumerateModels(input);
  assert(models.length > 0, label + ': 最小证据下应有模型');
  for (const model of models) {
    for (const claim of fixture.expected) {
      if (claim.val === 0) assert.equal(model.st[claim.cell], 0,
        label + ': 模型给出声明格有雷');
    }
    assert.equal(model.st[input.target.cell], input.target.value,
      label + ': 模型与目标结论不符');
  }

  // Removing either minimal clue must stop the default production entry.
  for (const removed of [0, 1]) {
    const reduced = clone(input);
    reduced.evidence.splice(removed, 1);
    const failed = Prover.proveHint(clone(reduced));
    assert.equal(failed.ok, false,
      label + ': 去掉一条线索后默认入口不应再成功');
  }

  // Explicit key-premise rejection in the same command.
  const changedBoard = clone(fixture.board);
  fixture.reject.change(changedBoard);
  const changedCtx = Support.context(changedBoard);
  const changedState = State.createState(changedCtx, changedCtx.facts);
  assert.equal(Operators.inspectOperator(changedCtx, changedState, step), null,
    label + ': 缺少关键前提后仍接受旧步骤');
  const changedInput = Support.publicInput(changedCtx);
  const changedModels = enumerateModels(changedInput);
  assert(changedModels.models.some(model =>
    model.st[changedInput.target.cell] === 1 - changedInput.target.value),
    label + ': 拒例应确实存在目标取反的模型');
  console.log('关键前提移除后拒绝 ' + fixture.op + ' · ' + label);

  // Checker rejects tampered claims/args and accepts a valid subset.
  const snapshot = State.snapshot(State.createState(ctx, ctx.facts));
  const request = { step, claims: step.claims, premises: [] };
  assert(Simple.check(ctx, snapshot, request));
  const subset = clone(step);
  subset.claims = subset.claims.filter(claim =>
    claim.prop.body.cell === input.target.cell);
  assert(Simple.check(ctx, snapshot, { ...request, step: subset,
    claims: subset.claims }), label + ': 合法子集声明应被接受');
  for (const mutate of [
    bad => { bad.claims[0].prop.body.val = 1; },
    bad => { bad.claims[0].prop.body.cell = input.target.cell === 0 ? 1 : 0; },
    bad => { bad.claims.push(clone(bad.claims[0])); },
    bad => { bad.args.chain = bad.args.chain.slice().reverse(); },
    bad => { bad.args.flag = input.target.cell; },
  ]) {
    const bad = clone(step);
    mutate(bad);
    assert.equal(Simple.check(ctx, snapshot, { ...request, step: bad,
      claims: bad.claims }), false, label + ': 篡改步骤必须拒绝');
  }
  assert.equal(Simple.check({ ...ctx, p: false }, snapshot, request), false);
  assert.equal(Simple.check({ ...ctx, clues: [] }, snapshot, request), false);
  assert.equal(Simple.check({ ...ctx, clues: [...ctx.clues, { ...ctx.clues[0] }] },
    snapshot, request), false);

  // No total or supplied adjacency is consulted; other numeric cells only
  // supply safety and their digits are not read by the theorem.
  const noTotal = new Proxy(ctx, {
    get(object, key) {
      assert.notEqual(key, 'total', label + ': P 原子不得读取总雷数');
      assert.notEqual(key, 'adj', label + ': P 原子不得信任外部邻接表');
      return object[key];
    },
  });
  assert(Simple.check(noTotal, snapshot, request));
  assert([...Simple.generate(noTotal, snapshot)].some(item =>
    item.op === fixture.op));
  const otherDigits = clone(input);
  otherDigits.rows = otherDigits.rows.map((row, r) => [...row].map((ch, c) => {
    const cell = r * otherDigits.N + c;
    const clueCells = input.evidence.map(item => item.cell);
    if (clueCells.includes(cell) || !/[0-9]/.test(ch)) return ch;
    return ch === '0' ? '4' : '0';
  }).join(''));
  const otherFacts = Array.from(Core.parseRows(input.N, otherDigits.rows));
  const otherCtx = { ...ctx, rows: otherDigits.rows, facts: otherFacts };
  const otherSnapshot = State.snapshot(State.createState(otherCtx, otherFacts));
  const otherInfo = Simple.analyzeSharedChain(otherCtx, otherSnapshot, step.args);
  assert(otherInfo);
  assert.deepEqual(otherInfo.claims, fixture.expected,
    label + ': 其他数字只作为已知安全格，其数值不得参与结论');

  console.log('PASS ' + label + ' · 默认 Prover.proveHint 一步 ' + fixture.op +
    ' → 公共重放/渲染 1 卡 · 模型 ' + models.length +
    ' 个 · audit=' + audited.classification);
  return { input, result, checked, text, html, models };
}

function exhaustiveSharedChainSoundness() {
  const N = 5;
  const a = { cell: 6, value: 1 };
  const b = { cell: 16, value: 2 };
  const chain = [10, 11, 12];
  const ringA = Wall2.ring(N, a.cell);
  const ringB = Wall2.ring(N, b.cell);
  const chainSet = new Set(chain);
  assert(chain.every(cell => ringA.includes(cell) && ringB.includes(cell)),
    '独立枚举的共享链必须同时在两环上');
  const ringAOut = ringA.filter(cell => cell >= 0 && !chainSet.has(cell));
  const rows = ['.....', '.1...', '.....', '.2...', '.....'];
  let checkedCases = 0, checkedModels = 0, infoCases = 0;
  for (const flag of [17, 15]) {
    const ringBOut = ringB.filter(cell => cell >= 0 &&
      !chainSet.has(cell) && cell !== flag);
    for (let code = 0; code < 3 ** ringAOut.length; code++) {
      let value = code;
      const st = new Array(N * N).fill(0);
      for (const cell of chain) st[cell] = -1;
      st[flag] = 1;
      for (const cell of ringBOut) st[cell] = 0;
      for (const cell of ringAOut) {
        st[cell] = (value % 3) - 1;
        value = Math.floor(value / 3);
      }
      const ctx = {
        N, n: N * N, rows: rows.slice(), p: true,
        clues: [a, b], target: { cell: 0, value: 0 }, version: 2,
      };
      const snapshot = { version: 2, st: st.slice(), scope: 'root', facts: [] };
      const args = { a, b, chain: chain.slice(), flag };
      const info = Simple.analyzeSharedChain(ctx, snapshot, args);
      checkedCases++;
      if (!info) continue;
      infoCases++;
      const rel = new Set();
      for (const cell of [...ringA, ...ringB])
        if (cell >= 0 && st[cell] === -1) rel.add(cell);
      const vars = [...rel].sort((x, y) => x - y);
      for (let mask = 0; mask < (1 << vars.length); mask++) {
        const board = st.slice();
        vars.forEach((cell, index) => {
          board[cell] = (mask >> index) & 1;
        });
        if (Wall2.clue(board, N, a.cell) !== a.value) continue;
        if (Wall2.clue(board, N, b.cell) !== b.value) continue;
        checkedModels++;
        for (const claim of info.claims) {
          assert.equal(board[claim.cell], 0,
            '共享链原子声明了非安全格：' + claim.cell);
        }
      }
    }
  }
  assert(infoCases > 0 && checkedModels > 0, '独立枚举没有覆盖任何有效模型');
  console.log('PASS exhaustive shared-chain soundness · premise states ' +
    checkedCases + ' · operator cases ' + infoCases + ' · models ' +
    checkedModels);
}

function extraFlagStartOrientation() {
  const input = {
    N: 5,
    rows: ['?.???', '.1.??', '...??', 'F2???', '?????'],
    target: { cell: 1, value: 0 },
    evidence: [
      { kind: 'clue', cell: 6, value: 1, p: true },
      { kind: 'clue', cell: 16, value: 2, p: true },
    ],
    p: true,
  };
  const result = Prover.proveHint(clone(input));
  assert.equal(result.ok, true, '旗在链起点的推广例默认入口失败：' + result.error);
  assert.equal(result.proof.mode, 'direct');
  assert.equal(result.proof.root.steps.length, 1);
  const step = result.proof.root.steps[0];
  assert.equal(step.op, Simple.SHARED_CHAIN_SAFE);
  assert.deepEqual(step.args, {
    a: { cell: 6, value: 1 },
    b: { cell: 16, value: 2 },
    chain: [10, 11, 12],
    flag: 15,
  });
  assert.deepEqual(step.claims.map(claim => claim.prop.body),
    [{ cell: 1, val: 0 }, { cell: 5, val: 0 }, { cell: 10, val: 0 }]);
  const checked = Prover.verifyProof(clone(result.proof));
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  const text = Prover.renderProofText(clone(result.proof), clone(input));
  const html = Prover.renderProofHtml(clone(result.proof), clone(input));
  assert.equal(text.includes('尚未支持'), false);
  assert.equal(html.includes('尚未支持'), false);
  const { models } = enumerateModels(input);
  assert(models.length > 0);
  for (const model of models)
    for (const claim of step.claims.map(item => item.prop.body))
      assert.equal(model.st[claim.cell], 0,
        '旗在链起点的推广例不得声明非安全格');
  assert(models.some(model => model.st[7] === 1),
    '旗在链起点的推广例应保留链另一侧可放雷的模型');
  console.log('PASS flag-at-chain-start orientation · default Prover.proveHint ' +
    'one step → public replay/render · models ' + models.length);
}

function main() {
  const frozen = frozenInput();
  const originalInput = Support.publicInput(Support.context(Original.board));
  assert.deepEqual(frozen, originalInput,
    '冻结 input 必须与 original fixture 的公开输入一致');
  checkFixture(Original, 'original [P]8x8-26-10066@r20 target=7:0');
  checkFixture(Promoted, 'promoted N=5 shared-chain length 2 target=0:0');
  extraFlagStartOrientation();
  exhaustiveSharedChainSoundness();
  console.log('PASS basic-next P no-proof gap: frozen input hash, ' +
    'no-options production proof, public replay/rendering, true promotion, ' +
    'same-command key-premise rejection, checker rejects and soundness');
}

if (require.main === module) main();

module.exports = { frozenInput, enumerateModels, checkFixture,
  exhaustiveSharedChainSoundness };
