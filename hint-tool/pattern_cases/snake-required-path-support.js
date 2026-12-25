'use strict';

// Shared checks for the two frozen total-count + [S] required-path examples.
// Both cases enter the real default P.proveHint with one argument and no options.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const Core = require('../proof_core');
const P = require('../prover');
const Certificate = require('../proof_certificate');
const View = require('../proof_snake_separator_chain_view');
const Audit = require('../scan_proof_audit');

const sha256 = value => crypto.createHash('sha256').update(value).digest('hex');
const clone = value => structuredClone(value);
const opOf = step => step.op || step.rule?.type;
const range = count => Array.from({ length: count }, (_, index) => index);

function assertFrozen(inputText, input, hashes) {
  assert.equal(JSON.stringify(input), inputText, '冻结 input 的文本未逐字保留');
  assert.equal(sha256(inputText), hashes.input, '冻结 input 哈希不符');
  assert.equal(sha256(JSON.stringify(input.evidence)), hashes.evidence,
    '最小 evidence 哈希不符');
  assert.equal(input.snake, true, '冻结 input 必须开启 [S]');
  assert(Number.isInteger(input.total), '冻结 input 必须携带授权总雷数');
  assert.deepEqual(input.evidence, [
    { kind: 'snake' },
    { kind: 'total', value: input.total },
  ], '最小 evidence 只能包含 [S] 与授权总雷数');
}

function runDefault(input) {
  const before = JSON.stringify(input);
  const result = P.proveHint(clone(input));
  assert.equal(result.ok, true, '真实默认无 options 入口失败：' + result.error);
  assert.equal(JSON.stringify(input), before, '真实默认入口不得修改冻结 input');
  const proof = result.proof;
  assert(proof, '默认入口没有返回 proof');
  assert.equal(proof.version, 2);
  assert.equal(proof.mode, 'direct');
  assert.equal(proof.snake, true);
  assert.equal(proof.total, input.total);
  return { result, proof };
}

function verifyReplay(input, proof) {
  const checked = Certificate.verifyProof(clone(proof));
  assert.equal(checked.ok, true, (checked.errors || []).join('；'));
  const trace = checked.trace;
  assert.equal(trace.version, 2);
  assert.equal(trace.scope, 'root');
  assert.equal(trace.status, 'proved');
  assert.deepEqual(trace.finish, { type: 'goal' });
  assert.deepEqual(trace.target, input.target);
  assert.deepEqual(trace.imports, []);
  assert.deepEqual(trace.assumptions, []);
  assert(!trace.children || trace.children.length === 0);
  assert.deepEqual(trace.before, Array.from(Core.parseRows(input.N, input.rows)));
  if (Object.hasOwn(trace, 'assumed'))
    assert.deepEqual(trace.assumed, trace.before);
  assert.equal(trace.after[input.target.cell], Core.SAFE);
  assert.deepEqual(
    Certificate.directGoalSteps(trace, input.target).map(entry => entry.index),
    range(trace.steps.length),
    '每一步都必须按原顺序进入目标依赖链一次'
  );
  assert.equal(proof.root.steps.length, trace.steps.length);
  trace.steps.forEach((entry, index) => {
    assert.equal(entry.index, index);
    assert.equal(entry.scope, 'root');
    assert.equal(entry.version, 2);
    assert(!entry.children || entry.children.length === 0);
    assert.deepEqual(entry.step, proof.root.steps[index]);
    if (index) assert.deepEqual(entry.before, trace.steps[index - 1].after);
  });
  assert.deepEqual(trace.steps.at(-1).after, trace.after);
  return { checked, trace };
}

function assertMechanism(input, proof, trace, expected) {
  const steps = proof.root.steps;
  const flagCells = [];
  for (let cell = 0; cell < input.N * input.N; cell++) {
    const row = Math.floor(cell / input.N), col = cell % input.N;
    if (input.rows[row][col] === 'F') flagCells.push(cell);
  }
  assert.equal(input.N, expected.N);
  assert.equal(input.total, expected.total);
  assert.equal(flagCells.length, expected.flags);
  assert.equal(steps.length, expected.steps);

  const source = steps[0];
  assert.equal(source.kind, 'bound');
  assert.equal(source.rule?.type, 'source');
  assert.deepEqual(source.rule.from, [{ kind: 'total' }]);
  assert.deepEqual(source.bound, {
    cells: expected.source.cells,
    side: 'exact',
    value: expected.source.value,
  });
  assert.deepEqual(trace.steps[0].refs, [{ kind: 'total' }]);
  assert.deepEqual(trace.steps[0].premises, [{
    ref: { kind: 'total' },
    fact: expected.source.bound ?? {
      cells: expected.source.cells,
      side: 'exact',
      value: expected.source.value,
    },
  }]);

  const cuts = steps
    .map((step, index) => ({ step, index }))
    .filter(item => opOf(item.step) === 'count.conn-separator');
  assert.equal(cuts.length, expected.cutCells.length, '必经分隔 cut 数不符');
  cuts.forEach(({ step, index }, cutIndex) => {
    const cutCell = expected.cutCells[cutIndex];
    assert.equal(step.kind, 'operator');
    assert.deepEqual(step.args, {});
    assert.deepEqual(step.children, []);
    assert.deepEqual(step.claims, [{
      id: cutIndex + 1,
      prop: {
        theory: 'count',
        body: { cells: [cutCell], side: 'min', value: 1 },
      },
    }]);
    assert.deepEqual(step.premises, [
      { kind: 'bound', scope: 'root', id: cutIndex + 1 },
      cutIndex === 0
        ? { kind: 'flag', cell: expected.firstCutFlag }
        : { kind: 'prop', scope: 'root', id: 1 },
    ]);
    assert.deepEqual(trace.steps[index].refs, step.premises);
    assert.deepEqual(trace.steps[index].facts, [{
      kind: 'prop',
      id: cutIndex + 1,
      scope: 'root',
      content: step.claims[0].prop,
    }]);

    const fill = steps[index + 1];
    assert(fill, '每个 cut 后必须有对应 count-fill');
    assert.equal(fill.kind, 'derive');
    assert.equal(fill.rule?.type, 'count-fill');
    assert.deepEqual(fill.rule.from, {
      kind: 'prop', scope: 'root', id: cutIndex + 1,
    });
    assert.deepEqual(fill.conclusions, [{ cell: cutCell, val: Core.MINE }]);
    assert.deepEqual(trace.steps[index + 1].refs, [fill.rule.from]);
  });

  const reductions = steps
    .filter(step => step.kind === 'bound' && step.rule?.type === 'reduce-known')
    .map(step => step.bound);
  assert.deepEqual(reductions, expected.reductions,
    '每次 cut 后缩小的精确格组或剩余雷数不符');

  const cover = steps.at(-1);
  assert.equal(cover.kind, 'operator');
  assert.equal(cover.op, 'bool.domino-partner-cover-safe');
  assert.deepEqual(cover.claims, [{
    id: expected.coverClaim,
    prop: {
      theory: 'bool',
      body: { cell: input.target.cell, val: Core.SAFE },
    },
  }]);
  assert(trace.steps.at(-1).refs.some(ref => ref.kind === 'bound'),
    '末尾安全结论必须读取前面的精确格组');
}

function verifyView(input, proof, trace, expected) {
  const rendered = View.render(clone(proof), clone(trace));
  assert(rendered, '严格完整 View 必须接受真实默认必经链');
  assert.equal(rendered.cards.length, expected.cards, '实际公开卡片数不符');
  const flattened = rendered.cards.flatMap(card => card.recordIndices);
  assert.deepEqual(rendered.cards.map(card => card.recordIndices),
    expected.cardRecordIndices, '每张卡覆盖的步骤不符');
  assert.deepEqual(rendered.recordIndices, range(expected.steps));
  assert.deepEqual(flattened, range(expected.steps),
    '每卡 recordIndices 未按原顺序恰好覆盖完整 trace');
  rendered.cards.forEach(card => {
    assert.equal(card.scope, 'root');
    assert.equal(card.role, 'derive');
    assert.deepEqual(card.before, trace.steps[card.recordIndices[0]].before);
    assert.deepEqual(card.after, trace.steps[card.recordIndices.at(-1)].after);
  });
  assert(rendered.html.includes('pfig'), '严格 View HTML 未生成棋盘图');
  assert(!/undefined|NaN/.test(rendered.html + rendered.text));

  const publicHtml = P.renderProofHtml(clone(proof));
  const publicText = P.renderProofText(clone(proof));
  assert.equal(typeof publicHtml, 'string');
  assert(publicHtml.includes('pfig'), '公共 HTML 未生成棋盘图');
  assert(publicHtml.includes('wr-'), '公共 HTML 缺少区域染色');
  assert(!publicHtml.includes('undefined') && !publicHtml.includes('NaN'));
  assert.equal(typeof publicText, 'string');
  assert(publicText.includes('目标必为空'), '公共文本缺少目标结论');
  assert(!publicText.includes('undefined') && !publicText.includes('NaN'));
  return rendered;
}

function assertRawGuards(proof, trace, cardCount) {
  const rejected = [
    ['top.extra=1', p => { p.extra = 1; }],
    ['top.extra=undefined', p => { p.extra = undefined; }],
    ['false flag junk', p => { p.multi = 'junk'; }],
    ['false flag null', p => { p.liar = null; }],
    ['false flag zero', p => { p.wall = 0; }],
    ['false flag object', p => { p.balance = {}; }],
    ['root.children=undefined', p => { p.root.children = undefined; }],
    ['root.children=[]', p => { p.root.children = []; }],
    ['root.imports nonempty', p => { p.root.imports.push({}); }],
    ['root.assumptions nonempty', p => { p.root.assumptions.push({}); }],
    ['own __proto__ field', p => {
      Object.defineProperty(p, '__proto__', {
        value: 1, enumerable: true, configurable: true, writable: true,
      });
      assert.equal(Object.getPrototypeOf(p), Object.prototype);
    }],
    ['own constructor field', p => {
      Object.defineProperty(p, 'constructor', {
        value: 1, enumerable: true, configurable: true, writable: true,
      });
    }],
    ['custom prototype', p => { Object.setPrototypeOf(p, {}); }],
    ['array symbol extra field', p => {
      p.root.steps[Symbol('extra-array-field')] = true;
    }],
    ['array non-enumerable extra field', p => {
      Object.defineProperty(p.root.steps, 'hidden', {
        value: true, enumerable: false, configurable: true, writable: true,
      });
    }],
    ['array hole', p => { delete p.root.steps[0]; }],
    ['non-enumerable array item', p => {
      Object.defineProperty(p.root.steps, '0', {
        value: p.root.steps[0],
        enumerable: false, configurable: true, writable: true,
      });
    }],
    ['negative zero field', p => { p.stats = -0; }],
  ];
  for (const [label, mutate] of rejected) {
    const candidate = clone(proof);
    mutate(candidate);
    assert.throws(() => View.renderChain(candidate, clone(trace)),
      `严格 View 必须拒绝 raw 变异：${label}`);
  }

  // The allowed spelling for an absent rule is either false or undefined.
  const allowed = clone(proof);
  for (const name of ['conn', 'outside', 'quad', 'triple', 'multi',
    'liar', 'wall', 'cancellation', 'cross', 'domino', 'p', 'e', 'balance']) {
    if (allowed[name] === false) allowed[name] = undefined;
  }
  assert.equal(View.renderChain(allowed, clone(trace)).cards.length, cardCount,
    'false 改 undefined 必须仍是允许的正例');
}

function findAndCheck(input, expected) {
  const { result, proof } = runDefault(input);
  const { trace } = verifyReplay(input, proof);
  assertMechanism(input, proof, trace, expected);
  const rendered = verifyView(input, proof, trace, expected);
  assertRawGuards(proof, trace, rendered.cards.length);
  const audit = Audit.auditProof(clone(input), result);
  assert.equal(audit.classification, 'verified-simple-candidate',
    '公共 Audit 分类不符：' + audit.reason);
  assert.equal(audit.renderedCardCount, expected.cards,
    '公共 Audit 卡数不符');
  assert.equal(audit.cardMetric?.renderError, null,
    '公共 Audit 渲染失败');
  return proof;
}

module.exports = {
  assertFrozen,
  assertMechanism,
  assertRawGuards,
  findAndCheck,
  runDefault,
  verifyReplay,
  verifyView,
};
